use eyre::{Result, ensure, eyre};
use flate2::read::GzDecoder;
use modal::{AppLookupParams, Client, ExecParams, Image, Sandbox, SandboxCreateParams};
use std::{
    env, fs,
    io::Read,
    path::Path,
    time::{Duration, Instant},
};

const DIR: &str = "/root";
const BUDGET: Duration = Duration::from_secs(17 * 60);

#[tokio::main]
async fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let bundle = args.next().ok_or_else(|| eyre!("missing archive"))?;
    let out = args
        .next()
        .ok_or_else(|| eyre!("missing output directory"))?;
    let tools = env::var("GPU_SANITIZERS")?;
    let mut file = fs::File::open(bundle)?;
    fs::create_dir_all(&out)?;
    let client = Client::from_env()?;
    let app = client
        .app_from_name(
            "tla-gpu-verify",
            AppLookupParams {
                create_if_missing: true,
                ..Default::default()
            },
        )
        .await?;
    let image = Image::from_registry("nvidia/cuda:12.8.1-devel-ubuntu24.04");
    let sandbox = client
        .create_sandbox(
            &app,
            &image,
            SandboxCreateParams {
                gpu: Some("L40S".into()),
                timeout: Some(Duration::from_secs(20 * 60)),
                workdir: Some(DIR.into()),
                env: [
                    ("GPU_SANITIZERS".into(), tools),
                    ("CUDA_CACHE_PATH".into(), "/root/.nv-cache".into()),
                    ("CUDA_CACHE_MAXSIZE".into(), (4u64 << 30).to_string()),
                ]
                .into(),
                ..Default::default()
            },
        )
        .await?;
    let result = verify(&sandbox, &mut file, Path::new(&out)).await;
    if let Err(error) = sandbox.terminate().await {
        if result.is_ok() {
            return Err(error.into());
        }
        eprintln!("Sandbox shutdown failed: {error}");
    }
    result
}

async fn verify(sandbox: &Sandbox, file: &mut fs::File, out: &Path) -> Result<()> {
    let start = Instant::now();
    // gpu-build always packs one top-level directory, whose name is user-selected
    let mut upload = sandbox
        .exec(
            ["tar", "-xzf", "-", "--strip-components=1"],
            ExecParams::default(),
        )
        .await?;
    let mut buf = vec![0; 512 * 1024];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        upload.stdin.write(&buf[..n]).await?;
    }
    upload.stdin.close().await?;
    let unpack = upload.output().await?;
    ensure!(
        unpack.exit_code == 0,
        "unpacking failed: {}",
        String::from_utf8_lossy(&unpack.stderr)
    );
    let seconds = BUDGET.saturating_sub(start.elapsed()).as_secs();
    ensure!(seconds > 0, "bundle transfer exceeded the time limit");
    let run = sandbox
        .exec(
            [
                "timeout",
                "-s",
                "KILL",
                &seconds.to_string(),
                "./xtask",
                "verify",
                "gpu-run",
                "--bundle",
                DIR,
            ],
            ExecParams {
                pty: true,
                ..Default::default()
            },
        )
        .await?
        .output()
        .await?;
    let log = format!(
        "{}\nexit {}, {} s in the container\n",
        String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n"),
        run.exit_code,
        start.elapsed().as_secs()
    );
    fs::write(out.join("run.log"), &log)?;
    println!("{log}");
    let mut args = vec!["tar", "-czf", "-"];
    for dir in ["results", "src/results/gpu/verify"] {
        if sandbox
            .exec(["test", "-d", dir], ExecParams::default())
            .await?
            .output()
            .await?
            .exit_code
            == 0
        {
            args.push(dir);
        }
    }
    if args.len() > 3 {
        let data = sandbox
            .exec(args, ExecParams::default())
            .await?
            .output()
            .await?;
        ensure!(
            data.exit_code == 0,
            "packing failed: {}",
            String::from_utf8_lossy(&data.stderr)
        );
        tar::Archive::new(GzDecoder::new(&data.stdout[..])).unpack(out)?;
    }
    ensure!(run.exit_code == 0, "gpu-run exited {}", run.exit_code);
    Ok(())
}
