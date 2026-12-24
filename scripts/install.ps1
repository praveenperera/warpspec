# Install warpspec from GitHub Releases on Windows x64.
#
# One-liner (PowerShell), run in a scope of its own so the script's preferences stay there:
#   & ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1)))
#
# With options:
#   & ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1))) -Tag v0.4.0
#
# Asset names match .github/workflows/release.yml:
#   warpspec-<tag>-x86_64-pc-windows-msvc.zip
#   warpspec-<tag>-x86_64-pc-windows-msvc.sha256
#
# npm ships the same binaries: npx warpspec check Spec.tla, or npm install -g warpspec.
# Linux and macOS use install.sh.

[CmdletBinding()]
param(
    # GitHub repository
    [string]$Git = "praveenperera/warpspec",
    # Release tag (default latest)
    [string]$Tag = "",
    # Install directory (default ~\.local\bin)
    [string]$To = "",
    # Also install the agent skill as <SkillDir>\warpspec, such as ~\.claude\skills
    [string]$SkillDir = "",
    # Where the release assets are, as <ReleaseUrl>/<tag>/<asset>; for testing
    [string]$ReleaseUrl = "",
    [switch]$Help
)

$ErrorActionPreference = "Stop"
# Windows PowerShell's progress bar slows downloads down many times over
$ProgressPreference = "SilentlyContinue"
# Windows PowerShell 5.1 may not offer TLS 1.2, which GitHub requires
if ($PSVersionTable.PSVersion.Major -lt 6) {
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
}

$Bin = "warpspec.exe"
$Target = "x86_64-pc-windows-msvc"
# crates.io holds only the upstream package, so a fork builds from its own repository
$FromSource = if ($Git -eq "praveenperera/warpspec") {
    "cargo install --locked warpspec"
} else {
    "cargo install --locked --git https://github.com/$Git warpspec"
}

function Say([string]$Message) {
    [Console]::Error.WriteLine("install.ps1: $Message")
}

function Fail([string]$Message) {
    throw "install.ps1: ERROR $Message"
}

# replaces the warpspec.exe in $To with the one in $From. A running warpspec.exe can be renamed
# but not overwritten, so the old binary moves aside first and moves back if the new one cannot
# take its place
function Install-Binary([string]$From, [string]$To) {
    # earlier upgrades leave the binaries that were running then; most have exited by now
    Get-ChildItem -LiteralPath $To -Filter ".$Bin.*.old" -Force -ErrorAction SilentlyContinue |
        Remove-Item -Force -ErrorAction SilentlyContinue
    $id = [guid]::NewGuid().ToString("N")
    $dest = Join-Path $To $Bin
    $new = Join-Path $To ".$Bin.$id.new"
    $old = Join-Path $To ".$Bin.$id.old"
    $moved = $false
    try {
        Copy-Item -LiteralPath (Join-Path $From $Bin) -Destination $new
        if (Test-Path -LiteralPath $dest) {
            Move-Item -LiteralPath $dest -Destination $old
            $moved = $true
        }
        Move-Item -LiteralPath $new -Destination $dest
    } catch {
        $err = $_.Exception.Message
        Remove-Item -LiteralPath $new -Force -ErrorAction SilentlyContinue
        if ($moved) {
            Move-Item -LiteralPath $old -Destination $dest -ErrorAction SilentlyContinue
        }
        Fail "failed to install to ${To}: $err"
    }
    if ($moved) {
        Remove-Item -LiteralPath $old -Force -ErrorAction SilentlyContinue
    }
}

# resolves $Path as PowerShell's own commands do: against the current location, with ~ as home
function Resolve-Dir([string]$Path) {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Path)
}

if ($Help) {
    @"
Install a binary release of warpspec from GitHub on Windows x64.

Usage:
    & ([scriptblock]::Create((irm https://github.com/$Git/releases/latest/download/install.ps1)))

    install.ps1 [-Git SLUG] [-Tag TAG] [-To DIR] [-SkillDir DIR]

Options:
    -Git SLUG       GitHub repository (default $Git)
    -Tag TAG        Release tag (default latest)
    -To DIR         Install directory (default ~\.local\bin)
    -SkillDir DIR   Also install the agent skill as DIR\warpspec, such as ~\.claude\skills
"@
    return
}

# a 32-bit PowerShell on 64-bit Windows reports x86 and keeps the real architecture here
$arch = if ($env:PROCESSOR_ARCHITEW6432) { $env:PROCESSOR_ARCHITEW6432 } else { $env:PROCESSOR_ARCHITECTURE }
if ($arch -ne "AMD64") {
    Fail "no release binary for Windows on $arch; the Windows release covers x64. Build with: $FromSource"
}

if (-not $To) { $To = Join-Path $HOME ".local\bin" }
$To = Resolve-Dir $To

$url = "https://github.com/$Git"
Say "GitHub repository: $url"
if (-not $Tag) {
    try {
        $Tag = (Invoke-RestMethod -UseBasicParsing -Uri "https://api.github.com/repos/$Git/releases/latest").tag_name
    } catch {
        Fail "failed to resolve the latest release of ${Git}: $($_.Exception.Message)"
    }
    if (-not $Tag) { Fail "no GitHub release found for $Git" }
    Say "Tag: latest ($Tag)"
} else {
    Say "Tag: $Tag"
}
if ($Tag -match '^v0\.[0-2]\.') {
    Fail "warpspec $Tag is too old to install; the oldest supported release is v0.3.0"
}
Say "Target: $Target"

if (-not $ReleaseUrl) { $ReleaseUrl = "$url/releases/download" }
$base = "warpspec-$Tag-$Target"
$archive = "$base.zip"
$download = "$ReleaseUrl/$Tag/$archive"
Say "Downloading: $download"

$td = Join-Path ([IO.Path]::GetTempPath()) ("warpspec-install-" + [guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $td | Out-Null
try {
    try {
        Invoke-WebRequest -UseBasicParsing -Uri $download -OutFile (Join-Path $td $archive)
    } catch {
        Fail "failed to download ${download}: $($_.Exception.Message)"
    }
    try {
        Invoke-WebRequest -UseBasicParsing -Uri "$ReleaseUrl/$Tag/$base.sha256" -OutFile (Join-Path $td "$base.sha256")
    } catch {
        Fail "failed to download $base.sha256: $($_.Exception.Message)"
    }

    # sha256sum output, one "<hash>  <file>" line per uploaded asset, "*<file>" in binary mode
    $expected = Get-Content -LiteralPath (Join-Path $td "$base.sha256") |
        ForEach-Object { $f = -split $_; if ($f.Count -ge 2 -and ($f[1] -eq $archive -or $f[1] -eq "*$archive")) { $f[0] } } |
        Select-Object -First 1
    $actual = (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $td $archive)).Hash.ToLowerInvariant()
    if (-not $expected -or $expected.ToLowerInvariant() -ne $actual) {
        Fail "checksum mismatch for ${archive}: expected $(if ($expected) { $expected } else { 'nothing' }), got $actual"
    }

    $extracted = Join-Path $td "archive"
    try {
        Expand-Archive -LiteralPath (Join-Path $td $archive) -DestinationPath $extracted
    } catch {
        Fail "failed to extract ${archive}: $($_.Exception.Message)"
    }
    if (-not (Test-Path -LiteralPath (Join-Path $extracted $Bin) -PathType Leaf)) {
        Fail "$archive does not contain $Bin"
    }
    $runs = $false
    try {
        & (Join-Path $extracted $Bin) --version | Out-Null
        $runs = $LASTEXITCODE -eq 0
    } catch {
        $runs = $false
    }
    if (-not $runs) { Fail "the downloaded $Bin does not run on this system" }

    Say "Installing to: $To"
    New-Item -ItemType Directory -Force -Path $To | Out-Null
    Install-Binary $extracted $To
    Say "installed $Bin $Tag to $To"

    if ($SkillDir) {
        $SkillDir = Resolve-Dir $SkillDir
        $raw = "https://raw.githubusercontent.com/$Git/$Tag/skills/warpspec"
        $skill = Join-Path $td "skill"
        New-Item -ItemType Directory -Force -Path (Join-Path $skill "examples") | Out-Null
        foreach ($f in @("SKILL.md", "examples/Lock.tla", "examples/Lock.cfg")) {
            try {
                Invoke-WebRequest -UseBasicParsing -Uri "$raw/$f" -OutFile (Join-Path $skill $f)
            } catch {
                Fail "failed to download $raw/${f}: $($_.Exception.Message)"
            }
        }
        New-Item -ItemType Directory -Force -Path $SkillDir | Out-Null
        $installed = Join-Path $SkillDir "warpspec"
        if (Test-Path -LiteralPath $installed) { Remove-Item -LiteralPath $installed -Recurse -Force }
        Copy-Item -LiteralPath $skill -Destination $installed -Recurse
        Say "installed the agent skill to $installed"
    }
} finally {
    Remove-Item -LiteralPath $td -Recurse -Force -ErrorAction SilentlyContinue
}

$run = "warpspec"
$onPath = ($env:PATH -split ";") | Where-Object { $_ -and ($_.TrimEnd("\") -eq $To.TrimEnd("\")) }
if (-not $onPath) {
    Say "warning: $To is not on PATH; add it for new terminals with:"
    Say "  [Environment]::SetEnvironmentVariable('Path', [Environment]::GetEnvironmentVariable('Path', 'User') + ';$To', 'User')"
    $run = Join-Path $To $Bin
}

# the interpreter, the CPU JIT and NVIDIA direct PTX need no compiler, so only mention Rust
if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
    Say "note: CPU checks (interpreter and Cranelift JIT) and NVIDIA GPU checks need no Rust toolchain;"
    Say "      stable Rust from https://rustup.rs and the Visual Studio C++ build tools are needed only for --cpu-backend rustc,"
    Say "      for the rare spec neither the JIT nor the interpreter checks"
}

Say "run: $run check Spec.tla"
