#!/bin/sh
# Install warpspec from GitHub Releases.
#
# One-liner (Linux x86_64 or arm64, or macOS on Apple silicon or Intel):
#   curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh
#
# Asset names match .github/workflows/release.yml:
#   warpspec-<tag>-x86_64-unknown-linux-gnu.tar.gz
#   warpspec-<tag>-aarch64-unknown-linux-gnu.tar.gz
#   warpspec-<tag>-aarch64-apple-darwin.tar.gz
#   warpspec-<tag>-x86_64-apple-darwin.tar.gz
#
# npm ships the same binaries: npx warpspec check Spec.tla, or npm install -g warpspec.
#
# Modified from avencera/speakrs, which started from https://github.com/japaric/trust.

DEFAULT_GIT="praveenperera/warpspec"
BIN="warpspec"
GEN="tla-gpu-gen"

help() {
    cat <<EOF
Install a binary release of warpspec from GitHub.

Usage:
    install.sh [options]

    curl -LSfs https://github.com/${DEFAULT_GIT}/releases/latest/download/install.sh | sh

Options:
    -h, --help        Display this message
    --git SLUG        GitHub repository (default ${DEFAULT_GIT})
    --tag TAG         Release tag (default latest)
    --to LOCATION     Install directory (default ~/.local/bin)
    --skill-dir DIR   Also install the agent skill as DIR/warpspec, such as
                      ~/.claude/skills or ~/.agents/skills
EOF
}

say() {
    echo "install.sh: $1" >&2
}

err() {
    if [ -n "${td:-}" ]; then
        rm -rf "$td"
    fi
    if [ -n "${staged:-}" ]; then
        rm -f "$staged"
    fi

    say "ERROR $1"
    exit 1
}

need() {
    if ! command -v "$1" > /dev/null 2>&1; then
        err "need $1 (command not found)"
    fi
}

need_value() {
    case ${2:-} in
        "" | --*)
            err "$1 requires a value"
            ;;
    esac
}

# expands a literal leading ~, as in --to=~/bin; the tildes are escaped because an
# unescaped one in a case pattern expands to $HOME and matches every path under it
expand_dest() {
    dest=$1
    case "$dest" in
        \~)
            dest=$HOME
            ;;
        \~/*)
            dest=$HOME/${dest#\~/}
            ;;
    esac
    printf '%s\n' "$dest"
}

# the glibc version of a Linux host, or nothing on musl (Alpine) and other libcs
glibc_version() {
    if command -v getconf > /dev/null 2>&1; then
        v=$(getconf GNU_LIBC_VERSION 2>/dev/null) || v=""
        case "$v" in
            "glibc "*)
                printf '%s\n' "${v#glibc }"
                return 0
                ;;
        esac
    fi
    if command -v ldd > /dev/null 2>&1; then
        # glibc's ldd prints "ldd (GNU libc) 2.35" first; musl's names musl
        v=$(ldd --version 2>&1 | head -n 1) || v=""
        case "$v" in
            *GNU* | *GLIBC* | *glibc*)
                printf '%s\n' "${v##* }"
                return 0
                ;;
        esac
    fi
    return 1
}

# the Linux binaries link glibc 2.28 or newer, as the npm package's shim checks
check_glibc() {
    glibc=$(glibc_version) \
        || err "no glibc found (musl, as on Alpine, is not supported); build from source instead: $from_source"
    major=${glibc%%.*}
    minor=${glibc#*.}
    minor=${minor%%.*}
    case "$major$minor" in
        *[!0-9]* | "")
            err "could not read the glibc version from '$glibc'; build from source instead: $from_source"
            ;;
    esac
    if [ "$major" -lt 2 ] || { [ "$major" -eq 2 ] && [ "$minor" -lt 28 ]; }; then
        err "glibc $glibc is older than 2.28, the oldest the binaries run on; build from source instead: $from_source"
    fi
}

# warpspec's GPU mode loads the CUDA driver at run time, so Linux ships glibc builds;
# Windows uses install.ps1
target_triple() {
    case "$(uname -s)/$(uname -m)" in
        Linux/x86_64 | Linux/amd64)
            printf 'x86_64-unknown-linux-gnu\n'
            ;;
        Linux/aarch64 | Linux/arm64)
            printf 'aarch64-unknown-linux-gnu\n'
            ;;
        Darwin/arm64)
            printf 'aarch64-apple-darwin\n'
            ;;
        Darwin/x86_64)
            # a shell under Rosetta reports x86_64 on Apple silicon
            if [ "$(sysctl -n hw.optional.arm64 2>/dev/null)" = 1 ]; then
                printf 'aarch64-apple-darwin\n'
            else
                printf 'x86_64-apple-darwin\n'
            fi
            ;;
        *)
            return 1
            ;;
    esac
}

# sha256sum is missing on older macOS, where shasum prints the same "<hash>  <file>" line
sha256() {
    if command -v sha256sum > /dev/null 2>&1; then
        sha256sum "$1"
    else
        shasum -a 256 "$1"
    fi
}

# copies $1 beside $2 and renames it over $2, so a failed copy keeps the old command and a
# running binary can be replaced; mktemp creates the file with an unpredictable name
install_bin() {
    staged=$(mktemp "$(dirname "$2")/.$(basename "$2").XXXXXX") || err "failed to create a file in $(dirname "$2")"
    cp "$1" "$staged" || err "failed to install $(basename "$2")"
    chmod 0755 "$staged" || err "failed to install $(basename "$2")"
    mv -f "$staged" "$2" || err "failed to install $(basename "$2")"
    staged=""
}

git=$DEFAULT_GIT
tag=""
dest=""
skill_dir=""

while test $# -gt 0; do
    case $1 in
        --git)
            need_value "$1" "${2:-}"
            git=$2
            shift
            ;;
        --help | -h)
            help
            exit 0
            ;;
        --tag)
            need_value "$1" "${2:-}"
            tag=$2
            shift
            ;;
        --to)
            need_value "$1" "${2:-}"
            dest=$2
            shift
            ;;
        --skill-dir)
            need_value "$1" "${2:-}"
            skill_dir=$2
            shift
            ;;
        *)
            err "unknown option: $1"
            ;;
    esac
    shift
done

need curl
need tar
need mkdir
need mktemp
need cp
need chmod
need mv
need rm
need uname
need awk
need dirname
need basename
if ! command -v sha256sum > /dev/null 2>&1 && ! command -v shasum > /dev/null 2>&1; then
    err "need sha256sum or shasum (command not found)"
fi

if [ -z "${HOME:-}" ]; then
    err "HOME is not set"
fi

# crates.io holds only the upstream package, so a fork builds from its own repository
if [ "$git" = "$DEFAULT_GIT" ]; then
    from_source="cargo install --locked warpspec"
else
    from_source="cargo install --locked --git https://github.com/$git warpspec"
fi

target=$(target_triple) \
    || err "no release binary for $(uname -s)/$(uname -m); the release covers Linux x86_64 and arm64, and macOS (Apple silicon and Intel). Elsewhere, build with: $from_source"
case "$target" in
    *-linux-gnu)
        check_glibc
        ;;
esac

if [ -z "$dest" ]; then
    dest=$HOME/.local/bin
fi
dest=$(expand_dest "$dest")

url="https://github.com/$git"
say "GitHub repository: $url"

if [ -z "$tag" ]; then
    latest_url=$(curl -fsSL -o /dev/null -w '%{url_effective}' "$url/releases/latest") \
        || err "failed to resolve the latest release of $git"
    case "$latest_url" in
        */releases/tag/*) ;;
        *)
            err "no GitHub release found for $git"
            ;;
    esac
    tag=${latest_url##*/}
    say "Tag: latest ($tag)"
else
    say "Tag: $tag"
fi
say "Target: $target"

base="$BIN-$tag-$target"
archive="$base.tar.gz"
download="$url/releases/download/$tag/$archive"
say "Downloading: $download"

td=$(mktemp -d 2>/dev/null || mktemp -d -t warpspec-install) \
    || err "failed to create a temporary directory"
curl -fsSL "$download" -o "$td/$archive" \
    || err "failed to download $download"
curl -fsSL "$url/releases/download/$tag/$base.sha256" -o "$td/$base.sha256" \
    || err "failed to download $base.sha256"

# sha256sum output, one "<hash>  <file>" line per uploaded asset
expected=$(awk -v f="$archive" '$2 == f || $2 == "*" f { print $1 }' "$td/$base.sha256")
actual=$(sha256 "$td/$archive" | cut -d ' ' -f 1)
if [ -z "$expected" ] || [ "$expected" != "$actual" ]; then
    err "checksum mismatch for $archive: expected ${expected:-nothing}, got $actual"
fi

tar -C "$td" -xzf "$td/$archive" || err "failed to extract $archive"
if [ ! -f "$td/$BIN" ] || [ ! -x "$td/$BIN" ]; then
    err "$archive does not contain an executable $BIN"
fi
has_gen=false
if [ -f "$td/$GEN" ] && [ -x "$td/$GEN" ]; then
    has_gen=true
else
    gen_kind=$("$td/$BIN" upgrade --print-generator 2>/dev/null || true)
    if [ "$gen_kind" != "generator: builtin" ]; then
        err "$archive holds neither an executable $GEN nor a $BIN with a built-in generator"
    fi
fi

say "Installing to: $dest"
mkdir -p "$dest" || err "failed to create $dest"
if [ "$has_gen" = true ]; then
    # pre-v0.3.0 releases run tla-gpu-gen beside warpspec, so install it first
    install_bin "$td/$GEN" "$dest/$GEN"
    install_bin "$td/$BIN" "$dest/$BIN"
    say "installed $BIN and $GEN $tag to $dest"
else
    install_bin "$td/$BIN" "$dest/$BIN"
    say "installed $BIN $tag to $dest"
fi

if [ -n "$skill_dir" ]; then
    skill_dir=$(expand_dest "$skill_dir")
    raw="https://raw.githubusercontent.com/$git/$tag/skills/warpspec"
    mkdir -p "$td/skill/examples" || err "failed to create a temporary directory"
    for f in SKILL.md examples/Lock.tla examples/Lock.cfg; do
        curl -fsSL "$raw/$f" -o "$td/skill/$f" || err "failed to download $raw/$f"
    done
    mkdir -p "$skill_dir" || err "failed to create $skill_dir"
    rm -rf "$skill_dir/warpspec"
    cp -R "$td/skill" "$skill_dir/warpspec" || err "failed to install the skill to $skill_dir/warpspec"
    say "installed the agent skill to $skill_dir/warpspec"
fi

rm -rf "$td"
td=""

run=$BIN
case ":$PATH:" in
    *:"$dest":*) ;;
    *)
        say "warning: $dest is not on PATH"
        run=$dest/$BIN
        ;;
esac

# the interpreter, the CPU JIT, Apple silicon Metal and NVIDIA direct PTX need no compiler, so
# only mention Rust
if ! command -v cargo > /dev/null 2>&1; then
    say "note: CPU checks (interpreter and Cranelift JIT), Apple silicon Metal and NVIDIA GPU checks need no Rust toolchain;"
    say "      stable Rust from https://rustup.rs is needed only for --cpu-backend rustc, for the rare spec neither the JIT nor the interpreter checks"
fi

say "run: $run check Spec.tla"
