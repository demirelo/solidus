#!/usr/bin/env bash
# Offline regression: model a Linux arm64 host without qemu, never run installers.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/bin" "$tmp/home"
cat >"$tmp/bin/uname" <<'STUB'
#!/bin/sh
case "$1" in
  -s) echo "${STUB_OS:-Linux}" ;;
  -m) echo "${STUB_ARCH:-aarch64}" ;;
  *) exit 99 ;;
esac
STUB
for name in curl git jq uv elan lake qemu-x86_64; do
    ln -s forbidden "$tmp/bin/$name"
done
rm "$tmp/bin/qemu-x86_64"
cat >"$tmp/bin/forbidden" <<'STUB'
#!/bin/sh
printf '%s\n' "$0 $*" >>"$COMMANDS"
exit 90
STUB
# The setup script also uses dirname; use a standalone path without system qemu.
ln -s "$(command -v dirname)" "$tmp/bin/dirname"
chmod +x "$tmp/bin/uname" "$tmp/bin/forbidden"
status=0
env HOME="$tmp/home" PATH="$tmp/bin" COMMANDS="$tmp/commands" \
    /bin/bash "$ROOT/scripts/setup.sh" >"$tmp/output" 2>&1 || status=$?
test "$status" -eq 1
grep -q 'Linux ARM64 needs qemu-x86_64' "$tmp/output"
test ! -e "$tmp/commands"
printf 'PASS: Linux ARM64 setup fails before running installers without qemu\n'

# --check and argument handling: same stubs, no HOME, no stubbed tool may run.
expect() {
    local want="$1" os="$2" arch="$3" text="$4" got=0
    shift 4
    env -i PATH="$tmp/bin" COMMANDS="$tmp/commands" STUB_OS="$os" STUB_ARCH="$arch" \
        /bin/bash "$ROOT/scripts/setup.sh" "$@" >"$tmp/output" 2>&1 || got=$?
    if [[ "$got" -ne "$want" ]] || ! grep -Fq -- "$text" "$tmp/output" ||
        [[ -e "$tmp/commands" ]]; then
        printf 'FAIL: setup.sh %s on %s/%s: exit %s, want %s\n' "$*" "$os" "$arch" "$got" "$want" >&2
        cat "$tmp/output" >&2
        exit 1
    fi
}
expect 1 Linux aarch64 'Linux ARM64 needs qemu-x86_64' --check
expect 0 Linux x86_64 'forge: not found' --check
expect 0 Darwin arm64 'uv: found' --check
expect 1 FreeBSD amd64 'setup supports macOS and Linux only' --check
expect 0 FreeBSD amd64 'usage: ' --help
expect 0 FreeBSD amd64 'usage: ' -h
expect 2 Linux x86_64 'unknown argument: --bogus' --bogus
expect 2 Linux x86_64 'unknown argument: ' ''
expect 2 Linux x86_64 'expected at most one argument' --check --help
ln -s forbidden "$tmp/bin/qemu-x86_64"
expect 0 Linux aarch64 'required host prerequisites: found' --check
rm "$tmp/bin/jq"
expect 1 Linux x86_64 'missing system prerequisites: jq' --check
ln -s forbidden "$tmp/bin/jq"
printf 'PASS: setup --check and argument handling run no stubbed tools\n'

# Without arguments, setup must still go on to the install steps.
status=0
env HOME="$tmp/home" PATH="$tmp/bin" COMMANDS="$tmp/commands" \
    /bin/bash "$ROOT/scripts/setup.sh" >"$tmp/output" 2>&1 || status=$?
test "$status" -eq 90
grep -q 'uv python install 3.12' "$tmp/commands"
printf 'PASS: setup without arguments still reaches the install steps\n'
