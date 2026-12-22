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
  -s) echo Linux ;;
  -m) echo aarch64 ;;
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
