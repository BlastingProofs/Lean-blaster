#!/usr/bin/env bash
# Install the compiler in the temporary directory of a fresh Linux x86_64 job.
set -euo pipefail
test "$(cat lean-toolchain)" = leanprover/lean4:v4.24.0
test "$(uname -sm)" = "Linux x86_64"
dest="${RUNNER_TEMP:?}/lean-4.24.0"
mkdir "$dest"
archive="$dest/lean.tar.zst"
curl -fLsS --retry 3 https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-linux.tar.zst -o "$archive"
printf '%s  %s\n' b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec "$archive" | sha256sum --check
tar --zstd -xf "$archive" --strip-components=1 -C "$dest"
"$dest/bin/lean" --version
echo "$dest/bin" >> "${GITHUB_PATH:?}"
