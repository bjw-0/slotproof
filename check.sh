#!/usr/bin/env bash
# Run from any directory. No global installs or writes to the checkout.
set -euo pipefail
cd -- "$(dirname -- "$0")"
for tool in node npm mktemp; do
  command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
done
node -e 'if(![22,24].includes(+process.versions.node.split(".")[0])) throw Error("Use Node 22 or 24")'
cache=${XDG_CACHE_HOME:-"$HOME/.cache"}
mkdir -p "$cache"
tmp=$(mktemp -d "$cache/slotproof.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"

echo '1/5  Engine, verifier and V8 coverage'
node coverage.mjs
echo '2/5  Independent input grammar'
node grammar.mjs
node --test certificate.test.mjs
echo '3/5  Mutation tests'
node mutations.mjs
node slotproof-reduce.mjs
node slotproof-reduce.mjs --demo

echo '4/5  Lean proofs and cross-language examples'
if ! lean --version 2>/dev/null | grep -q 'version 4\.19\.0,'; then
  if [[ $(uname -s)-$(uname -m) != Linux-x86_64 ]]; then
    echo 'Install Lean 4.19.0 on PATH for this platform.' >&2
    exit 1
  fi
  for tool in curl sha256sum tar zstd; do
    command -v "$tool" >/dev/null || { echo "Missing $tool" >&2; exit 1; }
  done
  curl -fsSL --retry 3 https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst -o "$tmp/lean.tar.zst"
  echo "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe  $tmp/lean.tar.zst" | sha256sum -c -
  tar --zstd -xf "$tmp/lean.tar.zst" -C "$tmp"
  export PATH="$tmp/lean-4.19.0-linux/bin:$PATH"
fi
lean --version
node bridge.mjs

echo '5/5  Offline browser interactions'
cp package.json package-lock.json browser.mjs "$tmp/"
npm ci --prefix "$tmp" --ignore-scripts --no-audit --no-fund
node "$tmp/browser.mjs" "$PWD/index.html"
echo 'All five checks passed.'
