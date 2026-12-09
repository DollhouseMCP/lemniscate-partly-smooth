#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
if grep -rnE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b' \
    LemniscateDyadic LemniscateDyadic.lean Axioms.lean Controls.lean; then
  exit 1
fi
test -z "$(git log --format=%H -- vendor/)"
test -z "$(git status --porcelain --untracked-files=all -- vendor/)"
bash scripts/fetch_chudnovsky.sh
