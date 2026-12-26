#!/usr/bin/env bash
# SPDX-License-Identifier: CC-BY-4.0
set -euo pipefail
cd "$(dirname "$0")"
python3 listings.py --check
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R latex/. "$work/"
for suffix in "" "-de"; do
    (cd "$work" && tectonic "main$suffix.tex")
    test -s "$work/main$suffix.pdf"
done
for suffix in "" "-de"; do
    cp "$work/main$suffix.pdf" "geometric-jacobians$suffix.pdf"
done
