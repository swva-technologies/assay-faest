#!/usr/bin/env bash
#
# Unpack the FAEST round-3 reference implementation from NIST's submission package (the one
# scripts/fetch_kat.sh takes the known-answer tests from, pinned by its SHA-256) into
# .lake/reference/src, and build, per parameter set, Assay's driver of the NIST signature API
# (differential/nist_sign_driver.c of the pinned Assay) with the reference's sources and its
# NIST generator, under AddressSanitizer and UBSan, as .lake/reference/<faest_...>.
# `lake exe diff` runs them. Needs OpenSSL's libcrypto (for the NIST generator).
#
# UBSan's alignment check is off: the Keccak code (XKCP's opt64) loads 64-bit lanes from
# unaligned addresses on purpose, which x86-64 allows.
#
# Usage (from the repository root): scripts/build_reference.sh
set -euo pipefail

PACKAGE_URL="https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/FAEST_round3.zip"
PACKAGE_SHA256="cd3d2228db4244a825e8931daf90c1ca6f795184339358f1b32c4f14fd64bc48"
REF_SUBDIR="nist_submission_round3/Reference_Implementation"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/.lake/reference"
SRC="$OUT/src"
DRIVER="$ROOT/.lake/packages/assay/differential/nist_sign_driver.c"
CC="${CC:-cc}"
FLAGS=(-O1 -g -std=gnu11 -fsanitize=address,undefined -fno-sanitize=alignment
  -fno-sanitize-recover=all -fno-omit-frame-pointer -DNDEBUG -DHAVE_OPENSSL -DFAEST_EXPORT=
  -DHAVE_RANDOMBYTES)

[ -f "$DRIVER" ] || { echo "missing $DRIVER: run lake build first" >&2; exit 1; }

if ! { [ -f "$SRC/.package-sha256" ] && [ "$(cat "$SRC/.package-sha256")" = "$PACKAGE_SHA256" ]; }; then
  work="$(mktemp -d)"
  trap 'rm -rf "$work"' EXIT
  curl -fsSL --retry 3 -o "$work/package.zip" "$PACKAGE_URL"
  echo "$PACKAGE_SHA256  $work/package.zip" | sha256sum -c --quiet -
  unzip -q "$work/package.zip" "$REF_SUBDIR/*" -d "$work/unpacked"
  rm -rf "$SRC"
  mkdir -p "$SRC"
  cp -R "$work/unpacked/$REF_SUBDIR/." "$SRC/"
  echo "$PACKAGE_SHA256" > "$SRC/.package-sha256"
fi

for dir in "$SRC"/faest_*; do
  name="$(basename "$dir")"
  # With HAVE_RANDOMBYTES, the reference's randomness.c draws from the NIST generator
  # (NIST-KATs/rng.c), as for its known-answer tests.
  "$CC" "${FLAGS[@]}" -I"$dir" -I"$dir/sha3" -o "$OUT/$name" "$DRIVER" "$dir"/*.c \
    "$dir"/sha3/*.c "$dir/NIST-KATs/rng.c" -lcrypto
  echo "built $OUT/$name"
done
