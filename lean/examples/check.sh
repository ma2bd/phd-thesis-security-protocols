#!/usr/bin/env bash
# Run every example through the executable and compare the verdict's first line with
# `examples/expected.tsv`. The compile-time pins of `Tool/Pins.lean` cover seven of the inputs;
# this covers all of them, and it is what catches a verdict changing by accident — as
# `nonconfluent.txt`'s did when the interreducedness check was added ahead of the confluence one.
#
# Changing a message is a deliberate act, so updating the expectations is part of the change:
#   ./examples/check.sh --update
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=./.lake/build/bin/decide-constraints
[ -x "$BIN" ] || { echo "build first: lake build decide-constraints" >&2; exit 1; }

generate() {
  for f in examples/*.txt; do
    printf '%s\t%s\n' "$(basename "$f")" "$("$BIN" "$f" 2>&1 | head -1)"
  done
}

if [ "${1-}" = "--update" ]; then
  generate > examples/expected.tsv
  echo "examples/expected.tsv updated ($(wc -l < examples/expected.tsv) inputs)"
else
  generate > /tmp/examples-actual.$$
  if diff -u examples/expected.tsv /tmp/examples-actual.$$; then
    echo "all $(wc -l < examples/expected.tsv) examples answer as recorded"
    rm -f /tmp/examples-actual.$$
  else
    rm -f /tmp/examples-actual.$$
    echo "a verdict changed; if that was intended, run ./examples/check.sh --update" >&2
    exit 1
  fi
fi
