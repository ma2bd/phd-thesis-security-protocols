#!/usr/bin/env bash
# Publish either the Verso manual (`manual`) or doc-gen4 API docs (`api`) for a source branch
# (`main` or `experiment`) into its slot on the `gh-pages` branch, preserving all other slots.
# Rewritten as a single orphan commit with `--force-with-lease` + retry so concurrent jobs cannot
# clobber each other and `gh-pages` does not accumulate HTML history.
#
# Usage: publish-gh-pages.sh <manual|api> <branch> <src_dir>
set -euo pipefail

MODE="${1:?usage: publish-gh-pages.sh <manual|api> <branch> <src_dir>}"
BRANCH="${2:?missing branch}"
SRC_DIR="${3:?missing src_dir}"

: "${REMOTE:=https://x-access-token:${GITHUB_TOKEN:?}@github.com/${GITHUB_REPOSITORY:?}.git}"
SHA_SHORT="${GITHUB_SHA:-local}"
SHA_SHORT="${SHA_SHORT:0:7}"
RUN_ID="${GITHUB_RUN_ID:-local}"

case "$MODE" in
  manual) LABEL="Verso manual" ;;
  api)    LABEL="API docs" ;;
  *)      echo "unknown mode: $MODE" >&2; exit 2 ;;
esac

write_landing() {
  cat > "$1/index.html" <<'HTML'
<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Security of Cryptographic Protocols — Lean 4 Formalisation</title>
  <style>
    body { font-family: system-ui, -apple-system, sans-serif; max-width: 44rem; margin: 3rem auto; padding: 0 1.25rem; line-height: 1.6; color: #1f2328; }
    h1 { font-size: 1.6rem; margin-bottom: 0.25rem; }
    p.sub { color: #57606a; margin-top: 0; }
    h2 { font-size: 1.15rem; margin-top: 2rem; border-bottom: 1px solid #d0d7de; padding-bottom: 0.3rem; }
    ul { padding-left: 1.25rem; }
    li { margin: 0.4rem 0; }
    a { color: #0969da; text-decoration: none; }
    a:hover { text-decoration: underline; }
    code { background: #f6f8fa; padding: 0.15em 0.35em; border-radius: 4px; font-size: 0.9em; }
  </style>
</head>
<body>
  <h1>Deciding Intruder Constraint Systems, Formalised</h1>
  <p class="sub">Lean 4 + Mathlib formalisation of Mathieu Baudet's PhD thesis (chapters 2–4).</p>
  <h2><code>main</code> branch (defended thesis algorithm)</h2>
  <ul>
    <li><a href="main/">Verso manual</a> — result-by-result report &amp; thesis label index</li>
    <li><a href="main/api/">API documentation</a> (doc-gen4)</li>
    <li><a href="https://github.com/ma2bd/phd-thesis-security-protocols/blob/pdf-main/main.pdf">Thesis PDF (<code>pdf-main</code>)</a></li>
  </ul>
  <h2><code>experiment</code> branch (positional arities, pending-set sweep, pruning &amp; S-inclusion)</h2>
  <ul>
    <li><a href="experiment/">Verso manual</a> — result-by-result report &amp; thesis label index</li>
    <li><a href="experiment/api/">API documentation</a> (doc-gen4)</li>
    <li><a href="https://github.com/ma2bd/phd-thesis-security-protocols/blob/pdf-experiment/main.pdf">Thesis PDF (<code>pdf-experiment</code>)</a></li>
  </ul>
  <h2>Source</h2>
  <ul>
    <li><a href="https://github.com/ma2bd/phd-thesis-security-protocols">GitHub repository</a></li>
  </ul>
</body>
</html>
HTML
}

WORKDIR="$(mktemp -d)"
trap 'rm -rf "$WORKDIR"' EXIT

for attempt in 1 2 3 4 5; do
  PUB="$WORKDIR/publish"
  rm -rf "$PUB"
  OLD_SHA=""
  if git -C "$WORKDIR" ls-remote --exit-code --heads "$REMOTE" gh-pages >/dev/null 2>&1; then
    git clone -q --depth 1 --branch gh-pages --single-branch "$REMOTE" "$PUB"
    OLD_SHA="$(git -C "$PUB" rev-parse HEAD)"
  else
    git init -q -b gh-pages "$PUB"
  fi

  if [ "$MODE" = "manual" ]; then
    SAVED_API=""
    if [ -d "$PUB/$BRANCH/api" ]; then
      SAVED_API="$WORKDIR/saved_api"
      rm -rf "$SAVED_API"
      mv "$PUB/$BRANCH/api" "$SAVED_API"
    fi
    rm -rf "$PUB/$BRANCH"
    mkdir -p "$PUB/$BRANCH"
    cp -a "$SRC_DIR/." "$PUB/$BRANCH/"
    if [ -n "$SAVED_API" ]; then
      mv "$SAVED_API" "$PUB/$BRANCH/api"
    fi
    write_landing "$PUB"
  else
    mkdir -p "$PUB/$BRANCH"
    rm -rf "$PUB/$BRANCH/api"
    cp -a "$SRC_DIR" "$PUB/$BRANCH/api"
  fi
  touch "$PUB/.nojekyll"

  if [ -n "$OLD_SHA" ]; then
    git -C "$PUB" checkout -q --orphan gh-pages-next
  fi
  git -C "$PUB" config user.name 'github-actions[bot]'
  git -C "$PUB" config user.email '41898282+github-actions[bot]@users.noreply.github.com'
  git -C "$PUB" add -A
  git -C "$PUB" commit -q -m "Publish ${LABEL} for ${BRANCH} at ${SHA_SHORT} (run ${RUN_ID})."

  if [ -n "$OLD_SHA" ]; then
    if git -C "$PUB" push --force-with-lease="refs/heads/gh-pages:${OLD_SHA}" "$REMOTE" HEAD:refs/heads/gh-pages; then
      exit 0
    fi
  else
    if git -C "$PUB" push "$REMOTE" HEAD:refs/heads/gh-pages; then
      exit 0
    fi
  fi

  if [ "$attempt" -eq 5 ]; then
    echo "::error::failed to push ${LABEL} to gh-pages after 5 attempts"
    exit 1
  fi
  sleep 5
done
