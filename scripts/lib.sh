#!/usr/bin/env bash
# Shared defaults for the project proof-tool wrappers.

PROJECT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"

ISABELLE_RELEASE="${ISABELLE_RELEASE:-${ISABELLE:-$HOME/fv/toolchains/isabelle/Isabelle2026/bin/isabelle}}"
AFP_RELEASE="${AFP_RELEASE:-${AFP:-$HOME/fv/toolchains/afp-2026}}"

ISABELLE_DEV="${ISABELLE_DEV:-$HOME/fv/toolchains/isabelle/Isabelle2025-2/bin/isabelle}"
AFP_DEV="${AFP_DEV:-$HOME/fv/toolchains/afp}"
AUTOCORRODE="${AUTOCORRODE:-$HOME/fv/src/autocorrode}"
BROWNIAN_DIR="${BROWNIAN_DIR:-$PROJECT_DIR/../Brownian_Motion}"
ITO_SERVER="${ITO_SERVER:-ito}"

absolute_path() {
  local path=$1 dir base
  if [[ $path = /* ]]; then
    printf '%s\n' "$path"
  else
    dir=$(dirname -- "$path")
    base=$(basename -- "$path")
    printf '%s/%s\n' "$(cd -- "$dir" && pwd)" "$base"
  fi
}

require_executable() {
  [[ -x $1 ]] || {
    printf 'error: executable not found: %s\n' "$1" >&2
    exit 1
  }
}
