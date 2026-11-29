#!/usr/bin/env bash
set -euo pipefail
source "$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/lib.sh"
require_executable "$ISABELLE_RELEASE"
exec "$ISABELLE_RELEASE" build -b -j 2 -o threads=4 \
  -d "$AFP_RELEASE/thys/Kolmogorov_Chentsov" \
  -d "$AFP_RELEASE/thys/Martingales" \
  -d "$AFP_RELEASE/thys/Ergodic_Theory" \
  -d "$AFP_RELEASE/thys/Lp" \
  -d "$BROWNIAN_DIR" -D "$PROJECT_DIR" "$@"
