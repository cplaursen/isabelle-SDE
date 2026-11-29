#!/usr/bin/env bash
set -euo pipefail
source "$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/lib.sh"
require_executable "$ISABELLE_DEV"

usage() {
  cat <<'EOF'
Usage: scripts/proof.sh COMMAND [ARGS...]

Development prover (Isabelle2025-2 / IC2):
  build-parent [BUILD-ARGS...]       build the Brownian_Motion parent and AFP dependencies
  start [IC2-START-ARGS...]          start the named resident server
  wait-ready [SECONDS]               wait until the server is ready
  status [--full]                    show server status and I/R connection data
  attach | stop                      attach to, or stop, the server

Theory checking:
  check FILE... [CHECK-OPTIONS...]   submit an incremental source check
  check-status                      poll the current/last check
  check-wait [SECONDS]              poll to a terminal verdict
  check-cancel                      cancel the current check
  check-attach [ARGS...]             interactive live check display

Inspection and REPL creation:
  query SUBTOOL [ARGS...]            diagnostics, sorry, entities, state-at, ...
  repl-create FILE:LINE NAME         create an Isabelle/REPL proof state
  ic2 ARGS...                        escape hatch for any other IC2 command

Relative .thy paths are made absolute for check and repl-create. The server
name defaults to "ito"; override it with ITO_SERVER.
EOF
}

ic2() { "$ISABELLE_DEV" ic2 "$@"; }

start_server() {
  if ic2 server status -n "$ITO_SERVER" >/dev/null 2>&1; then
    printf 'server %s already exists\n' "$ITO_SERVER"
    ic2 server status -n "$ITO_SERVER"
    return
  fi
  ic2 server start --daemon -N -n "$ITO_SERVER" -l Brownian_Motion \
    -d "$AFP_DEV/thys/Kolmogorov_Chentsov" \
    -d "$AFP_DEV/thys/Martingales" \
    -d "$AFP_DEV/thys/Ergodic_Theory" \
    -d "$AFP_DEV/thys/Lp" \
    -d "$BROWNIAN_DIR" -d "$PROJECT_DIR" -o threads=4 "$@"
}

wait_ready() {
  local limit=${1:-120} elapsed=0 output
  while (( elapsed < limit )); do
    output=$(ic2 server status -n "$ITO_SERVER" 2>&1 || true)
    if grep -q 'state=ready' <<<"$output"; then
      printf '%s\n' "$output"
      return 0
    fi
    if grep -q 'state=failed' <<<"$output"; then
      printf '%s\n' "$output" >&2
      return 1
    fi
    sleep 2
    ((elapsed += 2))
  done
  printf 'error: server %s was not ready after %s seconds\n' "$ITO_SERVER" "$limit" >&2
  ic2 server status -n "$ITO_SERVER" >&2 || true
  return 1
}

check_wait() {
  local limit=${1:-300} elapsed=0 output state
  while (( elapsed <= limit )); do
    output=$(ic2 check status -n "$ITO_SERVER" 2>&1)
    printf '%s\n' "$output"
    state=${output%%[[:space:]]*}
    case "$state" in
      ok) return 0 ;;
      failed) return 1 ;;
      idle) return 2 ;;
      running) ;;
      *) printf 'error: unknown check state: %s\n' "$state" >&2; return 2 ;;
    esac
    sleep 2
    ((elapsed += 2))
  done
  printf 'error: check did not finish after %s seconds\n' "$limit" >&2
  return 124
}

command=${1:-help}
[[ $# -eq 0 ]] || shift
case "$command" in
  help|-h|--help) usage ;;
  build-parent)
    "$ISABELLE_DEV" build -b -j 2 -o threads=4 \
      -d "$AFP_DEV/thys/Kolmogorov_Chentsov" \
      -d "$AFP_DEV/thys/Martingales" \
      -d "$AFP_DEV/thys/Ergodic_Theory" \
      -d "$AFP_DEV/thys/Lp" \
      -d "$BROWNIAN_DIR" "$@" Brownian_Motion Martingales Lp
    ;;
  start) start_server "$@" ;;
  wait-ready) wait_ready "$@" ;;
  status) ic2 server status -n "$ITO_SERVER" "$@" ;;
  attach) ic2 server attach -n "$ITO_SERVER" "$@" ;;
  stop) ic2 server stop -n "$ITO_SERVER" "$@" ;;
  check)
    args=()
    for arg in "$@"; do
      if [[ $arg == *.thy ]]; then args+=("$(absolute_path "$arg")"); else args+=("$arg"); fi
    done
    ic2 check -n "$ITO_SERVER" "${args[@]}"
    ;;
  check-status) ic2 check status -n "$ITO_SERVER" "$@" ;;
  check-wait) check_wait "$@" ;;
  check-cancel) ic2 check cancel -n "$ITO_SERVER" "$@" ;;
  check-attach) ic2 check attach -n "$ITO_SERVER" "$@" ;;
  query) ic2 query "$@" -n "$ITO_SERVER" ;;
  repl-create)
    [[ $# -ge 2 ]] || { usage >&2; exit 2; }
    location=$1; shift
    file=${location%:*}
    line=${location##*:}
    [[ $file != "$location" && $line =~ ^[0-9]+$ ]] || {
      printf 'error: expected FILE:LINE\n' >&2; exit 2;
    }
    ic2 repl-create "$(absolute_path "$file"):$line" "$@" -n "$ITO_SERVER"
    ;;
  ic2) ic2 "$@" ;;
  *) printf 'error: unknown command: %s\n\n' "$command" >&2; usage >&2; exit 2 ;;
esac
