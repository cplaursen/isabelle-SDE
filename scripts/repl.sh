#!/usr/bin/env bash
set -euo pipefail
source "$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/lib.sh"
require_executable "$ISABELLE_DEV"
REPL_PY="$AUTOCORRODE/ir/repl.py"
[[ -f $REPL_PY ]] || { printf 'error: I/R client not found: %s\n' "$REPL_PY" >&2; exit 1; }

usage() {
  cat <<'EOF'
Usage: scripts/repl.sh COMMAND [ARGS...]

The usual I/R commands are passed through unchanged:
  state R [-1]                 latest (or selected) proof state
  step R 'ISAR COMMAND'        run one proof command
  text R                       print accumulated proof text
  sledgehammer R [SECONDS]     search for a proof
  fork R NEW [INDEX]           fork a proof attempt
  back|show|remove|...          all other repl.py CLI verbs

Convenience searches:
  find-theorems R QUERY [MAX]  context-sensitive find_theorems (default 20)
  find-consts R QUERY          run Isabelle find_consts in the REPL context

Connection details are discovered from the named IC2 server. IR_PORT and
IR_AUTH_TOKEN may instead be supplied explicitly. Create a REPL first with:
  scripts/proof.sh repl-create thys/Foo.thy:LINE NAME
EOF
}

connection() {
  local status details
  if [[ -n ${IR_PORT:-} && -n ${IR_AUTH_TOKEN:-} ]]; then return; fi
  status=$("$ISABELLE_DEV" ic2 server status -n "$ITO_SERVER" 2>&1)
  details=$(sed -n 's/.*I\/R repl.py: port=\([0-9][0-9]*\) token=\([^ ][^ ]*\).*/\1 \2/p' <<<"$status" | head -1)
  [[ -n $details ]] || {
    printf 'error: server %s has no discoverable I/R endpoint\n' "$ITO_SERVER" >&2
    exit 1
  }
  read -r discovered_port discovered_token <<<"$details"
  IR_PORT=${IR_PORT:-$discovered_port}
  IR_AUTH_TOKEN=${IR_AUTH_TOKEN:-$discovered_token}
  export IR_AUTH_TOKEN
}

isar_quote() {
  local value=$1
  value=${value//\\/\\\\}
  value=${value//\"/\\\"}
  printf '"%s"' "$value"
}

command=${1:-help}
[[ $# -eq 0 ]] || shift
case "$command" in
  help|-h|--help) usage; exit 0 ;;
esac
connection

case "$command" in
  find-theorems|theorems)
    [[ $# -ge 2 ]] || { usage >&2; exit 2; }
    repl=$1 query=$2 max=${3:-20}
    exec python3 "$REPL_PY" cli --port "$IR_PORT" find-theorems "$repl" "$max" "$query"
    ;;
  find-consts|consts)
    [[ $# -eq 2 ]] || { usage >&2; exit 2; }
    repl=$1 query=$2 scratch="${1}__find_consts_$$"
    python3 "$REPL_PY" cli --port "$IR_PORT" fork "$repl" "$scratch" -1 >/dev/null
    set +e
    python3 "$REPL_PY" cli --port "$IR_PORT" step "$scratch" "find_consts $(isar_quote "$query")"
    result=$?
    set -e
    python3 "$REPL_PY" cli --port "$IR_PORT" remove "$scratch" >/dev/null || true
    exit "$result"
    ;;
  state)
    [[ $# -ge 1 ]] || { usage >&2; exit 2; }
    repl=$1 index=${2:--1}
    exec python3 "$REPL_PY" cli --port "$IR_PORT" state "$repl" "$index"
    ;;
  sledgehammer)
    [[ $# -ge 1 ]] || { usage >&2; exit 2; }
    repl=$1 seconds=${2:-10}
    exec python3 "$REPL_PY" cli --port "$IR_PORT" sledgehammer "$repl" "$seconds"
    ;;
  fork)
    [[ $# -ge 2 ]] || { usage >&2; exit 2; }
    repl=$1 new=$2 index=${3:--1}
    exec python3 "$REPL_PY" cli --port "$IR_PORT" fork "$repl" "$new" "$index"
    ;;
  *) exec python3 "$REPL_PY" cli --port "$IR_PORT" "$command" "$@" ;;
esac
