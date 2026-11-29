# Proof-tool wrappers

These scripts keep toolchain paths and server registration in one place. Agents
should use them instead of invoking an Isabelle binary directly.

## Release build (Isabelle2026)

```sh
./scripts/build.sh
```

Extra arguments are passed to `isabelle build`. Override defaults with
`ISABELLE_RELEASE`, `AFP_RELEASE`, or `BROWNIAN_DIR`. The older `ISABELLE` and
`AFP` names remain accepted by this script. Both wrappers expect the AFP
checkout to contain `Kolmogorov_Chentsov`, `Martingales`, `Lp`, and
`Ergodic_Theory` under `thys/`.

## Resident development prover (Isabelle2025-2)

Prepare the parent heap and session dependencies once, then start and wait for
the dedicated server:

```sh
./scripts/proof.sh build-parent
./scripts/proof.sh start
./scripts/proof.sh wait-ready
```

The start command does not replace an existing server. If a running server was
started before the AFP directories were registered, use a fresh `ITO_SERVER`
name rather than interrupting active work. Useful lifecycle commands are
`status`, `attach`, and `stop`.

Submit and poll an incremental theory check:

```sh
./scripts/proof.sh check thys/Ito_Elementary.thy --command-timeout 10
./scripts/proof.sh check-status
./scripts/proof.sh check-wait                 # polls until ok or failed
./scripts/proof.sh check-cancel
```

Inspect the loaded document with any IC2 query subtool:

```sh
./scripts/proof.sh query diagnostics thys/Ito_Elementary.thy
./scripts/proof.sh query sorry thys/Ito_Elementary.thy
./scripts/proof.sh query entities thys/Ito_Elementary.thy
./scripts/proof.sh query proof-blocks thys/Ito_Elementary.thy
./scripts/proof.sh query state-at thys/Ito_Elementary.thy --line 42
```

Create and use a cached Isabelle/REPL proof state:

```sh
./scripts/proof.sh repl-create thys/Ito_Elementary.thy:42 r42
./scripts/repl.sh state r42
./scripts/repl.sh step r42 'apply (intro allI impI)'
./scripts/repl.sh find-theorems r42 'name: measurable' 20
./scripts/repl.sh find-consts r42 '_ => real'
./scripts/repl.sh sledgehammer r42 10
./scripts/repl.sh text r42
./scripts/repl.sh remove r42
```

`repl.sh` supports every `repl.py cli` verb, including `show`, `fork`, `edit`,
`replay`, `truncate`, `back`, `interrupt`, `timeout`, `source`, and `raw`.
Connection credentials are discovered from the named server automatically.

For unusual IC2 operations, use the escape hatch:

```sh
./scripts/proof.sh ic2 --help
```

Defaults may be overridden with `ISABELLE_DEV`, `AFP_DEV`, `AUTOCORRODE`,
`BROWNIAN_DIR`, and `ITO_SERVER`. `IR_PORT` and `IR_AUTH_TOKEN` can override I/R
connection discovery.
