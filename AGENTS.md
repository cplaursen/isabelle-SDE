# Working on the Ito_Integral session

## Scope and non-negotiable design

Read README.md and PLAN.md first. This starts as a skeleton, not an existing
Itô integral library. Keep unfinished results as explicit prose tasks, not
`sorry`, `oops`, new axioms or assumptions asserting the desired construction.
Input locale assumptions may specify a filtered space, a martingale driver
and its bracket; bracket existence and concrete instantiations remain proofs.

**The integrator is parametric.** Generic definitions/theorems take M, F, X
and bracket A; do not fix `brownian_process` or substitute dt for dA in the
generic branch. Brownian motion is the main instance in `Ito_Brownian`.
The general first target is continuous square-integrable martingales with
bracket, later continuous local martingales. Do not claim arbitrary processes
or all semimartingales are supported. See PLAN.md for weighted integrability.

Equality conventions matter: pointwise, fixed-time M-AE, energy-measure AE,
and indistinguishability are different. Generic modules must not import the
Brownian adapter. The Brownian session is an upstream dependency: do not edit
it without a concrete need, and follow its own AGENTS.md if doing so.

Update PLAN.md whenever a stage is completed, so that any agent can understand
how far along the proof effort is without needing to read the theories.
Commit as you go: after a coherent proof milestone passes its required checks,
commit the relevant theories, session registration, and plan update together.
Inspect the staged diff first; leave unrelated working-tree edits out.

For the Astra → Luna → Sol proof workflow, track both proof agents from
step 15 onward in `LUNA_STATS.md` and `SOL_STATS.md`. Update the relevant
log at handoff, before committing a verified milestone. If Luna finishes a
step without escalation, record Sol as skipped. Keep partial contributions
and proofs already checked by the other agent distinct from new closures.

## Proof-tool wrappers

Use the project wrappers for routine work; agents should not need to invoke an
Isabelle binary or manage I/R credentials directly:

```sh
./scripts/build.sh                              # Isabelle2026 session build
./scripts/proof.sh build-parent                 # Isabelle2025-2 parent heap
./scripts/proof.sh start && ./scripts/proof.sh wait-ready
./scripts/proof.sh check thys/Ito_Elementary.thy --command-timeout 10
./scripts/proof.sh check-wait
./scripts/proof.sh query diagnostics thys/Ito_Elementary.thy
./scripts/proof.sh repl-create thys/Ito_Elementary.thy:LINE rLINE
./scripts/repl.sh state rLINE
./scripts/repl.sh find-theorems rLINE 'name: measurable' 20
./scripts/repl.sh find-consts rLINE '_ => real'
```

`proof.sh` also exposes server lifecycle, all IC2 queries, check cancellation,
and an `ic2` escape hatch. `repl.sh` passes through all Isabelle/REPL commands,
including step, text, fork, back, sledgehammer, timeout, and remove. See
`scripts/README.md`. The raw commands below document the underlying toolchains
and operational constraints, but normally use the wrappers above.

## Toolchains

Release/build: Isabelle2026 with matching AFP:

```sh
ISA26="$HOME/fv/toolchains/isabelle/Isabelle2026/bin/isabelle"
AFP26="$HOME/fv/toolchains/afp-2026"
./scripts/build.sh
# Equivalent registration, from this project directory:
"$ISA26" build -b -j 2 -o threads=4 \
  -d "$AFP26/thys/Kolmogorov_Chentsov" -d "$AFP26/thys/Martingales" \
  -d "$AFP26/thys/Ergodic_Theory" -d "$AFP26/thys/Lp" \
  -d "$PWD/../Brownian_Motion" -D "$PWD"
```

Proof development: the locally pinned AutoCorrode IC2 / Isabelle-REPL (I/R)
installation targets **Isabelle2025-2**, not Isabelle2026. Do not mix versions
or AFP checkouts. Establish baseline source compatibility first; 2026-only
syntax/dependencies may require a different proof-development setup. Never
report a 2025-2 check as a 2026 release build.

```sh
ISA="$HOME/fv/toolchains/isabelle/Isabelle2025-2/bin/isabelle"
AFP="$HOME/fv/toolchains/afp"
AC="$HOME/fv/src/autocorrode"
export PATH="$HOME/fv/toolchains/ir-venv/bin:$PATH"
PROJECT="$PWD"  # run from Ito_Integral
BROWNIAN="$(cd ../Brownian_Motion && pwd)"
```

If `ic2 --help` is missing, consult the upstream Brownian instructions and
local AutoCorrode documentation before changing installed components. Typical
registration is `make -C "$AC/ic2" ISABELLE_HOME="$(dirname "$ISA")"` and
installing `$AC/ir/requirements.txt` into the intended Python environment.

## Resident prover: session choice matters

Use a separate named server `ito`, not the potentially busy `brownian` server.
Start on parent `Brownian_Motion`, so all Ito theories are checked from source.
**Never use an Ito_Integral heap to verify edits to this session.** It can
leave those theories in the background and give misleading success.
When editing Brownian sources too, start from `Kolmogorov_Chentsov` instead
so those sources are also reprocessed.

Build a compatible parent heap once if needed (not as the proof iteration loop):

```sh
"$ISA" build -b -j 2 -o threads=4 \
  -d "$AFP/thys/Kolmogorov_Chentsov" -d "$AFP/thys/Martingales" \
  -d "$AFP/thys/Ergodic_Theory" -d "$AFP/thys/Lp" \
  -d "$BROWNIAN" Brownian_Motion Martingales Lp
"$ISA" ic2 server status -n ito
# Start only if no healthy server exists; never disrupt active work:
"$ISA" ic2 server start --daemon -N -n ito -l Brownian_Motion \
  -d "$AFP/thys/Kolmogorov_Chentsov" -d "$AFP/thys/Martingales" \
  -d "$AFP/thys/Ergodic_Theory" -d "$AFP/thys/Lp" \
  -d "$BROWNIAN" -d "$PROJECT" -o threads=4
"$ISA" ic2 server status -n ito
```

Wait for `state=ready`; daemon launch is not readiness. If startup fails,
inspect `"$ISA" ic2 server attach -n ito`. Keep a healthy prover running
across proof attempts. These are inherited workflow instructions, not a claim
that this project's 2025-2 baseline or a server named ito was already checked.

## Two proof loops

### Check theory structure once

```sh
FILE="$PROJECT/thys/Ito_Elementary.thy"
"$ISA" ic2 check -n ito "$FILE" --command-timeout 10
"$ISA" ic2 check status -n ito
```

Use absolute paths. Submission exit code zero does NOT mean proof success;
poll status to a terminal verdict. Only one check per server at a time.
Cancel obsolete checks with `"$ISA" ic2 check cancel -n ito`. Use `--line N`
for a structural prefix check, not repeated tactic experiments. Avoid unlimited
command timeouts. Do not repeatedly run full builds for proof development.

### Iterate inside a cached proof state

After checking the file, create a fresh REPL at the failing proof line:

```sh
"$ISA" ic2 repl-create "$FILE:LINE" rLINE -n ito
```

Use the port and token printed by that command, not guessed or committed ones:

```sh
export IR_AUTH_TOKEN='<printed-token>'
IR="python3 $AC/ir/repl.py cli --port <printed-port>"
$IR state rLINE -1
$IR timeout rLINE 10
$IR find-theorems rLINE 20 'name: measurable'
$IR step rLINE 'apply (intro allI impI)'
$IR sledgehammer rLINE 10
$IR text rLINE
```

`step` executes Isar commands. A failed step leaves the state unchanged;
**do not call back after a failed step**. State 0 is the initial state, -1 the
latest, not a subgoal number. `text` contains only added REPL text, not always
the source lemma statement. **No concurrent Sledgehammer calls** in this setup.
Optimize for **tokens per verified proof**. Planners should identify the key
mathematical reductions and leave routine subgoals to automation. Proof agents
should use Sledgehammer early and aggressively: if a known fact or obvious
one-line tactic does not close the goal, run `./scripts/repl.sh sledgehammer
rLINE 10` on the cached proof state before guessing lemma names or trying a
long sequence of tactics. Replay the suggested proof and keep the short,
stable reconstruction in the theory, not the `sledgehammer` command. If the
search times out or reconstruction fails, supply a relevant fact or split the
goal before trying again; do not repeat the same search unchanged. Recheck
the final source as usual. Do not reopen passing proofs just to run search.

When the missing piece is recognizable, use a targeted search in the cached
REPL rather than guessing names. For a known statement or term pattern, use
`find-theorems`. In particular, combine `intro` with a quoted term to find
rules that can introduce the current goal and contain that term:

```sh
./scripts/repl.sh find-theorems rLINE 'intro "integrable _ _"' 10
```

Replace `integrable _ _` with the relevant term pattern. If instead you know
the type of a missing constant but not its name, use `find-consts`, e.g.
`./scripts/repl.sh find-consts rLINE '_ => real'` (narrow the type when
possible). Apply a matching fact directly or supply it to Sledgehammer;
these searches are not mandatory preliminaries to every hammer call.

Compare alternatives with a fork:

```sh
$IR fork rLINE rLINE_alt -1
$IR step rLINE_alt 'apply auto'
$IR state rLINE_alt -1
$IR remove rLINE_alt
```

Other useful commands: `back` (undo a successful step), `edit`, `replay`,
`truncate`, `show`, `interrupt`, `help`, and `repls`. Check command help for
version-specific arguments. Do not embed token assignments inside `$IR`.

Copy the working proof to the source, run a final IC2 check, inspect terminal
status and remove the REPL with `$IR remove rLINE`.

## Diagnostics and verification

```sh
"$ISA" ic2 query diagnostics "$FILE" -n ito
"$ISA" ic2 query entities "$FILE" -n ito
"$ISA" ic2 query sorry "$FILE" -n ito
"$ISA" ic2 query proof-blocks "$FILE" -n ito
"$ISA" ic2 query state-at "$FILE" --line LINE -n ito
```

Use `query --help` / subtool help if option placement differs. Once loaded,
prefer contextual theorem search and prover queries to guessing lemma names.

Theory order is in ROOT. `Ito_Elementary` through `Ito_Process` form the
generic core; `Ito_Brownian` is an adapter; `Ito_SDE` uses both. Localization
and the formula are downstream, not prerequisites for initial SDE existence.

Before handoff: inspect changed sources (`git diff` if under version control),
check for admitted proofs/new axioms, and run the Isabelle2026 build once for
integration verification. Report exactly what passed and what remains only a
plan. A compiling stub or successful check submission is not a proved integral.
No session document is configured yet; do not claim AFP submission readiness.

Only stop an idle server when needed:

```sh
"$ISA" ic2 server stop -n ito
```
