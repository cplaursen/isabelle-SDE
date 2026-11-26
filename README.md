# Itô integration and SDEs in Isabelle/HOL

A new session extending the sibling `../Brownian_Motion` project. This is a
**project skeleton**, not a formalisation of the Itô integral yet. Theory files
contain implementation contracts in prose, not assumed theorems. There are no
new axioms or admitted proofs.

## Approach

Keep the real-valued driving process (integrator) **parametric**. Target
continuous square-integrable martingales on finite deterministic horizons:
construct elementary integrals, prove the bracket-weighted Itô isometry,
and extend by L² completion. Brownian motion is the main concrete instance,
with bracket t, not a fixed driver in the integral definition. Localize later
to continuous local martingales. See PLAN.md for the bracket prerequisites.

Next obtain a continuous martingale version and maximal estimates; these are
needed for an SDE theory, not just terminal-time L² random variables. First
SDE target: Brownian-driven strong existence and pathwise uniqueness for
scalar globally Lipschitz coefficients with linear growth.

The key initial gap is **filtration compatibility**: the existing Brownian
locale supplies independent increments but does not equip an arbitrary
filtration with independent future increments. Prove compatibility for the
natural filtration, and use an explicit relative-Brownian locale for users.
Do not silently assume arbitrary adapted Brownian motions have this property.

See [PLAN.md](PLAN.md) for definitions, proof obligations, milestones, and
library-audit tasks.

## Layout / intended dependency order

```
ROOT
thys/
  Ito_Filtration.thy          # filtered spaces and adaptedness
  Ito_Driver.thy              # parametric martingale/bracket interface
  Ito_Brownian.thy            # Brownian instance, natural-filtration bridge
  Ito_Elementary.thy          # finite predictable step processes and sums
  Ito_Isometry.thy            # orthogonality and elementary isometry
  Ito_L2.thy                  # predictable L² space, density, extension
  Ito_Process.thy             # integral process, martingale, continuous version
  Ito_Localization.thy        # stopping and locally square-integrable inputs
  Ito_Formula.thy             # quadratic variation and Itô formula
  Ito_SDE.thy                 # solution predicate, Picard iteration, uniqueness
  Ito_Examples.thy            # regression examples
scripts/build.sh
```

Localization and the formula form a downstream branch; global Lipschitz
SDE existence need not wait for either. The aggregate session loads
all stubs but does not imply that their advertised results have been proved.

## Build

Use the same Isabelle2026 / AFP checkout as `Brownian_Motion`. The checkout
must include both `thys/Kolmogorov_Chentsov` and `thys/Martingales` (add the
latter to a sparse checkout if necessary):

```sh
./scripts/build.sh
```

Overrides: `ISABELLE_RELEASE` (or `ISABELLE`), `AFP_RELEASE` (or `AFP`), and
`BROWNIAN_DIR`. The script registers the AFP parent and Brownian session
directories explicitly. It runs the session with document generation disabled.
For example:

```sh
ISABELLE="$HOME/fv/toolchains/isabelle/Isabelle2026/bin/isabelle" \
AFP="$HOME/fv/toolchains/afp-2026" ./scripts/build.sh
```

## Proof tools

Use the project wrappers rather than invoking an Isabelle binary directly:

```sh
./scripts/proof.sh build-parent
./scripts/proof.sh start
./scripts/proof.sh wait-ready
./scripts/proof.sh check thys/Ito_Elementary.thy
./scripts/proof.sh check-wait
./scripts/proof.sh repl-create thys/Ito_Elementary.thy:42 r42
./scripts/repl.sh state r42
./scripts/repl.sh find-theorems r42 'name: measurable'
```

They cover release builds, resident-server management, incremental checks,
diagnostic queries, Isabelle/REPL, Sledgehammer, `find_theorems`, `find_consts`,
and the remaining I/R commands. See [scripts/README.md](scripts/README.md).

## Proof discipline

Keep unimplemented results as prose tasks, not `sorry`, axioms, or locale
assumptions masquerading as completed construction. Locale assumptions may
specify the input probability space, filtration, martingale driver and bracket;
the canonical Brownian construction must eventually instantiate that interface.
Record whether equality means pointwise, almost surely at a fixed time,
bracket-energy almost everywhere, or indistinguishability. `Ito_Filtration` implements a filtered probability space, fixed-time
adaptedness and measurability lemmas. `Ito_Elementary` defines a raw
parametric sum and proves its empty-list identity. Neither a bracket
isometry nor a representation-independent integral is implemented.

`Ito_Filtration` now bridges the local filtered-space and adaptedness
interfaces to AFP Martingales and reuses its predictable sigma-algebra. `Ito_Driver` uses this bridge to specify a martingale X with supplied bracket A
and proves that for each fixed 0 ≤ s ≤ t, the driver increment has conditional
mean zero and its conditional second moment equals the conditional expectation
of the bracket increment, M-almost surely. The driver passed an Isabelle2025-2 IC2
source check and the session passed the Isabelle2026 build.
