# Itô integration and SDEs in Isabelle/HOL

An Isabelle session extending the sibling `Brownian_Motion` project. It
constructs the Itô integral on finite deterministic horizons for continuous
square-integrable martingales with a supplied bracket. It extends the
elementary isometry to all predictable finite-energy inputs and constructs
an adapted, almost surely continuous martingale representative with a
factor-4 maximal bound. It also constructs a progressive, almost surely
continuous local martingale integral for predictable inputs of locally
finite path energy. The integral's bracket is its accumulated squared-input
energy against the driver's bracket, with true compensation after each
admissible localizing stop in the local branch. If the driver is uniformly
bounded almost surely on a finite horizon, the §7 integral of its predictable
version against the driver is `(X_t² - X_0² - A_t)/2` almost surely
simultaneously on that horizon.
The finite-horizon scalar Itô formula relative to a given driver and
bracket is proved under a bounded first spatial weight. Finite-horizon
stochastic association identifies the actual fixed-time integral classes of
`G dJ` and `(G H) dX` for `J = ∫ H dX`, and their continuous representatives
agree simultaneously on the horizon almost surely. The finite-horizon
integral is also linear in the driver on a common filtration when the same
input has finite energy for both drivers and their linear combination, each
with its own supplied bracket. The identity holds in the actual L² class at
each prefix and almost surely simultaneously for continuous representatives.
No independence is needed. Signed clock transport also rewrites the
quadratic term against the original bracket. The local
scalar Itô formula constructs the product integral without a deterministic
bound on the unstopped spatial weight and holds on one full event for
all finite horizons and their prefixes. The generic finite-horizon strong
solution predicate uses the §7 stochastic integral and a pathwise integrable
Lebesgue drift. For constant coefficients it gives an explicit solution and
pathwise uniqueness, including for Brownian drivers. For compatible Brownian
drivers with time-Borel, uniformly state-Lipschitz, linear-growth coefficients
and raw F₀-measurable L² initial data, it proves existence and pathwise
uniqueness among all strong solutions of the finite-energy predicate on
every finite deterministic horizon. Under these coefficient bounds on all
nonnegative times, it pastes a single raw-adapted state that solves on every
horizon and is almost surely continuous on `[0,∞)`. Any two such states
agree on one full event for all nonnegative times. There are no new axioms
or admitted proofs.

## Approach

Keep the real-valued driving process (integrator) **parametric**. Target
continuous square-integrable martingales on finite deterministic horizons:
construct elementary integrals with a bracket-weighted isometry, then extend
by L² completion. Brownian motion is the main concrete instance,
with bracket t, not a fixed driver in the integral definition. The local
branch uses the supplied bracket and local witnesses for the centered driver
and its compensated square. It neither completes the raw filtration nor
requires finite expected unstopped energy.

The additive solution is `ξ + a*t + c*(X_t - X_0)` for any raw F₀-measurable
initial value ξ, without a moment assumption. Uniqueness means equality
almost surely simultaneously on the horizon; it does not constrain the
state after the horizon. The diffusion requires finite expected bracket
energy, not a bound on the expected squared state supremum. `Ito_S2`
separately constructs the complete metric space of raw-adapted,
almost surely continuous processes with square-integrable uniform norm,
modulo indistinguishability on the horizon. `Ito_Brownian_Picard` constructs
a Picard self-map on its fixed-initial subspace. It uses predictable versions,
not time continuity of the coefficients. The step is a contraction when
`2 L² T (T + 4) < 1`, but no smallness condition is needed for existence:
a sufficiently high iterate is contractive by a factorial bound. The unique
fixed class gives a strong solution. Pathwise Gronwall and the §7 maximal bound
then put every basic solution under these Brownian hypotheses in S², without
an S² assumption on the solution. If `Q(P)` is the expected energy of the
solution's predictable diffusion witness, the squared S² norm is at most
`3 exp(K T)² (1 + E[ξ²] + 4 Q(P))`, where `K` is the growth constant.
Thus any two such solutions agree on one full event for all times in `[0,T]`.
For a smaller horizon, the same state solves with a newly normalized
stochastic term. Integer horizons suffice for the all-time solution
predicate. The Brownian solutions on integer horizons agree on a single
full event on every overlap; deterministic time selection preserves raw
adaptedness when pasting them. The pasted state requires finite expected
diffusion energy on each horizon, not on `[0,∞)`, and its stochastic witness
may depend on the horizon. This does not cover solutions with merely locally
finite path energy.

`Ito_Brownian` proves **filtration compatibility** for the sibling
`brownian_process`: its future increments are independent of its raw
natural past, and it is a driver with bracket A_t=t. On each finite horizon
its predictable energy is the restriction of dt × M to the predictable
trace. The same results apply to a user-supplied Brownian filtration with
adaptedness and independent future increments; adaptedness alone is not
enough. The elementary construction uses the same generic driver interface
for the Brownian and non-unit clock examples.

The 2026-11-29 audit recorded all six original regression targets and separate
passing verdicts for Isabelle2025-2 source checking and the Isabelle2026 session
build. The AFP kernel prototype
was checked in Isabelle2025-2 but not adopted: the modest proof savings do not
justify two additional session dependencies. The public energy measure and
raw-filtration prefix proofs remain unchanged.

The scope does not include arbitrary semimartingales or convergence along
arbitrary partitions, nonadditive SDE existence for general random clocks,
weak or jump solutions, arbitrary Hilbert-valued noise, or AFP publication.

## When is this enough as an SDE foundation?

The target is a foundation for **scalar Brownian strong SDEs**. The existing
existence and pathwise uniqueness theorems cover time-Borel, globally
state-Lipschitz, linear-growth coefficients and square-integrable,
F₀-measurable initial data in the finite-energy solution class. Once the
[planned proofs](PLAN.md) are checked, a user should also be able to verify
an explicit candidate with Itô’s formula or the same-driver product rule and
identify it with the abstract solution by pathwise uniqueness. For that
comparison, almost surely finite diffusion energy on each compact horizon
should suffice; **finite expected energy** is still needed to put the
candidate in the stronger solution class. Geometric Brownian motion is the
planned example demonstrating both conclusions.

**Release acceptance test.** Write a short downstream theory for a scalar SDE
not used to develop the library. Using only the public API, verify a solution
and conclude pathwise uniqueness on a finite horizon. The user should prove
facts about their coefficients, measurability and integrability, not rebuild
stopping sequences or manipulate Picard representatives. If those internals
are needed, improve the interface before expanding the scope. Multidimensional
noise, weak solutions, jumps and general semimartingale drivers are not release
requirements for this target.

**Next extension after that test:** quantify stability under changes in initial
data. For two solutions with the same coefficients and Brownian driver, bound
the expected squared supremum of their difference on `[0,T]` by a constant
times the expected squared difference of their initial values. If superlinear
coefficients are the intended application, prioritize locally Lipschitz
existence up to explosion instead: local *energy* relaxes an integrability
requirement, not the coefficient hypotheses, and does not give a solution up
to a random lifetime.

## Layout / dependency order

```
ROOT
thys/
  Ito_Filtration.thy          # filtered spaces and adaptedness
  Ito_Driver.thy              # parametric martingale/bracket interface
  Ito_Energy.thy              # finite-horizon predictable bracket energy
  Ito_Brownian.thy            # Brownian instance, natural-filtration bridge
  Ito_Elementary.thy          # finite predictable step processes and sums
  Ito_Isometry.thy            # orthogonality and elementary isometry
  Ito_L2.thy                  # predictable L² space, density, extension
  Ito_Process.thy             # integral process, martingale, continuous version
  doob/                       # pinned Doob, sampled variation, stopping and Vitali theories
  Ito_Localization.thy        # stopping and locally square-integrable inputs
  Ito_Finite_Variation.thy    # signed Stieltjes integration against continuous BV paths
  Ito_Formula.thy             # brackets, dyadic convergence, and scalar formula
  Ito_S2.thy                  # raw-measurable prefix maxima and complete uniform L² quotient
  Ito_SDE.thy                 # solution contracts, horizon restriction, additive equations
  Ito_Brownian_Picard.thy      # Brownian S² Picard map, existence and uniqueness, horizon pasting
  Ito_Examples.thy            # regression examples
  Ito_Exit_Time.thy           # hitting/exit times as raw-filtration stopping times
  Ito_Local_Lipschitz_SDE.thy # augmented filtration; locally Lipschitz SDEs up to exit/explosion
  Ito_Dynkin.thy              # C² cut-offs, Dynkin martingale/supermartingale, Ville along LSDE solutions; generic pathwise locale ito_lsde_paths over Euclidean states with Ville from any Dynkin martingale property
  Ito_Strong_Markov.thy       # strong Markov property: restart of a relative Brownian motion at a stopping time
  Dyadic_Extras.thy           # Kolmogorov chaining for random pseudo-distances on dyadic intervals (extends AFP Kolmogorov_Chentsov)
  Ito_Flow.thy                # stochastic flow of a Lipschitz SDE: L² stability, continuous flow, random initial values
  Ito_Local_Flow.thy          # flow of a locally Lipschitz SDE up to its lifetime: joint progressivity, continuity, substitution
  Indep_Freeze.thy            # freezing an independent parameter: E f(π, ·) integrates the fixed-parameter expectations
  Param_Limit.thy             # jointly measurable a.s.-continuous limits of processes depending on a parameter
  Ito_Param_Integral.thy      # Itô integrals with jointly measurable versions in a parameter (Stricker–Yor)
  Wiener_Shift_Markov.thy     # simple Markov property of the Wiener shift; Wiener space x uniform stream as a relative Brownian motion
  Ito_Filtration_Transfer.thy # strong solutions transfer from a smaller filtration (e.g. natural) to a larger one
  Ito_Regular_Hitting.thy     # hitting times of regular (dyadically certified) paths as joint stopping times; certified flows
  Ito_Param_Flow.thy          # flows of locally Lipschitz SDEs depending measurably on a parameter; lifetime a joint stopping time; natural-filtration version
  Ito_Param_Flow_Regular.thy  # regularise Euclidean paths using rational times, with jointly measurable lifetime and left limit
  Ito_Natural_Freeze.thy      # an outcome algebra for natural paths independent of the ambient initial information
  Shift_Strong_Markov.thy     # strong Markov property of a measure-preserving shift at optional times; null-set augmentation keeps independence and measurability
  Ito_Multi_Brownian.thy      # Brownian motion in several dimensions: relative components, joint independent increments, and joint natural filtration
  Ito_Vector_Integral.thy     # vector Itô integrals: Euclidean-space-valued integrands against a finite family of scalar drivers, as sums of scalar integrals
  Ito_Multi_Formula.thy       # multivariate Itô formula (vector state, one scalar driver, Fréchet C², time-dependent); scalar formula as the real instance
  Ito_Multi_Formula_Local.thy # local multivariate Itô formula (stages, one driver), dt-form drift, vector generator ito_generator_md, Brownian Dynkin formula
  Ito_S2_Vector.thy           # coordinatewise S^2 space for Euclidean-space-valued processes: moments, sup norms, completeness, Volterra iteration
  Ito_Vector_Integral_Local.thy # vector integral: horizon cut, ito_integral_at form, stopping (AE), coordinates are local martingales, isometry and S^2 bound; closure of local-martingale witnesses
  Ito_Picard_Vector.thy       # vector SDEs: multi-driver solution notion ito_strong_solution_md, Picard existence and pathwise uniqueness for Lipschitz coefficients (one Brownian driver), bridge to ito_vec_integral_rep
  Ito_Local_Lipschitz_SDE_Vector.thy # vector locally Lipschitz SDEs (one driver): stopped-difference agreement, agree-until-exit, coordinatewise McShane cut-off, ito_lsde_solution_md existence/uniqueness, ito_lsde_props_md; scalar = 1-d vector equation
  Ito_Dynkin_Vector.thy       # vector C² calculus (sums, products, compositions, bumps, compactly supported extensions), Itô formula along vector strong solutions, locale ito_lsde_process_md (a sublocale of ito_lsde_paths), vector Dynkin martingale, supermartingale and Ville inequalities
  Ito_Vector_Filtration_Transfer.thy # transfer vector strong and local solutions to a larger Brownian filtration; scalar-driver natural-filtration corollary
  Ito_Param_Flow_Vector.thy   # jointly progressive Lipschitz solutions for several drivers; local flows with jointly stopping lifetimes for one driver
  Multi_Brownian_Euclidean.thy # bridge: Euclidean Brownian motion <-> several independent Brownian drivers (multi_borel_brownian_motion, relative_multi_brownian)
  Multi_Strong_Markov.thy      # joint strong Markov restart for several drivers (ito_multi_strong_markov); laws of AE limits on finite products
scripts/build.sh
```

`ito_lipschitz_solution_param_multi_md` gives one jointly progressive solution
family for several Brownian drivers and jointly measurable globally Lipschitz
coefficients. Each parameter has almost surely continuous solution paths, and
its time-zero value is pointwise the initial value.

`ito_lsde_param_flow_md_exists_natural` selects one total pair (flow and
lifetime) for one driver with both natural joint measurability and the ambient solution
contract. For each fixed admissible start, `ito_lsde_param_flow_md_good_AE`
identifies the pair with a local solution almost surely. The exceptional set
may depend on the start; continuity in the initial value is not asserted.

Localization and the formula form a separate branch; the generic additive
and Brownian Picard existence and uniqueness proofs use neither. On each prefix `[0,u]`, the squared S² distance between
Picard outputs is at most `2 L² (u + 4)` times the time integral of the input
squared-error profile on `[0,u]`. The profile is representative-independent,
Borel and integrable. The companion estimate bounds the output moment by
`3 E[ξ²] + 6 K² (u + 4) ∫₀ᵘ (1 + m_Y(s)) ds`, where `m_Y(s)` is the input
squared prefix norm. The two-cell regression uses state-dependent coefficients
discontinuous at `t = 1`, identifies the output class on unfinished prefixes,
and distinguishes the Volterra bound from the terminal-supremum bound.
A separate canonical Brownian regression checks existence and simultaneous
uniqueness for those coefficients on `[0,2]`, where the sufficient one-step
contraction bound exceeds one. A competing state needs only to satisfy the
finite-energy solution predicate, with no S² premise. At `T = 0`, both sides
of the difference estimate vanish and the fixed class is the class of the
constant extension of the initial value. The all-time two-cell regression
checks raw adaptedness, almost sure continuity, simultaneous pathwise
uniqueness for all nonnegative times, and agreement on `[0,2]` with any
finite-horizon solution, even without a global extension premise. The
Isabelle2025-2 IC2 source checks and the Isabelle2026 release build passed
with the all-time regression.

## Build

Use the same Isabelle2026 / AFP checkout as `Brownian_Motion`. The checkout
must include `thys/Kolmogorov_Chentsov`, `thys/Martingales`, `thys/Lp`, and
`thys/Ergodic_Theory` (required by `Lp`). Add missing directories to a sparse
checkout before building:

```sh
./scripts/build.sh
```

Overrides: `ISABELLE_RELEASE` (or `ISABELLE`), `AFP_RELEASE` (or `AFP`), and
`BROWNIAN_DIR`. The script registers the Brownian session and AFP dependency
directories explicitly. It runs the session with document
generation disabled. The Doob import closure and supporting stopping
and Vitali theories are [vendored with pinned attribution](thys/doob/README.md)
and need no separate checkout. For example:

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
`brownian_process_driver` proves the canonical Brownian instance.
Record whether equality means pointwise, almost surely at a fixed time,
bracket-energy almost everywhere, or indistinguishability. `Ito_Filtration`
implements a filtered probability space, fixed-time adaptedness and
measurability lemmas. `Ito_Elementary` proves representation independence
for stopped sums of elementary predictable processes and computes their
bracket-weighted energy. `Ito_Isometry` proves the zero mean and terminal
isometry for past-measurable grids of finite weighted energy, including the
empty grid at T=0. Conditioning cancels cross terms without assuming
independence. Polarization and equality of squared distances give L²
continuity and show that bracket-energy AE equality of inputs implies
terminal M-AE equality, not indistinguishability. `Ito_L2` proves full
predictable-trace density and uniquely extends the elementary map to a real-linear
isometry on energy-AE classes into L²(M). Restricting the horizon to S agrees
with zeroing the input after S and using the larger horizon. At S=0 the output
is the zero class. `Ito_Process` identifies each slice of the adapted
representative with the corresponding fixed-time class. A uniform limit of
elementary martingales gives AE continuous paths without completing the
filtration. Its measurable dyadic supremum equals the path supremum AE;
the expected square is at most four times the bracket energy. The version
is unique up to indistinguishability and consistent across each pair of
horizons. At T=0 the constructed process is identically zero on nonnegative
time. `Ito_Process` and `Ito_Examples` passed Isabelle2025-2 IC2 source checks;
the full session passed the Isabelle2026 release build.

`Ito_Examples` specializes the isometry to the restricted Brownian product
measure. The same two-cell integrand on [0,3], with coefficients 2 on (0,1]
and −1 on (1,3], has terminal second moment 6 with Brownian driver W and 24
with driver 2W and bracket A_t=4t, for which the squared-supremum bound is
96. The non-step input H(t,w)=t on (0,1] has terminal Brownian second moment
1/3 under the completed integral. The same non-step input checks driver
linearity for actual continuous representatives simultaneously on `[0,1]`
for `W + 2W = 3W`, with respective clocks `t`, `4t`, and `9t`.
`ito_grid_sum_constant_refinement_example` also checks the pointwise capped
increment for a generic driver after splitting `(0,3]` at time 1; it does
not require the driver to start at zero.

`Ito_Filtration` now bridges the local filtered-space and adaptedness
interfaces to AFP Martingales and reuses its predictable sigma-algebra.
An adapted process valued in a second-countable Banach space is itself
predictable if every sample in `space M` has a continuous path on [0,∞).
If the paths are only M-almost surely continuous, it has a predictable version
agreeing M-almost surely **simultaneously at all nonnegative times**. Neither result requires the usual conditions.
`Ito_Driver` uses this bridge to specify a martingale X with supplied bracket A
and proves that for each fixed 0 ≤ s ≤ t, the driver increment has conditional
mean zero and its conditional second moment equals the conditional expectation
of the bracket increment, M-almost surely. The driver passed an Isabelle2025-2 IC2
source check and the session passed the Isabelle2026 build.

`Ito_Energy` constructs the finite measure on predictable events in
(0,T] × space M from the supplied random bracket, with a pathwise integration
formula, past-event rectangle values and total mass E[A_T]. This does not
require a uniform bound on bracket paths or a Brownian driver.

`Ito_Localization` constructs `local_ito_integral_rep` by comparing §7
stage integrals on the minima of two raw stops and taking a countable
limit. Representatives are unique up to indistinguishability, even for
different localizing families. For every admissible family the stopped
processes are true martingales and agree with the §7 processes on each
finite horizon. The Brownian constant-input example checks two distinct
deterministic exhaustions and agreement with the square-integrable branch.

`Ito_Formula` proves that two supplied brackets for the same driver are
indistinguishable on nonnegative time. `Ito_Examples` checks this for a
competing bracket of the scaled Brownian driver `2W`, whose bracket is `4t`.
For a centered true martingale with an M-AE continuous path and uniform
M-AE bound on a deterministic finite horizon, `Ito_Formula` constructs a
predictable bracket for the driver frozen at that horizon. The full capped
dyadic sequence converges to this bracket uniformly in mean square, and a
subsequence converges uniformly M-AE. It also constructs the general
unstopped bracket for an M-AE continuous, square-integrable true martingale
with arbitrary L² initial value, without completion or right-continuity of
the filtration. On each fixed compact `[0,T]`, the full capped dyadic sequence
converges to this bracket uniformly in probability via measurable errors
agreeing M-AE with the path suprema. `Ito_Examples` checks this for `2W + 7`
with bracket `4t`.

For finite-horizon L² inputs, `Ito_Formula` gives the progressive integral
and a predictable bracket, indistinguishable from the accumulated path energy
of the input against the supplied bracket. The compensated square is a true
martingale. Both processes are pointwise frozen after the horizon and
pointwise zero for a zero horizon. For local inputs, one predictable clock
agrees with the finite path energy at all nonnegative times almost surely;
the stopped compensated squares are true martingales for every admissible
family. A competing continuous nondecreasing clock with true compensated-square
martingale witnesses on a separate raw exhaustion is indistinguishable from
this clock. No unstopped moment bound is asserted in this branch. Regression
examples check the nonconstant two-cell input against `2W` with bracket `4t`,
the zero-horizon trace API, and the local Brownian constant-input clock `4t`
with deterministic exhaustions `n+1` and `n+2`. Both theories passed
Isabelle2025-2 IC2 source checks, and the Isabelle2026 release build passed.

`ito_horizon.scalar_ito_formula_finite` states the formula for `Y = y + V + J`
relative to the supplied driver `J` and bracket `K`. It assumes a raw
`F 0`-measurable `y`, adapted continuous BV drift (path conditions M-AE),
and ordinary slice derivatives `f_t`, `f_x`, `f_xx` jointly continuous on
compact time-state rectangles. Only `f_x(s,Y_s)` needs a deterministic
bound M-AE on the horizon. A predictable version of that weight lies in
`K`-energy L². On one full event for all prefixes, the increment from the
actual `f(0,Y_0)` is the sum of the time integral, signed BV integral,
§7 integral against `J`, and half the signed integral against the sample's
bracket kernel. All terms vanish pointwise at the sole prefix when `T = 0`.
The two-cell scaled Brownian regression checks the formula against the
actual non-unit integral clock. The separate clock-transport regression
checks the signed value `-16t` on every prefix when integrating `-1` against
the clock of the input `-2` against `2W`.

`ito_horizon.scalar_ito_formula_finite_associate` retains the same progressive
stochastic term `I` in the formula: each slice belongs both to the integral
class of the predictable spatial weight against `J` and to the class of
that weight times `H` against `X`. The quadratic term uses `H² dA`. The
crossing-grid regression against `2W` tests product coefficients `−2, 1, −3`
and the explicit unfinished-cell value at `5/2`. A separate trace regression
checks that at `T = 0` both slice classes are the zero class (whose members
are only zero almost surely), while the normalized frozen processes are
pointwise zero on all nonnegative times.

`ito_bracket.scalar_ito_formula_local` applies to the actual local integral
`J = ∫ H dX` under the raw local-driver hypotheses and locally finite path
energy. For `Y = y + V + J`, it constructs a predictable version `P` of the
spatial weight and the actual local integral of `P H`. The common raw stages
reject initial values `|y + V₀| > n+1` at zero and otherwise bound both
stopped energies on the clock's support. The same formula, with the signed
BV drift and correction against `H² dA`, holds almost surely for all finite
horizons and prefixes simultaneously. No expected unstopped energy bound is
assumed. A Brownian regression with `H = 2` and negative drift checks the
nonzero initial value `Y₀ = 12`, the endpoint weights on `[0,1]`, and the
correction `4t` on those prefixes in every horizon. A second regression caps
an input with coefficients `2` and `−1` against `2W` at time `2`, inside the
second cell. It evaluates the negative drift as a signed time integral and
checks the capped clock `16 min(t,1) + 4 max(0,min(t,2)-1)`. For the sibling
Brownian motion, the actual local integral of a predictable version of `W`
against `W` equals `(W_t² - t)/2` on one full event for every `t ≥ 0`.
These local proofs need no global bound on the spatial weight.

On canonical Brownian motion, `brownian_geometric_formula` identifies the
actual local integral of a predictable version of `σ G` for
`G_t = exp((μ − σ²/2)t + σ W_t)`. On one full event for every `t ≥ 0`,
`G_t = 1 + ∫_(0,t] μ G_s ds + I_t`, and the diffusion has finite path
energy on each compact. This does not by itself prove finite expected
energy or the strong-solution predicate for `G`.
`brownian_ornstein_uhlenbeck_integrating_factor` instead constructs the
finite-energy §7 integral `J = ∫ c exp(ks) dW_s` on `[0,T]` for `k > 0`,
with its class at every prefix. For `U_t = exp(−kt)(x + J_t)`, the associated
formula identifies the normalized §7 diffusion integral simultaneously
with `c(W_t − W_0)` and proves the finite-horizon strong-solution predicate
with drift `−k U` and constant diffusion `c`. The unit-coefficient
regressions check both formulas with nonzero drift and diffusion.
