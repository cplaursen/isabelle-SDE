# Construction plan: parametric integrator, Brownian main instance

## Scope and interfaces

The driving process (integrator) is an explicit parameter, not the named
`brownian_process`. Initial generality: real continuous square-integrable
martingales on a fixed filtered probability space and finite horizons.
The construction localizes to continuous local martingales with a supplied
bracket and centered local martingale witnesses. Arbitrary stochastic
processes cannot be drivers of this isometric construction; a general
semimartingale interface would additionally combine finite-variation and
local-martingale integration and is out of the first milestone's scope.

For a driver X with bracket A, the central identity is

    E[(integral_0^T H dX)^2] = E[integral_(0,T] H^2 dA].

Here A is predictable, continuous, increasing, A_0=0, E[A_T]<infinity, and
X^2-A is a martingale. X need not start at zero: the integral uses increments.
Brownian motion W is the main instance, with the unit clock A_t=t, for which
the right side reduces to E[integral_0^T H^2 dt]. The generic construction
uses dA; no independence or Gaussian increment law belongs in the generic
driver interface. SDEs expose the driver parameter as well.

First SDE checkpoint: the generic finite-horizon solution contract and
explicit existence and pathwise uniqueness for constant drift and diffusion,
including Brownian drivers. The finite-horizon Brownian checkpoint proves
existence and pathwise uniqueness among all basic finite-energy strong
solutions for scalar deterministic b(t,x) and sigma(t,x), measurable in t,
uniformly Lipschitz in x, with linear growth, and a raw F₀-measurable L²
initial value. Under the same bounds on all nonnegative times, the all-time
Brownian checkpoint pastes a single state satisfying the finite-energy
predicate on every horizon and proves simultaneous pathwise uniqueness on
`[0,∞)`. Delay weak solutions, numerical convergence, jumps,
Stratonovich integration, and arbitrary Hilbert-valued noise. The existing
Euclidean Brownian construction can support a later matrix-valued extension.

## Implementation status (source inventory, not build verification)

| Area | Present in source | Milestone status |
| --- | --- | --- |
| Filtration | `filtered_probability_space`, filtration measurability lemmas, `adapted_on` and `adapted` with closure lemmas; bridge to AFP `real_finite_filtered_measure`, `adapted_process`, and its predictable sigma-algebra; continuous adapted paths imply predictability, AE-continuous paths give an indistinguishable predictable version | §1 complete |
| Elementary integrals | Strict predictable grids, common refinements, representation-independent stopped sums and bracket-weighted energy | §4 complete |
| Driver | `ito_driver`; conditional mean-zero increments for X and X²−A; conditional second moment of ΔX; weighted identity and one-sided integrability from finite bracket energy | §2 generic core complete; Brownian instance in §3 |
| Predictable energy | Finite trace measure `bracket_energy`, path-integral mixing, past-event rectangle masses and zero horizon; raw prefix versions for localization | §§2, 8 complete; AFP adapter evaluated and not adopted |
| Brownian adapter | Relative Brownian driver and canonical `brownian_process` on its raw natural filtration; predictable energy is restricted dt × M | §3 complete |
| Elementary isometry | Terminal isometry, polarization, L² continuity and energy-AE congruence; Brownian and scaled-driver regressions | §5 complete |
| Terminal L² extension | Full predictable-trace density; generic terminal linear isometry on AE classes, deterministic restriction and Brownian non-step regression | §6 complete |
| Integral process | Generic adapted AE-continuous square-integrable martingale, factor-4 measurable supremum bound, fixed-time identification, uniqueness up to indistinguishability and horizon consistency | §7 complete |
| Linearity in the driver | `ito_terminal_integral_driver_linear`, `ito_integral_at_driver_linear`, and `ito_integral_process_driver_linear` for three supplied brackets on one filtered space | Regression target 2 complete |
| Stopping/localization | Raw stopping, capped L¹ optional sampling, finite stopped energy, and the progressive local integral with stopped martingale and class identities for every admissible family | §8 stopping/localization complete |
| Bracket uniqueness | `supplied_bracket_unique`: two supplied brackets for the same `ito_driver` agree M-AE simultaneously at every nonnegative time | §8 uniqueness complete |
| Bracket existence and convergence | `continuous_square_integrable_martingale_bracket` constructs the predictable bracket without boundedness; `capped_dyadic_qvar_uniform_in_probability` proves full-sequence convergence on each fixed compact | §8 existence, uniqueness and capped-dyadic convergence complete |
| Integral bracket | Finite-horizon driver with bracket indistinguishable from accumulated path energy (including trace inputs and zero horizon); one local predictable clock with true stopped compensation for every admissible family and uniqueness against separately localized competing clocks | §8 integral-bracket checkpoint complete |
| Bounded-driver square identity | `bounded_driver_square_formula` identifies the §7 integral of a predictable version of the bounded driver against itself, simultaneously on the finite horizon | §8 square checkpoint complete |
| Signed finite-variation integral | `signed_stieltjes_integral` is the uniform limit of capped dyadic left sums for continuous weights and continuous real BV paths; signed interval identity and raw-adapted process version | §8 drift checkpoint complete |
| Signed weighted quadratic variation | `capped_dyadic_weighted_qvar_AE` transfers the compact unweighted subsequence to real integrals against the path bracket kernel; `ito_integral_process_finite_variation_weighted_qvar` keeps that limit after adding continuous BV drift and a time-constant initial value to the §7 integral | §8 weighted quadratic-variation and drift-error checkpoints complete |
| Deterministic scalar Taylor | Pointwise capped telescope, mesh/oscillation bound and uniform remainder on the chosen quadratically bounded sequence; time and BV drift limits | §8 deterministic checkpoint complete |
| Scalar linear martingale term | Bounded adapted compact-AE-continuous weights: capped left sums converge uniformly in mean square via measurable dominators to the actual §7 integral against `J`; joint AE uniform subsequence with quadratic variation | §8 linear-term checkpoint complete |
| Finite-horizon scalar Itô formula | `scalar_ito_formula_finite` identifies all four terms on one M-full event for all prefixes relative to the given `J,K`, with a bounded first spatial weight | §8 finite formula complete |
| Finite-horizon integral clock transport | `integral_bracket_kernel_density`, signed prefix substitution, and predictable trace energy and L² distance transport from `G` to `GH` | §8 clock transport checkpoint complete |
| Finite-horizon stochastic association | `ito_integral_at_associate` identifies the actual §7 slices, and `ito_integral_process_associate` gives indistinguishability; `scalar_ito_formula_finite_associate` retains the same progressive term in the original `X,A` coordinates | §8 finite association complete |
| Scalar formula from bounded local stages | Stopped-support energy and class congruence; `scalar_ito_formula_local_stage` on the inclusive stopped prefix; `scalar_ito_formula_from_bounded_stages` on one full event for all real horizons and prefixes | §8 bounded-stage formula complete |
| Predictable spatial weight for the local scalar formula | `scalar_ito_formula_predictable_weight` constructs one predictable version for the actual local `J`; `P H` is predictable and has finite pathwise bracket energy simultaneously on all finite horizons M-AE | §8 predictable-weight checkpoint complete |
| Common stages and local scalar Itô formula | `scalar_ito_formula_common_stages` constructs one admissible family for both inputs; `scalar_ito_formula_local` constructs the integral of `P H` and gives all four terms on one M-full event for every horizon and prefix | §8 local scalar formula complete |
| Strong solutions and additive SDEs | `ito_strong_solution_on`, witness independence and congruence for raw-adapted replacement states; explicit additive solutions and pathwise uniqueness with arbitrary raw F₀-measurable initial data | First SDE checkpoint complete |
| Finite-horizon S² | `Ito_S2`: raw-measurable prefix maxima, uniform L² distance modulo horizon indistinguishability, complete metric quotient, and closed fixed-initial subspaces | S² checkpoint complete |
| Brownian Picard and finite-energy strong solutions | `Ito_Brownian_Picard`: fixed-initial S² self-map, prefix Volterra and growth estimates, factorial iterate bound, S² existence, and a priori S² membership, moment bound and pathwise uniqueness for every basic solution under the Picard hypotheses on arbitrary finite horizons | Finite-horizon Brownian checkpoint complete |
| Strong solutions on all nonnegative times | `Ito_SDE`: generic restriction and integer-horizon characterization; `Ito_Brownian_Picard`: countable overlap consistency, raw-adapted pasting and simultaneous pathwise uniqueness | All-time Brownian checkpoint complete |

## 0. Library audit — complete (source inventory and reuse decisions)

**Evidence base.** Isabelle2026 `src/HOL/{Analysis,Probability}`, the sibling
`Brownian_Motion` sources, and AFP 2026 revision
`795031bada92b295d6127dc0fff7540b84f3a742`. The AFP working tree is sparse;
we searched the full revision's entry metadata (1,061 entries) and theory
paths for martingales, Doob, quadratic variation/stochastic integration,
Stieltjes measures, kernels and function spaces. To repeat independently,
use `git ls-tree -r --name-only REV thys`, `git archive REV metadata/entries`
(unpack and search titles/abstracts), and `git show REV:thys/ENTRY/FILE.thy`
in the AFP repository. Names below refer to inspected declarations. “Not
found” means no applicable result identified by this search, not a proof of
absence. No new imports are needed **for the audit**.

**Filtration, integration and conditioning (§§1–5).**

* Keep HOL-Probability `Stopping_Time.filtration` for the common carrier and
  increasing sigma-algebras. Expectation uses `M`, not the auxiliary `F t`.
  Reuse AFP `Martingales`: `Ito_Filtration` already interprets
  `real_finite_filtered_measure`; `adapted_iff_afp_adapted_process` and
  `afp_predictable_sigma_sets` bridge the time slices and the predictable
  rectangle generators. Use `predictable_process`, not a second predictable
  sigma-algebra. The predictable version for AE-continuous adapted paths
  is now proved in §1. Use `Martingale.martingale` rather than the different
  `DiscretePricing/Martingale` predicate.
* HOL `Conditional_Expectation` supplies `measurable_from_subalg`,
  `finite_measure_subalgebra_is_sigma_finite`, `real_cond_exp_diff` and
  `real_cond_exp_mult`. AFP `Conditional_Expectation_Banach.cond_exp` is the
  operator used by AFP martingales: `cond_exp_real` identifies it with the
  real operator M-AE for integrable inputs. `martingale.cond_exp_diff_eq_zero`
  gives the fixed-pair increment identity; `cond_exp_measurable_mult(2)`
  pulls out a past-measurable real factor when both the increment and the
  product are integrable. These are not independence statements.
* HOL-Analysis `Bochner_Integration`: `integral_cong_AE`, `integrable_bound`,
  `integral_dominated_convergence` and `integral_monotone_convergence_nonneg`
  are used in `Ito_Driver` for measurable representatives and truncation.
  Reuse `finite_energy_squared_increment` for the diagonal part of the sum;
  integrability is weighted by ΔA. Refinement and cross-term cancellation
  are separate §§4–5 proofs, not properties of the Bochner integral.

**Brownian adapter (§3 only).** Use `proc_source W` and `process W t`.
`brownian_motion` supplies `index`, `init_0`, `indep_increments`,
`normal_increments` and `AE_continuous`; `constructed_brownian_motion` is the
interpretation for `brownian_process`. `Kolmogorov_Chentsov/Stochastic_Processes`
provides `indep_incrementsE` for a sorted finite time list, relative to
`proc_target W`. When using Borel events, establish target compatibility
(`sets (proc_target W) = sets borel` for the concrete modification); the
real value type alone does not specify the target sigma-algebra.

* Reuse AFP `natural_filtration` and `sets_natural_filtration` in
  `Martingales/Stochastic_Process`. Its `indep_set_natural_filtration`
  assumes independent **values**, so it does not apply to W. Use finite
  intersections of past-coordinate cylinders: reconstruct past values from
  past increments on a common sorted grid using `init_0` M-AE, separate
  the future increment, then apply HOL `Independent_Family`'s
  `prob_space.indep_set_sigma_sets` (intersection-stable generators). This is the
  construction proved in §3.
* `Gaussian_Increments` supplies `centered_normal_mean`,
  `integrable_centered_normal_moment`, and `centered_normal_zero` (Dirac,
  not a zero-variance density). Transfer the law to moments, using HOL
  `integral_normal_moment_even` for the positive-variance second moment.
  With independence from the past, AFP `prob_space.cond_exp_indep` and
  `martingale_of_cond_exp_diff_eq_zero` give the proof route for W and
  W²−t. `real_filtered_measure.predictable_process_const'` covers the
  deterministic bracket t. §3 proves the relative-Brownian instance and
  identifies its predictable energy with restricted dt × M.

**Energy measure (§2).** For a deterministic clock, use HOL-Analysis
`Lebesgue_Measure.interval_measure`: `sets_interval_measure` gives Borel sets;
`measure_interval_measure_Ioc` gives a(b)−a(s) on (s,b] for a globally
nondecreasing, right-continuous a. Extend the clock constantly outside [0,T].
`lborel_eq_real` identifies the identity clock. AFP `Lebesgue_Stieltjes_Integral`
adds restriction facts such as `nn_integral_interval_measure_Ioc` for clocks
constant outside the interval; do not import it just to compute interval mass.

For random A, §2 constructs the same path measures directly in HOL, not
as a product with dt. On a measurable full-M-measure set of good paths it
clamps each path to [0,T] and uses the zero clock elsewhere. Measurability
of Borel time masses follows from the interval evaluations; it is a premise
of AFP `measure_kernel`, not a consequence of pathwise Stieltjes integration.
The time kernel is supported on (0,T]; the pushforward to **time/sample
pairs** retains the sample, which mixing the time kernel alone would lose.
HOL `Giry_Monad.subprob_algebra` requires mass ≤ 1 and AFP `finite_kernel`
requires a uniform bound. Neither bound is available or needed here. AFP
`Disintegration` provides `measure_disintegration` in the reverse direction.

**AFP kernel adapter evaluation (2026-11-29): retain the HOL implementation.**
A disposable `ito_horizon` prototype passed Isabelle2025-2 IC2 (`ok`,
2380 ms, 30 s command timeout), using the `Brownian_Motion` heap parent and
temporary registrations from matching AFP revision `e7a423143943`. It checked:

- `measure_kernel M borel bracket_kernel` and, for `T > 0`,
  `measure_kernel M predictable_trace time_sample_kernel`.
- `bracket_energy = bind_kernel M time_sample_kernel` for `T > 0` by
  `measure_eqI`, `sets_bind_kernel`, `emeasure_bind_kernel` and the existing
  mix lemma. A separate proof by unfolding both measure definitions also
  checked (including `T = 0`).
- The event-mass formula, **independently** of the existing mix lemma:
  `measure_kernel.nn_integral_measure` applied to `bracket_energy_def`
  obtains the mass without a separate local countable-additivity proof at
  `T > 0`; at `T = 0` the only trace event is empty.
- Both conjuncts of `time_sample_integral_mix`, using
  `nn_integral_measurable_kernel` and `nn_integral_bind_kernel` at `T > 0`.
  No `s_finite_kernel` or uniform mass bound is needed. At `T = 0` the source
  is nonempty but the trace target is empty, so the pair-kernel locale is
  impossible; the two nonnegative integrals vanish by empty carrier instead.

The positive-horizon integral proof is shorter, but the two locale interfaces,
measure bridge, and separate zero branches consume most of the savings:
about 45 lines for the replacement route, versus about 52 for the existing
induction and event-mass/countable-additivity block (not counting the scratch
cross-checks). The prototype does not remove `measurable_bracket_section` or
raw `F t` prefix versions. The modest net shortening does not justify adding
`S_Finite_Measure_Monad` and its parent `Standard_Borel_Spaces` to both
production registrations. Both AFP revisions have the tested APIs in Git;
the Isabelle2026 AFP sparse working tree lacks both entries. The prototype
was not built on Isabelle2026 and is not shipped. The public measure and
zero-horizon and raw-prefix proofs are unchanged.

**L² and extension (§6).** Use AFP `Lp/Lp` with p=2 for both ambient spaces,
with different measures: predictable energy μ_A on (0,T] × space M for the
domain, M for the range. `Lp_space` characterizes measurable real functions
of integrable |f|ᵖ; `Lp_I`/`Lp_D` compute the norm on this carrier.
`Lp_zero_space` identifies the zero seminorm with AE zero for measurable
functions. `Lp_complete` asserts completeness in the quasinorm sense of
`Lp/Functional_Spaces`: it yields representative limits, **not** a quotient
HOL type with pointwise-unique limits or a `banach` type-class instance.
HOL `L2_Norm.L2_set` is a finite-sum norm; `l2_complete` in AFP
`Fourier/Square_Integrable` uses Lebesgue measure on a real set. Neither
replaces the arbitrary-measure API.

Section 6 proves density in the full trace L² space before extending the
map by completeness. `borel_measurable_implies_sequence_metric` and
`Lp_domination_limit` give signed simple approximations in L². Approximation by
past-measurable rectangles is proved separately using the generating algebra
and finite measure. The range and domain use AE classes of representatives,
not a new completion or a Banach type-class instance.

**Process estimates and quadratic variation (§§7–8).** AFP `Doob_Convergence`
proves `upcrossing_inequality` and `submartingale_convergence_AE` in discrete
time; `expected_stopped_value_mono` in `Fair_Games_Theorem/Optional_Stopping`
compares bounded stopping times there. No finite-grid Doob L² maximum
inequality with constant 4 or continuous-time maximal theorem was identified.
The negative search result concerns the AFP catalogue; §7 instead uses the
external Doob proof from the pinned source documented there.
`Lp_tendsto_AE_subseq` gives a subsequence for a single measure; it is not
uniform-in-time convergence. Once there are
compatible bundled versions on [0,T], T>0, `modification_continuous_indistinguishable`
uses AE continuity of both versions, not merely fixed-time AE equality.
No stochastic quadratic-variation limit or bracket construction for continuous
L² martingales was found in the catalogue leads. The generic driver API keeps
its supplied A and X²−A input. Section 8 proves uniqueness, constructs the
bounded frozen and general unstopped brackets, proves capped dyadic
convergence, and identifies the integral bracket with its accumulated path energy.
Convergence along arbitrary partitions is not asserted.

**Dependency decision.** Keep `Brownian_Motion` as the parent session. The
random-energy implementation uses HOL `distr` and `measure_of` directly, so
`Kernels` requires no registration. `ROOT` depends on `Martingales` and, since
§6, `Lp`; the wrappers register the AFP directories including `Ergodic_Theory`,
a dependency of `Lp`.

## 1. Filtered spaces (`Ito_Filtration`)

Use real times, with negative times ignored (or extend F constantly to F_0
where a library locale requires all reals). Require space(F_t)=space M,
sets(F_t) subset sets M, monotonicity, and adaptedness as measurability from
F_t to borel. Keep M and F explicit in all public integration interfaces.
Prove continuous adapted processes have predictable versions as needed.

Start without usual conditions unless a reused theorem needs them. If
completion/right-continuity is later required, prove compatibility of the
canonical driver rather than silently strengthening the raw filtration.
Keep track of jointly measurable versions: fixed-time measurability plus AE
path continuity requires a version argument, not a silent identification.

Implemented in `Ito_Filtration`: `filtered_probability_space` combines
`prob_space M` with the HOL real-indexed `filtration`; `measurable_F_mono`
and `measurable_F_imp_M` lift coefficients to later times and the ambient
measure. `adapted_on` tests individual time slices; `adapted` restricts this
to nonnegative times. Restriction, addition, difference and multiplication
lemmas are checked. The locale is now interpreted as AFP
`real_finite_filtered_measure`; borel-valued `adapted` is proved equivalent
to AFP `adapted_process`, and `afp_predictable_sigma_sets` exposes the AFP
half-open-rectangle generator characterization. Thus AFP `martingale` and
`predictable_process` are reused rather than duplicated. The driver locale in
§2 uses this bridge.

**§1 complete.** For Borel-valued processes in a second-countable Banach
space (in particular, real-valued processes), `continuous_adapted_predictable`
proves that the original adapted process is predictable when every path on
`space M` is continuous on [0,∞). `AE_continuous_adapted_predictable_version`
requires path continuity only M-almost surely and supplies a predictable Y
with `AE w in M. ∀t≥0. Y t w = X t w`: one exceptional set for all times.
It does not assert that X itself is predictable in this case. The witness is
defined by applying HOL’s total `lim` to predictable left-endpoint samples
(with X at time zero). Convergence to X is proved on each continuous path;
no convergence on the exceptional paths is required. No completion,
right-continuity, or test for global path continuity in F₀ is needed. AFP predictability already
implies progressive and hence finite-horizon joint measurability.
`Ito_Filtration` passed the Isabelle2025-2 IC2 source check and the session
passed the Isabelle2026 release build.

## 2. Driver and bracket (`Ito_Driver`, `Ito_Energy`)

Design a locale over M, F, X and A. Input assumptions describe a continuous
square-integrable martingale X and a predictable continuous increasing A
starting at zero, integrable on finite horizons, with X^2-A a martingale.
These are input specifications, NOT assumed integral/isometry theorems.
The input interface is separate from bracket existence, which §8 proves
for continuous L² martingales.

Implemented: `Ito_Driver.ito_driver` takes both AFP martingale properties
and AFP predictability as input. `conditional_increment_zero` and
`conditional_compensated_increment_zero` give fixed-pair M-AE zero conditional
means for increments of X and X²−A respectively. `integrable_squared_increment`
bounds (ΔX)² by twice the sum of the endpoint squares.
`conditional_squared_increment` pulls the past-measurable factor 2X_s out of
the cross term after proving its product with ΔX is integrable. Both conditional
identities below are now proved M-AE for each fixed 0 ≤ s ≤ t, including s=t:

    E[Delta X | F_s] = 0
    E[(Delta X)^2 | F_s] = E[Delta A | F_s].

`bounded_weighted_squared_increment` proves E[xi² (ΔX)²] = E[xi² ΔA] for
F_s-measurable xi bounded M-almost surely. `weighted_squared_increment` also
allows any signed past-measurable weight when both products are integrable.
`finite_energy_squared_increment` now gives integrability of xi² (ΔX)² and
the same expectation identity assuming only integrability of xi² ΔA, for
any F_s-measurable real xi and fixed 0 ≤ s ≤ t. It cuts off xi on {|xi| ≤ n},
uses dominated convergence on the bracket side and monotone convergence on
the squared-increment side. No independence or unweighted L² assumption on
xi is needed. The driver passed the Isabelle2025-2 IC2 source check and the
session passed the Isabelle2026 build.

**§2 generic core complete.** In `Ito_Energy`, `ito_horizon` extends
`ito_driver` only by a fixed real `T ≥ 0`. `bracket_good_properties` extracts
one measurable M-full set on which *all* bracket path requirements hold.
`bracket_clock` clamps good paths to [0,T] and is zero elsewhere. The finite
Borel measure `bracket_kernel w` is its Stieltjes measure weighted by the
indicator of (0,T]. `bracket_kernel_Ioc`, `bracket_kernel_exceptional` and
`bracket_kernel_outside_horizon` compute its interval values and exclusions.
`measurable_bracket_kernel` proves sample measurability on each Borel time
set. `measurable_bracket_section` separately proves measurability of the mass
of the varying time section of a product-measurable event.

`time_sample_kernel` pushes the path measure on (0,T] forward by t ↦ (t,w),
retaining the sample. Its mixture `bracket_energy` has exactly the trace of
AFP predictability on (0,T] × space M (`sets_bracket_energy`,
`space_bracket_energy`). `bracket_energy_countably_additive` proves countable
additivity of the defining set function, and `emeasure_bracket_energy` gives
its value on every trace event. `bracket_energy_rectangle` gives
E[1_B (A_t−A_s)] in nonnegative-integral form for B ∈ F_s and 0 ≤ s ≤ t ≤ T.
`bracket_energy_total` and `finite_bracket_energy` give finite total mass
E[A_T]; `bracket_energy_zero_horizon` covers T=0. For any nonnegative
extended-real trace-measurable H, `measurable_bracket_path_integral` proves
measurability of its path integral and `bracket_energy_nn_integral` proves
that its M-integral equals the energy integral of H. No uniform bound on
path masses and no extra AFP session are used. `Ito_Energy` passed the
Isabelle2025-2 IC2 source check; the full session passed the Isabelle2026 build.

Bracket uniqueness and general unstopped existence are proved in §8. The measure construction alone is not
an Itô integral; see §§4–5 for elementary
integration and the non-unit deterministic clock regression.

## 3. Brownian adapter (`Ito_Brownian`)

**§3 complete.** `relative_brownian_motion` accepts a Borel-target Brownian
process adapted to a supplied filtration F and requires independence of each
future increment from F_s. `increment_moments` derives mean zero and second
moment t−s from the increment law, including the Dirac case s=t.
`conditional_increment_moments` gives the corresponding conditional moments
M-AE for each fixed 0 ≤ s ≤ t. `brownian_martingale` and
`brownian_compensated_martingale` prove that W and W²−t are martingales;
`driver` interprets `ito_driver` with the predictable clock A_t=t.

For the raw AFP `real_natural_filtration`, `past_cylinder_increment` groups
the increments on one sorted grid into the past block and the future
singleton. Telescoping recovers every cylinder coordinate minus W₀; the
M-AE equality W₀=0 then transfers event probabilities without completing the
filtration. `natural_filtration_increment_independent` uses intersection
stability of the finite cylinders to extend independence to the whole past.
It needs neither independence of W values nor right-continuity. Target
compatibility for the sibling `brownian_process` follows from its modification
of `gaussian_process`; `brownian_process_driver` gives the canonical witness.

For every T ≥ 0, `brownian_energy_eq_product_trace` identifies the §2 measure
with dt × M restricted first to (0,T] × space M and then to its predictable
trace. `brownian_energy_event` gives the mass of each trace event;
`brownian_process_energy_eq_product_trace` specializes the measure identity
to the canonical witness. No equality on the unrestricted product domain
is asserted. `Ito_Brownian` passed the Isabelle2025-2 IC2 source check; the
full session passed the Isabelle2026 release build. The generic core does
not import the adapter. See §4 for elementary representation independence.

## 4. Elementary predictable processes (`Ito_Elementary`)

For a partition 0=t_0<...<t_n=T, represent
H(t,omega)=sum_i xi_i(omega) 1_(t_i,t_{i+1}](t), with xi_i F_(t_i)-measurable.
Start with bounded xi_i; subsequently require E[xi_i^2 Delta A_i]<infinity.
Unweighted L² coefficients alone need not suffice for a random bracket.
Define, with explicit driver X,

    I_t^X(H)=sum_i xi_i (X_(min t t_{i+1})-X_(min t t_i)), t>=0.

**§4 complete.** `ito_partition` lists strictly increasing right endpoints
from its supplied initial time to T. `ito_step` is zero outside the
half-open cells; `ito_elementary_at_zero` gives zero at time zero for both
the integrand and the stopped sum. `ito_elementary_zero_horizon` gives the
empty grid and hence zero integrand, sum and energy when T=0.
`ito_past_measurable` tests each coefficient in the left-endpoint sigma-algebra.
`measurable_ito_step_product` and `ito_step_predictable` give product
measurability and AFP predictability; the restriction is measurable for
`bracket_energy`.

`ito_insert_knot` telescopes the two stopped increments pointwise.
`ito_refine_step` preserves past measurability, the represented integrand
and the stopped sum. `ito_representation_independent` compares any two
grids pointwise in the sample, for every evaluation time. For coefficient
M-AE equality or fixed-time M-AE equality of the two step processes, the
finite common grid gives a single M-full set on which the sums agree at
all evaluation times (`ito_coefficient_AE_cong`,
`ito_representation_independent_fixed_time_AE`). This upgrade uses the
finite grid, not a general inference from fixed-time equality.

`ito_step_energy_eq_grid_energy` identifies the squared-process integral
against `bracket_energy` with the sum of the expected nonnegative cell
weights xi_i² ΔA_i, allowing infinite energy.
`ito_step_square_integrable_iff` characterizes finite energy by integrability
of each real weight xi_i² ΔA_i. Bounded past-measurable coefficients suffice
(`bounded_ito_finite_energy`); no unweighted L² condition is assumed.
Refinement preserves energy and its finiteness (`ito_grid_energy_refine`),
and `ito_elementary_linear` constructs the predictable finite-energy linear
combination of two grids and proves pointwise linearity of the sums.

Sample-wise M-AE equality on the entire horizon implies energy-AE equality
for these processes (`ito_step_sample_AE_imp_energy_AE`). Energy-AE equality
itself suffices for equality of the grid energies (`ito_grid_energy_cong_AE`),
not for any sum congruence proved in §4. For terminal sum congruence under
energy-AE equality, use the §5 isometry.
`ito_grid_sum_constant` and the split of a two-cell grid in `Ito_Examples`
check the generic stopped-sum identities. `Ito_Elementary` and `Ito_Examples`
passed Isabelle2025-2 IC2 source checks; the full session passed the
Isabelle2026 release build.

## 5. Isometry (`Ito_Isometry`)

**§5 complete.** In `Ito_Driver`, `weighted_increment_zero` proves the
conditional and unconditional means vanish for an integrable weighted
increment, without requiring the past weight itself to be integrable.
`finite_energy_increment` proves measurability at the right endpoint,
square integrability, and the weighted diagonal identity.
`past_product_increment_zero` proves integrability and zero expectation
of the cross product of such a cell with a square-integrable past sum.
The summands need not be independent.

In `Ito_Isometry`, `ito_elementary_terminal_isometry` inducts over the
right-endpoint list, carrying a past-measurable accumulator. It proves zero
mean and equality of the terminal second moment and the bracket-energy
integral of the squared step input, with integrability on both sides. The
empty grid covers T=0. For two possibly different grids,
`ito_elementary_polarization` identifies the signed mixed moments, and
`ito_elementary_distance_sq` and `ito_elementary_L2_continuous` transfer
squared distances and their convergence to zero. Zero energy distance or
bracket-energy AE equality gives terminal M-AE equality
(`ito_elementary_terminal_cong_AE`, `ito_elementary_terminal_cong_energy_AE`),
not indistinguishability.

`Ito_Examples` checks T=0 and specializes the isometry to the Brownian
product measure restricted to the predictable trace on the horizon. For
T=3, the grid [1,3] with coefficients 2 and −1 gives second moment 6 for
W with A_t=t, and 24 for the same input against 2W with A_t=4t. The latter
interprets the scaled driver and its bracket, not a scaled integrand.
`Ito_Examples` passed the Isabelle2025-2 IC2 source check through the new
dependencies; the full session passed the Isabelle2026 release build.
The L² extension is §6.

## 6. Completion and density (`Ito_L2`)

`Ito_L2` works in time/sample order on the predictable trace
(0,T] × space M, with `bracket_energy` as the domain measure.
`ito_L2_space_iff`, `ito_L2_dist_sq`, and `ito_L2_dist_zero_iff` give the
real L² representative carrier, squared distance, and AE equivalence. The
clipped past rectangles generate the trace. `energy_grid_events` realizes
these generators and their finite Boolean combinations by exact grid
indicators on the trace; `energy_grid_events_dense` approximates every
trace event in symmetric-difference measure. `ito_elementary_dense` then
approximates every measurable square-integrable input by finite-energy grids,
using signed simple functions and L² dominated convergence. This is density
in the full predictable L² space, not a definition by closure.

**§6 complete.** `ito_terminal_integral` is the generic map on AE classes,
with codomain classes in L²(M). It is independent of the approximating grids,
agrees with terminal grid sums, is real-linear and exactly isometric into
L²(M), and is unique among sequentially continuous extensions on the quotient
carrier. `ito_terminal_integral_rep` characterizes its representatives via
norm limits of finite-energy grid sums. T=0 gives the zero range class.

`bracket_energy_restrict_horizon` identifies the smaller energy measure with
the restriction of the larger one. Restriction of L² inputs is contractive,
and extension by zero is isometric. Refining at S and cutting the grid there
identifies the prefix terminal sum with both the original stopped sum and the
larger terminal sum with zero coefficients after S. By density,
`ito_terminal_integral_restrict_horizon` identifies the two terminal classes for
all predictable finite-energy inputs and 0 ≤ S ≤ T. This includes S=0.

`Ito_Examples.brownian_time_input_terminal_second_moment` checks the completed
integral for the non-step input H(t,w)=t on (0,1], with second moment 1/3.
The Isabelle2025-2 source check passed for `Ito_Examples` and its dependencies;
the full session passed the Isabelle2026 release build.

The terminal classes now supply the fixed-time targets for §7. Bracket
existence and uniqueness are separate (§8).

## 7. Integral process (`Ito_Process`)

**§7 complete.** `ito_grid_sum_process` proves that every finite-energy grid
sum starts at zero, stops at T, and is a square-integrable martingale with
AE continuous paths. Adaptation uses pointwise terminal-prefix equality,
not measurability of future coefficients. The set-integral martingale proof
uses past-event indicators and weighted cell energy only.

`ito_integral_at H t` is the horizon-t terminal class of the restricted H.
By §6 this is also the horizon-T terminal class after zeroing the input
after t. `ito_grid_sum_fixed_time_L2` bounds the L² error against *every*
representative of that fixed-time class by the energy L² error, including
at t=0. `ito_grid_sum_maximal_distance` applies Doob to differences and
represents the path supremum by a measurable dyadic supremum, with second
moment at most four times the squared energy distance.

`ito_integral_process_exists` chooses deterministic geometric-rate grid
approximants. Cauchy–Schwarz and the maximal estimate give summable expected
successive uniform errors; the corresponding nonnegative series is finite
M-AE. The resulting uniform limit on [0,T] has continuous paths on one
M-full event. Its fixed-time representative is HOL's total `lim` of the
adapted slices, so no test of a future convergence event is needed in F_t.
The fixed-time L² bound and the L²-to-AE subsequence theorem identify each
slice with its terminal class, independently of the path construction.
The representative starts at zero and extends constantly after T, so at
T=0 it is pointwise zero on nonnegative time.

`ito_integral_process_martingale` passes each past-event set integral to the
limit by an L²-to-L¹ estimate. `ito_integral_process_maximal` applies Doob
to the resulting process and the terminal isometry, giving

    E[D²] <= 4 E[integral_(0,T] H² dA],

where D is measurable and equals the path supremum of |Y| M-AE. There is
no assertion of measurability of the raw uncountable supremum on exceptional
paths. The T=0 estimate does not use the positive-horizon Doob locale.

`ito_integral_process_unique` uses a countable dense subset containing both
endpoints and both AE continuity events. It gives indistinguishability on
[0,T], with [0,0] handled separately. Consequently the version is independent
of the approximants, agrees with the stopped elementary **process**, and is
invariant under bracket-energy AE equality of inputs. For each pair of
horizons, `ito_integral_process_restrict_horizon` gives indistinguishability
on the overlap; it does not intersect events over uncountably many horizons.
The raw filtration is unchanged. The §1 predictable-version theorem applies
to the stopped extension if a predictable representative is needed.

**Linearity in the driver (regression target 2).** On one filtered
probability space, let `X`, `Y`, and `cX+dY` each be drivers with their own
supplied bracket. No independence is required, and the third bracket is not
assumed to equal `c²A+d²B`. For the same trace input `H` in all three bracket
energy L² spaces, `ito_grid_sum_driver_linear` is pointwise, and
`ito_terminal_integral_driver_linear` gives equality of the completed L²(M)
classes. The terminal proof starts with a shared bounded grid for each
predictable rectangle and extends by disjoint sigma-algebra induction and
signed simple approximations that converge in all three energies.
`ito_integral_at_driver_linear` applies the terminal result on every prefix,
including zero. `ito_integral_process_driver_linear` uses continuity and
version uniqueness to give one full event for all prefixes, rather than
intersecting uncountably many fixed-time events. The Isabelle2025-2 IC2
source check of `Ito_Examples` and its imports passed on the
`Brownian_Motion` parent, and the Isabelle2026 release build passed.

**Provenance.** The [vendored six-theory Doob import closure](thys/doob/README.md)
comes from [`relative_arbitrage` at `bf6f5177`](https://github.com/dtraytel/relative_arbitrage/tree/bf6f5177b4e40a6f469dc16e5aba9ad78d67bfad/Continuous_Time_Martingales).
It needs no external session or changed heap parent. Section 8 records
its additional imports from the same pin.

**Verification.** Isabelle2025-2 IC2 source checks passed through
`Ito_Process` and `Ito_Examples` with `Brownian_Motion` as the heap parent,
and the Isabelle2026 release build passed for the full session. Regressions
check the pointwise zero process at T=0 and the measurable squared-supremum
bound 96 for the two-cell input against 2W with bracket 4t.

## 8. Downstream branches

### Stopping/localization (`Ito_Localization`)

**Stopped-driver milestone (Isabelle2025-2 IC2 checked).** `ito_stopping_time`
uses raw filtration sublevels of extended nonnegative times. `ito_stop`
returns a finite sample time, including at infinity. Progressive restrictions
make the stopped slices actually adapted. `ito_stopped_driver` constructs a
driver and bracket for the same filtration, agreeing with literal sampling
simultaneously at all nonnegative times M-AE. It uses Doob's square-integrable
running envelope for the driver and its square plus the integrable bracket
endpoint for the compensator. Optional sampling uses finite caps and the pinned
`Optional_Sampling` set-integral theorem. No everywhere path regularity,
filtration completion, right-continuity, or rate bound on A is assumed.

**Cutoff and energy milestone (Isabelle2025-2 IC2 checked).**
`predictable_ito_stop_event` proves that the cutoff event retains the stopping
time itself, by expressing its complement as a countable union of past-event
rectangles; `predictable_ito_cutoff` proves predictability of the masked input.
`stopped_bracket_kernel` identifies each good stopped clock's path measure
with the original restricted in mass by a time indicator. Mixing proves
`stopped_bracket_energy`: the stopped energy is a density on the original
trace, with the same carrier and sigma-algebra. `stopped_bracket_energy_cutoff_L2`
identifies squared energies and shows that an input in stopped energy L² is
in original energy L² after cutoff, even when the uncut input is not.
`ito_integral_process_AE_driver_cong` proves invariance of the finite-horizon
process under indistinguishable driver and bracket representatives.
`ito_integral_process_stopped_grid` identifies integration against the stopped
driver with the stopped original integral process for bounded grids.

**Stopped-integrand identity (Isabelle2025-2 IC2 checked).**
`ito_grid_cutoff_finite_stop` refines by the finite range of the capped stop;
the mask on each cell is past-measurable and the masked sum is the sampled
sum. Finite ceiling approximations are raw stops and converge from above to
the cap, including at a zero horizon or an infinite stop. Their cutoffs
converge in original bracket-energy L² for inputs in that space. This
identifies the terminal class on grids admissible for both drivers.
`ito_terminal_integral_cutoff` extends the identity by bounded-grid density
in the **stopped** energy, without requiring the uncut input to have finite
original energy. `ito_integral_process_cutoff` gives indistinguishability on
every fixed finite horizon, by restriction and continuity.

`ito_integral_process_stopped` additionally identifies the result with
stopped samples of a progressive representative of the original §7 integral,
when the uncut input also has finite original energy. The two maximal
bounds on differences from shared bounded grids give fixed-time L² equality;
continuity upgrades it to indistinguishability on the full horizon.
Isabelle2025-2 IC2 checked `Ito_Localization` and `Ito_Examples`, and the
Isabelle2026 release build passed. Regressions cover a zero stop (including
its terminal class), infinity, time zero, and a stop inside a two-cell grid.

**Capped L¹ optional sampling.** Let `Y` be a real true martingale with a
progressive representative whose paths are M-AE continuous on `[0,T]`, where
`T ≥ 0`. For a raw `ito_stopping_time` τ, `S = ito_stop τ T` is a HOL
stopping time. `progressive_ito_stop_pre_sigma_measurable` gives actual
Borel measurability of `Y(S)` in HOL's `pre_sigma S`, a subalgebra of `M`.
`finite_ito_stop_averaging` splits a test event into finite stop-value fibers.
The dyadic ceilings use the same integrable terminal value `Y T`; their
sampled values are uniformly integrable. Vitali gives integrability of
`Y(S)` and L¹ convergence of the ceiling samples. `ito_stop_optional_sampling`
identifies `Y(S)` M-AE with `cond_exp M (pre_sigma S) (Y T)` for each fixed
cap, and equates their defining set integrals with those of `Y T` on all
`pre_sigma S` events. Every integral uses `M`. At `T = 0` the sample is
`Y 0`; where `τ = ∞` it is `Y T`.

`ito_stop_optional_sampling_ordered` equates two ordered capped samples'
set integrals on every event before the smaller cap. `martingale_ito_stop`
uses it on the part of a past event where the stop has not occurred; the
samples coincide on the other part. With M-AE continuity on `[0,∞)`, the
stopped progressive representative is a true martingale. For a martingale
that is merely adapted with globally M-AE continuous paths,
`martingale_ito_stop_predictable_version` supplies a predictable version
and one M-AE event of agreement at all nonnegative times, which permits
random-time substitution. The raw measurability and integrability results
are for the representative, not an arbitrary indistinguishable modification.
No running integrable bound, square moment, bracket, filtration completion,
or right-continuity is used. This is a stopping theorem for true martingales,
not a true-martingale assertion for an unlocalized local witness.

This proof imports `Vitali_Convergence` and `Conditional_UI` from the same
[vendored pin](thys/doob/README.md). `Ito_Examples` checks the zero horizon
without any global continuity or zero-initial-value assumption and
specializes the predictable-version corollary to canonical Brownian motion
on its raw natural filtration. Isabelle2025-2 IC2 source checks passed for
`Ito_Localization` and `Ito_Examples` with `Brownian_Motion` as the heap
parent. The full Isabelle2026 release build passed.

**Local exhaustion infrastructure (Isabelle2025-2 IC2 checked).**
`raw_announced_level_stop` obtains raw extended stopping times from the
measurable rational observations. The finite sublevel identity tests
successive strict crossings using only observations strictly before the
cap; a collapsed sequence is sent to infinity, including on exceptional
paths. `ito_level_stop_continuous_path` identifies the alarm sublevels with
closed level hits on each continuous increasing path starting at zero.
`ito_raw_monitor_exhaustion` combines the alarms with two increasing raw
witness sequences and the caps `n+1`. Its prefix maximum is monotone
pointwise; on the common M-full event it equals the last alarm. The resulting
stops exhaust every finite time M-AE and bound the stopped monitor by `n+1`.
This theorem takes a monitor and its raw rational observations, not a
sequence already localizing bracket energy.

`ito_bounded_local_driver` applies capped L¹ sampling separately to the
true-martingale witnesses for the stopped centered driver `X - X 0` and its
centered square minus `A`. Given a bound on the stopped bracket, it proves
its integrability and then integrability of the stopped centered driver's
square by adding the bracket to the integrable compensated martingale.
It obtains a raw-adapted martingale and a predictable bracket agreeing with
both stopped samples simultaneously at all nonnegative times M-AE. The
compensated martingale transfer uses fixed-time M-AE equality and separately
proved adaptedness. `bounded_local_driver_exhaustion` combines these results
when `D` majorizes `A`, producing a driver at every stage and one M-full
agreement event across all stages and all nonnegative times. No square
integrability of `X 0` is assumed: without centering, no stopping can remove
a non-L² initial value. `Ito_Examples` checks the unit clock, collapsed
rational crossings and a driver initially and constantly equal to 7 that
centers to zero. Both theories passed Isabelle2025-2 IC2 source checks and
the full Isabelle2026 release build.

**Path-energy past versions.** `Ito_Energy` factors the path kernel into
`ito_bracket` and `ito_bracket_prefix`: a predictable bracket with the AE
path conditions suffices, without a driver or an integrable endpoint.
The finite-horizon API reuses these definitions and kernel lemmas.
`path_energy_past_version` gives an `F t`-measurable `ennreal` version of
`ito_path_energy H t` for a predictable real `H` at each fixed `t ≥ 0`.
The raw interval versions use endpoint increments; disjoint-union and
complement induction extend them to Borel time sets and to varying sections
of `borel ⨂M F t`. Nonnegative measurable-function induction gives the
integral versions. The M-measurable bracket good set is only used for AE
comparison, not tested for membership in the raw past. Neither local path
finiteness nor a moment bound is needed for this fixed-time theorem.

`bracket_kernel_restrict_prefix` gives deterministic prefix consistency
pathwise. The squared input times the bracket kernel is atomless, so its
finite cumulative mass on a compact prefix is continuous.
`path_energy_rational_versions` assumes only M-AE finiteness of the individual
positive-integer prefix integrals. It selects all nonnegative rational versions
and gives one M-measurable full event on which all agree with the path energy,
the bracket paths are good, and the real-valued energy clock is finite,
increasing and continuous on nonnegative time. It starts at zero, including
at the zero horizon. `Ito_Examples` instantiates the joint theorem with
`A_t = t`, `H = 2` and observations equal to `4q` on the common event.
The Isabelle2025-2 IC2 source check through `Ito_Examples` (including
`Ito_Localization`) and the full Isabelle2026 release build passed.

**Finite stopped energy by `A + K` (Isabelle2025-2 IC2 checked).**
`stopped_bracket_prefix_kernel` requires only the two bracket locales and
pointwise stopped-clock agreement on a good sample. It identifies the
stopped kernel at `T` with the original prefix kernel restricted in mass
through `ito_stop τ T`, including the stopping time. `stopped_path_energy`
uses deterministic prefix consistency to identify the resulting energy with
the original path energy at that sampled time. Neither statement requires
an unstopped `ito_driver` or an integrable unstopped endpoint.

`local_energy_driver_exhaustion` feeds `A + K` and the raw observations
`ennreal (A q) + k q` into `bounded_local_driver_exhaustion`, where `K` is
the real-valued cumulative path energy on good samples. Its inputs are the
local true-martingale witnesses for the centered driver and its square
minus `A`, predictable `H`, and M-AE path-energy finiteness at each positive
integer prefix separately. There is no assumption of finite expected
unstopped energy. The raw stops `τ_n` increase pointwise and are capped by
`n+1`. On one M-full event they exhaust every finite time, and for **all**
`n` and `T ≥ 0` the stopped driver and bracket agree with the corresponding
samples, while the stopped path energy equals the original path energy at
`ito_stop τ_n T` and is bounded by `n+1`.

For each `n` and each finite `T ≥ 0`, `predictable_bracket_energy_square`
mixes that path integral over `M` in the stopped driver. The nonnegative
squared-input integral is at most `n+1`, and the predictable input lies
in the stopped bracket's `ito_L2_space`, so §7 applies to that stage and
horizon. At `T = 0` the sampled time is zero, the path energy and stopped
bracket energy are zero, and the §7 process is pointwise zero on all
nonnegative time. `brownian_local_energy_exhaustion` checks the stopped
path energy `4 * ito_stop τ_n T` for `H = 2` against the Brownian unit clock,
zero integrated energy at the zero horizon, and §7 process existence at
horizon 1 for every stage. `Ito_Examples` and its dependencies passed the
Isabelle2025-2 IC2 source check with `Brownian_Motion` as the heap parent;
the full Isabelle2026 release build passed.

**Stopping/localization complete.** `ito_integral_process_progressive_exists`
freezes a predictable version pointwise after the horizon and sets time zero
pointwise to zero. Its slices retain their §7 classes by actual measurability
and fixed-time M-AE equality, including at the zero horizon.
`stopped_bracket_energy_L2` transfers finite uncut energy to the stopped
clock by domination. `ito_integral_process_compare_min` then compares two
stages using the *same* driver stopped at their minimum, without requiring
an unstopped square-integrable driver. `ito_integral_process_self_stop`
uses idempotence of a stage's driver and bracket to prove its integral also
stops there. `ito_integral_process_compare_min_horizons` first restricts to
the smaller deterministic horizon before sampling.

`local_ito_integral_rep_exists` takes the same inputs as
`local_energy_driver_exhaustion`: in particular it needs neither `X 0` in L²
nor finite expected unstopped energy. For an admissible family,
`local_ito_integral_rep_from_stages` takes the total limit of the stage/horizon
diagonal. Measurability holds without testing a full-path event. Countably
many comparisons and exhaustion give eventual equality to a continuous
stage on each integer compact and recover each stopped process on that
compact. The stopped processes are true martingales; no such claim is made
for the unstopped local integral.

`local_ito_integral_rep_unique` proves indistinguishability across different
families. `local_ito_integral_rep_stopped` gives the class identity and true
martingale for **every** admissible family, and
`local_ito_integral_rep_stopped_horizon` gives indistinguishability from any
continuous §7 stage representative on each fixed horizon. The raw filtration
is unchanged. The Brownian `H = 2` regression compares pasted representatives
for deterministic stops `n+1` and `n+2` on one event for all nonnegative
times, checks the §7 class at every deterministic time, and recovers `2W`
on `[0,1]`. The Isabelle2025-2 IC2 source check through `Ito_Examples`
passed with `Brownian_Motion` as the heap parent, and the full Isabelle2026
release build passed.

### Quadratic variation and Itô formula (`Ito_Formula`)

`Sampled_Quadratic_Variation.thy` in the same reference provides
`qvar_compensates_sampled` and `expectation_sq_sampled` for grid-sampled
martingales. Use them to check the finite-grid identities before taking a
partition limit; they do not give continuous-time bracket existence,
convergence to the supplied A, or Itô's formula.

**Supplied-bracket uniqueness complete.** `supplied_bracket_unique` takes
two `ito_driver` witnesses for the same `M`, `F` and `X` and yields one M-AE
event on which the brackets agree at all nonnegative times. The second witness
must include the compensated martingale property, not just the bracket path
conditions. The difference of the compensators is stopped using raw monitor
exhaustion for the sum of the clocks, which dominates absolute increments
of the difference. The dyadic squared increments of each stopped difference
have sums tending to zero by path continuity and bounded variation. Their
expectations are the stopped terminal second moment by
`expectation_sq_sampled`. Exhaustion removes the stops and countable dense-set
agreement plus continuity gives indistinguishability. This uses neither a
square moment of the unstopped clocks nor `X 0 = 0`. The scaled Brownian
regression `scaled_brownian_supplied_bracket_unique` identifies a competing
bracket with `4 * t` simultaneously on all nonnegative times. The
Isabelle2025-2 IC2 source checks for `Ito_Formula` and `Ito_Examples` passed
with `Brownian_Motion` as the heap parent, and the Isabelle2026 release build
passed for the full session.

**Bracket existence: finite-grid checkpoint complete.** In
`filtered_probability_space`, `bounded_martingale_sampled_qvar_second_moment`
takes a true martingale `Y` with finite deterministic-time square moments,
`Y 0 = 0` M-AE, and a fixed-time M-AE bound `|Y u| ≤ K` for each
`u ∈ [0,t N]`. For any deterministic grid nondecreasing through index `N`
and starting at zero, the realized quadratic sum `Q_N` satisfies
`Q_N² ∈ L¹(M)` and `E[Q_N²] ≤ 10 K² E[(Y (t N))²]`, uniformly in the grid.
Repeated times and `N = 0` are allowed. The proof freezes the grid at `N`;
the compensated square is a discrete square-integrable martingale whose
increments are `2 * Y (t k) * ΔY_k`. Its second moment and the sampled energy
identity give the bound without using a bracket, stopping, or continuity.
`fair_coin_sampled_qvar_second_moment` checks the bound for the fair-coin
martingale on the grid `[0,1,1]`, with exact second moment 1 and a
nonmonotone tail beyond the used grid. This example does not assume path
continuity. Isabelle2025-2 IC2 checked the source through `Ito_Examples`
with `Brownian_Motion` as parent; the Isabelle2026 release build passed.

**Bracket existence: bounded dyadic Cauchy checkpoint.** On `[0,T]` for
`T ≥ 0`, `capped_dyadic_qvar` caps both endpoints of every dyadic
increment, so it includes the unfinished cell. At `T = 0` it is pointwise
zero. `capped_dyadic_qvar_compensator` proves that the frozen square minus
the sum is a square-integrable true martingale at every resolution. This
uses finite bounded past-weighted increments with no bracket, integral,
isometry, or continuity assumption. For `m ≤ n`, the increment of the
difference of the two compensators along the fine grid is twice the fine
increment times the difference of the fine and coarse left samples.

`bounded_martingale_capped_dyadic_qvar_Cauchy` takes a true martingale
centered at zero M-AE, with M-AE continuous paths and one uniform M-AE bound
on `[0,T]`. For each pair `m,n` it supplies a nonnegative measurable `L²(M)`
dominator `D m n`. On one M-full event it bounds the absolute difference of
the capped sums simultaneously for all times in `[0,T]` and all pairs of
resolutions. For every `ε > 0`, `E[(D m n)²] < ε` for all sufficiently
large `m,n`. For `m ≤ n`, discrete orthogonality and Doob bound that second
moment by `16 E[W_m² Q_n(T)]`, where the clipped countable dyadic left-sample
modulus `W_m` tends to zero M-AE by uniform continuity with `E[W_m⁴] → 0`.
Cauchy–Schwarz and the checked grid-independent `E[Q_n(T)²]` bound give a
bound tending to zero in `m` uniformly over `n ≥ m`. The theorem does not
require measurability of the raw uncountable supremum on exceptional paths.
The regressions evaluate the unfinished cell on a deterministic path at two
resolutions and exercise the zero-horizon Cauchy statement. Isabelle2025-2
IC2 checked the source through `Ito_Examples` with `Brownian_Motion` as the
heap parent; the full Isabelle2026 release build passed.

**Bracket existence: bounded frozen-driver checkpoint complete.** In
`filtered_probability_space`, `bounded_martingale_capped_dyadic_bracket`
uses exactly the bounded dyadic Cauchy hypotheses. It constructs a predictable
bracket `A` witnessing `ito_driver` for `Z t = Y (min t T)`, not for the
unstopped `Y`. It also gives nonnegative measurable errors `S n` in `L²(M)`
representing the uniform distances from `Q n` to `A` on `[0,T]`, for all
`n` on one M-full event. The full sequence satisfies `E[(S n)²] → 0`, hence
converges uniformly in probability; an explicitly selected deterministic
strictly increasing subsequence converges uniformly M-AE. The raw
uncountable supremum need not be measurable on exceptional paths.

A fast subsequence makes the successive pair dominators summable M-AE. The
total slice limits are raw-adapted without restricting to a good-path set.
Continuity follows from the uniform limit; monotonicity comes from the
staircase of completed cells, whose difference from the capped sum is the
unfinished squared increment. Compact uniform continuity makes this error
vanish uniformly. Fatou gives both terminal square integrability of the
limit and the full-sequence mean-square error estimate; the terminal bound
also controls the finitely many early errors. The compensated martingale
identities pass on all past events by L¹ convergence with respect to `M`.
The predictable version agrees simultaneously at all nonnegative times
M-AE, so it transfers the path conclusions, freezing after `T`, and the
error identities. No supplied bracket, Itô isometry, filtration completion,
or right-continuity is needed. At `T = 0` the clock and errors are chosen
pointwise zero, while the frozen driver retains `Y 0` on nonnegative times.
Regressions check this boundary with only M-AE initial centering and the
positive-horizon zero martingale with supplied-bracket uniqueness and both
convergence conclusions. Isabelle2025-2 IC2 checked the source through
`Ito_Examples` with `Brownian_Motion` as the heap parent; the full
Isabelle2026 release build passed.

**Bracket-free bounded stages and compatible clocks.**
`martingale_running_abs_monitor` uses the continuous path's running absolute
maximum, with countable ennreal observations measurable in the raw rational
past. `martingale_bounded_stop_exhaustion` uses one predictable version of
the centered process and the raw alarms to give bounded true martingales.
The stops are pointwise increasing and capped by `j+1`; sampling, the bounds,
and exhaustion hold jointly M-AE. This stage assumes no bracket or square
moments. `martingale_bounded_bracket_stages` applies the bounded frozen
construction, removes deterministic freezing by the pointwise stop cap, and
compares stopped clocks over the same raw-adapted martingale by uniqueness.

**General unstopped bracket existence.** `martingale_pasted_bracket` takes
the total limit of the clocks on the predictable sigma-algebra, without
testing a path event. On a single full event, stage clocks stabilize on every
compact and are samples of the pasted clock. For each fixed time the
nonnegative clocks increase to that clock. The squared Doob envelope gives
dominated convergence of the stopped squares; monotone convergence then
establishes integrability of the pasted clock and its expected value.
Passing the compensated set-integral identities under domination gives a
true martingale, not merely a local one. `ito_driver_uncenter` proves the
square-integrable initial value times the centered martingale is a true
martingale by the weighted-increment identity on past events.
`continuous_square_integrable_martingale_bracket` constructs a predictable
bracket for `X` itself, with `E[A_t] = E[(X_t - X_0)^2]`. No supplied bracket,
completion or right-continuity is used. The regression
`constant_in_time_martingale_bracket` identifies the zero clock for any
square-integrable, raw `F 0`-measurable initial value held constant in time.

**Compact uniform convergence in probability.** For every fixed `T ≥ 0`,
`ito_driver.capped_dyadic_qvar_uniform_in_probability` constructs nonnegative
measurable errors from the dyadic points of `[0,T]`, including the endpoints.
They agree with the path suprema on one M-AE event for all resolutions. The
proof reapplies the bounded theorem on the requested compact's grid and
identifies the new clock with the stopped stage clock by uniqueness. Up to
the horizon, the original and centered stopped stage have identical capped
increments wherever the stop exceeds `T`. The global error tail is bounded
by the probability of stopping by `T` plus the bounded stage error tail.
Exhaustion sends the first term to zero as the stage increases; for a fixed
stage, the mean-square bound sends the second to zero as the grid is refined.
At `T = 0` the error representative is pointwise zero. The result concerns the
full capped dyadic sequence, not arbitrary partitions, full-sequence uniform
M-AE convergence, or a global mean-square bound. The shifted scaled Brownian
regression `shifted_scaled_brownian_capped_dyadic_qvar` identifies the bracket
of `2W + 7` as `4t` and checks the compact convergence result on its increments.
The Isabelle2025-2 IC2 source check through `Ito_Examples` passed with
`Brownian_Motion` as the heap parent, and the full Isabelle2026 release build
passed.

**Integral bracket: finite-horizon checkpoint complete.** In `ito_horizon`,
`ito_integral_process_bracket` takes a progressive, frozen §7 representative
`J` for predictable finite-energy `H` and constructs `ito_driver M F J K`.
Countably many raw rational-past versions are extended by a predictable
left supremum and real conversion. One M-full event identifies `K t` with
`enn2real (ito_path_energy H (min t T))` and gives finite path mass at every
nonnegative time, including `T` itself even when irrational. The clock is
pointwise zero initially and frozen after `T`; no good-path test is used in
`F t`. Its slices are integrable by terminal energy domination.

For each past event, a raw stop taking one of the two test times gives zero
expectation of the stopped compensated square by the stopped integral identity,
the terminal isometry in the stopped driver and the stopped path-kernel
identity. Subtract the constant stop at the earlier time to get the past-event
set-integral identity. This proves the true martingale `J²−K`, not just
unconditional second moments, and hence the fixed-pair conditional identity
of `ito_driver`. No Itô formula, completion or right-continuity is used.
`ito_integral_process_bracket_exists` supplies the progressive `J` as well.
`ito_integral_process_bracket_trace_exists` zero-extends and curries any §7
trace L² input and preserves all its prefix classes. At `T=0`, `J` and `K`
are pointwise zero on nonnegative time. `ito_integral_process_bracket_cong_energy_AE`
transfers the compensated martingale to the same actual driver before applying
supplied-bracket uniqueness to energy-AE equivalent inputs.

**Local integral bracket: stopped compensation and uniqueness complete.**
`local_ito_integral_rep_bracket` constructs a single predictable `ito_bracket`
clock from `path_energy_rational_versions`, under the same locally finite
path-energy hypothesis as the local construction. It equals the original path
energy simultaneously at every nonnegative time M-AE. For every admissible
stage family, the actual sampled square minus the sampled clock is a true
martingale: a finite horizon covering a fixed test pair identifies both
samples with the finite theorem's representatives, and raw adaptedness permits
the transfer. Together with §8's stopped integral martingales this gives local
witnesses, not an unstopped L¹ or true-martingale result.

`local_ito_integral_rep_bracket_unique` identifies any competing clock with
this path energy up to indistinguishability. The clock starts at zero and has
continuous nondecreasing paths M-AE. Its true compensated-square martingale
witnesses may use a separate countable raw exhaustion, not necessarily
monotone or admissible for the integral. Witness agreement is simultaneous
at all nonnegative times, permitting random-time substitution. The proof
uses the square-integrable integral stages, stops at the pairwise minima,
and applies supplied-bracket uniqueness to predictable clock versions for
the same actual stopped driver. Countably many comparisons and the two
exhaustion events remove the stops. The competing clock need not itself be
measurable for identification; the theorem gives it an indistinguishable
predictable version, not predictability of the literal clock. No unstopped
moment bound is required.

**Verification.** Isabelle2025-2 IC2 checked `Ito_Formula` and `Ito_Examples`
from source with `Brownian_Motion` as the heap parent. The full Isabelle2026
release build passed. Regressions check the actual scaled Brownian bracket
`16 * min t 1 + 4 * max 0 (min t 3 - 1)` for the nonconstant two-cell input,
including any competing bracket for the same representative; the pointwise
zero-horizon trace branch; and the local Brownian clock `4t` for `H = 2`.
The local regression `brownian_local_integral_compensated_bracket` checks true
compensation on both deterministic exhaustions `n+1` and `n+2`; a competing
predictable clock with witnesses at `n+2` is also indistinguishable from `4t`.

**Bounded-driver square checkpoint.** In `ito_horizon`,
`bounded_driver_square_formula` takes an M-AE bound on `|X|` simultaneously
on `[0,T]` and uses the supplied `A`. It obtains a globally indistinguishable
predictable version `P`, with trace input `case_prod P` in bracket-energy L²,
and the progressive §7 representative `I` with its fixed-time classes. On
one M-full event, `X_t² - X_0² = 2 I_t + A_t` for every `t ∈ [0,T]`.
The representative is pointwise zero initially and frozen after `T`;
`T = 0` is included, with `A_0 = 0` used only M-AE. No centering,
extra bound on `A_T`, or usual conditions on the filtration are required.

The strict dyadic grids use the left sample as the coefficient on each
half-open cell. Almost sure path continuity gives convergence on every
positive time on the same sample event; mixing the null vertical sections
transfers the convergence and bound to bracket-energy AE, giving L²
convergence by domination. The finite square telescope includes the
unfinished cell. The §7 maximal-distance bound and compact quadratic
variation convergence in probability give summable joint error tails on one
deterministic subsequence. Borel–Cantelli yields the simultaneous identity
without making the raw path supremum a measurable random variable.

`stopped_scaled_brownian_square_formula` checks the actual §7 classes for
integration of the stopped driver `2W + 7` against itself on `[0,1]`, with
clock `4 * ito_stop τ t w`. The raw bounded stage is chosen so that the
stop exceeds the horizon with positive probability. The formula retains
`7²` as the initial-square term. `bounded_driver_square_formula_zero_horizon`
checks the time-zero class and pointwise zero process on all nonnegative
time without assuming `X_0 = 0`. `Ito_Formula` and `Ito_Examples` passed
Isabelle2025-2 IC2 source checks with `Brownian_Motion` as the heap parent.
The full Isabelle2026 release build passed with both regressions.

**Signed finite-variation drift checkpoint (`Ito_Finite_Variation`).**
`ito_bounded_variation` bounds absolute-increment sums over arbitrary finite
ordered observations in `[0,T]`. It does not require the 2026-only
`Bounded_Variation` theory. `continuous_bv_jordan_clocks` proves interval
additivity of the variation supremum, continuity of the prefix variation,
and the continuous increasing decomposition of the signed increments. It
clamps the two clocks outside the horizon. Both Isabelle versions provide
`interval_measure` with the half-open interval mass identity.

`capped_dyadic_stieltjes_sum` caps both ends of each cell, uses the left
weight and includes the unfinished cell. The full sequence converges
uniformly on `[0,T]` to `signed_stieltjes_integral`. The proof controls each
clock's error by the weight oscillation times its mass. For **any** two
continuous increasing clocks whose differences give the original
increments, `signed_stieltjes_integral_increment` identifies each increment
on `(s,t]` with the difference of their real Lebesgue–Stieltjes integrals.
The weight is absolutely integrable on these intervals. In particular
constant weight 1 integrates to `v (min t T) - v 0` for nonnegative time,
not total variation. A zero horizon is pointwise zero, and from `T` onward
the integral is pointwise frozen.

`signed_stieltjes_integral_process` takes adapted weight and integrator,
with the continuous/BV path hypotheses M-AE on the compact. It uses the
same total slice limit, which is measurable in raw `F t` because each
capped sample is from at or before `t`. No good-path event is tested in the
filtration and no expected variation or moment bound is needed. Compact
uniform convergence and continuity of the frozen process hold together on
one M-full event. The `decreasing_affine_stieltjes` regression uses the
nonconstant weight `g(t)=t` against `v(t)=7-t`: the unfinished-cell sum at
resolution 1 and time `3/4` is `-1/8`, and the integral increment from `1/2`
to `3/4` is `-5/32`. It also checks a constant weight after the cap and the
zero horizon. The Isabelle2025-2 IC2 source check through `Ito_Examples`
passed with `Brownian_Motion` as the heap parent; the full Isabelle2026
release build passed.

**Signed weighted quadratic-variation checkpoint (`Ito_Formula`).**
`capped_dyadic_weighted_qvar` sums signed left weights times squared
increments, capping both endpoints at the prefix time. It retains the
unfinished cell and is pointwise zero on a zero horizon.
`capped_dyadic_qvar_uniform_AE_subsequence` extracts one deterministic
strict subsequence from the checked unweighted convergence in probability
by summable tails and Borel–Cantelli. `capped_dyadic_weighted_qvar_AE`
transfers **any** such unweighted uniformly M-AE convergent subsequence to
uniform convergence on `[0,T]` to the real integral of the weight over
`(0,t]` against the path bracket kernel. The subsequence is chosen without
the weight; only M-AE continuous weight paths on the compact are needed,
not measurability, a deterministic weight bound, or independence. This is
an almost sure uniform subsequence result, not a claim of uniform M-AE
convergence for the full sequence.

For fixed coarse resolution, grouping the fine squared increments gives
differences of capped cumulative sums at the coarse endpoints. The weight
replacement error is bounded by the coarse weight oscillation times the
nonnegative fine quadratic sum. This uses the squared increments as
nonnegative terms, not monotonicity of the capped quadratic-sum path
inside the unfinished cell. Uniform convergence of the unweighted sums
allows passage to the coarse sums against the bracket; the signed
Stieltjes result identifies the fine-resolution limit of those coarse sums.
`ito_integral_process_weighted_qvar` obtains the actual progressive §7
integral, its energy bracket and one subsequence that works for each
M-AE continuous weight, including weights defined from that integral.
`scaled_brownian_two_cell_weighted_qvar` checks the §7 integral of the
two-cell input against `2W` and the negative limit from weight `−2` against
its non-unit piecewise-linear clock. It checks pointwise zero sums at
`T = 0`; `signed_weighted_qvar_unfinished_cell` checks the value `−9/32`
with nonconstant signed weight `s − 1` at the interior prefix `3/4`.
The Isabelle2025-2 IC2 source check through `Ito_Examples` and the full
Isabelle2026 release build both passed.

**Finite-variation quadratic-error checkpoint (`Ito_Formula`).**
`capped_dyadic_weighted_qvar_finite_variation_bound` factors each cell's
error as `G ΔV (ΔV + 2 ΔJ)`; the time-constant initial value cancels.
The absolute difference of sums is bounded by
`B * (dV + 2*dJ) * Var_[0,T](V)`, where `B` bounds `|G|` on the path
and `dV`, `dJ` bound the path increments within mesh `h_n = T/2^n`.
The capped observations are ordered and their gaps are at most `h_n`,
including the unfinished cell; future cells have zero increments. At
`T = 0` the sums are pointwise zero. For continuous `J`, `V`, `G` and
BV `V`, `capped_dyadic_weighted_qvar_finite_variation_error` proves uniform
convergence of this error to zero along the **full** dyadic sequence.

`ito_integral_process_finite_variation_weighted_qvar` transfers the §7
weighted limit to `Y = y + V + J` along the **same** deterministic strict
subsequence as for `J`. For each choice of drift and signed random weight
with the stated almost-sure compact path properties, both uniform limits
and the accumulated-energy clock identity hold together on one full
M-event. No derivative, independence, or deterministic global bound is
needed; the weight may depend on `Y` or `J`. The subsequence does not
depend on the choice of drift or weight. The regressions
`finite_variation_weighted_qvar_unfinished_cell` (error `9/32` at prefix
`3/4`, full-sequence convergence, pointwise zero horizon) and
`scaled_brownian_two_cell_finite_variation_weighted_qvar` (the actual §7
integral with drift `-t`, initial value `7`, and weight `-(1+J_t²)`)
exercise the two results. The Isabelle2025-2 source check through
`Ito_Examples` and the full Isabelle2026 release build both passed.

**Deterministic scalar Taylor checkpoint (`Ito_Formula`).**
`capped_dyadic_taylor_telescope` splits the increment into a time change at
`Y_q` and a space change at `p`, for each capped cell `(p,q]`. The telescope
is pointwise at every prefix. `capped_dyadic_taylor_telescope_drift` writes
`Y = y + V + J` and splits only the linear spatial term: the time and two
linear sums are `capped_dyadic_stieltjes_sum` against `id`, `V`, and `J`.
This finite-sum identity needs no variation hypothesis on `J`. The weighted
quadratic sum is still that of `Y`, with weight `f_xx(·,Y)` and factor `1/2`.
The unfinished cell ends at the prefix, future cells vanish, and `T = 0`
is pointwise zero without a restriction on `Y 0`.

`capped_dyadic_taylor_remainder_bound` obtains the residual slopes using
`MVT2` in time and order-two `Taylor` in either spatial orientation. On a
compact time-state rectangle containing the path, the only derivative
witnesses are `f_t`, `f_x`, `f_xx` for ordinary real slice derivatives,
including at endpoints. For mesh `h_n = T/2^n`, a path oscillation bound
`hY` at distance `h_n`, a time-derivative oscillation bound `bt` at
rectangular distance at most `h_n + hY`, and a second-space-derivative
oscillation bound `bx` at fixed time and spatial distance at most `hY`,
the estimate is `|R_n(t)| ≤ bt*T + bx/2 * Q_n^Y(t)`.
`capped_dyadic_taylor_remainder_uniform` uses continuity of `Y` and joint
continuity of `f_t` and `f_xx` on the rectangle. If `r` is strictly
increasing and the unweighted capped sums on `r` are eventually bounded
uniformly over all prefixes, the remainder converges uniformly to zero
on `[0,T]` along that same sequence. The unfinished squared increment
need not be increasing; a bound solely at the terminal time is not used.
There is no global derivative bound, mixed derivative, or higher derivative
hypothesis. Joint continuity of `f_x` is used for its continuous weight,
not for the remainder.

`capped_dyadic_weighted_qvar_one` and `capped_dyadic_qvar_eventually_bounded`
let the preceding finite-variation weighted limit at weight `1` supply
the pathwise bound once its continuous clock limit is identified.
`continuous_on_scalar_taylor_weight` gives continuous left weights, and
`capped_dyadic_taylor_time_drift_limits` gives full-sequence uniform
convergence to the Lebesgue time integral and the signed Stieltjes drift
integral. `capped_dyadic_taylor_decreasing_cubic` checks the polynomial
`f(s,x) = s*x + x^3` on `Y(s) = -s` at `T = 2`, resolution `2`, prefix
`3/4`: the time, linear, and half-quadratic sums are `-1/8`, `-5/16`, and
`-3/32`, and the remainder is `-29/64`. It verifies the slice derivatives
and exercises uniform convergence along the full sequence using
`Q_n^Y(t) ≤ t²`. `capped_dyadic_taylor_zero_horizon` checks the symbolic
zero horizon. Isabelle2025-2 IC2 checked the source through `Ito_Examples`
with `Brownian_Motion` as the heap parent. The full Isabelle2026 release
build passed.

**Scalar linear martingale term checkpoint (`Ito_Formula`).** Apply
`bounded_adapted_capped_dyadic_integral` in `ito_horizon M F J K T` for the
§7 driver and energy bracket given by `ito_integral_process_bracket_exists`.
The weight need only be adapted on `[0,T]`, continuous there M-AE and
bounded by a deterministic constant simultaneously on the compact M-AE.
Freezing the weight after `T` gives a raw-adapted process to which the
predictable-version theorem applies. Its predictable version agrees with
the original weight simultaneously on `[0,T]` M-AE. The §7 integral of
that version against `J` is progressive, continuous M-AE and frozen after
`T`, and it belongs to the constructed slice class at each prefix.

`bounded_adapted_dyadic_grid_approximation` generalizes the square proof:
left samples on strict half-open dyadic cells converge in `K`-energy L²
by domination. The pathwise convergence and bound on the compact transfer
through the bracket kernel, not by intersecting fixed-time AE events.
At `T=0` the grid is empty and its energy distance is zero. The finite grid
integrals agree pointwise with the capped left sums in the Taylor telescope,
including the unfinished cell and the pointwise zero sum at `T=0`. This
is only the finite-sum syntax; no bounded-variation hypothesis on `J` or
signed Stieltjes interpretation of that term is used. The §7 maximal-distance
estimate gives measurable L² errors dominating the uniform difference on
one full event for all resolutions, with expected squares tending to zero.

`capped_dyadic_integral_uniform_AE_subsequence` extracts from any strictly
increasing deterministic subsequence. The joint result
`capped_dyadic_integral_qvar_uniform_AE_subsequence` refines the unweighted
QV subsequence and gives both uniform limits together M-AE. The weighted
QV and finite-variation quadratic-error lemmas can therefore use that same
refinement, and the unweighted convergence supplies the compact bound for
Taylor. The square formula now reuses this construction. The regression
`scaled_brownian_two_cell_capped_dyadic_integral` integrates the bounded
state-dependent weight `1 + min 2 |J|` against the actual two-cell §7
integral of `2W` with its non-unit piecewise clock. It checks the slice
classes, the unfinished cell at prefix `2`, and joint linear, unweighted
and weighted convergence. `bounded_adapted_capped_dyadic_integral_zero_horizon`
checks the pointwise zero process and the prefix class without assuming a
zero initial driver value. Isabelle2025-2 IC2 checked the source through
`Ito_Examples` with `Brownian_Motion` as the heap parent, and the full
Isabelle2026 release build passed.

**Finite-horizon scalar Itô formula relative to `J,K` complete.**
`ito_horizon.scalar_ito_formula_finite` uses the supplied driver `J` and
bracket `K`. In particular, first use `ito_integral_process_bracket_exists`
in the original `X,A` horizon for predictable finite-energy `H`; then
interpret the formula's horizon with the actual resulting `J,K`. The
formula does not select a second representative of that integral.

For `Y = y + V + J`, the initial value `y` is raw `F 0`-measurable;
`V` is adapted on `[0,T]` with continuous bounded-variation paths M-AE.
The ordinary time and first two space slice derivatives are required at
every time in `[0,T]`, including the endpoints, and are jointly continuous
on each compact time-state rectangle. Only `f_x(s,Y_s)` needs a
deterministic bound M-AE simultaneously on `[0,T]`. No moment of `y` or
total variation, deterministic bound on the state, or uniform bound on
`f_t` or `f_xx` is assumed. The continuous weights are pathwise integrable
against the finite time, variation, and bracket measures on the compact.

One deterministic strict subsequence works for the stochastic left sums
and unweighted QV of `J`. The same subsequence gives weighted QV of `Y`
and the unweighted bound over all prefixes needed to discard the Taylor
remainder. The time and signed BV drift limits hold along the full sequence.
Their joint limit identifies `f(t,Y_t) - f(0,Y_0)` at all prefixes on one
M-full event as the sum of the Lebesgue time integral, the signed Stieltjes
drift integral, the actual §7 integral against `J`, and half the signed
real integral against the sample's `K` kernel, not the mixed energy
measure. The stochastic integrand has a predictable version agreeing
with `f_x(s,Y_s)` on the entire horizon M-AE; the progressive integral
has the §7 class at each prefix, starts pointwise at zero, and is frozen
after `T`. At `T = 0` all four terms vanish pointwise at the sole prefix
and the integral process is pointwise zero on nonnegative time. The
initial term uses the actual `Y_0 = y + V_0 + J_0`, not just `y`.

`scaled_brownian_two_cell_scalar_ito_formula` checks both §7 slice
classes on `[0,3]` for the two-cell input against `2W` and the formula
for `y = 7`, `V_s = -s`, and `f(s,x) = s + sin x`. On one full event,
the time term is `t`, the integrand is `cos(Y)`, the drift is the negative
Lebesgue integral of `cos(Y)`, and the bracket weight is `-sin(Y)/2`
against the clock `16 min(t,1) + 4 max(0,min(t,3)-1)`.
`scalar_ito_formula_finite_zero_horizon` checks the prefix class and
pointwise zero conclusions for symbolic data. `Ito_Examples` and its
dependencies passed the Isabelle2025-2 IC2 source check with
`Brownian_Motion` as the heap parent; the full Isabelle2026 release build
passed.

**Finite-horizon integral clock transport.** On one M-full sample event,
`integral_bracket_kernel_density` identifies the path measure of the §7
integral's clock `K` as `H² dA`, supported on `(0,T]` for the original
predictable input `H`. In `Ito_Energy`, `path_energy_bracket_kernel` uses
deterministic prefix restriction, bracket interval masses and uniqueness of
finite Borel measures from their cumulative masses. The density uses a
clamped Borel version of the time slice off the horizon; there is no change
on the support.

`integral_bracket_signed_substitution` treats real weights whose paths are
continuous M-AE on `[0,T]`. Both signed Bochner set integrals are integrable
on one full event for all prefixes: the one against `K` uses the sample's
compact weight bound and finite `K` mass, and the one against `A` uses
that same integrability after density substitution. At the zero prefix
(including `T = 0`) the integration set is empty. There is no bound on
expected absolute signed weight energy required for this pathwise result.

`integral_bracket_energy_density` mixes the path identity on the predictable
trace. For any trace-measurable real `G`, `integral_bracket_energy_L2` gives
an extended-nonnegative squared-energy identity (which can be infinite),
L² membership equivalence for `G` versus `GH`, and equality of norms when
finite. `integral_bracket_energy_L2_dist` gives the corresponding equality
for differences of L² inputs. The scaled Brownian regression
`scaled_brownian_signed_integral_clock_transport` uses `X = 2W`, `A_t = 4t`,
`H = -2` and signed weight `-1`. The integral against the actual §7 clock
is `-16t` on one event for all prefixes, including for horizon zero.
The Isabelle2025-2 IC2 source check through `Ito_Examples` passed with
`Brownian_Motion` as the heap parent, and the full Isabelle2026 release
build passed.

**Finite-horizon stochastic association complete.**
`ito_grid_sum_associate_refine` identifies the two raw capped sums pointwise
on the sorted union of two strict grids. On the common grid, the earlier
inner increment is frozen on the tail, the later increments vanish in the
head, and the head increment retains the unfinished cell. The outer grid
is refined using the actual inner sum as its driver, not the original `X`.

`ito_terminal_integral_associate_bounded_grid` fixes a bounded outer grid
with coefficient bound `B`. Bounded inner grids approximate the entire
trace L² input with errors tending to zero. On the predictable trace,
bounded multiplication controls the error of the product by `B` times the
inner error. In `L²(M)` each outer increment uses two actual prefix classes
of `J`; the fixed-time §7 estimate and bounded multiplication give a
terminal grid-sum bound of `2 * length(qs) * B` times the inner error.
The raw identity makes the same random variable both the nested grid sum
and the original-driver product-grid sum. These two limits put the actual
outer grid sum against `J` in the original terminal class, without using
any bracket for the approximating drivers.

`ito_terminal_integral_associate` uses bounded-grid density in the *outer*
energy. Each approximating grid has a common representative in its two
terminal classes. By both terminal isometries and the checked transport of
input distances, the L² distance of the target representatives is zero.
The common trace sigma-algebra transports measurability, not equality of
outputs; it is the slice hypothesis on the actual `J` that identifies the
driver. `ito_integral_at_associate` applies the terminal identity to the
outer input cut off at each prefix of the original horizon, so it never
requires the given clock to freeze at a smaller horizon.
`ito_integral_process_associate` then gives one M-full event for all prefixes
for AE-continuous representatives, extending to all nonnegative times if
both representatives are pointwise frozen. The trace corollary uses a
predictable zero extension only on the energy carrier and returns the
classes for the original trace functions.

`scalar_ito_formula_finite_associate` uses the existing progressive `I`
from `scalar_ito_formula_finite` in the actual integral driver `J`.
The same `I` belongs to both slice classes, and the checked signed clock
substitution gives the bracket term with `f_xx(s,Y_s) H_s²` against `A` on
the same event as the formula. It assumes the same bounded first spatial
weight as the finite formula, and requires no new predictable modification
of `I`. The `2W` regressions check the nested pointwise grid identity and
both §7 slice memberships for the actual `J,K`, with crossed grids `[1,3]`
and `[2,3]`. Their common grid `[1,2,3]` has coefficients `−2, 1, −3`;
the formula at `5/2` checks the signed unfinished increment on the event
of agreement at all prefixes. The symbolic `T = 0` trace regression checks
both zero classes and pointwise zero for normalized frozen choices. An
arbitrary member of the zero class need only be zero M-almost surely.
The Isabelle2025-2 IC2 source check through `Ito_Examples` passed with
`Brownian_Motion` as the heap parent, and the Isabelle2026 release build
passed for the full session.

**Stopped-support congruence and bounded local formula checkpoint.**
`stopped_bracket_support_energy_AE` mixes the measurable disagreement set
using the stopped path kernel. Predictable inputs that agree M-AE
simultaneously on the inclusive support `(0, ito_stop τ T]` are equal
stage-energy-AE. `stopped_bracket_support_integral_cong` transfers finite
stage L² membership and identifies the §7 classes at every prefix. The
original bracket needs no integrable endpoint. In
`scaled_brownian_stopped_support_zero_stop`, inputs `0` and `1` disagree
pointwise at every positive time, but the stopped clock of `2W` at stop
zero gives equality in stage energy and the zero class at every prefix.

`scalar_ito_formula_local_stage` takes actual local representatives `J`
of `H` and `I` of `P H`, a predictable version `P` of the first spatial
weight, and a stage of a common admissible family with the stated
stopped bounds. It clips `y + V_0` and `V - V_0` separately so that the
state with the actual finite-stage representative of `J` is bounded on
the **entire deterministic horizon**, not just before the stop. Clipping
does not increase variation. The finite associated formula applies to
that state. The clips are inactive on a positive stopped prefix; the
stochastic integrands need agree only on the stage's bracket support.
The time argument is unchanged, the signed drift uses the increments
of `V`, the correction is against the original `H² dA`, and the initial
term is `f(0,Y_0)`. A zero stop contributes just the pointwise zero-prefix
identity, regardless of the initial value.

`scalar_ito_formula_from_bounded_stages` assembles those identities for a
given common exhausting family and given stage bounds. The countable
intersection over stages and positive integer horizons, followed by
signed Stieltjes and bracket-kernel restriction, gives one M-full event
for **every real horizon** `T ≥ 0` and **every prefix** `t ∈ [0,T]`.
`scalar_ito_formula_rejected_initial_stage` uses a zero driver and clock,
`y = 5`, `V_s = 7 - s`, and `f(s,x) = s + x²`. Stages with cap below
`12` are rejected at zero; the identity checks the signed drift
`(12 - t)² - 12²` after subtracting the time term. The Isabelle2025-2
IC2 source check through `Ito_Examples` (parent `Brownian_Motion`) and
the full Isabelle2026 release build both passed.

**Predictable spatial weight complete.** `scalar_ito_formula_predictable_weight`
uses the actual local integral representative `J`, a raw `F 0`-measurable
`y`, and a raw-adapted `V` with M-AE continuous paths on each positive
integer compact (bounded variation is not needed for this step). The
spatial derivative of `f_x` gives slice continuity, and joint compact
continuity of `f_x` gives path continuity of `f_x(s,y + V_s + J_s)`. The raw
predictable-version theorem gives one `P` agreeing M-AE simultaneously at
all `s ≥ 0`, in particular with `f_x(0,y + V_0)` because `J 0 = 0`
pointwise. The product `P H` is predictable. On each sample and compact
`[0,T]`, a bound `b` for the weight gives a path-energy bound of `b²` times
the energy of `H` against `A`. The assumed M-AE finite `H` energy at each
positive integer horizon yields finite `P H` energy M-AE simultaneously
for every real `T ≥ 0`. No deterministic bound or finite expected
unstopped energy is assumed or concluded. The regression
`brownian_local_scalar_ito_formula_predictable_weight` takes `H = 2`,
`y = 5`, `V_s = 7 - s`, and `f_x(s,x) = 2x`; it checks `P_0 = 24`,
`P_1 = 22 + 4 W_1`, all-time agreement with the weight of the actual `J`,
and finite energy for `P H`. The Isabelle2025-2 IC2 source check through
`Ito_Examples` (parent `Brownian_Motion`) and the full Isabelle2026 release
build both passed.

**Common stages and local scalar formula complete.**
`scalar_ito_formula_common_stages` puts `H` and `P H` on the same raw
stops, centered drivers, and stopped brackets. The zero-start monitor is
`A + enn2real(K_H) + sup_{0≤u≤t} (|J_u| + |V_u - V_0|)`. Its rational
observations use the raw adapted slices and the raw rational versions of
path energy. Stage `n` has cap `n+1` and is set to zero on the raw `F 0`
event `|y + V_0| > n+1`. This preserves pointwise monotonicity and the
bounds by both witness stops; exhaustion is preserved because each
sample's initial value is finite. On the inclusive positive-time bracket
support the state is in `[-2(n+1), 2(n+1)]` and time is in `[0,n+1]`.
Compact continuity bounds the weight there, and the stopped kernel of a
zero stage has no positive-time mass. The deterministic bounds on both
stopped path energies give stage L² membership at every finite horizon;
there is no expected unstopped energy hypothesis.

`scalar_ito_formula_local` constructs the predictable weight and the local
representative `I` of `P H` from those same stages, then applies
`scalar_ito_formula_from_bounded_stages`. It gives the time, signed BV,
actual local stochastic, and original-clock `H² dA` terms relative to the
actual `f(0,Y_0)` on one M-full event for every real horizon `T ≥ 0` and
all `t ∈ [0,T]`. The representative `J` of `H` is an input to this theorem
and is available under the same driver and energy hypotheses by
`local_ito_integral_rep_exists`.
`brownian_local_scalar_ito_formula_nonzero_initial` tests `H = 2`,
`y = 5`, `V_s = 7 - s`, and `f(s,x) = x²`: it checks the product
representative, both endpoint weights on `[0,1]`, and the formula with
initial square `12²`, signed drift, and correction `4t` for those
prefixes in every real horizon. The Isabelle2025-2 IC2 source check through
`Ito_Examples` (parent `Brownian_Motion`) and the full Isabelle2026 release
build both passed.

**Formula regressions complete.** `scaled_brownian_stopped_two_cell_local_formula`
checks the inclusive cutoff at the deterministic stop `2` inside the original
second cell `(1,3]`, for the input with coefficients `2` and `−1` against `2W`.
With drift `V_s = 7 - s` and initial contribution `5`, the state on a common
full event is

    Y_t = 12 - t + 4 W_(min(t,1)) - 2 (W_(min(t,2)) - W_(min(t,1))).

For `f(s,x) = x²/2` the actual local product integral of `P H`, where `P`
is a predictable version of `Y` and `H` is the cut-off input, satisfies
on that same event for every `t ≥ 0`

    I_t = (Y_t² - 12²)/2 + integral_(0,t] Y_s ds
          - (16 min(t,1) + 4 max(0,min(t,2)-1))/2.

The positive Lebesgue term on the right comes from subtracting the negative
signed drift; both clock cells are capped at the appropriate endpoints.
`brownian_self_integral` uses the same local formula with input `1`, no
drift and the unit Brownian clock. It gives a predictable `P` and an actual
local integral representative of `P` against the sibling `brownian_process`:
on one M-full event `P_t = W_t` and `I_t = (W_t² - t)/2` for every `t ≥ 0`.
Both proofs use `W_0 = 0` only M-almost surely; neither needs a deterministic
bound on the unstopped spatial weight. The Isabelle2025-2 IC2 source check
through `Ito_Examples` (parent `Brownian_Motion`) and the Isabelle2026 release
build both passed. Brownian `dt` formulas are corollaries, not definitions.

`brownian_geometric_formula` uses that same actual local integral of the
unit input, which agrees with canonical `W` on one full event at all
nonnegative times. For `G_t = exp((μ − σ²/2)t + σW_t)`, it constructs a
predictable `P` and the actual **local** integral `I = ∫ P dW`. On one full
event for all `t ≥ 0`, `P_t = σG_t`, the drift is Lebesgue-integrable on
`(0,t]`, `P` has finite path energy there, and

    G_t = 1 + integral_(0,t] μG_s ds + I_t.

The path bracket kernel is the restricted Lebesgue measure on good
samples, so the nonconstant quadratic weight contributes the time integral
of `σ²G/2`. The theorem does not establish finite **expected** bracket
energy or claim `ito_strong_solution_on` for this representative.
`brownian_geometric_unit_coefficients` checks the identified local integral
for `μ = σ = 1`.

`brownian_ornstein_uhlenbeck_integrating_factor` first constructs the actual
§7 integral `J = ∫ c exp(ks) dW_s` for `k > 0` on any finite `T ≥ 0`,
including its class at each prefix. The associated formula for
`U_t = exp(−kt)(x + J_t)` yields a stochastic term whose product input is
bracket-energy-AE equal to `c`. The two continuous §7 representatives
agree simultaneously, so the normalized constant-diffusion witness `I`
and `U` satisfy on one full event for every `t ∈ [0,T]`

    I_t = c(W_t − W_0),
    U_t = x + integral_(0,t] −k U_s ds + c(W_t − W_0).

Both inputs have finite expected bracket energy on `[0,T]`, and `U`
satisfies `ito_strong_solution_on` with drift `−k U` and diffusion `c`.
`brownian_ornstein_uhlenbeck_unit_coefficients` checks `k = c = 1`,
`x = 7`, and `T = 2` with the integrating-factor class and the explicit
identity against `W_t`. These are formula applications, not uses of Picard
existence. The Isabelle2025-2 IC2 source check through `Ito_Examples`
(parent `Brownian_Motion`) and the Isabelle2026 release build both passed.

### SDEs (`Ito_SDE`, `Ito_S2`)

**Finite-energy solution contract and additive checkpoint complete.**
`ito_strong_solution_on M F X A T ξ b σ Y` requires `ito_horizon M F X A T`,
raw F₀-measurability of ξ, raw adaptedness and M-AE continuity of Y on
[0,T], and M-AE pathwise Lebesgue set-integrability of `b(s,Y_s)` on (0,T].
The latter implies set-integrability on every prefix. The diffusion has a
predictable witness P agreeing with `σ(s,Y_s)` on [0,T] on one M-full event,
and P has finite expected bracket energy. The normalized §7 witness J is
progressive and M-AE continuous on nonnegative time, zero initially and
frozen after T pointwise, and its slices lie in the corresponding §7 classes.
The equation from ξ holds on one M-full event for every prefix [0,t]; in
particular `Y 0 = ξ` M-AE, not pointwise in general. The predicate places no
conditions on Y past T and does not require a moment of ξ or an S² bound.

`bracket_energy_AE_from_samples` turns simultaneous sample equality on (0,T]
into bracket-energy AE equality for measurable comparisons using the kernel
sections. `ito_sde_integral_witness_unique` then identifies the stochastic
terms up to indistinguishability on [0,T]; `ito_strong_solution_on_cong`
transfers the solution predicate to an indistinguishable state that is itself
raw adapted. The generic proofs use `Ito_Process`; the Brownian adapter is
used for the additive Brownian specializations. Neither needs localization
or Itô's formula. A general random bracket still needs clock-aware estimates
for existence beyond the additive case.

`ito_additive_strong_solution_on` and `ito_additive_strong_solution_on_unique`
prove for any supplied driver and any raw F₀-measurable ξ that the solution is
`ξ + a*t + c*(X_t - X_0)`, uniquely up to indistinguishability on [0,T] among
all solutions of the predicate. The diffusion witness is literally constant,
including at zero; its energy-trace comparison uses a one-cell grid when
T > 0 and the empty grid when T = 0. The representative starts at ξ
pointwise without requiring `X_0 = 0`. The relative Brownian regression takes
`a = -1`, `c = 2`, and `ξ = 1 + indicator B` for `B ∈ sets (F 0)`. The sibling
Brownian regression takes `ξ = 7` on its raw natural filtration; no nontrivial
initial event is assumed there. At T = 0 the regression checks pointwise
vanishing of the drift and normalized stochastic term, the zero fixed-time
class, the explicit initial slice and the arbitrary solution's M-AE initial
slice, without any assertion about the later state.

**Verification.** The Isabelle2025-2 IC2 source check of `Ito_SDE` and
`Ito_Examples` (including their source dependencies, using parent
`Brownian_Motion`) returned `ok`. The full Isabelle2026 `Ito_Integral`
release build via `./scripts/build.sh` passed. IC2 reported no `sorry` or
`oops` in `Ito_Energy`, `Ito_Formula`, `Ito_SDE`, or `Ito_Examples`.

**Finite-horizon S² checkpoint complete (`Ito_S2`).** In
`filtered_probability_space`, for `0 ≤ u ≤ T`, `ito_S2_sup_measurable_F`
proves raw `F u` measurability from the adapted slices at 0, u, and the
rationals strictly in between. On the M-AE continuous paths, these
measurable representatives are the actual path maxima simultaneously for
every prefix. `ito_S2_space` adds the L² requirement to the raw adaptedness and
M-AE continuity conditions, independently of `ito_strong_solution_on`.
The square of `ito_S2_dist` is the expected squared uniform error; its
zero relation on the carrier is indistinguishability on `[0,T]`, not
pointwise equality. `ito_integral_process_S2` transfers the §7 factor-4
estimate to this norm for the actual integral representative.

`ito_S2_complete` uses a deterministic fast subsequence with summable
uniform increments M-AE. The representative is the total slice-wise
limit, raw `F t`-measurable without a test for uniform path convergence.
Fatou's lemma gives square integrability of the limiting errors before
requiring the limit itself to lie in S². The entire Cauchy sequence then
converges in `ito_S2_dist`. `ito_S2_metric_space` and
`ito_S2_quotient_complete` provide the nonempty complete quotient metric
space used by the Brownian fixed-point argument below; the S² lemmas alone
assert no contraction.
Evaluation at any time in `[0,T]` is 1-Lipschitz in L² distance. For a
raw F₀-measurable L² initial value, its M-AE initial class defines a
nonempty closed subspace, witnessed by constant extension. At `T = 0`,
the quotient is in bijection with raw F₀-measurable L² slices modulo M-AE
equality, and the distance is exactly the L² distance of these slices.
No restriction is imposed on later values. `brownian_S2_zero_horizon`
checks this boundary with initial value 7 and arbitrary later slices;
`brownian_S2_nonzero_initial` checks the prefix maxima, raw measurability,
squared norm 64, and the initial class of `Y_t = 7 + t` on `[0,1]`.
The Isabelle2025-2 IC2 source check of `Ito_S2`, `Ito_SDE`, and
`Ito_Examples` returned `ok` on the `Brownian_Motion` parent. All three
reported zero `sorry`/`oops`, and the full Isabelle2026 release build passed.

**Brownian Picard self-map checkpoint (`Ito_Brownian_Picard`).** For a
compatible Brownian driver on `[0,T]`, the locale takes raw F₀-Borel L²
initial data and deterministic coefficients with Borel time sections and
common state-Lipschitz and linear-growth bounds on the horizon. It derives
joint Borel measurability after zero extension and composes the coefficients
with a predictable version of the state frozen at `T`. It does not assume
any time continuity or that the literal state composition is predictable.
`brownian_predictable_square_prefix` gives the nonnegative Tonelli identity
on the Brownian predictable energy trace at any horizon; an integrable
sample dominator gives finite coefficient energy. The total prefix drift is
raw-adapted and is continuous on the good paths, where it agrees with the
literal pathwise drift integrals for all prefixes. The stochastic term is
the actual normalized progressive §7 witness. Output representatives start
pointwise at the initial value, including throughout nonnegative time when
`T = 0`.

`brownian_picard_class_initial_space` gives a self-map of the fixed-initial
S² subspace, independent of input and witness choices. Its fixed classes
are exactly S² representatives satisfying the generic strong-solution
predicate (`brownian_picard_fixed_iff`). The a priori estimate below handles
membership for basic solutions independently of the fixed-point proof.
For outputs `U,V` from `Y,Z` with the same initial value, the checked estimate
`brownian_picard_diff_prefix_sup` is

    E[sup_{t≤u}|U_t−V_t|²] ≤ 2 L² u (u + 4) E[sup_{t≤u}|Y_t−Z_t|²],   0 ≤ u ≤ T.

The suprema denote the existing measurable `ito_S2_sup` representatives.
The proof uses terminal linearity and the §7 maximal bound on the difference
frozen at `u`. The terminal class map is Lipschitz with constant
`sqrt (2 L² T (T + 4))`, so the bound is contractive when this is less than
one. The regression `brownian_picard_two_cell` identifies the step class for
time-discontinuous coefficients by comparison with the §7 grid sums, for all
prefixes on one full event. The Isabelle2025-2 IC2 source check of
`Ito_Examples` and its imports passed on the `Brownian_Motion` parent, with
zero `sorry`/`oops` in the Picard, S² and examples theories; the Isabelle2026
release build passed.

**Brownian Picard Volterra checkpoint complete.** For each `Y ∈ S²_T`,
`ito_S2_moment` is the expected square of the existing measurable prefix
supremum. It is nondecreasing, Borel on `[0,T]`, and Lebesgue integrable
on every prefix. Monotonicity is proved from continuous paths and
integrable raw-measurable sample suprema at each fixed time, not from a
joint-measurability assumption on the literal state or on the sample
supremum as time varies. `ito_S2_class_error` is the corresponding squared
difference profile on pairs of classes at the original horizon; it agrees
with every choice of representatives and at `T` is exactly the squared
quotient metric. Its prefix integral is unchanged by including `s = 0`.

`brownian_picard_diff_prefix_volterra` and `brownian_picard_class_volterra`
prove, for `0 ≤ u ≤ T`,

    e_{ΦA,ΦB}(u) ≤ 2 L² (u + 4) ∫₀ᵘ e_{A,B}(s) ds.

Differences of predictable coefficient versions are bounded at each time
by the input error **at that time's prefix**. Real Fubini on the measurable
Brownian product trace transports the integrated squares in both directions,
after square integrability is established. Time Cauchy–Schwarz bounds the
squared drift maximum by `u` times its square energy, and the §7 maximal
estimate bounds the stochastic part by four times its square energy.
Neither argument requires time-continuous coefficients or completed
filtrations. `brownian_picard_diff_prefix_sup` remains a corollary by
monotonicity. The two-cell regression compares `Y_t = 2` with `Z_t = 2 + t`:
on `[0,1]` their input profile is `s²`, yielding the bound `10/3` on the
squared output error at 1 rather than the prefix-supremum bound `10`.
`brownian_picard_volterra_zero_horizon` checks both sides at `T = 0`.

`brownian_picard_growth_prefix` separately gives

    m_U(u) ≤ 3 E[ξ²] + 6 K² (u + 4) ∫_(0,u] (1 + m_Y(s)) ds.

This is an additional estimate for the already constructed step, not a
prerequisite for factorial contraction. The self-map, finite initial
error, and the difference Volterra estimate suffice for that argument.

**Brownian finite-horizon S² fixed-point checkpoint complete.**
`brownian_picard_iterate_initial_space` keeps every iterate in the
fixed-initial subspace. For `A,B` in that subspace, `n :: nat`,
`0 ≤ u ≤ T`, and `C = 2 L² (T + 4)`, `brownian_picard_iterate_volterra`
proves

    e_{(Φ ^^ n) A,(Φ ^^ n) B}(u) ≤ (C u)^n / real (fact n) * e_{A,B}(T).

The base case uses profile monotonicity, and the induction bounds the
coefficient on the whole horizon by `C` and integrates a power on `[0,u]`.
`brownian_picard_iterate_lipschitz` uses the terminal profile identity and
nonnegativity of the metric to get the Lipschitz constant
`sqrt ((C T)^n / real (fact n))`. The exponential series shows that this
constant can be made less than one for each finite `T ≥ 0`. The proof of
`brownian_picard_class_fixed` applies the library's Banach theorem on the
nonempty complete fixed-initial subspace to that iterate. The iterate
commutes with `Φ`, so uniqueness for the iterate forces its fixed class
to be fixed by `Φ`; conversely every `Φ` fixed class is fixed by the iterate.

`brownian_strong_solution_on_S2_exists` turns the fixed class into a raw-adapted
S² representative satisfying `ito_strong_solution_on` with the Brownian unit
clock. `brownian_strong_solution_on_S2_unique` compares any two S² solutions:
the equation puts both initial values in the same M-AE initial class, and
fixed-class equality gives indistinguishability on `[0,T]`. Neither result
requires the sufficient one-step contraction condition or constrains the
state after `T`. `brownian_picard_fixed_zero_horizon` identifies the fixed
class at `T = 0` with the class of the constant extension of the initial value.

**Brownian finite-energy uniqueness checkpoint complete.** Under the same
Picard hypotheses, `brownian_strong_solution_on_apriori` extracts the actual
predictable diffusion witness `P` and §7 integral `J` from a basic solution.
It applies `ito_prefix_gronwall` to `1 + |Y_t|` using the drift growth bound,
the simultaneous solution equation and pathwise prefix integrability. The
path bound on one full event for all `t ∈ [0,T]` is

    |Y_t| ≤ exp(K T) (1 + |ξ| + ito_S2_sup T J).

The measurable stochastic supremum is square integrable by the §7 factor-4
estimate. Together with the L² initial condition, this proves S² membership
and the bound

    m_Y(T) ≤ 3 exp(K T)² (1 + E[ξ²] + 4 ∫ P² dμ).

Here `μ` is the Brownian predictable energy measure on the horizon.
`brownian_strong_solution_on_imp_S2` exposes membership directly, and
`brownian_strong_solution_on_unique` gives equality on one M-full event for
all times in `[0,T]` without an S² premise on either solution. The solution
predicate itself is unchanged. `brownian_picard_two_cell_strong_solution`
instantiates the sibling Brownian motion's raw natural filtration at `T = 2`,
with state-dependent drift and diffusion changing at time 1 and squared
one-step bound 24. It checks existence and initial value 2 M-AE, and compares
with an arbitrary basic finite-energy solution, deriving both its S² membership
and simultaneous equality to the constructed solution. Isabelle2025-2 IC2
source checks for `Ito_Brownian_Picard` and `Ito_Examples` returned `ok` on the
`Brownian_Motion` parent, with zero `sorry`/`oops` in both. The full
Isabelle2026 release build passed.

**All-time Brownian checkpoint complete.** In the generic driver locale,
`ito_strong_solution_on_restrict` preserves the very same state on any
`0 ≤ S ≤ T`. It retains the predictable diffusion witness and restricts its
bracket energy. A new normalized §7 witness freezes at `S`, and §7 horizon
consistency identifies it with the old witness on one full event for all
prefixes of `S`. No coefficient assumptions are needed for restriction.
`ito_strong_solution` requires the same state to solve on every nonnegative
deterministic horizon. The integer horizons, including zero, suffice; each
such state is raw adapted and M-AE continuous on `[0,∞)`.

For a compatible relative Brownian driver, `brownian_picard_on_nonnegative`
restricts the time-Borel coefficients with uniform state-Lipschitz and
linear-growth bounds on nonnegative time and raw F₀-measurable L² initial
data to any finite Picard locale. `brownian_strong_solution_on_integer_consistent`
uses restriction and finite-horizon uniqueness to get one M-full event for
every integer pair and every time in their overlap.
`brownian_strong_solution_paste` chooses a covering integer deterministically
for each time, independent of the sample, so each pasted slice is raw
`F t`-measurable. On a single full event the pasted state agrees with each
integer-horizon solution throughout its horizon. Finite-horizon existence
and pasting give `brownian_strong_solution_exists`; `brownian_strong_solution_unique`
gives equality M-AE simultaneously at all nonnegative times, not pointwise
equality. Neither result requires filtration completion, finite expected
energy on `[0,∞)`, or an integral witness frozen at every horizon at once.
The state must still have finite expected diffusion energy on each finite
horizon; merely locally finite path energy is not covered. The finite-energy
contract does not by itself imply S² without additional hypotheses.

`brownian_picard_two_cell_strong_solution_global` uses canonical Brownian
motion with `ξ = 2`, drift `x` up to time `1` and diffusion `−x` after time
`1`. It checks raw adaptedness, M-AE continuity, all-time indistinguishability,
and agreement on `[0,2]` with an arbitrary finite-horizon solution, without
assuming the competitor extends globally. The Isabelle2025-2 IC2 source check
of `Ito_Process`, `Ito_SDE`, `Ito_Brownian_Picard`, and `Ito_Examples` returned
`ok` on the `Brownian_Motion` parent, with zero `sorry`/`oops` in all four.
The full Isabelle2026 release build passed.

## Regression targets (`Ito_Examples`)

1. Generic driver (checked in §§4–7): `ito_terminal_integral_zero` gives the
   zero-input L² class, `ito_elementary_zero_horizon` the pointwise zero grid
   at `T = 0`, and `ito_grid_sum_constant` the capped driver increment times
   the coefficient. `ito_refine_grid` and `ito_representation_independent`
   give pointwise refinement identities, exercised by
   `ito_grid_sum_constant_refinement_example` on `[1,3]` and
   `ito_split_first_cell_example` on a nonconstant grid. The zero-horizon
   isometry and normalized integral process also have regressions.
2. Two drivers on one space: finite-horizon integral linearity with
   supplied brackets for both drivers and their combination and finite energy
   in all three (proved in §§6–7). `brownian_time_input_driver_linear` uses
   the actual continuous integral representatives for `H(t,w)=t` against
   `W`, `2W`, and `3W`, with clocks `t`, `4t`, and `9t`, and compares them
   simultaneously on `[0,1]`. The `W` term has terminal second moment `1/3`.
3. Non-unit deterministic clock (`X=2W`, `A_t=4t`):
   `scaled_brownian_two_cell_second_moment` checks the §5 isometry and
   `scaled_brownian_supplied_bracket_unique` checks indistinguishability in §8.
4. Brownian deterministic L² input: `brownian_elementary_terminal_isometry`
   checks the second moment for step inputs in §5;
   `brownian_time_input_terminal_second_moment` checks it for the non-step
   input `H(t,w)=t` at `T=1` in §6.
5. Additive Brownian SDE and S²: explicit solution, pathwise uniqueness,
   zero-horizon boundary, and nonzero initial value in the S² quotient (checked).
   Brownian Picard: one step from the constant state 2 with drift `x` up to
   time 1 and diffusion `−x` after time 1 on `[0,2]`; the class includes the
   actual increment from 1 on unfinished prefixes and equals 4 at time 1.
   Comparing against the input `2 + t` checks the nonconstant error profile
   and the sharper Volterra bound; the zero horizon checks vanishing of the
   output error and integrated input error. Fixed-point regressions check
   strong existence, a priori S² membership and simultaneous uniqueness
   among basic finite-energy solutions on `[0,2]` for the same coefficients
   on canonical Brownian motion and identify the fixed class at `T = 0` (checked).
   `brownian_picard_two_cell_strong_solution_global` reuses those coefficients
   and checks uniqueness simultaneously over `[0,∞)` and comparison with a
   finite solution on `[0,2]`.
6. Formula regressions (checked in §8):
   `scaled_brownian_stopped_two_cell_local_formula` covers the stopped input
   against `2W` with negative drift; `brownian_self_integral` gives
   `integral W dW = (W_t² - t)/2`. `brownian_geometric_unit_coefficients`
   checks the actual local diffusion integral, not a finite-expected-energy
   strong solution claim. `brownian_ornstein_uhlenbeck_unit_coefficients`
   checks the finite-horizon strong solution with actual §7 integrals from
   `brownian_ornstein_uhlenbeck_integrating_factor` (`k > 0`).

## Completion criteria

Each milestone needs kernel-checked proofs, a concrete instantiation and
small examples, no new axioms or admitted proofs. Distinguish input locale
hypotheses from constructed objects. State whether equality is pointwise,
fixed-time M-AE, mu_A-AE or indistinguishability. A successful skeleton build
is not evidence that any of the proposed mathematical results are proved.

## Final status — 2026-11-29

**Source coverage: all in-scope mathematical milestones and all six
regression targets are present.** The milestone descriptions above record
how the proofs were developed; their individual toolchain results are
historical checkpoints. The final coverage is:

- §§1–3: raw predictable versions, the supplied-bracket driver and the
  finite trace measure (`AE_continuous_adapted_predictable_version`,
  `conditional_squared_increment`, `bracket_energy_nn_integral`), with
  `brownian_process_driver` and `brownian_process_energy_eq_product_trace`
  as the canonical instantiation. Only the Brownian trace uses `dt × M`.
- §§4–7: pointwise representation independence, energy-AE to terminal
  M-AE congruence, density and the linear terminal isometry on L² classes,
  and the actual continuous martingale version. `ito_integral_process_maximal`,
  `ito_integral_process_restrict_horizon` and `ito_integral_process_driver_linear`
  record the maximal bound and simultaneous comparison of representatives.
- §8: `local_ito_integral_rep_exists`, `local_ito_integral_rep_unique`,
  `continuous_square_integrable_martingale_bracket`,
  `capped_dyadic_qvar_uniform_in_probability` and `local_ito_integral_rep_bracket`
  cover stopping, local construction, bracket existence and compensation.
  `scalar_ito_formula_finite_associate` and `scalar_ito_formula_local` give
  the scalar formula with the actual product integral and `H² dA`, on one
  full event for all applicable prefixes (all finite horizons in the local
  branch). The AFP kernel experiment is complete; the adapter is not shipped.
- SDEs: `ito_additive_strong_solution_on` and its uniqueness theorem apply
  to a supplied driver; `brownian_strong_solution_on_S2_exists`,
  `brownian_strong_solution_on_unique`, `brownian_strong_solution_exists`
  and `brownian_strong_solution_unique` cover the finite-horizon and all-time
  Brownian checkpoints under the stated coefficient and initial-data bounds.
  Uniqueness is simultaneous M-AE, not pointwise. The geometric example
  identifies the local diffusion integral only, and the OU example gives a
  finite-horizon strong solution for `k > 0`.

**Final verification and release verdict: pass for the scoped Isabelle
session.** `./scripts/proof.sh check thys/Ito_Examples.thy --command-timeout 20`
reached terminal `ok` (29499 ms) using `./scripts/proof.sh check-wait 180` on
`ito`, Isabelle2025-2 with the `Brownian_Motion` heap parent, not an
`Ito_Integral` heap. The separate all-local-theory check
(`thys/*.thy thys/doob/*.thy`, same timeout and wait) returned `ok` (486 ms,
resident source cache). IC2 reported zero `sorry`/`oops` in all 24 local
`.thy` files, including the untracked theories; the source scan found no
axiom or oracle declarations. Separately, one `./scripts/build.sh` run
successfully rebuilt `Ito_Integral` on Isabelle2026 with matching AFP
(`Finished Ito_Integral`, 1 min 30 s session elapsed; 1 min 39 s overall).

This verdict does not cover arbitrary semimartingale drivers, convergence
along arbitrary partitions, nonadditive SDE existence for a general random
clock, weak solutions, numerical convergence, jumps, Stratonovich or
arbitrary Hilbert-valued integration, a matrix-valued extension, or AFP
publication. These are outside the completed scope.
