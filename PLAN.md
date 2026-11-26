# Construction plan: parametric integrator, Brownian main instance

## Scope and interfaces

The driving process (integrator) is an explicit parameter, not the named
`brownian_process`. Initial generality: real continuous square-integrable
martingales on a fixed filtered probability space and finite horizons.
Later: continuous local martingales by localization. Arbitrary stochastic
processes cannot be drivers of this isometric construction; a general
semimartingale interface would additionally combine finite-variation and
local-martingale integration and is out of the first milestone's scope.

For a driver X with bracket A, the central identity is

    E[(integral_0^T H dX)^2] = E[integral_(0,T] H^2 dA].

Here A is predictable, continuous, increasing, A_0=0, E[A_T]<infinity, and
X^2-A is a martingale. X need not start at zero: the integral uses increments.
Brownian motion W is the main instance, A_t=t; ONLY there does the right side
reduce to E[integral_0^T H^2 dt]. No independence or Gaussian increment law
belongs in the generic driver interface. SDEs expose the driver parameter
as well; the first existence theorem is specialized to Brownian drivers.

First SDE milestone: strong existence and pathwise uniqueness on finite
horizons for scalar deterministic b(t,x), sigma(t,x), measurable in t,
uniformly Lipschitz in x, with linear growth, and an F_0-measurable L² initial
value. Delay weak solutions, numerical convergence, jumps, Stratonovich
integration, and arbitrary Hilbert-valued noise. The existing Euclidean
Brownian construction can support a later matrix-valued extension.

## Implementation status (source inventory, not build verification)

| Area | Present in source | Next proof obligation |
| --- | --- | --- |
| Filtration | `filtered_probability_space`, filtration measurability lemmas, `adapted_on` and `adapted` with closure lemmas; bridge to AFP `real_finite_filtered_measure`, `adapted_process`, and its predictable sigma-algebra | Predictability/version theorem for continuous adapted processes |
| Elementary integrals | `ito_elementary_sum` and its empty-list identity | Valid partitions, refinement and representation independence |
| Driver | `ito_driver`; conditional mean-zero increments for X and X²−A; conditional second moment of ΔX; bounded weighted identity | One-sided weighted integrability and energy measure |
| Brownian adapter, isometry and later stages | Prose contracts | Instantiate the driver and prove the integral results below |

## 0. Library audit (before freezing definitions)

* `Brownian_Motion.brownian_motion` fixes W as a stochastic_process, with
  source M=proc_source W and values process W t omega. Its facts include
  `index`, `init_0`, `indep_increments`, `normal_increments`, `AE_continuous`.
  `brownian_process` is the concrete witness; Euclidean drivers also exist.
* HOL-Probability provides `Stopping_Time` (locale `filtration`, a common
  carrier and increasing sigma-algebras) and `Conditional_Expectation`.
  Filtration measures encode sigma-algebras; expectations are taken with M,
  not automatically with those measures.
* Audit Lp/L² quotient spaces, completeness, Bochner integration, conditional
  expectation and independence extension APIs in HOL-Analysis/Probability.
* Audit the FULL AFP catalogue for martingale, Doob, quadratic variation,
  Lebesgue-Stieltjes measure and random-measure kernel support. The local AFP
  checkout is sparse; absence locally does not establish absence upstream.
* Decide whether the existing L² quotient API is suitable. Prefer a closed
  subspace of ambient L² to a new quotient construction if possible.

Audit checkpoint (AFP 2026 tree `795031b`; candidates, not new imports):

* `Martingales/Filtered_Measure` has `real_finite_filtered_measure`;
  `Martingales/Stochastic_Process` has `adapted_process`, `predictable_process`
  and `sets_predictable_sigma` with exactly the half-open rectangle and
  time-zero generators of stage 6. Compare these interfaces before defining
  predictability locally. `Martingales/Martingale` supplies `martingale`.
* `Lp/Lp` has `Lp_complete`; check its representation and AE contract before
  choosing the completion. `Lebesgue_Stieltjes_Integral` has
  `nn_integral_interval_measure_Ioc`; a pathwise interval measure alone does
  not prove measurability in the sample. `Doob_Convergence` is a candidate,
  not a verified continuous-time maximal estimate.
* HOL `Conditional_Expectation` provides `measurable_from_subalg` (used
  below), `finite_measure_subalgebra_is_sigma_finite`, `real_cond_exp_diff`
  and `real_cond_exp_mult`. Check integrability before using the latter two.

Acceptance: record the lemma/dependency inventory, reuse decisions and missing
infrastructure for the first proof path. The checked interface and Brownian
instantiation are deliverables of §§2–3, not prerequisites for closing the audit.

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
`predictable_process` will be reused rather than duplicated. No joint
measurability or theorem making continuous adapted processes predictable has
been proved yet. The driver locale in §2 uses this bridge.

## 2. Driver and bracket (`Ito_Driver`)

Design a locale over M, F, X and A. Input assumptions describe a continuous
square-integrable martingale X and a predictable continuous increasing A
starting at zero, integrable on finite horizons, with X^2-A a martingale.
These are input specifications, NOT assumed integral/isometry theorems.
Make the provisional interface explicit: bracket existence for every
continuous L² martingale is a separate theorem, not free infrastructure.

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
Neither proof factors expectations or requires independence. Next, truncate
xi² and use monotone convergence to derive integrability of xi² (ΔX)² and
the same identity assuming only integrability of xi² ΔA.

Construct the energy measure mu_A on predictable time/sample events by
mu_A(B) = E[integral_(0,T] 1_B(t,omega) dA_t(omega)]. Prove pathwise Stieltjes
measurability, countable additivity, mu_A(total)=E[A_T], and integration/Fubini
identities. This is NOT generally a product measure. Handle exceptional paths
by choosing a measurable increasing version, or define the kernel on a
measurable full-measure set and extend by zero.

First end-to-end test across §§2–5: specialize the interface to a deterministic
continuous increasing clock A_t=a(t), use its deterministic Stieltjes measure,
and check the elementary isometry for X=cW, A_t=c²t (e.g. c=2). This can run
before the random-kernel construction; it does not discharge that obligation.

Acceptance: conditional moment and weighted-energy identities and a rigorous
energy measure. A later bracket-existence proof broadens the usable drivers.

## 3. Brownian adapter (`Ito_Brownian`)

Define the raw natural filtration using sigma({W_u: 0<=u<=t}) on space M.
Extend finite-dimensional increment independence to that sigma-algebra via
a generator / pi-lambda argument. An arbitrary filtration with adapted W
need not have independent future increments: require relative independence
when accepting a user-supplied Brownian driver.

Derive mean zero, variance t-s and conditional increment moments, including
the degenerate s=t case. Prove W and W^2-t are martingales and instantiate
`Ito_Driver` with A_t=t, first for arbitrary compatible Brownian drivers,
then for `brownian_process`. Completion/right-continuity, if used, need
separate preservation arguments. No generic integral definition imports this
adapter; the main use case must not leak into the generic dependency branch.

Acceptance: a canonical witness and equality of mu_A with the restriction of
(dt on (0,T]) x M to the predictable sigma-algebra on (0,T] x space M.
In particular the two measures agree on every predictable event there; no
equality of their unrestricted domains is claimed.

## 4. Elementary predictable processes (`Ito_Elementary`)

For a partition 0=t_0<...<t_n=T, represent
H(t,omega)=sum_i xi_i(omega) 1_(t_i,t_{i+1}](t), with xi_i F_(t_i)-measurable.
Start with bounded xi_i; subsequently require E[xi_i^2 Delta A_i]<infinity.
Unweighted L² coefficients alone need not suffice for a random bracket.
Define, with explicit driver X,

    I_t^X(H)=sum_i xi_i (X_(min t t_{i+1})-X_(min t t_i)), t>=0.

Handle T=0 as the empty partition, time zero as a separate endpoint, and
repeated points by either normalization or a strict-partition condition.
Prove product/predictable measurability, refinement, coefficient AE
congruence, linearity, and representation independence. Ordinary M-AE and
mu_A-AE are different equivalences; state which is used in every lemma.

Acceptance: representation-independent elementary integrals and energy.

## 5. Isometry (`Ito_Isometry`)

Prove zero mean, diagonal weighted-energy identity and vanishing cross terms
using conditional moments. Coefficients can depend on previous increments;
summands are NOT generally independent. Conclude isometry, polarization,
continuity and invariance under zero mu_A-distance.

Acceptance: generic elementary isometry, Brownian specialization in examples.

## 6. Completion and density (`Ito_L2`)

Use time/sample order throughout. On [0,T] x space M the predictable
sigma-algebra is generated by (s,t] x B for 0<=s<t<=T and B in F_s,
and {0} x B for B in F_0. Use its trace on (0,T] for mu_A; if working on
[0,T], extend mu_A by zero on the time-zero slice. Define predictable L²(mu_A),
quotienting by mu_A-AE equality. Prove elementary predictable inputs dense:
bounded simple functions from the generating algebra, then truncation.
If the domain is first defined as the closure of elementary inputs, proving
its identification with predictable L² remains a named obligation.

Extend the elementary map uniquely as a bounded linear isometry to L²(M).
Prove independence of approximating sequence, linearity, horizon restriction,
and the public representative/AE contract. Expose an operator parameterized
by (M,F,X,A), not a global integral tied to the concrete Brownian witness.
Investigate independence of the chosen bracket version via bracket uniqueness.

Acceptance: a generic terminal integral. There is no continuous process yet.

## 7. Integral process (`Ito_Process`)

Define the fixed-time L² classes I_t by deterministic stopped inputs, and
prove the martingale identities by L² convergence from elementary inputs.
Construct a process representative in this order:

1. Apply discrete Doob L² to differences of elementary integral martingales
   on increasing finite grids containing 0 and T and exhausting the rational
   times in [0,T]. By continuity of elementary paths almost surely and monotone
   convergence, the same bound holds for their uniform distance.
2. For an elementary sequence approximating H in energy, use this bound to
   extract a subsequence converging uniformly on [0,T] almost surely. Define
   its limit at each t by the pointwise limit where it exists, zero otherwise:
   this test uses only F_t information, not a future exceptional event. On
   the common uniform-convergence event the resulting paths are continuous.
3. Identify each fixed-time limit with I_t by L² convergence. Transfer the
   martingale identities and pass the maximal bound to the limit to obtain:

    E[sup_(t<=T) |I_t^X(H)|^2] <= 4 E[integral_(0,T] H^2 dA].

The adapted version with almost surely continuous paths is unique up to
indistinguishability. Use rational times, endpoints and continuity to get one common
full-measure set and horizon consistency. Fixed-time AE equality must not
silently become simultaneous equality for all t.

Acceptance: generic continuous martingale integral and maximal estimate.

## 8. Downstream branches

### Stopping/localization (`Ito_Localization`)

Prove stopped-integral identities for both driver/bracket and integrand,
predictability of stopped inputs, and compatibility under localization.
Extend to continuous local-martingale drivers and locally finite bracket
energy. Specify extended stopping times or handle infinity explicitly.
Justify any use of usual filtration conditions. This branch enables local
Lipschitz SDEs and local formulas, but is not required for global Brownian
Lipschitz existence.

### Quadratic variation and Itô formula (`Ito_Formula`)

Prove bracket uniqueness and existence (if not previously available), and
identify quadratic variation through a precisely stated partition convergence
mode. Prove the integral bracket is integral H² dA. Derive the scalar C^(1,2)
formula for Y=Y_0+V+integral H dX, V continuous finite variation, with second
order term (1/2) integral f_xx H² dA. Start with bounds ensuring integrability;
localize for locally bounded derivatives. Brownian dt formulas are corollaries,
not definitions. Do not use the formula circularly to establish the isometry.

### SDEs (`Ito_SDE`)

Define a strong solution relative to (M,F,X,A) as an adapted continuous process
satisfying Y_t=Y_0+integral_0^t b(s,Y_s) ds+integral_0^t sigma(s,Y_s) dX_s,
almost surely simultaneously for all t in [0,T], with explicit integrability.
The definition is generic; a general martingale driver requires clock-aware
hypotheses for existence. Do not claim the Brownian proof works for arbitrary
random brackets without further estimates.

First prove global Lipschitz/linear-growth existence for any compatible
Brownian driver. Define S²([0,T]) as adapted processes with almost surely
continuous paths and finite expected squared supremum, modulo
indistinguishability. Prove completeness for the norm
(E[sup_(0<=t<=T)|Y_t|²])^(1/2), using a countable dense grid with endpoints
for the measurable supremum representative. Obtain predictable versions for
the Picard integrands, prove a small-time contraction using drift estimates
and Doob, and concatenate intervals. Iterated factorial estimates are an
alternative. The first pathwise uniqueness theorem compares S² solutions
with the same initial value and Brownian driver on the same filtered space.
To extend it to all solutions of the predicate, first prove that each lies
in S² by an a priori estimate, or give a separate localized uniqueness proof. Establish horizon
consistency before claiming a solution on all nonnegative time.

The first existence theorem needs `Ito_Process` and the Brownian adapter,
not localization or Itô's formula. Keep that dependency distinction visible.

## Regression targets (`Ito_Examples`)

1. Generic driver: zero, T=0, constant c gives c(X_t-X_0), partition refinement.
2. Two different drivers on one space: integral linearity in the integrator
   where joint martingale hypotheses and sufficient energy bounds hold.
3. Non-unit deterministic clock (e.g. X=cW, A=c²t): ensures dt is not baked in.
4. Brownian deterministic L² input: variance equals time L² norm.
5. Additive Brownian SDE with explicit strong solution.
6. After formula: integral W dW=(W_t²-t)/2 for W_0=0; geometric Brownian
   motion; Ornstein-Uhlenbeck via a deterministic integrating factor.

## Completion criteria

Each milestone needs kernel-checked proofs, a concrete instantiation and
small examples, no new axioms or admitted proofs. Distinguish input locale
hypotheses from constructed objects. State whether equality is pointwise,
fixed-time M-AE, mu_A-AE or indistinguishability. A successful skeleton build
is not evidence that any of the proposed mathematical results are proved.
