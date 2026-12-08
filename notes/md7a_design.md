# MD.7a — distinct-driver orthogonality on a finite horizon

Design against Ito_Integral `c6a7698`, Isabelle-SdL `ad0a6d4:PLAN.md`
(Decision 17, Representation, MD.7). The signatures below are written for Isar,
not prover-checked. This is a design only; it does not advance the plan's
completion status.

## Interface and landing

Use the existing `ito_orthogonal_drivers M F X A` in `Ito_Multi_Brownian`.
For a pair the proof uses only the two `driver` facts and
`orthogonal[OF ij] : martingale M F 0 (\<lambda>t w. X i t w * X j t w)`.
No `finite` type class, Brownian increment independence, common clock,
zero initial values for the **drivers**, or extra moment hypotheses are
needed. The existing `relative_multi_brownian.orthogonal` interpretation
supplies the Brownian instance; for `unit`, the distinct-index premise is
vacuous. Orthogonality in *unconditional mean* alone would not suffice:
coefficients can be arbitrary functions of the raw common past.

Create `thys/Ito_Multi_Covariation.thy`, importing `Ito_Multi_Brownian` only
for this landing (the chain through `Ito_Local_SDE_Comparison`,
`Ito_Local_SDE`, `Ito_Local_Bridge`, and `Ito_Localization` already includes
`Ito_Process`). Register immediately after `Ito_Multi_Brownian` in `ROOT` at
integration. No change to existing locales or integral definitions. Do not
introduce a pairwise energy measure, an L¹ quotient, a new representative
predicate, or an import from `Ito_Vector_Integral`. Use separate
`ito_horizon.bracket_energy M F (A k) T` for each input. A pair of §7 frozen
representatives has the literal zero predictable cross compensator: the
product is a true L¹ martingale. This is not a claim that the product is
zero a.s., not a pathwise qvar theorem, and not a uniqueness theorem for
arbitrary signed BV compensators. No global predictability requirement on
`H : real \<times> 'a \<Rightarrow> real` beyond membership in its bracket-energy
L² trace space is needed. Use `case_prod H` at the call site for curried inputs. The
literal constant-zero process is predictable (`afp.predictable_process_const'`),
continuous, of zero variation and normalized at zero, so no version
selection is needed for the compensator itself.

## A. From the driver product to elementary products

In `context ito_orthogonal_drivers`, first prove:

```isabelle
lemma conditional_mixed_increment_zero:
  assumes ij: "i \<noteq> j" and st: "0 \<le> s" "s \<le> t"
  shows "integrable M (\<lambda>w. (X i t w - X i s w) * (X j t w - X j s w))"
    and "AE w in M. cond_exp M (F s)
      (\<lambda>v. (X i t v - X i s v) * (X j t v - X j s v)) w = 0"
```

Interpret both drivers and their underlying martingales. All three terms of
`delta (Xi * Xj) = Xi_s * delta Xj + Xj_s * delta Xi + delta Xi * delta Xj`
are integrable by `integrable_real_product_of_squares`, using
`ito_driver.integrable_squared_increment` and the corresponding slice
facts. Get conditional mean zero of the left side by
`martingale.cond_exp_diff_eq_zero[OF orthogonal[OF ij] st]`. For each past
term use the other component's `ito_driver.weighted_increment_zero(1)` (or
`cond_exp_measurable_mult(2)` and its `conditional_increment_zero`). Now
subtract by conditional linearity on `afp.sigma_finite_subalgebra_F[OF st(1)]`.
No condition on `X i 0` is used. The first conclusion explicitly supplies
integrability of the unweighted mixed increment for the weighting step.

Design the following private one-cell seam in the same context. `P` and `Q`
are the two past sums, `h` and `g` the respective cell coefficients, and
`B` is a raw past event:

```isabelle
private lemma ito_mixed_cell_product_set_integral:
  fixes P Q h g :: "'a \<Rightarrow> real"
  assumes ij: "i \<noteq> j" and st: "0 \<le> s" "s \<le> t"
    and B: "B \<in> sets (F s)"
    and past: "P \<in> borel_measurable (F s)" "Q \<in> borel_measurable (F s)"
      "h \<in> borel_measurable (F s)" "g \<in> borel_measurable (F s)"
    and sq: "integrable M (\<lambda>w. (P w)^2)" "integrable M (\<lambda>w. (Q w)^2)"
    and en: "integrable M (\<lambda>w. (h w)^2 * (A i t w - A i s w))"
      "integrable M (\<lambda>w. (g w)^2 * (A j t w - A j s w))"
  shows "set_lebesgue_integral M B
      (\<lambda>w. (P w + h w * (X i t w - X i s w)) *
           (Q w + g w * (X j t w - X j s w))) =
    set_lebesgue_integral M B (\<lambda>w. P w * Q w)"
```

Let `U = h * delta Xi`, `V = g * delta Xj`. Get `F t` measurability and L²
of `U,V` from each `finite_energy_increment(1,2)`. Products `P*V`, `Q*U`
and `U*V` are L¹ by `integrable_real_product_of_squares`; multiply by the
bounded event indicator using `integrable_mult_indicator`. For the mixed
term apply `cond_exp_measurable_mult(2)` to **one** multiplier
`indicator B * h * g` and the unweighted mixed increment: only the product
and the unweighted increment need to be integrable, not the multiplier.
The two past-sum terms use `weighted_increment_zero(2)` with multipliers
`indicator B * P * g` or `indicator B * Q * h`. To integrate the mixed term,
copy the whole-space `cond_exp_set_integral` argument at the end of
`Ito_Driver.weighted_increment_zero`. Expand `(P+U)*(Q+V)-P*Q`; the three
indicator-weighted integrals vanish. This handles unbounded grid
coefficients of finite **own-clock** energy and does not assume a fourth
moment.

For aligned grids use an accumulator, following the induction in
`Ito_Isometry.ito_grid_sum_accumulator` and the two-way time case in
`Ito_Process.grid_sum_set_increment_zero` (both are private proof templates,
not importable API). Proposed private statement in the same context:

```isabelle
private lemma ito_aligned_grid_product_set_integral:
  fixes P Q :: "'a \<Rightarrow> real"
  assumes ij: "i \<noteq> j" and a: "0 \<le> a"
    and st: "0 \<le> s" "s \<le> T" "s \<le> a \<or> s \<in> set bs"
    and B: "B \<in> sets (F s)"
    and part: "ito_partition a T bs"
    and C: "ito_past_measurable F a bs C" "ito_finite_energy M (A i) a bs C"
    and D: "ito_past_measurable F a bs D" "ito_finite_energy M (A j) a bs D"
    and past: "P \<in> borel_measurable (F a)" "Q \<in> borel_measurable (F a)"
    and sq: "integrable M (\<lambda>w. (P w)^2)" "integrable M (\<lambda>w. (Q w)^2)"
  shows "set_lebesgue_integral M B
      (\<lambda>w. (P w + ito_grid_sum (X i) a bs C s w) *
           (Q w + ito_grid_sum (X j) a bs D s w)) =
    set_lebesgue_integral M B
      (\<lambda>w. (P w + ito_grid_sum (X i) a bs C T w) *
           (Q w + ito_grid_sum (X j) a bs D T w))"
```

Induct on `bs` with `a P Q` arbitrary (keep `s,T,B` fixed). At `b # bs`,
carry `P + C b * delta Xi` and `Q + D b * delta Xj` into the tail at `b`;
`finite_energy_increment` and `measurable_F_mono` give the induction
premises and `spaceN_add`/`ito_L2_space_iff` handle the accumulated square
moments. If `b \<le> s`, the head increment is full at both times and the IH
suffices. Otherwise the knot premise and the tail's partition bounds give
`s \<le> a`; the tails at `s` are zero by `ito_grid_sum_before`. The IH
reduces the terminal product integral to the updated accumulator product;
apply the one-cell equality with `B` carried to `F a` by `sets_F_mono`.
Empty grids need no divisions or positive horizon.

Public statements (same locale):

```isabelle
lemma ito_aligned_grid_product_martingale:
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and C: "ito_horizon.ito_energy_grid M F (A i) T bs C"
    and D: "ito_horizon.ito_energy_grid M F (A j) T bs D"
  shows "martingale M F 0
    (\<lambda>t w. ito_grid_sum (X i) 0 bs C t w * ito_grid_sum (X j) 0 bs D t w)"

lemma ito_aligned_grid_distinct_drivers_isometry:
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and C: "ito_horizon.ito_energy_grid M F (A i) T bs C"
    and D: "ito_horizon.ito_energy_grid M F (A j) T bs D"
  shows "expectation (\<lambda>w. ito_grid_sum (X i) 0 bs C T w * ito_grid_sum (X j) 0 bs D T w) = 0"
    and "expectation (\<lambda>w. (ito_grid_sum (X i) 0 bs C T w + ito_grid_sum (X j) 0 bs D T w)^2) =
      integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T) (\<lambda>z. (case_prod (ito_step 0 bs C) z)^2) +
      integral\<^sup>L (ito_horizon.bracket_energy M F (A j) T) (\<lambda>z. (case_prod (ito_step 0 bs D) z)^2)"

lemma ito_grid_distinct_drivers_product_martingale:
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and C: "ito_horizon.ito_energy_grid M F (A i) T bs C"
    and D: "ito_horizon.ito_energy_grid M F (A j) T cs D"
  shows "martingale M F 0
    (\<lambda>t w. ito_grid_sum (X i) 0 bs C t w * ito_grid_sum (X j) 0 cs D t w)"
```

* For the first statement use `afp.martingale_of_set_integral_eq`. Adaptedness
  and L¹ of every slice follow from the two `ito_grid_sum_process` facts
  using `adapted_real_mult` and `integrable_real_product_of_squares`.
  At `0 \<le> s \<le> t`, if `T \<le> s` both sums are frozen. Else set
  `u = min t T` and insert `{s,u} - {0}` into the shared grid with
  `ito_refine_step` / `ito_grid_energy_refine`, separately for each clock.
  Cut the resulting list with `takeWhile (\<lambda>b. b \<le> u)` (use
  `ito_partition_prefix`, `ito_prefix_past`, `ito_prefix_finite_energy`).
  At `u` use `ito_grid_sum_prefix_stopped`; at `s \<le> u` the discarded
  cells contribute zero since their left endpoints are at least `u`.
  This last identity has a short list induction (the private
  `Ito_Process.grid_sum_prefix_before` is the template; don't cite it as
  public). Use the accumulator with `a=0`, `P=Q=0`. If `u=0` or `s=u`,
  equality is reflexive. This treats a slice in an unfinished cell too.
* For the isometry take `B = space M`, `s = 0`, use the normalized grid sums
  and `martingale.set_integral_eq`. Expand the square (all terms integrable)
  and use the two `ito_elementary_terminal_isometry(4)` identities.
* For different grids, use `sorted_list_of_set (set bs \<union> set cs)`.
  Refine the two inputs separately with the other endpoint set, using
  `ito_refine_step(1,2,4)` and each horizon's `ito_grid_energy_refine(2)`.
  The pointwise identities hold at **all** times, not just the knots, so
  the aligned product theorem applies. No common approximation in two
  energy measures is needed.

## B. L²×L² to L¹, independent of the grids

Use `context filtered_probability_space` for the following proof unit in
`Ito_Multi_Covariation`. The last statement consumes a property of the
*approximating sequence only*, not of the desired limit.

```isabelle
private lemma ito_L2_expectation_abs_mult_le:
  fixes f g :: "'a \<Rightarrow> real"
  assumes "f \<in> ito_L2_space M" "g \<in> ito_L2_space M"
  shows "expectation (\<lambda>w. abs (f w * g w)) \<le>
    ito_L2_dist M f 0 * ito_L2_dist M g 0"

private lemma ito_L2_product_L1_limit:
  fixes f g :: "nat \<Rightarrow> 'a \<Rightarrow> real" and F0 G0 :: "'a \<Rightarrow> real"
  assumes f: "\<And>n. f n \<in> ito_L2_space M" and g: "\<And>n. g n \<in> ito_L2_space M"
    and lim: "F0 \<in> ito_L2_space M" "G0 \<in> ito_L2_space M"
    and conv: "(\<lambda>n. ito_L2_dist M (f n) F0) \<longlonglongrightarrow> 0"
      "(\<lambda>n. ito_L2_dist M (g n) G0) \<longlonglongrightarrow> 0"
  shows "(\<lambda>n. expectation (\<lambda>w. abs (f n w * g n w - F0 w * G0 w))) \<longlonglongrightarrow> 0"

lemma ito_product_martingale_L2_limit:
  fixes U V :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and J K :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes ad: "adapted F J borel" "adapted F K borel"
    and lim: "\<And>t. 0 \<le> t \<Longrightarrow> J t \<in> ito_L2_space M"
      "\<And>t. 0 \<le> t \<Longrightarrow> K t \<in> ito_L2_space M"
    and approx: "\<And>n t. 0 \<le> t \<Longrightarrow> U n t \<in> ito_L2_space M"
      "\<And>n t. 0 \<le> t \<Longrightarrow> V n t \<in> ito_L2_space M"
    and conv: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>n. ito_L2_dist M (U n t) (J t)) \<longlonglongrightarrow> 0"
      "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>n. ito_L2_dist M (V n t) (K t)) \<longlonglongrightarrow> 0"
    and prod: "\<And>n. martingale M F 0 (\<lambda>t w. U n t w * V n t w)"
  shows "martingale M F 0 (\<lambda>t w. J t w * K t w)"
```

For the first bound derive the squared Cauchy–Schwarz estimate using
`Cauchy_Schwarz_nn_integral`, `nn_integral_eq_integral`, and
`ito_L2_dist_sq` (compare the **private** `ito_abs_cross_energy_moment` in
`Ito_Covariation`, with `N=M` and real-valued functions directly). Product
L¹ is already supplied by `integrable_real_product_of_squares`. Take the
nonnegative bound without dividing, including zero norms. For the second
bound expand the error as `(f_n - F0)*g_n + F0*(g_n - G0)`. Integrate the
triangle bound and apply the first lemma to each term; `ito_L2_dist_tendsto`
against the constant zero function gives convergence of `||g_n||₂` to
`||G0||₂`. The resulting upper bound tends to zero. For the last theorem,
restrict to `B \<in> sets (F s)` (hence `sets M`). The error in the two set
integrals of products is bounded by the expectation of their absolute
difference (via `abs (indicator B) \<le> 1`). Pass equality at `s,t` by
`LIMSEQ_unique`, as in `ito_integral_process_martingale`. Check limit
adaptedness separately with `adapted_real_mult` and slice integrability
via L²×L²; neither AE convergence nor path suprema are required. The
private `Ito_Process.set_integral_error_le_L2` is the wrong bound to apply
to the products themselves: they need not be L².

## C. Integration seam and public endpoint

In `context ito_orthogonal_drivers`:

```isabelle
lemma ito_integral_process_distinct_drivers_product_martingale:
  fixes H G :: "real \<times> 'a \<Rightarrow> real"
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and G: "G \<in> ito_L2_space (ito_horizon.bracket_energy M F (A j) T)"
    and J: "adapted F J borel" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at M F (X i) (A i) H t"
    and K: "adapted F K borel" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_horizon.ito_integral_at M F (X j) (A j) G t"
  shows "martingale M F 0 (\<lambda>t w. J t w * K t w)"

lemma ito_integral_at_distinct_drivers_orthogonal:
  fixes H G :: "real \<times> 'a \<Rightarrow> real"
  assumes ij: "i \<noteq> j" and T: "0 \<le> T" and t: "t \<in> {0..T}"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and G: "G \<in> ito_L2_space (ito_horizon.bracket_energy M F (A j) T)"
    and U: "U \<in> ito_horizon.ito_integral_at M F (X i) (A i) H t"
    and V: "V \<in> ito_horizon.ito_integral_at M F (X j) (A j) G t"
  shows "integrable M (\<lambda>w. U w * V w)"
    and "expectation (\<lambda>w. U w * V w) = 0"
    and "expectation (\<lambda>w. (U w + V w)^2) =
      integral\<^sup>L (ito_horizon.bracket_energy M F (A i) t) (\<lambda>z. (H z)^2) +
      integral\<^sup>L (ito_horizon.bracket_energy M F (A j) t) (\<lambda>z. (G z)^2)"
```

Interpret `I: ito_horizon M F "X i" "A i" T` and `L: ito_horizon M F "X j"
"A j" T` using `ito_horizon.intro[OF driver]` and `ito_horizon_axioms.intro`.
Use `I.ito_elementary_dense` and `L.ito_elementary_dense` independently.
`ito_grid_sum_fixed_time_L2` gives pointwise-in-time L² convergence at
*every* prefix (by sandwiching with the errors on `[0,T]`); after `T` freeze
both sides. `ito_grid_sum_process(4)` and `ito_integral_process_martingale(2)`
supply their L² memberships. Now apply B using A's different-grid theorem
for each pair of approximants. Continuity and normalization are not
hypotheses needed by the martingale argument: the existing
`ito_integral_process_progressive_exists` supplies both (and the exact
slice memberships) for simultaneous representatives. Applied to those
representatives, the product is AE continuous on one event by intersection;
no uncountable intersection of slice AE facts is involved.

For arbitrary prefix class members use those actual normalized reps and
`ito_integral_at_class` / `ito_L2_class_def`: `U = J t` and `V = K t` AE at
this fixed `t`. The integrability holds for any class members, and the
product expectation equals that of `J t * K t`; the latter is zero by the
whole-space martingale equality and the pointwise zero initial slices.
For the last conjunct, use `horizon_input_L2` and
`ito_terminal_integral_second_moment` in the two *t*-horizon interpretations
and expand the square. The product is not assigned an `ito_L2_class`.
At `T=0`, the actual normalized reps are pointwise zero on nonnegative
time, whereas arbitrary members of the zero slice class are only zero AE.

## Why not prove it by linearity in the driver?

`relative_multi_brownian.linear_combination_driver` is a real reuse seam:
for the Brownian pair it gives `Xi ± Xj` with bracket `2t`. Generically
one could first prove the two-driver version with bracket `Ai + Aj` for
both signs by expanding the compensated square and invoking `orthogonal`.
`ito_terminal_integral_driver_linear` and `ito_integral_process_driver_linear`
then identify the **same input** integrated against these combinations
with sums/differences of its two integrals. Together with the §7 square
compensation, that can show the equal-input case (once the input is in all
appropriate energy spaces and the two combination clocks are identified).
But polarizing in the input only gives `B(H,G) + B(G,H) = 0`, where
`B(H,G)` puts `H` on driver `i` and `G` on driver `j` (equivalently the sum
of the two products is a martingale). Commuting real multiplication does
not swap the input-to-driver assignments. There is also no assumption
that `H` is L² for `Aj` or `G` for `Ai`. `Ito_Covariation`'s current
`ito_cross_bracket_compensated_martingale` polarizes two inputs on **one**
driver with one energy, so it cannot repair either issue. Conditioning
first is valid at the weakest practical interface and avoids constructing
extra drivers or combined bracket measures for MD.7a. Polarization once
the product martingale is established will be useful for qvar.

## Execution and acceptance

Two independent Flash proof units, one upstream `Brownian_Motion` heap
server and separate cached I/R states; the parent is the only source
writer and check owner.

| State | Owned proof goals | Dependencies and return gate |
|---|---|---|
| `md7a_grid` | A: conditional mixed increment, one cell, aligned accumulator, aligned and different-grid products, elementary isometry | Only existing driver/elementary/process API. Return replayable I/R text for A, with the mixed cell weighted by the past event and with the interior-prefix case handled. No use of B or specialization to Brownian motion. |
| `md7a_limit` | B: Cauchy–Schwarz bound, L¹ product limit, product martingale closure | Only existing L² space, measure and martingale API. Return replayable I/R text for B, no application to a particular grid and no A lemma injected as an axiom. |

The parent checks a minimal complete theory/context first to seed the
loaded document. Fork/use separate named I/Rs from the checked theory
header or context boundaries just before `end`; try the declarations as
REPL commands on those states, not as unfinished source lemmas. Keep the
shared source unchanged while the two states are in use. Serialize any
Sledgehammer calls; keep tactic timeouts bounded. The parent replays and
integrates A and B, then fills C and the regressions. One focused retry
with the concrete error is enough before escalation; no statement/locale
redesign in routine proof filling.

Future implementation acceptance, all required:

1. `conditional_mixed_increment_zero`, both grid product theorems, the
   elementary isometry, `ito_integral_process_distinct_drivers_product_martingale`
   and `ito_integral_at_distinct_drivers_orthogonal` elaborate and close with
   the displayed hypotheses. No admissions, new axioms, extra Brownian or
   boundedness premises, or same-input replacement for the unequal-input
   result. Registers the new theory with no import cycle; no edits for later
   milestones. The actual §7 class at `t` and the appropriate `t`-energy,
   not just an abstract limit or a terminal moment, are in the API.
2. Include two regression lemmas in the new theory:
   `ito_distinct_drivers_crossing_grid_prefix_example` in
   `relative_multi_brownian`: take `i \<noteq> j`, `T=3`, grids `[1,3]` and
   `[2,3]`, coefficients `2,-1` and `3,1` respectively, and the unfinished
   prefix `t=5/2`. Use `ito_energy_grid_bounded` and
   `ito_grid_sum_fixed_time_class` on actual capped sums; verify their
   cross expectation is zero there and the square of their sum has mean
   `24 = 11/2 + 37/2` (using Brownian `dt` energy). This is a relative-BM
   theorem, not a new construction of canonical multidimensional Brownian
   motion. `ito_distinct_drivers_zero_horizon_example` in
   `ito_orthogonal_drivers`: the actual normalized progressive witnesses
   are pointwise zero on nonnegative time but arbitrary slice class members
   only vanish AE; test the process and slice conclusions without requiring
   a nonempty grid. Existing one-driver results remain unchanged.
3. Parent verification from the project root using the shared wrappers:
   `proof.sh config` must report `Brownian_Motion` (never the Ito_Integral
   heap) and the Isabelle2025-2/matching AFP paths. Reuse a suitable named
   ready server or prepare the parent once, start and `wait-ready`; all
   worker I/Rs use that same named server. Parent submits
   `proof.sh check thys/Ito_Multi_Covariation.thy --command-timeout 10`,
   waits for terminal `ok` with `proof.sh check-wait`, checks diagnostics
   and `proof.sh query sorry thys/Ito_Multi_Covariation.thy` (none).
   Run one final `"$HOME/Documents/Isabelle/scripts/build.sh"` using
   Isabelle2026 and the matching release AFP. Review the diff (including
   ROOT, regressions, no staged/unrelated files before handoff); only then
   record this landing as complete separately from the rest of MD.7.

## PaperLib comparison

`formal-papers/PaperLib/Probability/StochasticCalculus/MultiIto.lean`
(surveyed at `d081ab71d`) proves terminal cross expectation for unequal
inputs, then passes to conditioning using a stop equal to `s` on a past
event and `t` elsewhere. The Isabelle aligned-grid route requires less
infrastructure: the one-cell weighted cancellation already handles the
past event and `ito_grid_energy_refine` preserves each input's own-clock
energy. Lean's unweighted coefficient L² assumption is not valid for a
generic bracket. If the refined-grid argument needs a fallback, insert
`s,u` and mask the coefficients on `(s,u]` of one input by `indicator B`,
where `B ∈ sets (F s)`. Predictability follows from the left endpoints;
own-clock finite energy follows by restriction of the existing energy.
Terminal orthogonality of the two interval sums then tests the mixed
increment. This avoids needing stopped-driver and stopped-integral
witnesses merely to implement the event-encoded stop.

## After MD.7a (ordering only)

1. Prove preservation of orthogonality under a **common** raw stop, with
   versions agreed on a single AE event (`ito_stopped_driver`,
   `martingale_ito_stop`, `martingale_fixed_time_AE_cong`). For centered
   stopped drivers also subtract the initial-value terms, justified by
   L² and past-measurable multiplication; centering is not definitionally
   silent. Then take common stages controlling both stopped energies and
   use `local_ito_integral_rep_stopped_horizon` / the cutoff comparison API
   to obtain a local product martingale. For general local drivers, separate
   scalar witnesses alone do **not** witness orthogonality; require or
   derive a compatible raw orthogonality witness. No expected unstopped
   path energy is asserted.
2. Capped dyadic distinct-driver cross qvar: for each compact use the
   two integral brackets `B_J`, `B_K` (for continuous frozen reps, use
   `continuous_square_integrable_martingale_bracket` if starting from only
   trace L² inputs). After MD.7a, `(J ± K)^2 - (B_J+B_K)`
   are true martingales in a finite-horizon square-integrable stage by
   expansion. This supplies the same bracket for `J+K` and `J-K` (verify
   the other `ito_driver` premises). Apply
   `capped_dyadic_qvar_uniform_in_probability` to each and
   `ito_cross_qvar_polarization`; use measurable error bounds and a union
   bound. The finite version only needs MD.7a; the local version also
   needs common stages. Do not assert convergence for arbitrary partitions.
3. For MD.3–4, combine same-driver coordinate qvar with zero distinct-driver
   qvar using finite common subsequences and the existing weighted-qvar
   machinery (unweighted cancellation alone does not imply weighted
   convergence). For MD.5, sum the finite prefix second moments over
   drivers and a state basis to get the vector isometry; apply Doob to
   each coordinate **sum** and use the existing S²v Volterra iteration with
   the column Lipschitz/energy sum. Picard can proceed from the vector
   isometry without waiting for the formula; Brownian `dt` is what gives
   the ordinary time-integrated Volterra estimate. For MD.6, first lift
   stopped difference/agree-until-exit and cutoff/exhaustion from multi-driver
   Picard; then lift the formula-dependent Dynkin/Ville results and reuse
   the parametric/regular flow interfaces. Keep the `unit`/scalar corollaries;
   no MD.8 (joint strong Markov/fresh model) or 7b proof work here.

## Implementation checkpoints

- [x] Seed `Ito_Multi_Covariation` and prove `conditional_mixed_increment_zero`
  and `ito_L2_expectation_abs_mult_le`. Two Flash agents replayed these in
  separate I/R states on the same `Brownian_Motion` server. The integrated
  source passed Isabelle2025-2 IC2 with no errors or admissions. The private
  bound lives in an anonymous context nested inside `filtered_probability_space`.
  The theory is not registered in `ROOT` yet.
- [x] One-cell product equality and L¹ product convergence, proved in the two
  shared I/R lanes and verified in the integrated source by Isabelle2025-2 IC2
  (zero errors or admissions).
- [x] `ito_product_martingale_L2_limit`: transfer the past-event identities
  with an L¹ bound on the error in each set integral. Integrated source
  passed Isabelle2025-2 IC2 (zero errors or admissions).
- [x] Aligned-grid accumulator `ito_aligned_grid_product_set_integral`, the two
  list facts it needs (`ito_mem_takeWhile_le`, `ito_grid_sum_prefix_below`),
  `ito_aligned_grid_product_martingale`,
  `ito_grid_distinct_drivers_product_martingale` (union refinement, each input
  refined in its own clock) and
  `ito_aligned_grid_distinct_drivers_isometry`. Refinement inserts
  `{s, min t T} - {0}`, the cut is `takeWhile`, and the accumulator runs with
  zero initial functions. Integrated source passed Isabelle2025-2 IC2 (zero
  errors or admissions) with no Sledgehammer use; the two public product and
  isometry statements take only the two own-clock energy grids.
- [x] `ito_integral_process_distinct_drivers_product_martingale` and
  `ito_integral_at_distinct_drivers_orthogonal`, replayed first under the trial
  `grid_prod` wrapper and then integrated with that single call replaced by
  `ito_grid_distinct_drivers_product_martingale[OF ij T gC[of n] gD[of n]]`
  (no trial context or premise in the source). Density is taken separately in
  each of the two `T`-horizon energies, the `T`-floor is handled by freezing
  the grid sums and the representative, and the second statement works with
  arbitrary members of the actual `t`-prefix classes
  (`ito_terminal_integral` over `ito_L2_class` of the `t`-horizon energy),
  transporting by representative AE equality. Integrated source passed
  Isabelle2025-2 IC2 (zero errors or admissions), no Sledgehammer.
- [x] Regressions and `ROOT` registration:
  `ito_distinct_drivers_crossing_grid_prefix_example` (in
  `relative_multi_brownian`: grids `[1,3]`/`[2,3]`, coefficients `2,-1`/`3,1`,
  unfinished prefix `5/2`, cross mean `0`, square mean `24 = 11/2 + 37/2`)
  and `ito_distinct_drivers_zero_horizon_example` (in
  `ito_orthogonal_drivers`: the actual progressive witnesses are pointwise
  zero, arbitrary class members only vanish AE, no grid needed). Both use only
  checked facts, and `Ito_Multi_Covariation` is registered immediately after
  `Ito_Multi_Brownian` in `ROOT`. The appended text first carried raw UTF-8
  symbols, which the Isabelle2026 build rejected with
  `*** Inner lexical error (line 925 ...) *** at "× 'a ⇒ real";
  *** Failed to parse type; *** At command "lemma" (line 924)`. It was
  rewritten to the project's escape spellings (`\<times>`, `\<lambda>`,
  `\<^sup>`, ...), and a decode-then-diff check shows the rewrite is purely
  additive over the already checked text. The escaped source passed
  Isabelle2025-2 IC2 (`ok 101833ms`, terminal) with zero diagnostics and zero
  admissions. Development work for MD.7a is complete.
- [x] Isabelle2026 release gate: closed for the MD.7a content as of
  `fdc6ce0` (`795031ba` AFP, Isabelle2026, `isabelle build -b -j 1 -o threads=2`,
  `Finished Ito_Integral`, `0:04:19 elapsed`, no errors, no admissions). See
  "Isabelle2026 release gate: closed" below for the exact command and evidence.
  The earlier attempt recorded here was blocked on host memory and, separately,
  on a raw-UTF-8 lexer error that the escape rewrite above removed; the observed
  prover hook is still `--minheap 500 --enablegcsharing` with no `--maxheap`.

## MD.7 stage checkpoints (stopped common past)

- [x] Stopped-driver stage lemmas, replayed independently in `md7_stop_01` and
  integrated verbatim after a token-by-token escape audit (all copied tokens are
  valid Isabelle symbols, no raw UTF-8): `martingale_F0_weighted_driver`,
  `ito_driver_centered_product_martingale`,
  `martingale_ito_stop_product_versions`, `ito_orthogonal_drivers_stopped`
  (four stopping lemmas, including preservation of orthogonality for the stopped
  family and for its centred version) and `local_ito_integral_stages_shrink`
  (one-input local-stage shrink from a dominating clock to an exhausting one;
  no synchronised-stage variant is included). `local_ito_integral_stages` and
  `local_ito_integral_stagesD` come from `Ito_Localization`, which is already in
  the `Ito_Multi_Covariation` import closure, so no import was added. Integrated
  source passed Isabelle2025-2 IC2 (`ok 95066ms`, terminal) with zero diagnostics
  and zero admissions, and the printed signatures match the replayed statements.
- [x] Isabelle2026 release gate for these stage lemmas: closed as part of the
  `fdc6ce0` session build (see "Isabelle2026 release gate: closed").

## MD.7 §2 local product checkpoint

- [x] Synchronised local stages and the local product witness, replayed in
  `md7_local_prod_02` from a clean prefix and integrated verbatim after
  `local_ito_integral_stages_shrink`:
  `local_ito_integral_stages_synchronized` (min of the two exhaustion clocks and
  of the raw-witness clock; returns the clock facts),
  `local_ito_integral_rep_stage_product_martingale` (the sampled representatives
  `J (ito_stop (r n) ·)` and `K (ito_stop (r n) ·)` multiply to a martingale via
  the frozen `T = t` representatives and the MD.7a distinct-driver product
  theorem) and the public
  `local_ito_integral_rep_product_martingale`. The public conclusion is Sol §2's
  signature verbatim: two separate scalar stage families `U, B` and `V, D` on the
  same synchronised clock `r`, the per-stage martingales of the sampled
  representatives, and the raw witness for `J * K` built from the exact centred
  mixed increment `(X - X 0) * (Y - Y 0)`. No qvar material, no new imports, no
  `ROOT` change. Attempting to keep only the endpoint public failed: marking the
  two preparation lemmas `private` inside an anonymous `context begin ... end`
  block is rejected at a `private lemma (in filtered_probability_space)` with
  `Non-reinitializable local theory context`, so the three lemmas stay public as
  replayed. Integrated source passed Isabelle2025-2 IC2 (`ok 2548ms`, terminal)
  with zero diagnostics and zero admissions; the printed signatures match the
  replay.
- [x] Isabelle2026 release gate for §2: closed as part of the `fdc6ce0`
  session build (see "Isabelle2026 release gate: closed").

## MD.7 §2 finite-qvar preparation

- [x] Shared-bracket lemma `ito_driver_sum_diff_shared_bracket`
  (`filtered_probability_space`): from the two drivers and the true product
  martingale `(λt w. J t w * K t w)` both `J + K` and `J - K` are drivers, for
  the literally same clock `λt w. B t w + D t w` and for both signs. It is
  integrated verbatim from the independent replay and needs one new direct
  import, `Ito_Covariation` (acyclic; `ROOT` has it at line 19, before
  `Ito_Multi_Brownian` at line 44). No `ROOT` change. The integrated source
  passed Isabelle2025-2 IC2 (`ok 64884ms`, terminal) with zero diagnostics and
  zero admissions.
- [x] Visibility of the finite-qvar context, checked in the cached state after
  the check: `ito_horizon.ito_cross_qvar_def`,
  `Ito_Covariation.ito_horizon.ito_cross_qvar_polarization`,
  `Ito_Formula.capped_dyadic_qvar_continuous` and
  `Doob_Inequality.horizon_sq_int_martingale.dy_floor_tendsto` all resolve (the
  definition is locale-qualified: plain `ito_cross_qvar_def` is not a fact
  name).
- [x] Finite cross-qvar, landed verbatim from the independently replayed block
  after `ito_driver_sum_diff_shared_bracket` and before the vector-isometry
  context: `ito_cross_qvar_abs_sup_version` (theory level,
  `filtered_probability_space`; the exact supremum of the cross-qvar processes
  is a.s. realized by a measurable nonnegative sequence, and only adaptedness
  plus a.s. continuity on `{0..T}` are premises -- no predictability and no
  global product premise), `ito_cross_qvar_zero_of_product_martingale` (the
  same realization derived from two drivers and the true product martingale)
  and `ito_integral_cross_qvar_zero_uniform_in_probability` (the public
  endpoint: premises exactly `i \<noteq> j`, `0 \<le> T`, each driver's own-clock
  trace `ito_L2_space (ito_horizon.bracket_energy M F (A i) T)` and the reps'
  adaptedness, freezing, actual prefix-class membership and a.s. continuity;
  it derives the product martingale internally and returns the measurable
  supremum plus convergence in probability). The inserted text is byte
  identical to `/tmp/md7_qvar_three_lemmas.thy`
  (sha256 `ebd61b64...6255063`, 366 ASCII lines, 0 raw non-ASCII) and the diff
  over `2626586` is 367 additions, 0 deletions. No `md7_probe_unfold` scratch
  lemma. Integrated source passed Isabelle2025-2 IC2 on server `ito_md7`
  (`ok 141956ms`, terminal) with zero diagnostics and zero
  `sorry`/`oops`; the printed signatures match the replayed statements.
- [x] Isabelle2026 release gate for this preparation: closed as part of the
  `fdc6ce0` session build (see "Isabelle2026 release gate: closed").

## MD.7 §3 local cross-qvar checkpoint

- [x] `ito_cross_qvar_capped_cell_cong` and
  `local_ito_integral_cross_qvar_zero_uniform_in_probability`, integrated
  verbatim from the independently replayed block (296 ASCII lines, sha256
  `e371683b...0d955da3`) at theory level after
  `ito_integral_cross_qvar_zero_uniform_in_probability` and before the
  prefix-isometry `context ito_orthogonal_drivers`; the diff over `7f5bba6` is
  297 additions and 0 deletions, with no new import and no `ROOT` change. The
  helper compares one cross-qvar sample cell under pointwise agreement on
  `{0..T}`, so it keeps the same `T` and `n`; the endpoint takes the two
  drivers' brackets and paths, the two `local_ito_integral_rep`s and the raw
  mixed witness `\<lambda>t w. (X t w - X 0 w) * (Y t w - Y 0 w)`, derives the
  synchronised stages and the true stopped stage products internally, and
  returns a measurable nonnegative sequence equal a.s. to the exact compact
  supremum of the **original** reps' cross qvar on that same `T, n` grid,
  together with its convergence in probability along the full sequence. No
  global predictability premise, no assumed true product and no extra
  hypothesis is added. The intended `Ito_Multi_Covariation` and the downstream
  `Ito_S2_Vector` passed one Isabelle2025-2 IC2 check together on the guarded
  server `ito_md7` (`--command-timeout 10`, `ok 147751ms`, terminal) with zero
  diagnostics and zero admissions in both files. Windows guard log for this
  batch: `/tmp/ito-md7-guard.log` (the older
  `/tmp/md7a_stage_server_watch.log` is stale and must not be read as the
  current guard).
- [x] Independent vector-bound export audit for the released `fdc6ce0` source,
  which the earlier host-memory guard had prevented: `thys/Ito_S2_Vector.thy`
  is byte identical to `fdc6ce0` (empty diff), and the exported
  `Ito_S2_Vector.ito_orthogonal_drivers.ito_vec_integral_process_prefix_S2`
  still reads exactly `J \<in> ito_S2v_space u` plus
  `ito_S2v_moment M u J \<le> 4 * (\<Sum>i\<in>S. \<Sum>c\<in>Basis. \<integral>\<^sup>L
  (ito_horizon.bracket_energy M F (A i) u) ...)`, under only `finite S`,
  `0 \<le> u`, the per-column own-clock energy, compact adaptedness, a.s.
  compact continuity, prefix-class membership and the coordinate equation: no
  driver-count factor and no identity for `ito_S2v_sup`. This recheck also
  supplied the diagnostics and admissions the blocked lane could not query
  (zero errors, zero `sorry`/`oops`).
- [ ] Isabelle2026 release gate for the local cross-qvar: pending. The closed
  gate above covers source through `fdc6ce0` only; this integration is newer
  and no 2026 rebuild was run in this batch.

## MD.7 weighted cross-qvar checkpoint

- [x] The weighted-pair polarization seam, integrated verbatim from the
  independently replayed 136 ASCII lines at theory level in
  `thys/Ito_Multi_Formula.thy`: immediately after the `end` of the
  `ito_horizon` context (now line 647) and before
  `lemma (in prob_space) L2_tendsto_AE_refine`, i.e. directly after the
  weighted block and its `capped_dyadic_weighted_qvar_cong_horizon`. The block
  consists of the global, type-general definition `ito_weighted_cross_qvar
  J K T G n t w = (wqvar(J+K) - wqvar(J-K)) / 4` with the **same** `T`, `n`,
  `G`, `t`, `w` in both terms; the pure metric helper
  `uniform_limit_diff_div4_zero`; and the theorem
  `filtered_probability_space.ito_weighted_cross_qvar_zero_AE_refine`. The
  latter takes `0 \<le> T`, a strict mono `r`, the two drivers `J, K` with
  brackets `B, D`, the martingale product of `J * K`, and only the weight
  continuity `AE w. continuous_on {0..T} (\<lambda>s. G s w)`; it returns
  `strict_mono q` and a.s. uniform convergence of the polarized weighted sums
  to zero on `{0..T}`. It derives the literal shared clock `B + D` for both
  signs from `ito_driver_sum_diff_shared_bracket`, refines `r` first for the
  sum and then for the difference, transports the first limit with
  `eventually_subseq`, conjoins the two weighted limits with `AE_conj_iff`, and
  cancels the identical signed integrals. No `ito_horizon` premise leaks: the
  theorem is `(in filtered_probability_space)` with `T, r, J, K, B, D, G` all
  explicitly quantified.
- [x] The three accepted algebra lemmas follow the weighted block in
  dependency order, reusing the definition above and adding no second copy of
  it: `ito_weighted_cross_qvar_cells` (cell form with the same `T` and `n`),
  `ito_weighted_cross_qvar_sum` (bilinear expansion over one finite index set
  `S` for both drivers; the same `S` on both sides, and `S = {}` is admitted,
  where both sides are zero), and `ito_weighted_cross_qvar_cong_horizon`
  (transfer along simultaneous pointwise agreement on `{0..T}` with
  `0 \<le> T` and `t \<in> {0..T}`, via the existing
  `capped_dyadic_weighted_qvar_cong_horizon`). The trial scratch replay of the
  definition was not duplicated, and no private helper of the trial lane was
  carried over. Diff over `255669a`: 198 additions (136 replayed seam lines,
  one blank separator, 61 algebra lines), 0 deletions, no new import and no
  `ROOT` change.
- [x] One Isabelle2025-2 IC2 check of `Ito_Multi_Formula` on the guarded server
  `ito_md7` (`--command-timeout 10`, logic `Brownian_Motion`, threads 2):
  terminal `ok 6713ms`, `error (file): 0 found`, `0 sorry/oops`, and the
  entities of the checked document list the definition at line 649 and the
  three algebra lemmas at lines 786, 802 and 831, i.e. the snippet is exactly
  the replayed 136 lines after the weight block. Windows host memory stayed
  between 6.1 and 7.2 GiB available (`/tmp/ito-md7-guard.log`), never near the
  3.5 GiB pause level.
- [ ] Isabelle2026 release gate for the weighted seam: pending; the closed gate
  covers source through `fdc6ce0` only.

## MD.5 finite-prefix vector isometry checkpoint

- [x] `ito_vec_integral_at_prefix_isometry` (stored locale-qualified as
  `ito_orthogonal_drivers.ito_vec_integral_at_prefix_isometry`) with the private
  helper `ito_finite_sum_square_expectation`, integrated verbatim from the
  independent replay in three matching scopes (`context ito_orthogonal_drivers`,
  an anonymous `context begin ... end` holding the private helper, and an inner
  `context` fixing `S`, `u` and `P` for the exported isometry). The private
  helper is hidden (`thm ito_orthogonal_drivers.ito_finite_sum_square_expectation`
  is undefined). Premises are exactly: the locale instance, `finite S`,
  `0 ≤ u`, the per-column energy `case_prod (P i c) ∈ L²` of the *same* fixed
  horizon `u` in each column's own bracket, membership of the actual prefix
  classes `U i c ∈ ito_integral_at M F (X i) (A i) (case_prod (P i c)) u`, and
  the pointwise coordinate sum `J w ∙ c = (∑i∈S. U i c w)`. There is no
  finiteness-of-type premise (`'i` is arbitrary, only `finite S`; `'v` is an
  arbitrary `euclidean_space`), no Brownian/martingale/continuity/adaptation
  hypothesis, and no new import. Off-diagonal terms use
  `ito_integral_at_distinct_drivers_orthogonal(1,2)` at `T = t = u`, the
  diagonal uses `ito_terminal_integral_second_moment`, and the norm is expanded
  in `Basis`. Integrated source passed Isabelle2025-2 IC2 (`ok 2485ms`,
  terminal) with zero diagnostics and zero admissions, and the printed
  signature matches the replay.
- [x] Read-only preparation for the eventual `ito_vec_integral_process_prefix_S2`
  in `Ito_S2_Vector`: `Ito_Multi_Covariation` is not in that theory's import
  closure and `Ito_S2_Vector` is not in `Ito_Multi_Covariation`'s (41 vs 43
  theories), so the prospective `imports Ito_Multi_Covariation` is acyclic and
  `ROOT` already orders `Ito_Multi_Covariation` (line 45) before
  `Ito_S2_Vector` (line 49). `Ito_Process` and therefore `doob/Doob_Inequality`
  are already in `Ito_S2_Vector`'s closure, so the raw scalar Doob API
  (`doob_maximal_inequality`, `doob_maximal_inequality'`, `maxabs_*`,
  `hits_*`) is visible there; `Ville_Inequality` is not. No files were edited
  for this check.
- [x] Generic scalar Doob seam landed in `thys/Ito_Process.thy`: the
  theory-level `lemma (in filtered_probability_space)
  ito_continuous_martingale_maximal` immediately before `context ito_horizon`
  (now line 88). Its premises are `0 \<le> u`, `martingale M F 0 Y`, terminal
  integrability only on the compact (`\<And>t. t \<in> {0..u} \<Longrightarrow> Y t \<in>
  ito_L2_space M`) and a.s. continuity on `{0..u}`; no driver, Brownian,
  adaptedness/predictability, common-clock or stopped-process hypothesis, and
  L² is *weaker* than the previous private proof's global slice premise
  because the proof freezes `Y` after `u`. The conclusion is the original
  private statement in the original order: `D \<in> ito_L2_space M`,
  `\<forall>w. 0 \<le> D w`, a.s. domination on `{0..u}`, a.s. equality with the
  exact compact supremum, and the factor-4 bound at `Y u`. Only the body of the
  private `continuous_martingale_maximal` was replaced, by the replayed
  one-line wrapper `by (rule ito_continuous_martingale_maximal[OF
  horizon_nonnegative Y(1) _ Y(3)]) (use Y(2) in auto)`, so its statement and
  five-fact `obtains` order are unchanged; the exported fact
  `Ito_Process.ito_horizon.continuous_martingale_maximal` still shows exactly
  that signature, and its consumer `ito_grid_sum_maximal_distance` is
  untouched. Inserted text is byte identical to the replayed block (116 ASCII
  lines) and both theories passed one Isabelle2025-2 IC2 check together on
  server `ito_md7` (`ok 75112ms`, terminal) with zero diagnostics and zero
  admissions.
- [x] Isabelle2026 release gate for the vector isometry: closed as part of the
  `fdc6ce0` session build (see "Isabelle2026 release gate: closed").
- [x] Vector Doob seam landed in `thys/Ito_S2_Vector.thy`: the theory-level
  `lemma (in ito_orthogonal_drivers) ito_vec_integral_process_prefix_S2` after
  the `filtered_probability_space` context (exported as
  `ito_orthogonal_drivers.ito_vec_integral_process_prefix_S2`), in the shared
  own-clock context `finite S`, `0 \<le> u`, and per-column energy
  `case_prod (P i c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)`.
  Its premises are only compact adaptedness `adapted_on {0..u}`, a.s. compact
  continuity, prefix-class membership `I i c t \<in> ito_integral_at ... t` for
  `t \<in> {0..u}`, and the coordinate equation
  `J t w \<bullet> c = (\<Sum>i\<in>S. I i c t w)`; `S = {}` is admitted. It concludes
  `J \<in> ito_S2v_space u` and `ito_S2v_moment M u J \<le> 4 * (\<Sum>i\<in>S.
  \<Sum>c\<in>Basis. \<integral>\<^sup>L (ito_horizon.bracket_energy M F (A i) u) ...)`, i.e.
  exactly four times the own-clock column energies, with no further
  driver-count factor and no identity for `ito_S2v_sup` (only the scalar
  per-coordinate supremum is identified, a.s.). Proof shape: freeze each
  component at the horizon (`\<lambda>t. I i c (min t u)`), obtain martingale and
  global slices from `ito_integral_process_martingale`, coordinate sums from
  `martingale_sum`, the new scalar `ito_continuous_martingale_maximal` per
  coordinate, transfer with `ito_S2_spaceI_bound` and `ito_S2_sup_eq_SUP_AE`,
  then `norm_sq_Basis` and `ito_vec_integral_at_prefix_isometry` at `u`. The
  file gains the direct import `Ito_Multi_Covariation`; this is acyclic (that
  theory's import closure has 18 theories and excludes `Ito_S2_Vector`), and
  the import-only check passed `ok 12835ms`. The 242-line insertion is byte
  identical to a block replayed as one REPL step from the theory-level anchor
  (zero errors, 0.7 s); the integrated IC2 check on server `ito_md7`
  (`--command-timeout 10`) then passed terminally, `ok 2578ms` per
  `/tmp/ito-md7-server.log`. The text contains no `sorry`/`oops`/sledgehammer
  and declares no new constants besides the one lemma; diagnostics and
  admissions were not re-queried because the server was immediately afterwards
  stopped by the Windows host memory guard (`Stopping ito_md7: Windows host
  memory guard`) with no check running.
- [x] Isabelle2026 release gate for the vector Doob bound: closed as part of
  the `fdc6ce0` session build (see "Isabelle2026 release gate: closed").

## MD.7 Volterra prefix estimate checkpoint

- [x] `brownian_horizon.brownian_sq_energy_estimate` (file 01 of the accepted
  Volterra replay) landed in `thys/Ito_S2_Vector.thy` as a
  `context brownian_horizon ... end` block at theory level, immediately after
  the `filtered_probability_space` context and before the prefix-isometry
  `context ito_orthogonal_drivers` (lines 530-630, 103 additions including one
  separator line). All three companion facts it consumes,
  `ito_S2v_sup_L2`, `ito_S2v_value_le` and `ito_S2v_expectation_le`, are earlier
  in the same file, so the required placement is after them and not at the
  earlier `ito_S2v_space` anchor. The lemma keeps the explicit `0 \<le> L`
  premise (unlike the Picard wrapper, which reads it from the locale) and
  exports exactly the replayed three conclusions: per-column
  `case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)`,
  the a.s. compact bound `|H c t w| \<le> L * ito_S2v_sup u G w`, and
  `(\<Sum>c\<in>Basis. \<integral> ...) \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)`.
- [x] `brownian_md_energy_estimate` in `thys/Ito_Picard_Vector.thy` keeps its
  statement byte for byte (same fixes, same locale-supplied `L`, same three
  conclusions in the same order) and only its body was replaced, by the
  replayed one-line-wrapper style proof: derive
  `brownian_horizon W F T` from the locale axioms, apply
  `brownian_horizon.brownian_sq_energy_estimate` with
  `constants_nonnegative(1)`, then discharge the three conclusions with
  `r(1)`, `r(2)`, `r(3)`. The 75-line proof body between `proof -` and
  `qed` is reduced to the 10-line wrapper (diff hunk `-869,75 +869,10`), and
  the scratch wrapper lemma
  `brownian_md_energy_estimate_from_horizon` is **not** added: `thm
  brownian_picard_md.brownian_md_energy_estimate_from_horizon` reports
  `Undefined fact`, while the exported unit signature is unchanged and still
  reads `\<And>c. c \<in> Basis \<Longrightarrow> ...` for all three parts.
- [x] The three multi-driver facts landed as one new subsection at the end of
  `thys/Ito_Picard_Vector.thy` (line 1501 onward), each in its own
  `context relative_multi_brownian` block at the same qualified scope used by
  the accepted replay, in dependency order:
  `relative_multi_brownian.brownian_sq_energy_estimate_multi` (line 1506),
  `relative_multi_brownian.brownian_predictable_drift_moment_multi`
  (line 1564), and the target
  `relative_multi_brownian.brownian_multi_picard_md_diff_prefix_volterra`
  (line 1597). The target keeps the supplied witnesses `I` with their
  adaptedness, a.s. continuity and prefix-class premises, the drift/column
  dominance bounds in `Lb` and `Lc`, and the coordinate equation; it concludes
  `R \<in> ito_S2v_space u` and
  `ito_S2v_moment M u R \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>S. (Lc i)^2)) *
  (LINT s:{0..u}|lborel. ito_S2v_moment M s G)`. The coefficient is exactly
  `2 * (u * Lb\<^sup>2 + 4 * (\<Sum>i\<in>S. (Lc i)\<^sup>2))`, with no extra
  driver-count factor, no premise that the output `R` already carries vector
  S\<^sup>2 membership, no existence premise and no `finite S` premise
  (`'i` is finite by type, so
  `S = {}` is admitted). Printed with `thm` from a REPL at the end of the
  checked document; the scratch signature file 06 matches.
- [x] One Isabelle2025-2 IC2 check over `Ito_S2_Vector` and
  `Ito_Picard_Vector` together on the guarded server `ito_md7`
  (`--command-timeout 10`): terminal `ok 19468ms` for both theories, `error
  (file): 0 found` and `0 sorry/oops` in each. The only source changes are the
  01 block, the 02 body replacement and the 03-05 subsection; no new import,
  no `ROOT` change, no `axiomatization`, no private reshaping of the existing
  Picard material. Windows host memory stayed between 6.7 and 7.3 GiB
  available (`/tmp/ito-md7-guard.log`), never near the 3.5 GiB pause level, and
  the server was left `state=ready` with no owned REPLs.
- [ ] Isabelle2026 release gate for the Volterra prefix estimate: pending; the
  closed gate covers source through `fdc6ce0` only.

## MD.5 multi-driver Picard witness checkpoint

- [x] The 240-line ASCII Picard witness block accepted by the proof lane
  `6d9a1fa6` (`md5_multi_step_01_verified.thy`, sha256
  `2786e79d...226d0d0`, byte identical to the fenced block in that lane's
  output) is integrated verbatim at theory level in
  `thys/Ito_Picard_Vector.thy`, after the last `context relative_multi_brownian`
  `end` (line 1911) and before the final theory `end`, under a one-line
  `subsection` heading. The diff over `a14b295` is 243 additions and 0
  deletions in a single hunk, with no import, no `ROOT` change, no edit to any
  other theory and no raw syntax Unicode (0 non-ASCII bytes in the insertion;
  the whole file still has 0 `sorry`/`oops`/`axiomatization`/`sledgehammer`).
- [x] Declaration scope is exactly the bounded witness batch, with no
  self-map or solution claim: `brownian_multi_picard_md` (line 1915) is a
  `relative_multi_brownian` extension fixing a finite driver family `W`, the
  per-driver diffusion `\<sigma> i`, Lipschitz/growth data `Lb, Kb, K\<sigma>`,
  and per-driver column constants `Lc i`; `brownian_multi_picard_md_rep Y U`
  (line 1934) is the single relation; `_repE` (line 1943) is its definitional
  eliminator; `_rep_exists` (line 2054) produces `U` for arbitrary
  `Y \<in> ito_S2v_space T`. There is no step map, fixed-point, contraction,
  iterate or `ito_strong_solution_md` assertion, and
  `thm brownian_multi_picard_md.brownian_multi_picard_md_step` is
  `Undefined fact`.
- [x] Hypothesis audit: the locale assumptions are `horizon_nonnegative`,
  `initial_measurable`, `initial_L2`, `time_borel_drift`,
  `time_borel_diffusion` (per driver), `drift_lipschitz`, `drift_growth`,
  `column_lipschitz` (per driver, constant `Lc i`), `column_growth` (aggregate
  over the whole finite family: `(\<Sum>i\<in>UNIV. (norm (\<sigma> i t x))^2) \<le>
  K\<sigma>^2 * (1 + norm x)^2`), and
  `constants_nonnegative` (`0 \<le> Lb`, `0 \<le> Kb`, `0 \<le> K\<sigma>`,
  `0 \<le> Lc i`). `thm` probes print the per-driver column Lipschitz and the
  aggregate column growth with the locale predicate as their only premise, and
  `initial_L2` as `integrable M (\<lambda>w. (norm (\<xi> w))^2)`. `_rep_exists`
  needs only `horizon_nonnegative`, the time-Borel/Lipschitz/growth bounds and
  the nonnegativity constants; `initial_measurable` and `initial_L2` are
  present for the later S\<^sup>2/iteration batch and are not used here.
- [x] Witness shape: `_repE` returns actual scalar processes, not per-time
  facts - `B c` predictable per `c \<in> Basis`, and for every driver
  `i` and `c \<in> Basis` a pair of processes `P i c`, `J i c` with
  `ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T
  (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)` - together with the
  vector-sum equation for `U` and its coordinate form
  `U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w +
  (\<Sum>i\<in>UNIV. J i c t w)`. The relation is indexed by `UNIV` throughout, the
  per-component horizon/energy facts are reused separately, and the partial
  projections used to build `B`, `P` are pointwise truncations of `Y` on
  `{0..T}`.
- [x] One Isabelle2025-2 IC2 check of `Ito_Picard_Vector` on the guarded
  server `ito_md7` (`--command-timeout 10`): terminal `ok 2878ms`, `error
  (file): 0 found`, `0 sorry/oops`; the checked document's entities list the
  new helpers from line 1974 and `brownian_multi_picard_md_rep_exists` at
  line 2054. Signature probe from a short-lived REPL at the end of the checked
  document (removed afterwards, the other lane's `md7_weighted_same_01` REPL
  and `Ito_Multi_Formula` were not touched) printed `_rep_exists` as
  `locale \<Longrightarrow> Y \<in> ito_S2v_space T \<Longrightarrow> (\<And>U. rep Y U \<Longrightarrow> thesis)
  \<Longrightarrow> thesis` and `_repE` with the five witness facts above.
  Windows host memory stayed at 6.1-6.7 GiB available
  (`/tmp/ito-md7-guard.log`), never near the 3.5 GiB pause level, and the
  server was left `state=ready` with no owned REPLs.
- [ ] Isabelle2026 release gate for the multi-driver Picard witness batch:
  pending; the closed gate covers source through `fdc6ce0` only.

## MD.5 multi-driver Picard self-map checkpoint

- [x] The 198-line ASCII self-map block accepted by proof lane `7f710b8b`
  (`md5_multi_selfmap_01_verified.thy`, sha256
  `1ddca572...81b3920b`, byte identical to the fenced block in that lane's
  output) is integrated verbatim **inside** the committed
  `brownian_multi_picard_md` locale, immediately after the `_rep_exists` `qed`
  (line 2152) and before the locale `end`, starting at line 2154. The diff over
  `3bcef19` is 199 additions and 0 deletions in a single end-of-locale hunk
  (198 block lines plus one separator blank), with no import, no `ROOT` change,
  no edit to any other theory, 0 non-ASCII bytes in the insertion, and still
  0 `sorry`/`oops`/`axiomatization`/`sledgehammer` in the file.
- [x] Closure and choice: `brownian_multi_picard_md_rep_S2` (line 2163) turns
  `Y \<in> ito_S2v_space T` plus `brownian_multi_picard_md_rep Y U` into
  `U \<in> ito_S2v_space T`, closing the drift term through
  `multi_input_bound`/`multi_growth_dominator`/`brownian_predictable_drift_moment_multi`,
  the diffusion term through `ito_sde_integral_witnessD` per driver and
  `orthogonal.ito_vec_integral_process_prefix_S2` at `S = UNIV`, `u = T`, and
  the initial term through `initial_measurable`/`initial_L2` and `ito_S2_const`.
  `brownian_multi_picard_md_step Y` (line 2276) is the Hilbert choice
  `SOME U. brownian_multi_picard_md_rep Y U` (printed `_step_def`), and
  `brownian_multi_picard_md_step` (line 2279) proves exactly the two facts
  `rep Y (step Y)` and `step Y \<in> ito_S2v_space T` for `Y \<in> ito_S2v_space T`.
  `multi_ito_S2_add` (line 2154) is the locale-local scalar S\<^sup>2 addition
  helper, named distinctly from the unit locale's local `ito_S2_add`.
- [x] Pointwise initialization and zero horizon:
  `brownian_multi_picard_md_rep_initial` (line 2292) proves `U 0 w = \<xi> w`
  for every horizon from the witness facts `J i c 0 = 0` and the drift prefix
  at `0`, and `brownian_multi_picard_md_rep_zero_horizon` (line 2321) proves
  `T = 0 \<Longrightarrow> 0 \<le> t \<Longrightarrow> U t w = \<xi> w` using `J i c t = J i c T`
  and `min t T = 0`. Both are coordinatewise `euclidean_representation`
  consequences of the retained pointwise coordinate equation.
- [x] No stronger growth assumptions and no premature claims: the added facts
  assume only the locale instance, `Y \<in> ito_S2v_space T`, the relation, and
  `T = 0`/`0 \<le> t` for the zero-horizon statement. There is no representative
  equivalence or uniqueness, no rep-difference bound, no iterate or contraction
  statement, and no public-SDE conclusion in this batch. The legacy unit
  interface is untouched because the whole change is one additive hunk at the
  end of `Ito_Picard_Vector`: `brownian_picard_md`, `ito_strong_solution_md_on`
  and `brownian_md_energy_estimate` are byte identical to `3bcef19`.
- [x] One Isabelle2025-2 IC2 check of `Ito_Picard_Vector` on the guarded server
  `ito_md7` (`--command-timeout 10`): terminal `ok 2651ms`, `error (file):
  0 found`, `0 sorry/oops`; the checked document's entities list
  `multi_ito_S2_add` (2154), `brownian_multi_picard_md_rep_S2` (2163), the
  `brownian_multi_picard_md_step` definition and lemma (2276, 2279),
  `brownian_multi_picard_md_rep_initial` (2292) and
  `brownian_multi_picard_md_rep_zero_horizon` (2321). A short-lived REPL at the
  locale end printed the exports (two conclusions for `_step`, membership for
  `_rep_S2`, the two initialization statements) and `_step_def`, then was
  removed. Windows host memory stayed at 6.3-6.9 GiB available
  (`/tmp/ito-md7-guard.log`), never near the 3.5 GiB pause level; the server was
  left `state=ready` with no REPLs.
- [ ] Isabelle2026 release gate for the self-map closure: pending; the closed
  gate covers source through `fdc6ce0` only.

## MD.7 weighted same-driver and distinct-driver checkpoint

- [x] Three accepted ASCII blocks are integrated verbatim into
  `thys/Ito_Multi_Formula.thy` from the two released proof lanes, with the
  whole diff over `f3b8eb7` being 462 additions and 0 deletions in three
  additive hunks (at old lines 694, 998 and 1007): the global helper
  `uniform_limit_diff_div4` (57 lines, from `/tmp/md7_w01_ALL_ACCEPTED.thy`,
  lane `9388b4fc`) directly after `uniform_limit_diff_div4_zero` (now line
  695); the `context ito_horizon ... end` block (314 lines, same file) after
  `set_integral_polarization`, carrying `weighted_qvar_signed_AE_refine`
  (line 1060) and `ito_integral_weighted_cross_qvar_AE_refine` (line 1132);
  and the 88-line theory-level lemma
  `(in ito_orthogonal_drivers) ito_integral_weighted_cross_qvar_distinct_AE_refine`
  (line 1381, `/tmp/md7_weighted_dist_01_snippet.thy`, lane `a79fc491`) after
  `continuous_on_path_weight` and before the finite-horizon multivariate Itô
  subsection (now line 1470). The lane header comments were not copied, all
  three inserted blocks are byte identical to their accepted files, contain no
  non-ASCII bytes and no `sorry`/`oops`/`axiomatization`/`sledgehammer`, and no
  other source file, import or `ROOT` entry was touched.
- [x] `uniform_limit_diff_div4` is the general unequal-limit form
  `uniform_limit I a l` and `uniform_limit I b m` imply uniform convergence of
  `(a j t - b j t)/4` to `(l t - m t)/4`, with no further hypothesis. The
  signed helper `ito_horizon.weighted_qvar_signed_AE_refine` takes one supplied
  strict-monotone `r`, predictability of `H`, its bracket energy, the prefix
  classes of the supplied `J`, and only a.s. path continuity of `J` and of the
  weight `G`; it refines `r` once and returns integrability of
  `G * H^2` as well as uniform convergence of `capped_dyadic_weighted_qvar J T G`
  to the integral of `G * H^2`, both against the **original** driver's clock
  `bracket_kernel M A T w`. The main same-driver theorem
  `ito_horizon.ito_integral_weighted_cross_qvar_AE_refine` takes separate
  energies for `H1` and `H2` in that one clock, the corresponding prefix
  classes and a.s. continuities, refines `r` once (internally `q1` then `q2`
  with `eventually_subseq`), and concludes integrability of `G * H1 * H2` and
  uniform convergence of `ito_weighted_cross_qvar J1 J2 T G (r (q j))` to the
  integral of `G * H1 * H2` under the original clock.
- [x] The distinct-driver lemma keeps the two drivers' energies separate,
  `H1 \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)` and
  `H2 \<in> ito_L2_space (ito_horizon.bracket_energy M F (A j) T)`, with prefix
  classes against `X i`/`A i` and `X j`/`A j`, the side condition `i \<noteq> j`,
  `0 \<le> T`, and only a.s. continuity of `J`, `K` and `G`; it refines the
  supplied `r` once and concludes that `ito_weighted_cross_qvar J K T G (r (q d))`
  tends to **zero** uniformly on `{0..T}`. Neither the signed helper, the
  same-driver theorem nor the distinct lemma assumes adaptedness or freezing of
  the supplied representatives. For provenance: the distinct proof applies
  `ito_integral_process_progressive_exists` together with
  `ito_integral_process_bracket` directly, because the bundled
  `ito_integral_process_bracket_exists` does not export the chosen version's
  a.s. path continuity that `ito_integral_process_unique` needs; the
  normalization is unchanged.
- [x] One Isabelle2025-2 IC2 check of `Ito_Multi_Formula` on the guarded server
  `ito_md7` (`--command-timeout 10`): terminal `ok 6882ms`, `error (file):
  0 found`, `0 sorry/oops`; the checked document's entities list
  `uniform_limit_diff_div4` (695), `weighted_qvar_signed_AE_refine` (1060),
  `ito_integral_weighted_cross_qvar_AE_refine` (1132) and the distinct lemma
  (1381). A short-lived REPL at the end of the checked document printed all
  four exported signatures - the original-clock `set_integrable`/`uniform_limit`
  conclusions, the two separate-energy premises with `i \<noteq> j`, and the
  zero limit - then was removed. Windows host memory stayed at 6.3-6.9 GiB
  available (`/tmp/ito-md7-guard.log`), never near the 3.5 GiB pause level, and
  the server was left `state=ready` with no REPLs.
- [ ] Isabelle2026 release gate for the weighted pair: pending; the closed gate
  covers source through `fdc6ce0` only.

## MD.5 rep-difference prefix Volterra checkpoint

- [x] The two accepted proof texts from lane `22d511a1` are integrated in order
  inside `brownian_multi_picard_md` in `thys/Ito_Picard_Vector.thy`, after the
  `_rep_zero_horizon` `qed` (line 2351) and before the locale `end`:
  `brownian_multi_picard_md_rep_diff_prefix_volterra` (289 lines,
  `/tmp/md5_main_lemma.txt`, sha256 `cebc3636...3b03`) now at line 2353, then
  `brownian_multi_picard_md_step_diff_prefix_volterra` (23 lines,
  `/tmp/md5_step_corollary.txt`, sha256 `66970066...bf6d`) now at line 2643.
  The diff over `6140485` is 314 additions and 0 deletions in one hunk at line
  2352 (the 312 text lines plus two separator blanks); both blocks are byte
  identical to the accepted files, ASCII only, with no
  `sorry`/`oops`/`axiomatization`/`sledgehammer`, and no other theory, import
  or `ROOT` entry was touched.
- [x] Statement audit. The wrapper takes exactly `Y, Z \<in> ito_S2v_space T`,
  `brownian_multi_picard_md_rep Y U`, `brownian_multi_picard_md_rep Z V` and
  `u \<in> {0..T}`, and concludes `(\<lambda>t w. U t w - V t w) \<in> ito_S2v_space u`
  together with
  `ito_S2v_moment M u (\<lambda>t w. U t w - V t w) \<le>
  2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) *
  (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))`.
  The witnesses `U` and `V` are the actual rep outputs, the coefficient is the
  exact `2 * (u * Lb^2 + 4 * sum (Lc i)^2)`, there is no driver-count factor,
  no output vector-S\<^sup>2 membership premise (membership is concluded), and the prefix is
  preserved (`u`, not `T`). Proof shape: destroy both reps with `_repE` into
  drift/diffusion/integral witnesses, form the coefficient differences
  `B - E`, `P - Q`, `J - K`, derive the per-column drift and per-driver column
  Lipschitz bounds from `drift_lipschitz` / `column_lipschitz` on the input
  difference `Y - Z`, obtain scalar path integrability of the drift
  coordinates from predictability and the compact bound via
  `ito_predictable_drift_prefix` rather than from any vector-S\<^sup>2
  membership of `U`/`V` (which would be circular), split the coordinate
  equation with `set_integral_diff` and `ito_integral_at_input_linear` at
  `1`/`-1`, and finally instantiate the committed
  `brownian_multi_picard_md_diff_prefix_volterra` at `S = UNIV`. The landed
  `_rep_S2` is used only for the raw `adapted_on {0..T}` fact on the vector
  difference.
- [x] Corollary audit. `brownian_multi_picard_md_step_diff_prefix_volterra`
  applies `brownian_multi_picard_md_step(1)` to `Y` and `Z` and then the
  wrapper, keeping the same exact coefficient on `step Y - step Z` under only
  `Y, Z \<in> ito_S2v_space T` and `u \<in> {0..T}`. Neither lemma adds
  assumptions beyond the committed locale, and neither claims a contraction,
  a fixed point, an iterate or existence/uniqueness; no new definitions are
  introduced.
- [x] Anchor/environment note: the proof lane could not create a REPL at
  `Ito_Picard_Vector.thy:2351/2352` because the resident document carried an
  unconsolidated node there, and therefore replayed at the earlier equivalent
  locale level (`:2290`, after `brownian_multi_picard_md_step`). This
  integration's **fresh actual-disk** IC2 check re-executed the whole file and
  now provides the missing source-level verification: a REPL created at the
  real locale end (`:2667`, after the insertion) works and prints both
  exported signatures. The earlier anchor refusal is therefore resolved for
  this file by the check, not by any restart.
- [x] One Isabelle2025-2 IC2 check of `Ito_Picard_Vector` on the guarded server
  `ito_md7` (`--command-timeout 10`): terminal `ok 5939ms`, `error (file):
  0 found`, `0 sorry/oops`; entities list
  `brownian_multi_picard_md_rep_diff_prefix_volterra` at 2353 and
  `brownian_multi_picard_md_step_diff_prefix_volterra` at 2643, and the `thm`
  probe prints the exact coefficient and premises above for both. Windows host
  memory stayed at 8.5-9.4 GiB available (`/tmp/ito-md7-guard.log`), never near
  the 3.5 GiB pause level; the server was left `state=ready` with no owned
  REPLs, and the variation-error lane's `md7_weighted_bv_01` REPL in
  `Ito_Multi_Formula` was not touched.
- [ ] Isabelle2026 release gate for the rep-difference bound: pending; the
  closed gate covers source through `fdc6ce0` only.

## MD.5 iterate limit and compact-AE fixedness checkpoint

- [x] The accepted proof text from lane `402e8df9` is integrated inside
  `brownian_multi_picard_md` in `thys/Ito_Picard_Vector.thy`, after the
  `_iterate_zero_horizon` `qed` and before the locale `end`:
  `brownian_multi_picard_md_iterate_limit` at line 2783,
  `brownian_multi_picard_md_step_diff_prefix_sup` at line 2815 and
  `brownian_multi_picard_md_iterate_limit_fixed` at line 2845. The diff over
  `3de79cc` is 111 additions and 0 deletions in one hunk at line 2782, byte
  identical (md5 `df1b7bf3...58a3d5`) to the accepted checkpoint
  `/tmp/md5_unit2_accepted.txt` (sha256 `93dde79d...719b6a`), ASCII only, with
  no `sorry`/`oops`/`axiomatization`/`sledgehammer`, no new definitions, and no
  other theory, import or `ROOT` entry touched.
- [x] Statement audit. The first lemma has no premises and `obtains Z` with
  `Z \<in> ito_S2v_space T` and
  `(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. iterate n t w - Z t w)) \<longlonglongrightarrow> 0`,
  i.e. actual S\<^sup>2v convergence in the `ito_S2v_moment` at `T` and not a
  per-time limit. The second takes exactly `Y, Z \<in> ito_S2v_space T` and
  concludes
  `ito_S2v_moment M T (\<lambda>t w. step Y t w - step Z t w) \<le>
  2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * T *
  ito_S2v_moment M T (\<lambda>t w. Y t w - Z t w)`,
  the terminal `C*T` form of the committed prefix estimate with the same exact
  coefficient and no smallness side condition. The third takes only
  `Z \<in> ito_S2v_space T` plus that S\<^sup>2v limit and concludes
  `AE w in M. \<forall>t\<in>{0..T}. step Z t w = Z t w`, the compact-AE fixed-point
  equation, established by `tendsto_sandwich` on `?Y (Suc n) = step (?Y n)`,
  `LIMSEQ_Suc` and `ito_S2v_limit_unique` with `step Z` membership from
  `brownian_multi_picard_md_step(2)`. No lemma asserts a literal equality of
  `Z` with a constructed process, a representative or that equation at a
  single time, and none introduces a contraction, uniqueness, iterate
  existence or public solution packaging.
- [x] One Isabelle2025-2 IC2 check of the actual on-disk source on the guarded
  server `ito_md7` (`--command-timeout 10`, `threads=2`, parent
  `Brownian_Motion`): terminal `ok 1486ms`, `error (file): 0 found`,
  `0 sorry/oops`, and entities list the three lemmas at 2783/2815/2845, so the
  loaded document carries the new commands. Windows host memory was 7.7-8.0 GiB
  available throughout (`/tmp/ito-md7-guard.log`), never near the 3.5 GiB pause
  level; the server was left `state=ready`.
- [ ] Still open in this unit: the public forward packaging
  (`brownian_multi_strong_solution_md_on_S2_exists` with `U = step Z` and
  `brownian_multi_picard_md_repE`), S\<^sup>2v uniqueness, and the Isabelle2026
  release gate, which stays closed only for source through `fdc6ce0`.

## Isabelle2026 release gate: closed

One real Isabelle2026 session build (never `-n`, which in Isabelle means "take
existing session build databases", not a dry run) on 2026-12-08, with no dev
server, REPL, `poly` or `java` process running and the Ito tree clean at
`fdc6ce0`:

```sh
/home/cplaursen/fv/toolchains/isabelle/Isabelle2026/bin/isabelle build \
  -b -j 1 -o threads=2 \
  -d ~/fv/toolchains/afp-2026/thys/Kolmogorov_Chentsov \
  -d ~/Documents/Isabelle/Brownian_Motion \
  -d ~/fv/toolchains/afp-2026/thys/Martingales \
  -d ~/fv/toolchains/afp-2026/thys/Ergodic_Theory \
  -d ~/fv/toolchains/afp-2026/thys/Lp \
  -D ~/Documents/Isabelle/Ito_Integral
```

- Toolchain: `Isabelle2026`; AFP `afp-2026` at `795031ba`; parent
  `Brownian_Motion` at `c3377e7`; prover hook
  `ML_OPTIONS="--minheap 500 --enablegcsharing"` (still no `--maxheap`).
- Verdict: `Finished Ito_Integral (0:04:09 elapsed time, 0:07:23 cpu time,
  factor 1.78)`, `0:04:19 elapsed` in total, with no `FAILED` and no
  `Unfinished session(s)` line, and a fresh
  `heaps/polyml-5.9.2_x86_64_32-linux/Ito_Integral` (77.6 MB) plus its `.db`.
  No heap for this session existed under Isabelle2026 before this run, so all of
  `ROOT` was processed against the release toolchain.
- `isabelle build_log -H Error Ito_Integral`, `-H SORRY` and `-H Legacy` are all
  empty: zero errors, zero admissions, zero legacy markup.
- Warnings are the library's long-standing hygiene classes only (1748 lines
  under `thys/`: `Ignoring duplicate rewrite rule` 859, `Rule already declared
  as unsafe introduction (intro)` 770, `Introduced fixed type variable(s)` 34,
  `Unification bound exceeded` 14, `Metis` 8), spread over `Ito_Examples`,
  `Ito_Covariation`, `Ito_Formula` and the rest; none names the new qvar or Doob
  facts.
- Host-memory guard: Windows `FreePhysicalMemory` sampled every 10 s;
  `15575 MiB` immediately before launch, minimum `6797 MiB` during the build,
  never below the `4608 MiB` warning level, so the `3072 MiB` interrupt never
  fired. Logs: `/tmp/md7a_release_2026_retry.log` and
  `/tmp/md7a_release_2026_retry_mem.log`; the earlier failure log
  `/tmp/md7a_release_2026.log` is untouched.
- Scope: this closes the 2026 gate for the source verified at `fdc6ce0` — MD.7a,
  the MD.7 stopped/common-past stages, the shared bracket, the §2 local product,
  the finite-qvar preparation, and the MD.5 vector isometry and vector Doob
  bound. It does not claim completion of the MD.7 or MD.5 milestones
  themselves. The REPL-accepted local-qvar artifacts are not part of this build
  because they are not integrated, and the weighted cross-qvar draft remains
  unverified and offline.
