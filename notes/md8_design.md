# MD.8: d-dim Wiener space and shift, d-dim fresh model, d-dim strong Markov

Design only (no prover runs). Written against Ito_Integral at the `cc20dbb` state
(the scratch `Scratch_Multi_Future.thy` is being proof-filled), Brownian_Motion
`Wiener_Shift.thy`, and Isabelle-SdL `PLAN.md` (MD.8, MS.5, PaperLib refs). All
statements are Isar sketches. **No one-driver statement changes.**

## 0. What MS.5 consumes (SdL usage audit)

Scalar Ito API that SdL uses today, and the multi-driver analogue MS.5 needs:

| SdL use (file) | scalar Ito fact | multi analogue | status |
|---|---|---|---|
| `SdL_SDE_Kernel_MD` | `ito_lsde_param_flow_md_exists_natural` | `ito_lsde_param_flow_multi_md_exists_natural` | exists |
| `SdL_SDE_Kernel_MD`, `_Measurable_MD`, `_Ville_MD` (27 uses) | `ito_natural_future`, `subalgebra_ito_natural_future` | `multi_natural_future`, `subalgebra_multi_natural_future` | scratch (MD.7) |
| `SdL_SDE_Kernel_MD` | `pflow_left_natural_future_measurable` | `natural_kernel_multi_md_data(5)` | scratch |
| `SdL_SDE_Ville_MD` | `natural_kernel_md_data`, `pflow_cross_natural_measurable`, `ito_lsde_param_flow_md_good_AE`, `ville_natural_kernel_md_random` | `natural_kernel_multi_md_data`, `pflow_cross_multi_natural_measurable`, `ito_lsde_param_flow_multi_md_good_AE`, `ville_natural_kernel_multi_md_random` | scratch |
| `SdL_SDE_Sem_MD` etc. | `ito_lsde_props_md`, `_exist_deterministic`, `_unique` | `ito_lsde_props_multi_md`, `_exist`, `_unique` | exist |
| `SHP_Fresh_Time` | `relative_brownian_motion_ito_augment` | `relative_multi_brownian_ito_augment` | exists |
| `SHP_Fresh_Time` | `prob_space.indep_set_null_augment` | same (generic) | exists |
| `SHP_Fresh_Time.fresh_end_clocked_run` | `interpret ito_strong_markov W (ito_augment M F) τ`; `SM.shift_strong_markov` (θ generic) | **B12** `relative_multi_brownian.multi_shift_strong_markov` | MD.8 |
| `SHP_Fresh_Model` (canonical instance of `sdl_fresh`) | `fresh_model`, `fresh_W`, `fresh_F`, `fresh_shift`, `fresh_drop`, `fresh_draw`, `fresh_relative_brownian_motion`, `fresh_shift_{0,add,drop,joint_measurable,preserving,indep_past}`, `fresh_W_{shift,drop}`, `fresh_drop_{measurable,preserving}`, `fresh_draw_{measurable,uniform,shift,indep_drop}`, `wiener_paths`, `wiener_space`, `unif_stream`, `wiener_shift_def`; SdL-local `fresh_model_generated` | `multi_fresh_*` (**B5–B11**) | MD.8 |

So MD.8 has to supply the following. (1) A multi-driver instance of every
`sdl_fresh` assumption. The SdL-side locale will take
`relative_multi_brownian M F W` in place of `relative_brownian_motion W F`, and
`W_θ` holds for each `i`. (2) The strong Markov step at an optional time of the
augmented filtration. The Kernel/Ville items belong to MD.7 (scratch) and are
listed here only for completeness.

**On the PLAN warning.** The fresh-model strong Markov is the shift form: the
event `{θ_τ ∈ B}` ranges over the joint outcome. `shift_strong_markov` is already
generic in `θ`; it needs only fixed-time independence of `θ s` from `F s`, the
measure preservation, and generation by orbit-right-continuous functions. The
joint ingredient is therefore the fixed-time independence `multi_fresh_shift_indep_past`.
It comes from the scratch's **joint** cylinder theorem `multi_future_indep_past`,
never from coordinatewise facts. So no coordinatewise restart argument enters.
A general (non-canonical) joint restart theorem is Phase C, a stretch goal that
MS.5 does not need.

## Placement and dependencies

- **Phase A**: new `Brownian_Motion/Multi_Wiener_Shift.thy`, which imports
  `Wiener_Shift Euclidean_Brownian_Motion` (for `indep_vars_PiM_finite_family`).
  Register it after `Wiener_Shift` in `Brownian_Motion/ROOT`.
  *Process:* editing Brownian_Motion forces a rebuild of the Ito_Integral and
  SdL heaps. Prototype Phase A in a scratch theory that imports
  `Brownian_Motion.Wiener_Shift` and `Brownian_Motion.Euclidean_Brownian_Motion`
  over the existing Ito parent heap. Move it into Brownian_Motion only at
  integration (one heap rebuild).
- **Phase B**: new `Ito_Integral/thys/Multi_Wiener_Shift_Markov.thy`. It imports
  `Wiener_Shift_Markov`, `Shift_Strong_Markov`, `Ito_Multi_Brownian`,
  `Brownian_Motion.Multi_Wiener_Shift` and **the theory where the scratch's
  sections 1–2 land** (`indep_sets_increments_filtration_gen`, `multi_future_*`,
  `multi_natural_future`). Recommendation: land those two sections in a light
  theory `Ito_Multi_Natural_Freeze` (imports `Ito_Multi_Brownian`,
  `Shift_Strong_Markov`), not in `Ito_Param_Ville_Random`, so that MD.8 does not
  depend on the parametric-flow chain. Register it in ROOT after
  `Ito_Param_Ville_Random` (or directly after the landing theory).
- Hard prerequisite: `relative_multi_brownian.multi_future_indep_past` and
  `Int_stable_multi_future_cylinders` (scratch, statements fixed).

Conventions: `'i::finite`; `X i ≡ process (W i)`; time domain `{0..}`; follow the
`Wiener_Shift_Markov` proofs line by line wherever a unit says "copy".

---

## Phase A — Brownian_Motion/Multi_Wiener_Shift.thy

**A1 (routine; mirrors `wiener_paths`…`space_wiener`)**
```isabelle
definition multi_wiener_paths :: "('i::finite \<Rightarrow> real \<Rightarrow> real) set" where
  "multi_wiener_paths = {w. \<forall>i. w i \<in> wiener_paths}"
definition multi_wiener_space :: "('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener_space = PiM UNIV (\<lambda>_. wiener_space)"
definition multi_wiener :: "('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener = PiM UNIV (\<lambda>_. wiener)"
lemma space_multi_wiener_space: "space multi_wiener_space = multi_wiener_paths"
lemma sets_multi_wiener [simp, measurable_cong]: "sets multi_wiener = sets multi_wiener_space"
lemma space_multi_wiener: "space multi_wiener = multi_wiener_paths"
lemma prob_space_multi_wiener: "prob_space multi_wiener"
lemma multi_wiener_space_coordinate [measurable]:
  "(\<lambda>w. w i t) \<in> borel_measurable multi_wiener_space"
lemma multi_wiener_space_component [measurable]:
  "(\<lambda>w. w i) \<in> multi_wiener_space \<rightarrow>\<^sub>M wiener_space"
lemma measurable_multi_wiener_spaceI:
  assumes "\<And>i. (\<lambda>x. f x i) \<in> N \<rightarrow>\<^sub>M wiener_space"
  shows "f \<in> N \<rightarrow>\<^sub>M multi_wiener_space"
lemma multi_wiener_component_law: "distr multi_wiener wiener_space (\<lambda>w. w i) = wiener"
```
Hints: `space_PiM`, `PiE_UNIV_domain`; `sets_PiM_cong`; `prob_space_PiM` with
`prob_space_wiener`; `measurable_component_singleton`; `measurable_PiM_single'`
(or `measurable_PiM_component_rev`); `product_prob_space.PiM_component`, after
locating the exact name with find-theorems.

**A2 (routine; mirrors `measurable_wiener_eval`)**
```isabelle
lemma measurable_multi_wiener_eval:
  assumes "w \<in> M \<rightarrow>\<^sub>M multi_wiener_space" "f \<in> borel_measurable M" "\<And>x. x \<in> space M \<Longrightarrow> 0 \<le> f x"
  shows "(\<lambda>x. w x i (f x)) \<in> borel_measurable M"
```
Use `measurable_wiener_eval[OF measurable_compose[OF assms(1) multi_wiener_space_component]]`.

**A3 (routine; mirrors `wiener_process`, `wiener_brownian_motion`)**
```isabelle
definition multi_wiener_process :: "'i::finite \<Rightarrow> (real, 'i \<Rightarrow> real \<Rightarrow> real, real) stochastic_process" where
  "multi_wiener_process i = prob_space.process_of multi_wiener borel {0..} (\<lambda>t w. w i t) 0"
lemma shows multi_wiener_process_source: "proc_source (multi_wiener_process i) = multi_wiener"
  and multi_wiener_process_target: "proc_target (multi_wiener_process i) = borel"
  and multi_wiener_process_index: "proc_index (multi_wiener_process i) = {0..}"
  and multi_wiener_process_apply: "0 \<le> t \<Longrightarrow> process (multi_wiener_process i) t w = w i t"
theorem multi_wiener_brownian_motion: "brownian_motion (multi_wiener_process i)"
```
Copy the `fresh_W_borel_brownian_motion` proof with `fst` replaced by `(λw. w i)`
and `distr_fresh_fst` by `multi_wiener_component_law`. Increment independence
uses `indep_vars_distr_iff`; the law uses `distr_distr`; continuity holds pathwise.

**A4 (moderate, joint; the d-dim Wiener increment theorem)**
```isabelle
theorem multi_wiener_indep_increments:
  assumes "set l \<subseteq> {0..}" "sorted l" "2 \<le> length l"
  shows "prob_space.indep_vars multi_wiener (\<lambda>_. borel)
    (\<lambda>(i, k) w. w i (l ! k) - w i (l ! (k - 1))) (UNIV \<times> {1..<length l})"
```
Unfold `multi_wiener_def` and apply `indep_vars_PiM_finite_family` with
`I = UNIV` and `J = {1..<length l}` (both are finite and nonempty), `M = λ_. wiener`
and `X i k v = v (l!k) - v (l!(k-1))`. Each factor is the `ind` step of
`fresh_W_borel_brownian_motion` (from `wiener_bm.indep_increments`). Close the
conclusion's `(λ(i,j). N i j)` by `case_prod`/`indep_vars_cong`.

**A5 (routine; mirrors `wiener_shift_*`)**
```isabelle
definition multi_wiener_shift :: "real \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> real" where
  "multi_wiener_shift s w = (\<lambda>i. wiener_shift s (w i))"
lemma multi_wiener_shift_0 [simp]: "multi_wiener_shift 0 w = w"
lemma multi_wiener_shift_add: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow>
  multi_wiener_shift t (multi_wiener_shift s w) = multi_wiener_shift (s + t) w"
lemma multi_wiener_shift_apply: "w \<in> multi_wiener_paths \<Longrightarrow> 0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow>
  multi_wiener_shift s w i t = w i (s + t) - w i s"
lemma multi_wiener_shift_paths: "w \<in> multi_wiener_paths \<Longrightarrow> multi_wiener_shift s w \<in> multi_wiener_paths"
```

**A6 (routine)**
```isabelle
lemma measurable_multi_wiener_shift_joint:
  "(\<lambda>p. multi_wiener_shift (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_wiener_space \<rightarrow>\<^sub>M multi_wiener_space"
lemma measurable_multi_wiener_shift [measurable]: "multi_wiener_shift s \<in> multi_wiener_space \<rightarrow>\<^sub>M multi_wiener_space"
```
For each `i`, compose `measurable_wiener_shift_joint` with
`(λp. (fst p, snd p i))`, then apply `measurable_multi_wiener_spaceI`. The second
lemma follows as in `measurable_wiener_shift`.

**A7 (moderate)**
```isabelle
theorem multi_wiener_shift_preserving:
  "0 \<le> s \<Longrightarrow> distr multi_wiener multi_wiener_space (multi_wiener_shift s) = multi_wiener"
```
Route 1: a product-of-distr lemma for finite `PiM` with one map applied
coordinatewise. Search with
`find-theorems 'distr (PiM _ _) (PiM _ _) _ = PiM _ _'`; the likely name is
`distr_PiM_finite_prob_space`. Combine it with `wiener_shift_preserving` and
`PiM_cong`. Route 2 (fallback): `measure_eqI_PiM_finite` on rectangles
`PiE UNIV A`. The preimage is
`PiE UNIV (λi. wiener_shift s -\` A i ∩ wiener_paths)`; then apply
`emeasure_distr`, `emeasure_PiM` (finite `UNIV`) and, in each factor,
`emeasure_distr` with `wiener_shift_preserving`.

**A8 (optional, routine)** Bridge to the existing vector locale:
`euclidean_brownian_motion` for `process_of multi_wiener borel {0..} (λt w. χ i. w i t) 0`.
MS.5 does not need it; skip unless it is cheap.

---

## Phase B — Ito_Integral/thys/Multi_Wiener_Shift_Markov.thy

### B1–B3: constructor from jointly independent increments (general; new, but a direct lift)

This is the multi analogue of `borel_brownian_motion ⊆ natural_driver`
(`Ito_Brownian.natural_filtration_increment_independent`). It also serves any
other family with jointly independent increments.

```isabelle
locale multi_borel_brownian_motion = prob_space M
  for M :: "'a measure" +
  fixes W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
  assumes source: "\<And>i. proc_source (W i) = M"
    and component: "\<And>i. borel_brownian_motion (W i)"
    and joint_indep_increments: "\<And>l. set l \<subseteq> {0..} \<Longrightarrow> sorted l \<Longrightarrow> 2 \<le> length l \<Longrightarrow>
      indep_vars (\<lambda>_. borel) (\<lambda>(i, k) w. process (W i) (l ! k) w - process (W i) (l ! (k - 1)) w)
        (UNIV \<times> {1..<length l})"
```
Do **not** declare an `X` abbreviation in this locale. It would clash with
`relative_multi_brownian.X` once the sublocale below exists; write
`process (W i)` instead.

**B1 (routine)** `multi_borel_brownian_motion.multi_natural_filtered:
"filtered_probability_space M (multi_natural_filtration M W)"`. Copy
`multi_past_filtered_probability_space`. The subalgebra step uses measurability
of `process (W i) u` in `M`, which holds through `component` and `source`
(`borel_brownian_motion.coordinate_measurable`).

**B2 (new argument, a lift of `past_cylinder_increment`)**
```isabelle
abbreviation (in multi_borel_brownian_motion) "multi_past_cylinder C \<equiv>
  {w \<in> space M. \<forall>d\<in>C. process (W (fst d)) (fst (snd d)) w \<in> snd (snd d)}"
lemma (in multi_borel_brownian_motion) multi_past_cylinder_increment:
  assumes st: "0 \<le> s" "s \<le> t" and fin: "finite C" and C: "C \<subseteq> UNIV \<times> {0..s} \<times> sets borel"
    and B: "B \<in> sets (vimage_algebra (space M) (\<lambda>w i. process (W i) t w - process (W i) s w) (PiM UNIV (\<lambda>_. borel)))"
  shows "prob (multi_past_cylinder C \<inter> B) = prob (multi_past_cylinder C) * prob B"
```
Follow the scalar proof. Set `us = sorted_list_of_set ((λd. fst (snd d)) ` C)` and
`l = 0 # us @ [s,t]`. Take `inc` from `joint_indep_increments` on
`UNIV × {1..<n+2}`, then group with `indep_var_restrict` into the blocks
`UNIV × {1..n}` (past) and `UNIV × {n+1}` (future). The future vector is
`(λh i. h (i, n+1)) ∘ restrict`; it is measurable
`PiM (UNIV×{n+1}) → PiM UNIV (λ_. borel)` by `measurable_PiM_single'`. Recover
each past increment `X i u - X i 0` by telescoping for each `i`. Transfer the
cylinder with `AE_finite_all`/`AE_all_countable` over `i` of
`init_0` (component). Group sizes are the scalar ones times `UNIV`, and
nothing else changes.

**B3 (moderate; copy `natural_filtration_increment_independent` + `multi_past_component`)**
```isabelle
sublocale multi_borel_brownian_motion \<subseteq> multi_natural:
  relative_multi_brownian M "multi_natural_filtration M W" W
```
- `joint_future`: use the Int-stable generator
  `{multi_past_cylinder C | C. finite C ∧ C ⊆ UNIV × {0..s} × sets borel}`.
  Then apply `indep_set_sigma_sets` and `indep_sets_mono_sets`, exactly as in the
  scalar proof (lines 315–343 of `Ito_Brownian`).
- `component`: `relative_brownian_motion.intro` with `component i`, B1, and
  adaptedness by `sigma_sets.Basic`. Get `independent_future` from
  `joint_future` by monotonicity. The single increment is the vector composed
  with `measurable_component_singleton`; see the `vsub` step in
  `Ito_Multi_Brownian.cross_martingale` for the vimage inclusion.
- `indep_components`: take `joint_indep_increments [s,t]` on `UNIV × {1}` and
  reindex with `indep_vars_compose2`/`indep_vars_cong` through the bijection
  `i ↦ (i,1)`. For `s = t`, all increments are 0 (constants are independent) or
  else `[s,t]` still has length 2. Check that `sorted [s,s]` is fine; it is.

*Optional (ambitious; not needed):* the converse
`relative_multi_brownian M F W ⟹ multi_borel_brownian_motion M W`. It follows
from `indep_sets_increments_filtration_gen` with values in
`PiM UNIV (λ_. borel)` together with `indep_components`, using
`indep_vars` collection over blocks.

### B4: the canonical d-dim simple Markov property (routine copies)

```isabelle
interpretation multi_wiener_mbm: multi_borel_brownian_motion multi_wiener multi_wiener_process
  \<comment> \<open>A3 (+ target borel), A4 via multi_wiener_process_apply\<close>
abbreviation multi_wiener_past :: "real \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener_past \<equiv> multi_natural_filtration multi_wiener multi_wiener_process"
abbreviation multi_wiener_future :: "real \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener_future s \<equiv> sigma multi_wiener_paths (multi_wiener_mbm.multi_natural.multi_future_cylinders s)"
lemma multi_wiener_shift_future_measurable:
  "0 \<le> s \<Longrightarrow> multi_wiener_shift s \<in> multi_wiener_future s \<rightarrow>\<^sub>M multi_wiener_space"
theorem multi_wiener_future_indep_past:
  "0 \<le> s \<Longrightarrow> prob_space.indep_set multi_wiener (sets (multi_wiener_past s)) (sets (multi_wiener_future s))"
theorem multi_wiener_shift_indep_past:
  "0 \<le> s \<Longrightarrow> prob_space.indep_set multi_wiener (sets (multi_wiener_past s))
     (sets (vimage_algebra multi_wiener_paths (multi_wiener_shift s) multi_wiener_space))"
```
Copy `wiener_shift_future_measurable`. Each preimage of the coordinate `(i,t)` is
`multi_future_cylinder s {(i, s+t, B)}`; then use
`measurable_multi_wiener_spaceI` and `measurable_wiener_spaceI` coordinatewise.
`multi_wiener_future_indep_past` is
`multi_wiener_mbm.multi_natural.multi_future_indep_past` plus space rewriting.
The last theorem copies `wiener_shift_indep_past`. The interpretation needs
`'i` to stay polymorphic: annotate as `Euclidean_Brownian_Motion` does.

### B5–B11: the d-dim fresh model (routine copies of `Wiener_Shift_Markov` §§ fresh)

Type abbreviation suggestion:
`type_synonym 'i multi_fresh = "('i \<Rightarrow> real \<Rightarrow> real) \<times> (nat \<Rightarrow> real)"`.

**B5** model:
```isabelle
definition multi_fresh_model :: "('i::finite) multi_fresh measure" where
  "multi_fresh_model = multi_wiener \<Otimes>\<^sub>M unif_stream"
lemma prob_space_multi_fresh_model: "prob_space multi_fresh_model"
lemma space_multi_fresh_model: "space multi_fresh_model = multi_wiener_paths \<times> UNIV"
lemma sets_multi_fresh_model [measurable_cong]: "sets multi_fresh_model = sets (multi_wiener_space \<Otimes>\<^sub>M unif_stream)"
lemma fst_multi_fresh_measurable [measurable]: "fst \<in> multi_fresh_model \<rightarrow>\<^sub>M multi_wiener_space"
lemma snd_multi_fresh_measurable [measurable]: "snd \<in> multi_fresh_model \<rightarrow>\<^sub>M unif_stream"
lemma distr_multi_fresh_fst: "distr multi_fresh_model multi_wiener_space fst = multi_wiener"
```
**B6** maps and process:
```isabelle
definition multi_fresh_shift :: "real \<Rightarrow> 'i::finite multi_fresh \<Rightarrow> 'i multi_fresh" where
  "multi_fresh_shift s \<omega> = (multi_wiener_shift s (fst \<omega>), snd \<omega>)"
definition multi_fresh_drop :: "'i::finite multi_fresh \<Rightarrow> 'i multi_fresh" where
  "multi_fresh_drop \<omega> = (fst \<omega>, \<lambda>n. snd \<omega> (Suc n))"
definition multi_fresh_draw :: "'i::finite multi_fresh \<Rightarrow> real" where
  "multi_fresh_draw \<omega> = snd \<omega> 0"
definition multi_fresh_W :: "'i::finite \<Rightarrow> (real, 'i multi_fresh, real) stochastic_process" where
  "multi_fresh_W i = prob_space.process_of multi_fresh_model borel {0..} (\<lambda>t \<omega>. fst \<omega> i t) 0"
\<comment> \<open>source/target/index/process/apply lemmas as for fresh_W\<close>
lemma multi_fresh_shift_0 [simp], multi_fresh_shift_add, multi_fresh_shift_drop,
  multi_fresh_draw_shift, multi_fresh_W_drop:
  "process (multi_fresh_W i) t (multi_fresh_drop \<omega>) = process (multi_fresh_W i) t \<omega>"
lemma multi_fresh_W_shift: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space multi_fresh_model \<Longrightarrow>
  process (multi_fresh_W i) t (multi_fresh_shift s \<omega>) =
    process (multi_fresh_W i) (s + t) \<omega> - process (multi_fresh_W i) s \<omega>"
```
**B7** Brownian structure:
```isabelle
theorem multi_fresh_W_multi_borel_brownian_motion:
  "multi_borel_brownian_motion multi_fresh_model multi_fresh_W"
definition multi_fresh_F :: "real \<Rightarrow> 'i::finite multi_fresh measure" where
  "multi_fresh_F = multi_natural_filtration multi_fresh_model multi_fresh_W"
theorem multi_fresh_relative_multi_brownian:
  "relative_multi_brownian multi_fresh_model multi_fresh_F multi_fresh_W"
```
`component` is a copy of `fresh_W_borel_brownian_motion` through `λω. fst ω i`
and `multi_wiener_component_law`. Joint increments come from A4 transferred by
`indep_vars_distr_iff[OF prob_space_multi_fresh_model fst_multi_fresh_measurable]`
over `UNIV × {1..<length l}`, using `distr_multi_fresh_fst`. Then
`multi_borel_brownian_motion.multi_natural` (B3) gives the second theorem.
**B8** shift measurability and law: `multi_fresh_shift_joint_measurable`,
`multi_fresh_shift_measurable [measurable]`, `multi_fresh_shift_preserving`.
Copy them, using A6/A7 and `pair_measure_distr`.
**B9** the key fixed-time joint independence:
```isabelle
theorem multi_fresh_shift_indep_past:
  "0 \<le> s \<Longrightarrow> prob_space.indep_set multi_fresh_model (sets (multi_fresh_F s))
     (sets (vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model))"
```
Copy `fresh_shift_indep_past` verbatim with these substitutions: `wiener` to
`multi_wiener`; `wiener_future_indep_past` to B4; and generator rectangles
`(process (multi_wiener_process i) u -\` B ∩ multi_wiener_paths) × UNIV` (now
quantified over `i` as well as `u`). Reuse `indep_set_pair_rectangles`
unchanged; it is generic.
**B10** draws: `multi_fresh_draw_measurable`, `multi_fresh_drop_measurable`,
`multi_fresh_draw_drop_law`, `multi_fresh_draw_uniform`,
`multi_fresh_drop_preserving`, `multi_fresh_draw_indep_drop`. Copy them; the
scalar proofs use the first factor only through `prob_space wiener`, `space_wiener`
and `sets`. Reuse `distr_pair_snd_prob` and `unif_stream_iter` unchanged.
*Optional dedup:* generalise these to `Q ⊗ unif_stream` for an arbitrary
`prob_space Q`, without touching the scalar statements. Skip unless the copy
turns out longer than about 60 lines.
**B11** generation (copied from SdL's `SHP_Fresh_Model.fresh_model_generated`; it
belongs with the model, in Ito):
```isabelle
lemma multi_fresh_model_generated:
  "\<exists>\<F> :: ('i::finite multi_fresh \<Rightarrow> real) set. (\<forall>f\<in>\<F>. f \<in> borel_measurable multi_fresh_model) \<and>
     sets multi_fresh_model \<subseteq> sigma_sets (space multi_fresh_model)
       {f -` V \<inter> space multi_fresh_model | f V. f \<in> \<F> \<and> V \<in> sets borel} \<and>
     (\<forall>f\<in>\<F>. \<forall>\<omega>\<in>space multi_fresh_model. \<forall>t\<ge>0. continuous (at_right t) (\<lambda>s. f (multi_fresh_shift s \<omega>)))"
```
Use `𝓕 = {λω. fst ω i u | i u. 0 ≤ u} ∪ {λω. snd ω n | n}`. Copy the SdL proof,
with `fstN` via `measurable_multi_wiener_spaceI` ∘ `measurable_wiener_spaceI`.
Right-continuity is coordinatewise with `wiener_shift_def`, as SdL lines 91–110.

### B12–B14: d-dim strong Markov

**B12 (routine; the generic wrapper SdL needs)** in `context relative_multi_brownian`:
```isabelle
theorem multi_shift_strong_markov:
  fixes \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<tau> :: "'a \<Rightarrow> ennreal" and \<F> :: "('a \<Rightarrow> real) set"
  assumes opt: "ito_optional_time M F \<tau>"
    and \<theta>_measurable: "(\<lambda>p. \<theta> (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M"
    and \<theta>_preserving: "\<And>t. 0 \<le> t \<Longrightarrow> distr M M (\<theta> t) = M"
    and \<theta>_indep: "\<And>s. 0 \<le> s \<Longrightarrow> indep_set (sets (F s)) (sets (vimage_algebra (space M) (\<theta> s) M))"
    and Fm: "\<And>f. f \<in> \<F> \<Longrightarrow> f \<in> borel_measurable M"
    and gen: "sets M \<subseteq> sigma_sets (space M) {f -` V \<inter> space M | f V. f \<in> \<F> \<and> V \<in> sets borel}"
    and rc: "\<And>f w t. f \<in> \<F> \<Longrightarrow> w \<in> space M \<Longrightarrow> 0 \<le> t \<Longrightarrow> continuous (at_right t) (\<lambda>s. f (\<theta> s w))"
    and A: "A \<in> sets (ito_pre_sigma_plus M F \<tau>)" and Afin: "A \<subseteq> {w \<in> space M. \<tau> w < top}"
    and B: "B \<in> sets M"
  shows "measure M (A \<inter> {w \<in> space M. \<theta> (enn2real (\<tau> w)) w \<in> B}) = measure M A * measure M B"
```
Proof: `interpret SM: ito_strong_markov "W (undefined::'i)" F τ` using
`component`, `source` and `opt`; the `undefined` component trick has precedent
in `ito_lsde_param_flow_multi_md_exists_natural`. Then apply
`SM.shift_strong_markov`, with `source` rewriting `proc_source`.
`shift_strong_markov` never uses the driver, so this is joint whenever `θ_indep`
is.

**B13 (routine-moderate; canonical d-dim strong Markov for the augmented filtration, as SdL uses it)**
```isabelle
lemma multi_fresh_shift_indep_augment:
  "0 \<le> s \<Longrightarrow> prob_space.indep_set multi_fresh_model
     (sets (ito_augment multi_fresh_model multi_fresh_F s))
     (sets (vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model))"
theorem multi_fresh_shift_strong_markov:
  assumes "ito_optional_time multi_fresh_model (ito_augment multi_fresh_model multi_fresh_F) \<tau>"
    and "A \<in> sets (ito_pre_sigma_plus multi_fresh_model (ito_augment multi_fresh_model multi_fresh_F) \<tau>)"
    and "A \<subseteq> {\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top}" and "B \<in> sets multi_fresh_model"
  shows "measure multi_fresh_model (A \<inter> {\<omega> \<in> space multi_fresh_model. multi_fresh_shift (enn2real (\<tau> \<omega>)) \<omega> \<in> B}) =
    measure multi_fresh_model A * measure multi_fresh_model B"
corollary multi_fresh_shift_strong_markov_stopping:
  \<comment> \<open>ito_stopping_time + ito_pre_sigma, via ito_stopping_time_optional and sets_ito_pre_sigma_subset_plus\<close>
```
The first lemma copies SdL's `θ_indep_augment` (`prob_space.indep_set_null_augment`
with B9). The theorem is B12 in the interpretation
`relative_multi_brownian_ito_augment[OF multi_fresh_relative_multi_brownian]`,
using B8, B11 and the first lemma.

**B14 (routine; the canonical joint restart law)** For an optional `τ` as in
B13, put `Mfin = uniform_measure multi_fresh_model fin`. Then
`distr Mfin multi_fresh_model (λω. multi_fresh_shift (enn2real (τ ω)) ω) = multi_fresh_model`
and `prob_space.indep_set Mfin (sets (ito_pre_sigma_plus …)) (sets (vimage_algebra … θ_τ …))`.
Together they say that the restarted d-dim path (all coordinates jointly) is a
d-dim Wiener path independent of `F_{τ+}`. Both follow from B13 by
`measure_uniform_measure`, with `A = fin` (`fin_in_G`) for the law. This is
the "d-dim strong Markov" deliverable of MD.8 in canonical form.

---

## Phase C — stretch (new argument; **not** needed by MS.5)

The general joint restart is a locale `ito_multi_strong_markov` =
`relative_multi_brownian M F W` + optional `τ`, with
`R i = ito_restart (X i) τ`, `G`, `fin` and `Mfin` as in the scalar locale. The targets are:
```isabelle
theorem multi_restart_indep_past:
  assumes "set l \<subseteq> {0..}" "sorted l" "l \<noteq> []" "l ! 0 = 0"
  shows "prob_space.indep_sets Mfin (\<lambda>k. if k = 0 then sets (ito_pre_sigma_plus M F \<tau>)
    else sets (vimage_algebra (space Mfin) (\<lambda>w i. R i (l ! k) w - R i (l ! (k - 1)) w) (PiM UNIV (\<lambda>_. borel)))) {0..<length l}"
theorem multi_restarted_relative_multi_brownian: "relative_multi_brownian Mfin G (\<lambda>i. restarted i)"
```
- C1 `multi_markov_grid`: copy `markov_grid` with `joint_future`. The law of
  the vector increment is `PiM UNIV (λ_. centered_normal h)`, from
  `indep_components` + `normal_increments` via `indep_vars_iff_distr_eq_PiM'`.
- C2 limit. The scalar `distr_AE_limit_const` (Lévy uniqueness) has **no**
  vector counterpart in the library. Do not try Cramér–Wold. Instead,
  generalise the open/closed window argument of `shift_strong_markov` to
  finitely many coordinate functions `f_i = ΔR_i`. Convergence holds only AE
  (paths are a.s. continuous), so compare measures via `emeasure_mono_AE`.
  Close with `measure_eqI_generator_eq` on the Int-stable windows that generate
  `PiM UNIV borel`, which is PaperLib's `Measure.pi_eq` step
  (`StrongMarkov.lean` `map_restrict_shiftedBrownian_increments`).
  Cleanest: one generic lemma `grid_window_limit` (finite family, AE pointwise
  limit, per-`n` product identity on open and closed windows ⟹ identity on
  `sigma`), which C2 instantiates.
- C3: `strong_markov_indep` copy, then `indep_sets_increments_filtration_gen`
  (scratch) with `N = PiM UNIV (λ_. borel)`.
Estimate: C2 ≈ 250 lines (Opus); C1/C3 are Sonnet copies.

---

## Ordered unit list (dependencies; S = Sonnet-fillable copy, O = needs new argument/Opus review)

| # | unit | file | depends | kind |
|---|---|---|---|---|
| 0 | scratch §1–2 landed (`multi_future_indep_past`, `multi_natural_future`) | Ito_Multi_Natural_Freeze (rec.) | — | (MD.7) |
| 1 | A1 | BM/Multi_Wiener_Shift | — | S |
| 2 | A2, A5 | same | A1 | S |
| 3 | A3 | same | A1 | S |
| 4 | A4 | same | A3 | S (moderate) |
| 5 | A6 | same | A2, A5 | S |
| 6 | A7 | same | A6 | S (moderate; find lemma name) |
| 7 | B1 + locale | Ito/Multi_Wiener_Shift_Markov | — | S |
| 8 | B2 | same | 7 | **O** (lift; ~110 lines) |
| 9 | B3 sublocale | same | 8 | S (moderate) |
| 10 | B4 | same | 0, 3, 4, 6, 9 | S |
| 11 | B5, B6 | same | 1, 5 | S |
| 12 | B7 | same | 4, 9, 11 | S |
| 13 | B8 | same | 5 (A6), 6 (A7), 11 | S |
| 14 | B9 | same | 10, 12, 13 | S (moderate copy) |
| 15 | B10 | same | 11 | S |
| 16 | B11 | same | 11, 2 | S |
| 17 | B12 | same | none beyond existing Shift_Strong_Markov | S |
| 18 | B13 | same | 14, 16, 17 | S |
| 19 | B14 | same | 18 | S |
| 20 | C1–C3 | Ito (new theory) | 0 | **O** (stretch) |

Units 1–6 can run in parallel with 7–9 and 17. After 18, MS.5's SdL side can start.

## Risks / open questions

1. **Scratch landing location** decides the imports. If it goes into
   `Ito_Param_Ville_Random`, MD.8 inherits the whole parametric-flow chain
   (build time and memory); see the recommendation above.
2. **Abbreviation clash**: `relative_multi_brownian` declares `X`. If
   `multi_borel_brownian_motion` declares `X` too, the sublocale gives ambiguous
   syntax, so keep the locale free of abbreviations. The `natural` prefix of the
   scalar `borel_brownian_motion` interpretation also appears inside components:
   B2/B3 must name `prob_space M`'s `prob`/`indep_vars` unambiguously (use
   `prob_space.indep_vars M` explicitly if needed).
3. **Lemma names unverified**: `distr_PiM_finite_prob_space`,
   `product_prob_space.PiM_component`, `indep_vars_compose2`, `AE_finite_all`,
   `emeasure_PiM`, `measure_eqI_PiM_finite`. Confirm with I/R `find-theorems`
   before relying on them; fallbacks are given where it matters (A7).
4. **Brownian_Motion heap churn**: one rebuild cascades to Ito_Integral and SdL
   (memory budget: one server at a time). Prototype Phase A in an Ito scratch
   theory, then move it into Brownian_Motion and do a single integration build.
5. **Polymorphic global interpretation** (`multi_wiener_mbm` with free
   `'i::finite`): follow `constructed_euclidean_brownian_motion`. If
   interpretation-with-sort causes trouble, state B4 lemmas directly via
   `multi_borel_brownian_motion.multi_natural.…[OF …]` instances.
6. **Types**: the multi fresh outcome is `('i ⇒ real ⇒ real) × (nat ⇒ real)`, a
   different type from the scalar `fresh_model`. MS.5's SdL locale must be
   instantiated at the SDE's `'i`. With `'i = unit` the model is isomorphic to
   the scalar one but not equal. Keep scalar SdL on the scalar model; do not try
   to derive one from the other.
7. **Generality choice**: B12 relies on `ito_strong_markov` through the
   component trick, because `shift_strong_markov` sits inside that locale. A
   cleaner generalisation (`filtered_probability_space` + optional `τ`) would
   mean moving about 350 lines of proof; defer it.
8. **Phase C** is the only part with a real new limit argument. MS.5 does not
   need it. Leave it unchecked in PLAN (MD.8 "general restart" sub-item) if it
   is deferred.

## Phase C: status (2026-12-11)

Done in `thys/Multi_Strong_Markov.thy` (550 lines, in ROOT after `Multi_Brownian_Euclidean`).
Locale `ito_multi_strong_markov` = `relative_multi_brownian` + `optional: ito_optional_time M F τ`;
`multi_restart_indep_past` and `multi_restarted_relative_multi_brownian` under
`fin_pos: emeasure M fin ≠ 0`, as the scalar `restart_indep_past` (without it `Mfin` is not a
probability space). C2 is `distr_AE_limit_const_PiM`: the scalar `distr_AE_limit_const` applied
to window-gap functions, closed by `measure_eqI_generator_eq` on the Int-stable open windows
(`sets_PiM_pi_window`); no Cramér–Wold. C1/C3 copy the scalar proofs. Integrated 2025-2 build
passed (12:39, no Error/SORRY/Legacy).
