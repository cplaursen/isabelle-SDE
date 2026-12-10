# MD.1 and MD.2: audit and design (2026-12-10)

Design only. Written against Ito_Integral `58e078b` (master) and Brownian_Motion
`3986c90`, and against Isabelle-SdL `PLAN.md` ("Appendix: Multidimensional Itô
calculus", MD.1, MD.2). No `.thy` file or `ROOT` was changed.

**Prover status.** A scratch check (`MD12_Scratch.thy`, importing
`Multi_Wiener_Shift_Markov`, `Ito_Vector_Integral` and `Ito_S2_Vector`) was
submitted to the `ito_integral` server, which runs on the Brownian_Motion heap.
While the server processed Ito_Integral from source, free memory on the Windows
host fell to 1.6 GB (`vmmemWSL` was 17 GB). I cancelled the check under the
memory rule and ran no further prover work. **All statements below come from
source reading.** Every existing lemma name and statement cited was copied from
the `.thy` sources at these commits. Names marked "(confirm)" are HOL/AFP
library facts I expect to exist; check each with `find_theorems` before use.

**Prover lanes for the fillers.** Each check on a Brownian_Motion-heap server
reprocesses all of Ito_Integral, which takes 10–17 GB. Two lanes are cheaper:
- **MD.1 (new theory, not in ROOT):** use a server started with
  `-l Ito_Integral`, after one `build -b` of the Ito_Integral heap. The new
  theory imports `Ito_Integral.Multi_Wiener_Shift_Markov` from the heap.
- **MD.2 (additions to theories in ROOT):** develop each step in a scratch
  theory over the Ito_Integral heap, then paste the result into its target
  theory. Run one final check of the edited target on a Brownian_Motion-heap
  server, or run the 2025-2 session build. Remember the pitfall: a server on the
  Ito_Integral heap treats ROOT theories as already loaded.

---

## 1. Audit

### MD.1 (canonical instance; bridge)

| Bullet | Status | Evidence / what is missing |
|---|---|---|
| Components of a d-dim BM with their joint natural filtration form a `relative_multi_brownian` | **(a) done, more generally** | `Multi_Wiener_Shift_Markov.thy`: locale `multi_borel_brownian_motion M W` (components `borel_brownian_motion`, `joint_indep_increments` over `UNIV × grid`) and `sublocale multi_borel_brownian_motion ⊆ multi_natural: relative_multi_brownian M (multi_natural_filtration M W) W`. Proof lemmas: `multi_past_cylinder_increment`, `multi_natural_joint_future`, `multi_natural_component`, `multi_natural_indep_components`. Instances: `multi_wiener_mbm` (`multi_wiener = PiM UNIV (λ_. wiener)`), `multi_fresh_mbm`, `multi_fresh_relative_multi_brownian`. Also `relative_multi_brownian.relative_multi_brownian_multi_past` (`Ito_Multi_Brownian`) restricts any relative family to its own natural filtration. |
| The same instance on `euclidean_brownian_source` specifically | **(c) missing, subsumed** | No interpretation exists for `euclidean_brownian_source` or `euclidean_brownian_process`. Under Decision 6 a separate instance is not worth doing. It drops out of bridge step M4 as `constructed_euclidean_relative_multi_brownian`. |
| Bridge `relative_multi_brownian M F W ⟹ euclidean_brownian_motion (χ i. X i)`, with F-independence | **(c) missing** | Nothing in either library mentions `euclidean_brownian_motion` outside `Euclidean_Brownian_Motion.thy` and `Multi_Wiener_Shift.thy`, where it is used only for `indep_vars_PiM_finite_family`. The ingredients exist: `indep_sets_increments_filtration_gen` (`Ito_Strong_Markov`), `indep_vars_distr_iff` (`Wiener_Shift`), `borel_measurable_vec_lambda`, and `euclidean_centered_normal_def`. |
| Converse: any `euclidean_brownian_motion` (with a filtration) gives a `relative_multi_brownian` | **(c) missing** | Ingredients exist: `euclidean_centered_normal_coordinate` and `euclidean_centered_normal_independent_coordinates`. The block-independence lemma (M3) is new. **Hidden premise:** `euclidean_brownian_motion` has no `target` assumption, unlike the scalar `borel_brownian_motion.target`. The bridge therefore needs `sets (proc_target V) = sets borel`; the constructed process satisfies it (`euclidean_brownian_process_target`). |
| Add `Ito_Multi_Brownian`, `Ito_Vector_Integral` to ROOT; README line | **(a) done** | ROOT lists both; README lines 170–171. |

**MD.1 decision.** The general canonical instance is done, as
`multi_borel_brownian_motion ⊆ relative_multi_brownian` for the joint natural
filtration. It holds on any probability space with any jointly independent
Brownian family, so the `euclidean_brownian_source` instance is subsumed. Only
the bridge to Brownian_Motion's vector-valued locale `euclidean_brownian_motion`
is missing. It adds no generality: it changes representation, and SdL does not
need it, since MS.5 uses `multi_fresh_*`. **User decision U1:** do the bridge or
drop it (§3). Recommendation: do part 1 (M1–M5, about 450 lines): Euclidean
motion ⟹ calculus, which lets every vector BM from Brownian_Motion be integrated
against. Treat part 2 (M6–M7, about 250 lines), the calculus family ⟹ Euclidean
law, as optional. Part 2 completes the equivalence, and Decision 6 favours it,
but nothing consumes it.

### MD.2 (vector integral, rest)

| Bullet | Status | Evidence / what is missing |
|---|---|---|
| Horizon cut | **(c) missing** | Only scalar: `ito_horizon_cut`, `predictable_ito_horizon_cut`, `ito_horizon_cut_path_energy_finite`, `ito_horizon_cut_L2`, `ito_horizon_cut_local_integral_{exists,compare,normalized,restrict}`, `local_ito_integral_rep_compare_horizon` (`Ito_Local_Bridge`). No vector cut and no vector compare lemma. |
| `ito_integral_at` (L²) form | **(b) partly done** | The consumers exist: the MD.7 own-clock prefix isometry `ito_orthogonal_drivers.ito_vec_integral_at_prefix_isometry` (`Ito_Multi_Covariation`) and the Doob bound `ito_orthogonal_drivers.ito_vec_integral_process_prefix_S2` (`Ito_S2_Vector`). Both take coordinates `J•c = Σ_i U i c` with `U i c ∈ ito_integral_at`. **Missing:** a lemma that produces this form from `ito_vec_integral_rep`. Its scalar core is also missing: no lemma says that a `local_ito_integral_rep` of an L² integrand lies in `ito_integral_at` (there are only the `ito_horizon_cut_*` comparison lemmas, which use a normalised version `K`). Then the isometry and S² wrappers for `ito_vec_integral_rep`. |
| Stopping commutes with the vector integral | **(c) missing** | Only scalar: `ito_cutoff`, `ito_stop_event`, `predictable_ito_cutoff`, `local_ito_integral_rep_cutoff_exists`, `local_ito_integral_rep_cutoff` (AE on `[0,T]`), `local_ito_integral_rep_compare_stop`. |
| Each coordinate is a local martingale | **(c) missing** | Scalar: `ito_bracket.local_ito_integral_rep_local_martingale` (localising sequence, stopped `J` is a martingale). The library's local-martingale predicate is `ito_raw_local_martingale_witness` (`Ito_Local_SDE`). It has no closure lemmas (sum, scale, zero), and a coordinate of a multi-driver integral is a *sum* of local integrals with different localising sequences. |
| (Milestone A) isometry from same-driver results | **superseded** | MD.7 gives the multi-driver prefix isometry, so only the `ito_vec_integral_rep` wrapper (D7) is missing. |

Precedent for the shape of MD.2: `Ito_Picard_Vector.ito_strong_solution_md_vec_integral`
and `Ito_Dynkin_Vector` (around line 1013) unfold `ito_vec_integral_repE` by hand
each time. The lemmas below are the reusable form of that pattern.

---

## 2. MD.2 design

Conventions: `X A :: 'i::finite ⇒ real ⇒ 'a ⇒ real`,
`H G :: 'i ⇒ real ⇒ 'a ⇒ 'v::euclidean_space`, and coordinates `H i • b` for
`b ∈ Basis`. The vector lemmas assume `drivers: "⋀i. ito_local_driver M F (X i) (A i)"`,
as `ito_vec_integral_rep_unique` does. The exception is the `ito_integral_at`
lemmas, which need `ito_driver`, because `ito_horizon` requires it.
**Locale caveat:** `ito_orthogonal_drivers` fixes `'i` without the `finite`
sort, and `ito_vec_integral_rep` requires `'i::finite`. Vector lemmas that need
orthogonality are therefore stated **globally**, with
`orth: "ito_orthogonal_drivers M F X A"`, and call
`ito_orthogonal_drivers.<lemma>[OF orth ...]`. Brownian corollaries go in
`context relative_multi_brownian`, where `'i::finite`.

### D1. Scalar: local integral of an L² integrand is in `ito_integral_at` (S)

File: `thys/Ito_Local_Bridge.thy`, in the last `context ito_horizon`, after
`local_ito_integral_rep_cutoff_finite`.

```isabelle
lemma ito_horizon_cut_local_integral_at:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
    and L: "local_ito_integral_rep M F X A (ito_horizon_cut T P) L" and t: "t \<in> {0..T}"
  shows "L t \<in> ito_integral_at (case_prod P) t"

lemma local_ito_integral_rep_integral_at:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
    and J: "local_ito_integral_rep M F X A P J" and t: "t \<in> {0..T}"
  shows "J t \<in> ito_integral_at (case_prod P) t"
```
Sketch.
- First lemma: `obtain K` by `ito_horizon_cut_local_integral_normalized[OF P L2]`.
  Its last clause gives `AE w. L t w = K t w`. Measurability: `L t ∈ borel_measurable (F t)`
  comes from `progressive_process.adapted` (unfold `local_ito_integral_rep_def`;
  copy `local_ito_integral_rep_coordinates(2)`, `Ito_Multi_Formula_Local`), then
  into `M` by the filtration subalgebra (`measurable_from_subalg` or `subalg`, as
  used in `Ito_Local_Bridge`). Close with
  `ito_integral_at_AE_cong[OF L2 t K(5)[OF t] meas]`, using AE symmetry.
- Second lemma: `obtain L` by `ito_horizon_cut_local_integral_exists[OF P L2]`.
  Use `bracket.local_ito_integral_rep_compare_horizon[OF J L P predictable_ito_horizon_cut[OF P] horizon_nonnegative]`.
  The premise `agree` holds by `AE_I2` and `ito_horizon_cut_def`. Then apply the
  first lemma and `ito_integral_at_AE_cong`.

Validation: check `Ito_Local_Bridge` (prefix) or the scratch file; `query sorry`
is empty. Size: about 40 lines.

### D2. Closure of `ito_raw_local_martingale_witness` (O for `_add`, S for the rest)

File: `thys/Ito_Vector_Integral.thy`, new section "Local martingales" after
"Linearity". It needs `martingale_sum` and `martingale_scale` from
`Ito_Multi_Brownian`. The lemmas are generic, so they may later move to
`Ito_Local_SDE_Comparison`.

```isabelle
context filtered_probability_space
begin

lemma ito_raw_local_martingale_witness_zero:
  "ito_raw_local_martingale_witness M F (\<lambda>t w. 0)"

lemma ito_raw_local_martingale_witness_scale:
  fixes c :: real
  assumes "ito_raw_local_martingale_witness M F Z"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. c * Z t w)"

lemma ito_raw_local_martingale_witness_add:
  assumes Y: "ito_raw_local_martingale_witness M F Y" and Z: "ito_raw_local_martingale_witness M F Z"
    and Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and Zc: "AE w in M. continuous_on {0..} (\<lambda>t. Z t w)"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. Y t w + Z t w)"

lemma ito_raw_local_martingale_witness_sum:
  assumes S: "finite S"
    and Z: "\<And>k. k \<in> S \<Longrightarrow> ito_raw_local_martingale_witness M F (Z k)"
    and Zc: "\<And>k. k \<in> S \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Z k t w)"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. \<Sum>k\<in>S. Z k t w)"

end
```
Sketches.
- `_zero`: take `ρ n = λ_. top` and `U n = λt w. 0`. The martingale is
  `martingale_sum` with `S = {}`, or `martingale_const` (confirm). Exhaustion is
  `ennreal t < top`.
- `_scale`: use the same `ρ` with `U' n = λt w. c * U n t w` and `martingale_scale`.
- `_add` (the one O step):
  - Obtain `(ρ1, U1)` and `(ρ2, U2)` by `ito_raw_local_martingale_witnessE`. Set
    `ρ n w = min (ρ1 n w) (ρ2 n w)`.
  - The stopping-time property is `ito_stopping_time_min`. Monotonicity is
    `min_mono`.
  - Exhaustion: combine the two AE facts, take `max n1 n2`, and use monotonicity.
  - For each `n`, `U1 n` is AE continuous on `{0..}`. On the AE set,
    `U1 n t w = Y (ito_stop (ρ1 n) t w) w` for all `t ≥ 0`. Continuity follows
    from `Yc`, `continuous_ito_stop` and `continuous_on_compose2`.
  - Apply `martingale_ito_stop_predictable_version[OF stop(ρ n) U1-martingale U1-cont]`
    (`Ito_Localization`), which needs no progressiveness. It gives `Y1` with
    `martingale (λt w. Y1 (ito_stop (ρ n) t w) w)` and
    `AE ∀t≥0. Y1 (ito_stop (ρ n) t w) w = U1 n (ito_stop (ρ n) t w) w`.
    Do the same for `Z`, giving `Y2`.
  - Witness `U n = λt w. Y1 (...) + Y2 (...)`. It is a martingale by
    `martingale_sum` over `{True, False}`, or by AFP `martingale.add` (confirm).
  - Identification: `U1 n (ito_stop (ρ n) t w) w = Y (ito_stop (ρ1 n) (ito_stop (ρ n) t w) w) w`.
    This instantiates the AE `∀t'≥0` fact at `t' = ito_stop (ρ n) t w ≥ 0`
    (`ito_stop_nonneg`). Then `ito_stop_min` turns it into
    `Y (ito_stop (λw. min (ρ n w) (ρ1 n w)) t w) w`, which equals
    `Y (ito_stop (ρ n) t w) w` because `min (ρ n w) (ρ1 n w) = ρ n w`.
  - Combine over all `n` with `AE_all_countable`.
- `_sum`: `finite_induct` from `_zero` and `_add`. The partial sums are AE
  continuous by `AE_finite_allI` and `continuous_on_sum`.

Validation: scratch check, no sorry. Size: about 130 lines (about 90 for `_add`).

### D3. Vector horizon cut and comparison (S)

File: `thys/Ito_Vector_Integral.thy`, new section "Horizon cut and comparison".

```isabelle
definition ito_vec_horizon_cut ::
  "real \<Rightarrow> ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::zero) \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "ito_vec_horizon_cut T H i s w = (if s \<in> {0<..T} then H i s w else 0)"

lemma ito_vec_horizon_cut_inner:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  shows "(\<lambda>s w. ito_vec_horizon_cut T H i s w \<bullet> b) = ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)"
  by (simp add: fun_eq_iff ito_vec_horizon_cut_def ito_horizon_cut_def)

theorem ito_vec_integral_rep_compare_horizon:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H G :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and K: "ito_vec_integral_rep M F X A G K"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and G: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. G i s w \<bullet> b)"
    and T: "0 \<le> T" and agree: "AE w in M. \<forall>i. \<forall>s\<in>{0<..T}. H i s w = G i s w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = K t w"

theorem ito_vec_integral_rep_compare_stop:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H G :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and K: "ito_vec_integral_rep M F X A G K"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and G: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. G i s w \<bullet> b)"
    and T: "0 \<le> T" and a: "ito_stopping_time M F a"
    and agree: "AE w in M. \<forall>i. \<forall>s\<in>{0<..ito_stop a T w}. H i s w = G i s w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop a t w) w = K (ito_stop a t w) w"

lemma ito_vec_integrable_horizon_cut:
  fixes A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes brackets: "\<And>i. ito_bracket M F (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b. b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) T w < top"
  shows "ito_vec_integrable M F A (ito_vec_horizon_cut T H)"

theorem ito_vec_integral_rep_horizon_cut_exists:
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b. b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) T w < top"
  obtains J where "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"

corollary ito_vec_integral_rep_horizon_cut_agree:
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and J: "ito_vec_integral_rep M F X A H J"
    and K: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) K"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = K t w"

corollary ito_vec_integral_rep_horizon_cut_restrict:
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)" and S: "0 \<le> S" "S \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and J: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"
    and K: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut S H) K"
  shows "AE w in M. \<forall>t\<in>{0..S}. J t w = K t w"
```
Sketches.
- Compare lemmas:
  - Unfold `J` and `K` with `ito_vec_integral_repE`, giving `I` and `L`.
  - Per `(i, b)`, apply `ito_bracket.local_ito_integral_rep_compare_horizon`
    (or `_compare_stop`), getting `ito_bracket M F (A i)` from `drivers[of i]`
    through `ito_local_driver_def`. Project `agree` with `eventually_mono`.
  - Combine with `AE_finite_allI` twice, as in `ito_vec_integral_rep_unique`,
    then `simp add: Jeq Keq`.
- `ito_vec_integrable_horizon_cut`: unfold `ito_vec_integrable_def`, rewrite with
  `ito_vec_horizon_cut_inner`, then apply
  `filtered_probability_space.predictable_ito_horizon_cut` and
  `ito_bracket.ito_horizon_cut_path_energy_finite`, which gives every `u ≥ 0`;
  take `u = real (Suc n)`. The `filtered_probability_space` instance comes from
  `brackets[of undefined]` (`ito_bracket` extends it; HOL types are nonempty).
- `_exists`: apply `ito_vec_integral_rep_exists[OF drivers]` to the previous
  lemma.
- `_agree`: apply `compare_horizon` with `G = ito_vec_horizon_cut T H`. Its
  coordinates are predictable by `ito_vec_horizon_cut_inner` and
  `predictable_ito_horizon_cut`, and `agree` holds by `AE_I2` and the definition.
- `_restrict`: apply `compare_horizon` to the cut integrands at `T` and `S`;
  they agree on `(0, S]`.

Validation: scratch check, no sorry. Size: about 130 lines.

### D4. `ito_integral_at` form (S)

File: `thys/Ito_Vector_Integral.thy`, section "L² form on a finite horizon".

```isabelle
theorem ito_vec_integral_rep_integral_at:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "ito_vec_integral_rep M F X A H J"
  obtains I where
    "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"

theorem ito_vec_horizon_cut_integral_at:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"
  obtains I where
    "\<And>i b. b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)) (I i b)"
    "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
```
Sketch: `ito_vec_integral_repE[OF J]`, rewriting the second theorem with
`ito_vec_horizon_cut_inner`. Then use
`interpret Hi: ito_horizon M F "X i" "A i" T by (intro ito_horizon.intro drivers ito_horizon_axioms.intro T)`
and D1 (`Hi.local_ito_integral_rep_integral_at` or
`Hi.ito_horizon_cut_local_integral_at`). The second theorem needs only `L2` at
`T`. `H` may have infinite energy after `T`, so no representation of `H` itself
need exist. That is why it is stated separately.

Validation: scratch check. Size: about 50 lines.

### D5. Stopping commutes with the vector integral (S, one O spot)

File: `thys/Ito_Vector_Integral.thy`, section "Stopping".

```isabelle
definition ito_vec_cutoff ::
  "'a measure \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::zero) \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "ito_vec_cutoff M a H i s w = (if (s, w) \<in> ito_stop_event M a then H i s w else 0)"

lemma ito_vec_cutoff_inner:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  shows "(\<lambda>s w. ito_vec_cutoff M a H i s w \<bullet> b) = (\<lambda>s w. ito_cutoff M a (case_prod (\<lambda>s w. H i s w \<bullet> b)) (s, w))"
  by (simp add: fun_eq_iff ito_vec_cutoff_def ito_cutoff_def)

lemma predictable_ito_vec_cutoff:
  assumes "filtered_probability_space M F" "ito_stopping_time M F a"
    "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
  shows "predictable_process M F 0 (\<lambda>s w. ito_vec_cutoff M a H i s w \<bullet> b)"

theorem ito_vec_integral_rep_stop:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and a: "ito_stopping_time M F a"
  obtains V where "ito_vec_integral_rep M F X A (ito_vec_cutoff M a H) V"
    "AE w in M. \<forall>t\<ge>0. V t w = J (ito_stop a t w) w"
```
Sketch.
- `predictable_ito_vec_cutoff`: from `filtered_probability_space.predictable_ito_cutoff`
  and `ito_vec_cutoff_inner` (with `case_prod_unfold`, as in
  `Ito_Local_Lipschitz_SDE` line 947).
- Main theorem:
  - Unfold with `ito_vec_integral_repE[OF J]` to get `I`.
  - Per `(i, b)`, `ito_bracket.local_ito_integral_rep_cutoff_exists[OF I a]`
    gives a representation of the cutoff integrand. Choose `Vc (i, b)` by the
    pair/`metis` trick of `ito_vec_integral_rep_exists`.
  - `local_ito_integral_rep_cutoff[OF I a Vc _]` at `T = real n` gives AE on
    `[0, n]`. Combine with `AE_all_countable` and `ito_integer_horizon_gt` to get
    `AE ∀t≥0`; then `AE_finite_allI` over `i` and `b`.
  - Set `V t w = Σ_b (Σ_i Vc (i,b) t w) *R b`. The representation is
    `ito_vec_integral_rep_def` with `ito_vec_cutoff_inner`. The equality uses
    `Jeq`.

Exact form (optional, O): `ito_vec_integral_rep M F X A (ito_vec_cutoff M a H) (λt w. J (ito_stop a t w) w)`.
This would need the stopped coordinates to be `progressive_process`.
`progressive_ito_stop_adapted` gives only adaptedness, and
`ito_continuous_adapted_progressive` (`Ito_Local_Lipschitz_SDE`) needs
continuity on *all* of `space M`, while a representation is only AE continuous.
Defer it; the AE form is the standard statement.

Validation: scratch check. Size: about 90 lines.

### D6. Coordinates (every linear functional) are local martingales (S given D2)

File: `thys/Ito_Vector_Integral.thy`, section "Local martingales" (after D2).

```isabelle
theorem ito_vec_integral_rep_local_martingale:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and v :: 'v
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w \<bullet> v)"

corollary ito_vec_integral_rep_coordinate_local_martingale:
  assumes "\<And>i. ito_local_driver M F (X i) (A i)" "ito_vec_integral_rep M F X A H J" "b \<in> Basis"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w \<bullet> b)"

context relative_multi_brownian
begin
corollary brownian_vec_integral_local_martingale:
  "brownian_vec_integral_rep H J \<Longrightarrow> ito_raw_local_martingale_witness M F (\<lambda>t w. J t w \<bullet> v)"
end
```
Statement choice (Decision 6): every linear functional `J•v`, not only basis
coordinates. The theorem has no `orthogonal` premise.
Sketch.
- `J t w • v = Σ_(i,b) ∈ UNIV × Basis. (v • b) * I i b t w`: from `Jeq`,
  `inner_sum_left`, `inner_scaleR_left` and `sum.cartesian_product`. Prove it as
  a `fun_eq_iff` rewrite.
- Each `I i b` is a witness: `ito_bracket.local_ito_integral_rep_local_martingale`
  gives `τ` with the stopped `I i b` a martingale. Take `U n` equal to the
  stopped process itself (`AE_I2`).
- Continuity comes from `local_ito_integral_rep_def`.
- Close with `ito_raw_local_martingale_witness_scale` and `_sum` (D2).

Validation: scratch check. Size: about 50 lines.

### D7. Vector isometry and Doob bound for `ito_vec_integral_rep` (S)

File: `thys/Ito_S2_Vector.thy`, at the end, outside every locale context (see
the locale caveat).

```isabelle
theorem ito_vec_integral_rep_isometry:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes orth: "ito_orthogonal_drivers M F X A" and u: "0 \<le> u"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
    and J: "ito_vec_integral_rep M F X A H J"
  shows "integrable M (\<lambda>w. (norm (J u w))^2)"
    and "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"

theorem ito_vec_integral_rep_S2:
  (same fixes and assumptions, with T for u)
  shows "J \<in> filtered_probability_space.ito_S2v_space M F T"
    and "ito_S2v_moment M T J \<le>
      4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
```
Also add the two `ito_vec_horizon_cut` variants, whose premise `J` is a
representation of `ito_vec_horizon_cut T H`; they are proved the same way from
D4's second theorem. Add Brownian corollaries in `context relative_multi_brownian`
(`brownian_vec_integral_isometry`, `brownian_vec_integral_S2`), using `orthogonal`
(the sublocale instance) and `component_driver`.

Sketch.
- `interpret ito_orthogonal_drivers M F X A by (rule orth)`; take `drivers` from
  `driver`.
- Get `I` from D4, then:
  - isometry: `ito_orthogonal_drivers.ito_vec_integral_at_prefix_isometry[OF orth finite_UNIV u L2' cls coord]`
    with `S = UNIV`, `P i c = λs w. H i s w • c`, `U i c = I i c u`, and `J := J u`;
  - S²: `ito_vec_integral_process_prefix_S2[OF orth finite_UNIV T L2' ad cont cls coord]`,
    with `ad` from `progressive_process.adapted` restricted to `adapted_on {0..T}`
    (unfold `adapted_on`), and `cont` from `local_ito_integral_rep_def` by
    `continuous_on_subset`.
- Confirm the premise order of both locale lemmas with `thm` first: the locale
  premise, then the context premises `fin u0 en`, then `cls coord`. Line 855 of
  `Ito_S2_Vector` uses `[OF fin u0 en]` inside the locale. The name of
  `ito_S2v_space` outside the locale may be `filtered_probability_space.ito_S2v_space M F`
  (check with `term`).

Validation: check `Ito_S2_Vector` (or scratch). Size: about 90 lines including
the corollaries.

### MD.2 totals

About 580 lines: D1 40, D2 130, D3 130, D4 50, D5 90, D6 50, D7 90. After
D1–D7 land, mark MD.2 done in PLAN.md and add a README line for each new section
if the README lists sections.

---

## 3. MD.1 design (bridge; pending decision U1)

New theory `thys/Multi_Brownian_Euclidean.thy`:
```isabelle
theory Multi_Brownian_Euclidean
  imports Multi_Wiener_Shift_Markov
begin
```
(`Multi_Wiener_Shift_Markov` imports `Brownian_Motion.Multi_Wiener_Shift`, which
imports `Euclidean_Brownian_Motion`.) Keep it **out of ROOT** until M7. Register
it after `Multi_Wiener_Shift_Markov` at the end, then add a README line.
Placement (Decision 7): the bridge relates a Brownian_Motion locale to Ito_Integral
locales (`borel_brownian_motion`, `relative_multi_brownian`,
`multi_borel_brownian_motion` are all Ito_Integral), so it belongs in
Ito_Integral. The pure-probability lemma M3 could move upstream to
`Euclidean_Brownian_Motion.thy` later, at the cost of one Brownian_Motion heap
rebuild.

### M1. Process constructors (S)
```isabelle
definition euclidean_component ::
  "(real, 'a, real^'d::finite) stochastic_process \<Rightarrow> 'd \<Rightarrow> (real, 'a, real) stochastic_process" where
  "euclidean_component V i =
    prob_space.process_of (proc_source V) borel {0..} (\<lambda>t w. process V t w $ i) 0"

definition multi_vec_process ::
  "'a measure \<Rightarrow> ('d::finite \<Rightarrow> (real, 'a, real) stochastic_process) \<Rightarrow> (real, 'a, real^'d) stochastic_process" where
  "multi_vec_process M W = prob_space.process_of M borel {0..} (\<lambda>t w. \<chi> i. process (W i) t w) 0"

lemma
  assumes target: "sets (proc_target V) = sets borel"
  shows euclidean_component_source: "proc_source (euclidean_component V i) = proc_source V"
    and euclidean_component_target: "proc_target (euclidean_component V i) = borel"
    and euclidean_component_index: "proc_index (euclidean_component V i) = {0..}"
    and euclidean_component_apply: "0 \<le> t \<Longrightarrow> process (euclidean_component V i) t w = process V t w $ i"

lemma
  assumes "prob_space M" "\<And>i t. 0 \<le> t \<Longrightarrow> process (W i) t \<in> borel_measurable M"
  shows multi_vec_process_source: "proc_source (multi_vec_process M W) = M"
    and multi_vec_process_target: "proc_target (multi_vec_process M W) = borel"
    and multi_vec_process_index: "proc_index (multi_vec_process M W) = {0..}"
    and multi_vec_process_apply: "0 \<le> t \<Longrightarrow> process (multi_vec_process M W) t w = (\<chi> i. process (W i) t w)"
```
Template: the `multi_wiener_process_*` block (`Multi_Wiener_Shift.thy` lines
67–83): `prob_space.source_process_of`, `target_process_of`, `index_process_of`,
`process_process_of`. `prob_space (proc_source V)` is `proc_source.prob_space_axioms`.
Measurability of `λw. process V t w $ i` comes from
`stochastic_process_measurable` with `measurable_cong_sets[OF refl target]`, as
in `borel_brownian_motion.coordinate_measurable`; for `multi_vec_process` use
`borel_measurable_vec_lambda`. Size: about 50 lines.

### M2. Coordinate increments; coordinates are Brownian (S)
```isabelle
context euclidean_brownian_motion
begin

lemma increment_indep_coordinates:
  assumes target: "sets (proc_target W) = sets borel" and st: "0 \<le> s" "s \<le> t"
  shows "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
    (\<lambda>i w. (process W t w - process W s w) $ i) UNIV"

lemma euclidean_component_borel_brownian_motion:
  assumes target: "sets (proc_target W) = sets borel"
  shows "borel_brownian_motion (euclidean_component W i)"

end
```
Sketch.
- First lemma: `euclidean_centered_normal_independent_coordinates[of "t - s"]`,
  rewritten by `normal_increments[symmetric]`, then
  `indep_vars_distr_iff` (`Wiener_Shift`) with `f = λw. W t w - W s w` and
  `N = borel` (`UNIV ≠ {}`).
- Second lemma: `borel_brownian_motion.intro brownian_motion.intro`.
  - `index` and `target`: M1.
  - `init_0`: `init_0` with `vec_eq_iff`.
  - `indep_increments`: `indep_incrementsI`. Apply `indep_incrementsE[OF indep_increments]`,
    then `prob_space.indep_vars_compose2` (confirm) with `(λx. x $ i)`, which is
    measurable from `proc_target W` to `borel` via `target`. Then `indep_vars_cong`
    with `euclidean_component_apply`; list elements are `≥ 0`.
  - normal increments: `distr_distr` gives `distr (euclidean_centered_normal (t-s)) borel (λx. x $ i)`,
    which `euclidean_centered_normal_coordinate` evaluates to the coordinate law.
    Use `distr_cong` with `euclidean_component_apply`.
  - continuity: `continuous_on_vec_nth` / `continuous_on_component` (confirm), then
    `continuous_on_cong`.

Size: about 120 lines.

### M3. Independence of coordinates across independent blocks (O)
```isabelle
lemma (in prob_space) indep_vars_vec_blocks:
  fixes Y :: "'k \<Rightarrow> 'a \<Rightarrow> real^'d::finite" and K :: "'k set"
  assumes Y: "indep_vars (\<lambda>_. borel) Y K"
    and coords: "\<And>k. k \<in> K \<Longrightarrow> indep_vars (\<lambda>_. borel) (\<lambda>i w. Y k w $ i) UNIV"
  shows "indep_vars (\<lambda>_. borel) (\<lambda>(i, k) w. Y k w $ i) (UNIV \<times> K)"
```
Search `find_theorems "indep_vars _ _ _ (_ \<times> _)"` first. If nothing fits,
prove it by `indep_vars_def2` and `indep_setsI`:
- Take a finite nonempty `J ⊆ UNIV × K` and sets `A (i, k) = (λw. Y k w $ i) -` B (i, k) ∩ space M`,
  with `B` chosen by `bchoice`.
- Let `Kj = snd ` J` and `box k = {x. ∀i. (i, k) ∈ J ⟶ x $ i ∈ B (i, k)}`.
  `box k` is Borel (finite intersection of coordinate preimages).
- `⋂_{j∈J} A j = ⋂_{k∈Kj} (Y k -` box k ∩ space M)`.
- `Y` independent: `prob = Π_{k∈Kj} prob (Y k -` box k ∩ space M)`
  (`indep_varsD` / `indep_setsD`).
- Within block `k`, `coords` over the nonempty index `{i. (i, k) ∈ J}` gives
  `prob (Y k -` box k) = Π_{i} prob (A (i, k))`.
- Reassociate the products: `J = Sigma Kj (λk. {i. (i,k) ∈ J})` after `prod.swap`
  or `prod.Sigma`, reindexed by `prod.reindex` with `prod.swap`.

Size: 120–180 lines.

### M4. Euclidean BM ⟹ `multi_borel_brownian_motion`; canonical instance (S given M2, M3)
```isabelle
theorem (in euclidean_brownian_motion) euclidean_multi_borel_brownian_motion:
  assumes target: "sets (proc_target W) = sets borel"
  shows "multi_borel_brownian_motion (proc_source W) (euclidean_component W)"

corollary (in euclidean_brownian_motion) euclidean_natural_relative_multi_brownian:
  assumes target: "sets (proc_target W) = sets borel"
  shows "relative_multi_brownian (proc_source W)
    (multi_natural_filtration (proc_source W) (euclidean_component W)) (euclidean_component W)"

corollary constructed_euclidean_relative_multi_brownian:
  "relative_multi_brownian euclidean_brownian_source
    (multi_natural_filtration euclidean_brownian_source (euclidean_component euclidean_brownian_process))
    (euclidean_component (euclidean_brownian_process :: (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process))"

lemma euclidean_component_brownian_process_apply:
  "0 \<le> t \<Longrightarrow> process (euclidean_component (euclidean_brownian_process :: (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) i) t w
    = process brownian_process t (w i)"
```
Sketch.
- The main theorem is `multi_borel_brownian_motion.intro`:
  - `prob_space`: `proc_source.prob_space_axioms`.
  - `source`, `component`: M1, M2.
  - `joint_indep_increments`: apply M3 with `K = {1..<length l}` and
    `Y k = λw. W (l!k) w - W (l!(k-1)) w`.
  - `Y` is independent by `indep_incrementsE[OF indep_increments]`. Rewrite
    `proc_target` to `borel` (`indep_vars` depends only on `sets`; use
    `indep_vars_cong` with `target`).
  - `coords` is M2's first lemma (`sorted` gives `l!(k-1) ≤ l!k`).
  - Finish with `indep_vars_cong`, `vector_minus_component` and
    `euclidean_component_apply`.
- First corollary: `interpret E: multi_borel_brownian_motion ...`, then
  `E.multi_natural.relative_multi_brownian_axioms` (pattern:
  `multi_fresh_relative_multi_brownian`).
- Canonical instance: `constructed_euclidean_brownian_motion` with
  `euclidean_brownian_process_target`. This is the original MD.1 instance.

Size: about 80 lines.

### M5. Euclidean BM relative to a filtration ⟹ `relative_multi_brownian` (S)
```isabelle
theorem (in euclidean_brownian_motion) euclidean_relative_multi_brownianI:
  assumes target: "sets (proc_target W) = sets borel"
    and filt: "filtered_probability_space (proc_source W) F"
    and adapted: "adapted F (process W) borel"
    and future: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      prob_space.indep_set (proc_source W) (sets (F s))
        (sets (vimage_algebra (space (proc_source W)) (\<lambda>w. process W t w - process W s w) borel))"
  shows "relative_multi_brownian (proc_source W) F (euclidean_component W)"
```
Sketch.
- `relative_multi_brownian.intro filt`, then the axioms:
  - `source`: M1.
  - `component`: `relative_brownian_motion.intro` with M2, `filt`, and:
    - `adapted_W`: coordinate of `adapted`; `adapted_on` holds only on `{0..}`,
      where `euclidean_component_apply` applies.
    - `independent_future`: the vimage algebra of the coordinate increment is
      contained in that of the vector increment, since the coordinate is
      `(λx. x $ i) ∘ increment`. Use `sets_vimage_algebra2` and
      `measurable_vimage_algebra1`/`2` (confirm), then
      `indep_sets_mono_sets` / `indep_set_mono` (confirm).
  - `joint_future`: the same subset argument with the map
    `(λx i. x $ i) ∈ borel →M PiM UNIV (λ_. borel)` (`measurable_PiM_single'` or
    `measurable_restrict`).
  - `indep_components`: M2's first lemma with `indep_vars_cong`.

Size: about 110 lines.

### M6. `relative_multi_brownian` ⟹ Euclidean BM of the vector (O; optional part 2)
```isabelle
context relative_multi_brownian
begin

theorem multi_vec_euclidean_brownian_motion: "euclidean_brownian_motion (multi_vec_process M W)"

lemma multi_vec_adapted: "adapted F (process (multi_vec_process M W)) borel"

lemma multi_vec_independent_future:
  "0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> indep_set (sets (F s)) (sets (vimage_algebra (space M)
    (\<lambda>w. process (multi_vec_process M W) t w - process (multi_vec_process M W) s w) borel))"

lemma euclidean_component_multi_vec:
  "0 \<le> t \<Longrightarrow> process (euclidean_component (multi_vec_process M W) i) t w = X i t w"

end
```
Sketch.
- `indep_increments`:
  - Apply `indep_sets_increments_filtration_gen` (`Ito_Strong_Markov`) with
    `D k = λw i. X i (l!k) w - X i (l!(k-1)) w` and `N = PiM UNIV (λ_. borel)`.
  - `DF` follows from `X_adapted_at`, the filtration's monotonicity and
    `measurable_PiM_single'`. `indep` is `joint_future`.
  - Restrict to `{1..<length l}` by `indep_sets_mono_index` (as at
    `Ito_Strong_Markov` line 798) and convert to `indep_vars` (`indep_vars_def2`,
    `sets_vimage_algebra2`).
  - Compose with `λx. χ i. x i` (`borel_measurable_vec_lambda`,
    `indep_vars_compose2`), then `indep_vars_cong` with `multi_vec_process_apply`.
- `normal_increments`:
  - `distr M borel (λw. χ i. D w i) = distr (distr M (PiM UNIV (λ_. borel)) D) borel (λx. χ i. x i)`
    by `distr_distr`.
  - `prob_space.indep_vars_iff_distr_eq_PiM` (confirm; HOL `Independent_Family`)
    with `indep_components` gives
    `distr M (PiM UNIV _) D = PiM UNIV (λi. distr M borel (D_i))`
    (`restrict_UNIV`).
  - Each factor is `centered_normal (t - s)` (`borel_brownian_motion.normal_increments`
    of the component, `source`), so the result is `euclidean_centered_normal_def`.
- `init_0` and continuity: `AE_finite_allI`, `vec_eq_iff`, and
  `continuous_on_vec_lambda` (confirm).
- `multi_vec_independent_future`: the vector increment is a measurable image of
  the `PiM` increment, so the subset argument applies with `joint_future`.

Size: about 200 lines.

### M7. Corollaries and integration (S)
```isabelle
corollary (in multi_borel_brownian_motion) multi_vec_euclidean_brownian_motion':
  "euclidean_brownian_motion (multi_vec_process M W)"
  \<comment> \<open>from M6 via the sublocale multi_natural\<close>

corollary (in relative_multi_brownian) relative_multi_brownian_multi_borel:
  "multi_borel_brownian_motion M W"
  \<comment> \<open>M6 + M4 applied to multi_vec_process M W, then indep_vars_cong with
      euclidean_component_multi_vec (times \<ge> 0); components from component\<close>

corollary multi_wiener_euclidean_brownian_motion:
  "euclidean_brownian_motion (multi_vec_process multi_wiener
     (multi_wiener_process :: 'd::finite \<Rightarrow> _))"
```
Then add `Multi_Brownian_Euclidean` to ROOT after `Multi_Wiener_Shift_Markov`.
Add a README line and tick MD.1 in PLAN.md. Size: about 50 lines.

**Part 1 = M1–M5 (about 480 lines); part 2 = M6–M7 (about 250 lines).** If part
2 is dropped, M7 keeps only the ROOT/README integration.

---

## 4. Ordered steps for the proof filler

Each step appends fully proved content. MD.2 steps edit ROOT theories in place,
so each must leave its file sorry-free and checked. Validate in a scratch theory
first (see the prover lanes above), paste, and run one check of the target file.
Then confirm with `query sorry`, plus `query diagnostics` with no errors. MD.1
steps grow `Multi_Brownian_Euclidean.thy` outside ROOT; ROOT changes only at M7.

| # | Tag | File | Content | Depends | Lines |
|---|---|---|---|---|---|
| 1 | S | `Ito_Local_Bridge.thy` (ctx `ito_horizon`, end) | D1: `ito_horizon_cut_local_integral_at`, `local_ito_integral_rep_integral_at` | — | 40 |
| 2 | S | `Ito_Vector_Integral.thy` | D3: `ito_vec_horizon_cut`, `_inner`, `ito_vec_integral_rep_compare_horizon`, `_compare_stop` | — | 70 |
| 3 | S | `Ito_Vector_Integral.thy` | D3: `ito_vec_integrable_horizon_cut`, `ito_vec_integral_rep_horizon_cut_exists`, `_agree`, `_restrict` | 2 | 60 |
| 4 | S | `Ito_Vector_Integral.thy` | D4: `ito_vec_integral_rep_integral_at`, `ito_vec_horizon_cut_integral_at` | 1, 2 | 50 |
| 5 | S | `Ito_Vector_Integral.thy` | D5: `ito_vec_cutoff`, `_inner`, `predictable_ito_vec_cutoff`, `ito_vec_integral_rep_stop` (AE form) | — | 90 |
| 6 | S | `Ito_Vector_Integral.thy` | D2: `ito_raw_local_martingale_witness_zero`, `_scale` | — | 30 |
| 7 | **O** | `Ito_Vector_Integral.thy` | D2: `ito_raw_local_martingale_witness_add`, then `_sum` | 6 | 100 |
| 8 | S | `Ito_Vector_Integral.thy` | D6: `ito_vec_integral_rep_local_martingale`, `_coordinate_local_martingale`, `relative_multi_brownian.brownian_vec_integral_local_martingale` | 7 | 50 |
| 9 | S | `Ito_S2_Vector.thy` (end, global) | D7: `ito_vec_integral_rep_isometry`, `ito_vec_integral_rep_S2`, cut variants, `brownian_vec_integral_isometry`, `brownian_vec_integral_S2` | 4 | 90 |
| 10 | — | (parent) | integrated 2025-2 `Ito_Integral` build; PLAN MD.2 tick; README; commit | 1–9 | — |
| 11 | S | `Multi_Brownian_Euclidean.thy` (new, not in ROOT) | M1 | U1 | 50 |
| 12 | S | same | M2: `increment_indep_coordinates`, `euclidean_component_borel_brownian_motion` | 11 | 120 |
| 13 | **O** | same | M3: `prob_space.indep_vars_vec_blocks` | — | 150 |
| 14 | S | same | M4 + canonical instance | 12, 13 | 80 |
| 15 | S | same | M5: `euclidean_relative_multi_brownianI` | 12 | 110 |
| 16 | **O** | same | M6 (part 2) | 11 | 200 |
| 17 | S | same + ROOT + README | M7, register in ROOT, build, PLAN MD.1 tick | 14–16 | 50 |

Hints that apply to all steps:
- Use `ito_vec_integral_repE` and its `Jeq` / coordinate clause. Copy the
  `AE_finite_allI` pattern of `ito_vec_integral_rep_unique`, and the pair-choice
  pattern of `ito_vec_integral_rep_exists`.
- Get `ito_bracket M F (A i)` from `drivers[of i]` by `unfolding ito_local_driver_def`.
- Inside `ito_orthogonal_drivers`, never state a lemma that mentions
  `ito_vec_integral_rep`, because the sort of `'i` cannot be strengthened there.
- Confirm every name marked "(confirm)" with `find_theorems`/`find_consts`
  before relying on it.
- Steps 1–9 are independent of MD.1, and MD.1 is independent of MD.2. Steps 1–5
  and 6–8 can run in two lanes. Steps 12–13 can run in parallel.

---

## 5. Decisions for the user

- **U1 (MD.1 bridge).** Choose one:
  - (a) Do part 1 (M1–M5, about 480 lines): any Brownian_Motion `euclidean_brownian_motion`
    with Borel target, for its natural filtration or a filtration it is relative
    to, gives a `relative_multi_brownian`. The original `euclidean_brownian_source`
    instance is a corollary. **Recommended.**
  - (b) Also do part 2 (M6–M7, about 250 lines): the converse, and
    `relative_multi_brownian ⟹ multi_borel_brownian_motion`. Decision 6 favours
    this, but nothing consumes it.
  - (c) Drop the bridge and close MD.1 as subsumed by `multi_borel_brownian_motion`
    and `multi_wiener_mbm` / `multi_fresh_mbm`. Record this in PLAN.md.
- **U2 (target premise).** `euclidean_brownian_motion` lacks a Borel-target
  assumption, and the bridge needs one, so M2–M5 take it as a premise. The
  alternative is to add `target` to the locale in Brownian_Motion, like
  `borel_brownian_motion`. That is a statement change upstream, which needs one
  heap rebuild and an SdL check. It is not a SOUNDNESS issue: the constructed
  instance already has `proc_target = borel`. Recommendation: keep it a premise.
- **D5 exact form.** The stopped integral as an exact `ito_vec_integral_rep` is
  deferred, because the representation is only AE continuous. The AE form is
  what downstream uses need.

## 6. Decisions taken (orchestrator, 2026-12-10, under the standing rules)

- **U1: (b).** Do both parts of the bridge (M1–M7), per SdL Decision 6 (most general
  version in scope).
- **U2: premise.** Keep `sets (proc_target V) = sets borel` as a premise. Adding it to the
  upstream locale would only narrow it.
- **D5 exact form:** stays in scope (Decision 6) as a later step after step 9. The AE form
  comes first.
- **Placement (memory).** Checks that reprocess all of Ito_Integral peaked at about 17 GB on
  the host, so the MD.2 lemmas do not go into ROOT theories during development. They go into
  a new theory `thys/Ito_Vector_Integral_Local.thy`, which imports `Ito_S2_Vector` and
  `Ito_Local_Bridge` and stays outside ROOT until step 10. That includes the scalar D1 lemmas
  and D7. Development uses an IC2 server on the existing `Ito_Integral` heap. Step 10
  registers the theory after `Ito_S2_Vector` and runs one integrated build. The same applies
  to `Multi_Brownian_Euclidean.thy` (step 17).

## 7. Progress

- [x] Step 1 (D1): `ito_horizon_cut_local_integral_at`, `local_ito_integral_rep_integral_at`
  in `context ito_horizon` of the new `thys/Ito_Vector_Integral_Local.thy` (not in ROOT),
  with the design's statements. IC2 `ito_dev` `ok`, 0 sorry.
- [x] Steps 2–3 (D3): `ito_vec_horizon_cut`, `_inner`, `ito_vec_integral_rep_compare_horizon`,
  `_compare_stop`, `ito_vec_integrable_horizon_cut`, `ito_vec_integral_rep_horizon_cut_exists`,
  `_agree`, `_restrict`, with the design's statements (only `fixes` type annotations added).
  IC2 `ok`, 0 sorry.
- [x] Steps 4–5 (D4, D5 AE form): `ito_vec_integral_rep_integral_at`,
  `ito_vec_horizon_cut_integral_at` (premise `ito_driver`, as designed), `ito_vec_cutoff`,
  `_inner`, `predictable_ito_vec_cutoff`, `ito_vec_integral_rep_stop` (AE form). Design
  statements verbatim. IC2 `ok`, 0 sorry. The D5 exact form remains open.
- [x] Steps 6–7 (D2): `ito_raw_local_martingale_witness_zero`, `_scale`, `_add` (common
  sequence `min ρ1 ρ2`, via `martingale_ito_stop_predictable_version` and `ito_stop_min`),
  `_sum`, in `context filtered_probability_space`. Design statements verbatim. IC2 `ok`, 0 sorry.
- [x] Steps 8–9 (D6, D7): `ito_vec_integral_rep_local_martingale`,
  `_coordinate_local_martingale`, `relative_multi_brownian.brownian_vec_integral_local_martingale`;
  `ito_vec_integral_rep_isometry`, `_S2`, `ito_vec_horizon_cut_isometry`, `_S2`,
  `brownian_vec_integral_isometry`, `_S2`, derived from the MD.7 prefix lemmas. Helpers
  added: `local_ito_integral_rep_raw_local_martingale_witness`, `_isometry_core`,
  `_S2_core`, `relative_multi_brownian.orthogonal_drivers_brownian`.
- [x] Step 10: `Ito_Vector_Integral_Local` registered in ROOT after `Ito_S2_Vector`, plus README.
  Integrated 2025-2 `Ito_Integral` build passed (5:24, no Error/SORRY/Legacy; Windows minimum
  5.8 GiB). Remaining for MD.2: the exact D5 form (stays in scope).
- [x] Steps 11–12 (M1, M2): new `thys/Multi_Brownian_Euclidean.thy` (not in ROOT):
  `euclidean_component`, `multi_vec_process` and their source/target/index/apply lemmas,
  `increment_indep_coordinates`, `euclidean_component_borel_brownian_motion` (Borel-target
  premise, U2). Helpers: `euclidean_component_measurable`, `increment_measurable`. IC2 `ok`, 0 sorry.
  Paused here by SdL Decision 22 (SdL-facing work first); next: step 13 (M3, O).
- [x] Step 13 (M3): `prob_space.indep_vars_vec_blocks`, design statement verbatim (no library
  fact; `indep_vars_def2` + `indep_setsI`, products reassociated by `prod.Sigma`). IC2 `ok`, 0 sorry.
- [x] Steps 14–15 (M4, M5): `euclidean_multi_borel_brownian_motion`,
  `euclidean_natural_relative_multi_brownian`, `constructed_euclidean_relative_multi_brownian`,
  `euclidean_component_brownian_process_apply`, `euclidean_relative_multi_brownianI`. Design
  statements verbatim. IC2 `ok`, 0 sorry.
- [x] Steps 16–17 (M6, M7): `relative_multi_brownian.multi_vec_euclidean_brownian_motion`,
  `multi_vec_adapted`, `multi_vec_independent_future`, `euclidean_component_multi_vec`;
  corollaries `multi_vec_euclidean_brownian_motion'`, `relative_multi_brownian_multi_borel`,
  `multi_wiener_euclidean_brownian_motion`. Design statements verbatim; `indep_increments` via
  `indep_sets_increments_filtration_gen` on the vector increment directly. Theory registered in
  ROOT after `Multi_Wiener_Shift_Markov`; README line. Integrated 2025-2 build passed (14:01,
  no Error/SORRY/Legacy). MD.1 complete.
- [x] Step 18 (D5 exact form): the exact form is true as stated, with no extra hypothesis.
  `local_ito_integral_rep` asks for a progressive `J` (plus `J 0 = 0`, AE continuity,
  stage classes), and stopping preserves progressivity: `ito_stop τ` is adapted and
  continuous everywhere, hence progressive (`continuous_adapted_predictable`), so
  `(s, w) ↦ (ito_stop τ s w, w)` maps `restrict_space borel {0..t} ⊗ F t` to itself and
  composes with the progressive `J`; the AE continuity of `J` is not needed for this.
  New in `Ito_Vector_Integral_Local.thy`, after `ito_vec_integral_rep_stop`:
  `filtered_probability_space.progressive_ito_stop`,
  `ito_bracket.local_ito_integral_rep_AE_cong` (an indistinguishable progressive,
  AE-continuous, zero-at-0 process is again a representative),
  `ito_bracket.local_ito_integral_rep_cutoff_exact`, and
  `ito_vec_integral_rep_stop_exact` (goal statement verbatim, hypotheses of
  `ito_vec_integral_rep_stop`). Developed in a scratch theory outside ROOT: IC2 `ito_dev`
  `ok`, 0 sorry. MD.2 complete. Integrated 2025-2 build passed (12:11, no Error/SORRY/Legacy).
