# MD.9: continuous flow in the initial value for d ≥ 2. Design (2026-12-11)

Design only. Written against Ito_Integral `664dd60` (master) and Isabelle-SdL
`f5787da`, and against Isabelle-SdL `PLAN.md` (Appendix, "Generalisation table" row
"Flow continuous in the initial value (d ≥ 2)", the MD.6b design note at lines
1590–1625, MD.9 at line 1895, and "PaperLib proof references"). No `.thy` file in
`ROOT` was changed.

**Prover status.** All new statements in §3 and §4 type-check on the Isabelle2025-2
server `ito_dev` (heap `Ito_Integral`) in a scratch theory importing
`Ito_Param_Flow_Vector`, `Ito_Dynkin_Vector_Extras` and `Ito_Flow`. The check returned
`ok`, and `query sorry` listed exactly the 10 intended `sorry`s. The scratch theory
has since been deleted. Library facts cited as existing were found with
`find_theorems` in that context or read from project sources.

---

## 1. Consumers: what SdL needs from x-continuity for d ≥ 2

**Finding: no SdL theorem needs MD.9. This confirms Decision 22.**

Every use of a flow that is continuous in `x` is in the scalar chain:

| SdL theory | Flow used | Needs x-continuity? |
|---|---|---|
| `SDE/SdL_SDE_sem.thy` (`sde_flow`, `sde_slice_flow`, lines 78–134) | scalar `ito_lsde_flow`, `ito_lsde_flow_exists` | yes, but d = 1, done (5b.2a) |
| `SDE/SdL_SDE_sem.thy` `SDE_ville_random_aux` (l. 1748, used at l. 1909) → `diff_random_sc` | scalar `ito_lsde_flow_substitution` | yes, d = 1, done |
| `SDE/SdL_SDE_sem.thy` `sde_pflow` (l. 294) | scalar `ito_lsde_param_flow` (stated through `ito_lsde_flow`) | d = 1, done |
| `SDE/SdL_SDE_Kernel_MD.thy`, `SdL_SDE_Sem_MD.thy`, `SdL_SDE_Ville_MD.thy` | `ito_lsde_param_flow_multi_md` (per `(p, x)`), `pflow_good`/`pflow_reg` (time-only certification), `ito_lsde_param_flow_multi_md_good_AE`, `ville_natural_kernel_multi_md_random` (freezing) | **no** |
| `SDE/SdL_SDE_Scalar.thy` `SDE1_ville_random` (l. 72) | derived from `SDE_md_ville_random` with `'v = real` | no |
| `Fresh/SHP_Fresh_Time.thy` (l. 2082) | the text records that flow substitution is no longer needed | no |

The vector random-start results (`SDE_md_ville_random_integral`, `SDE_md_ville_random`)
freeze an independent initial value against the natural future algebra
(`Ito_Natural_Freeze`, `Ito_Param_Ville_Random`). They never substitute a random start
into a flow. `SdL_SDE_Sem_MD.thy` l. 343 says so explicitly: "no selection across starts
and no substitution of a random start in an almost-sure fact". Even the scalar program
`SDE1` now inherits its random-start rule from the vector one. A grep of SdL for
`sorry` outside prototypes finds nothing.

**What MD.9 would enable** (none of it planned in PLAN):
1. **One null set for all starts.** Statements of the form `AE w. ∀x∈G. …`, for example
   robust safety of a whole compact set of initial states
   (`P(∃x∈K. the run from x leaves S)`), or pathwise comparison across starts. The
   per-`(p, x)` flow gives only `∀x. AE w. …`.
2. **Substitution of a random start without independence.** One could substitute
   `Φ (ξ w) t w` for an `F₀`-measurable start `ξ` under a filtration where freezing
   is unavailable. SdL's filtrations are all natural or augmented natural, where
   freezing already works.
3. **Foundations for later work.** A homeomorphism or differentiable flow, and hence
   Malliavin or hypoelliptic arguments. These are far off.
4. **Feller continuity** (`x ↦ E f(Xˣ_t)` continuous). This does *not* need MD.9:
   continuity in probability is enough, and it follows from the moment estimate
   (layer M below) without Kolmogorov. This "MD.9-lite" is worth knowing about if a
   continuity-in-state rule is ever wanted.

---

## 2. What exists, and the routes

### Existing foundations

- **Kolmogorov.** The AFP `Kolmogorov_Chentsov` (under Brownian_Motion) has a single
  **real** index (time intervals); `Euclidean_Brownian_Motion` uses it for time only.
  `Dyadic_Extras.kolmogorov_dyadic_holder` is pseudo-distance chaining over a real
  dyadic interval. It needs moments `E d(x,y)^a ≤ C|x−y|^{1+β}`: one parameter.
  There is no multi-parameter or cube version.
- **How the scalar flow gets x-continuity** (`Ito_Flow.ito_flow_exists`):
  `ito_flow_L2_stability` gives `E sup_{[0,T]} |Xˣ−Xʸ|² ≤ C|x−y|²` (Picard-rep +
  `gronwall_monotone_set`). It applies `kolmogorov_dyadic_holder` with
  `d x y w = sup_t |Xˣ_t − Xʸ_t|`, `a = 2`, `1+β = 2`, so it chains in `x` only, with
  values in path space. `dyadic_path_extension` then extends from dyadic `x`, and
  `ito_flow_AE_limit` identifies the limit. `Ito_Local_Flow` localises with cutoffs
  and an exhaustion. **For d parameters, chaining needs exponent > d, so p = 2 fails
  for every d ≥ 2.** L^p moments with p > d are unavoidable.
- **Moments.** There is no BDG and no Doob L^p (p > 2). Doob L² exists for continuous
  martingales: `filtered_probability_space.ito_continuous_martingale_maximal`
  (`Ito_Process`), `E (sup_{[0,u]}|N|)² ≤ 4 E N_u²`. The vendored
  `doob/Doob_Inequality` has the weak maximal inequality and L² only.
- **Itô / Dynkin for vector processes.** `md_multi_ito_formula_finite`
  (`Ito_Multi_Formula`, multi-driver, needs bounded `Df` along the path),
  `md_dynkin_formula_local`, and **`ito_lsde_process_multi_md.dynkin_martingale_multi_md`**
  (`Ito_Dynkin_Vector` l. 1143). The last says: for `U ∈ ito_lsde_inner G` and
  `ito_c2_on_md V f Df D2f`, the Dynkin process stopped at the exit from `U` is an
  `ito_augment M F`-martingale. C² by composition comes from
  `ito_c2_on_md_compose_real_on` and `ito_c2_on_md_blinfun_affine` (`Ito_Dynkin_Vector_Extras`).
- **SDE layer.** `ito_strong_solution_md`, `brownian_multi_strong_solution_md_{exists,unique}`
  (global Lipschitz, `Ito_Picard_Vector`), `ito_lsde_props_multi_md_{exist,unique}`,
  `ito_lsde_props_multi_md_process` (`Ito_Local_Lipschitz_SDE_Vector`, `Ito_Dynkin_Vector`),
  `ito_lsde_cutoff_md`. There is no non-explosion lemma for globally Lipschitz
  coefficients.
- **PaperLib.** `formal-papers` is at `~/Documents/Isabelle/formal-papers`.
  `BurkholderLp.lean` lifts an everywhere-continuous-martingale BDG
  (`ParabolicSPDE/MartingaleBDG`) and is too heavy to port for this purpose.
  `KolmogorovContinuity/EuclideanExt.lean` `exists_holderModification_euclideanSet`
  takes moments `E d^p ≤ M|x−y|^q` with `q > d`, the same hypothesis as K3 below.
  Port only its counting idea (≈ d·2^{nd} neighbour pairs per level). Its
  covering-number machinery is not needed.

### Route (i): Kolmogorov on cubes, with L^{2m} moments. **Recommended.**

- **Moment estimate without BDG.** Apply the Itô formula to the **even polynomial**
  `f_m(u,v) = (‖u−v‖²)^m` on the **pair process** `(Xˣ, Xʸ)`, which solves the
  doubled SDE on `'v × 'v` with coefficients `(b u, b v)` and `(σᵢ u, σᵢ v)`. Its
  generator satisfies `|𝓛f_m| ≤ K_m f_m`, with
  `K_m = m(2L_b + (2m−1)ΣᵢL_i²)`. The Dynkin martingale of the existing
  `dynkin_martingale_multi_md`, stopped at the exit from a ball, gives:
  - (pointwise) `E f_m(Z_{t∧τ}) ≤ f_m(z₀) + K_m∫₀ᵗ E f_m(Z_{s∧τ}) ds`, so by Gronwall
    and Fatou `E‖Δ_t‖^{2m} ≤ e^{K_m t}‖x−y‖^{2m}`, for any m;
  - (sup) `sup_{t≤T} f_m(Z_{t∧τ}) ≤ f_m(z₀) + K_m∫₀ᵀ f_m(Z_{s∧τ}) ds + sup_t|N_t|`. Doob L²
    gives `E sup|N| ≤ 2 (E N_T²)^{1/2}`, and
    `N_T = f_m(Z_{T∧τ}) − f_m(z₀) − ∫𝓛f_m`, so
    `E N_T² ≤ 3(E f_{2m} + f_{2m}(z₀) + T K_m²∫E f_{2m})`, which is O(‖x−y‖^{4m}) by
    the pointwise bound at 2m (using `f_m² = f_{2m}`). Hence
    `E sup_{t≤T}‖Xˣ_t−Xʸ_t‖^{2m} ≤ C‖x−y‖^{2m}`.
  - This needs **neither BDG nor Doob L^p**: only the existing Dynkin martingale,
    Doob L² and Gronwall.
- **Kolmogorov.** Take `m = DIM('v)`, `a = 2d`, `d + β = 2d` (β = d), and `γ = 1/4 < β/a`.
  Use the pseudo-distance `d x y w = sup_{t∈[0,n]}‖Φ x t w − Φ y t w‖` as in the
  scalar proof, so there is no chaining in time.
- **Missing foundations.** Cube chaining (K), the moment layer (M), the vector global
  flow (F) and the local flow (L). See §5 for sizes.

### Route (ii): the coordinate trick. **Rejected.**

- It reduces to the scalar machinery coordinate by coordinate, or applies the 1-D
  Kolmogorov in `x₁` with `x'` frozen as a parameter.
- For a coupled system the coordinates `Xˣ•c` are not scalar SDE solutions in their
  own coordinate, so the scalar flow theorems do not apply. That is unsound for
  coupled drift and diffusion. For decoupled systems it is sound but useless.
- 1-D chaining in `x₁` for each fixed dyadic `x'` gives only **separate** continuity,
  with a Hölder constant that depends on the line. Separate continuity does not give
  joint continuity. Making the constant uniform over lines is exactly the
  d-dimensional union bound, so the trick saves nothing.
- The scalar `pflow_cert` trick (`q − x + Φ p x r w`) is a time-only certification.
  It already serves the per-`(p, x)` vector flow and does not touch x-continuity.

### Route (iii): the globally Lipschitz case first. **Adopted as staging.**

This is how the scalar chain was built (`Ito_Flow`, then `Ito_Local_Flow`).
- **Phase 1** = K + M + F gives `ito_flow_md`: global Lipschitz, every path jointly
  continuous in `(x, t)`.
- **Phase 2** = L gives `ito_lsde_flow_multi_md` for open `G` and locally Lipschitz
  coefficients, by cutoff and exhaustion as in `ito_lsde_flow_exists`.
- **Phase 3** (optional) adds substitution.
- A parametric continuous flow (the vector analogue of the scalar
  `ito_lsde_param_flow`, which is continuous in `x`) is **out of scope**: it needs
  parametric Kolmogorov and has no consumer.

### Further variants, noted only

- **Additive noise** (σᵢ constant). Pathwise Gronwall gives
  `‖Xˣ_t − Xʸ_t‖ ≤ e^{L t}‖x−y‖` for every ω, so there is no Kolmogorov and no moments.
  About 400 lines, but too special to be useful.
- **MD.9-lite.** Layer M alone (about 1,150 lines) gives continuity in probability,
  hence Feller continuity, without any chaining.

---

## 3. Exact statements for the first steps (type-checked)

The convention follows the scalar chain: solutions are for the augmented filtration
`ito_augment M F`, in `context relative_multi_brownian` (so `'i::finite`, and
`X i = process (W i)`).

### K2/K3: Kolmogorov on dyadic cubes (`thys/Dyadic_Cube.thy`, imports `Dyadic_Extras`)

```isabelle
definition dyadic_cube :: "real ⇒ real ⇒ 'v::euclidean_space set" where
  "dyadic_cube lo hi = {x. ∀c∈Basis. x ∙ c ∈ dyadic_interval lo hi}"

definition dyadic_cube_floor :: "nat ⇒ 'v::euclidean_space ⇒ 'v" where
  "dyadic_cube_floor k x = (∑c∈Basis. dyadic_floor k (x ∙ c) *⇩R c)"

lemma dyadic_chaining_cube:
  fixes d :: "'v::euclidean_space ⇒ 'v ⇒ real" and γ lo hi :: real and N :: nat
  assumes nonneg: "⋀x y. 0 ≤ d x y" and sym: "⋀x y. d x y = d y x"
    and tri: "⋀x y z. d x z ≤ d x y + d y z"
    and refl: "⋀x. x ∈ dyadic_cube lo hi ⟹ d x x = 0"
    and step: "⋀n x c. N ≤ n ⟹ c ∈ Basis ⟹
       (∀c'∈Basis. ∃k::int. x ∙ c' = real_of_int k / 2 ^ n) ⟹
       (∀c'∈Basis. lo ≤ x ∙ c' ∧ x ∙ c' ≤ hi) ⟹ x ∙ c + (1/2) ^ n ≤ hi ⟹
       d x (x + (1/2) ^ n *⇩R c) ≤ ((1/2) powr γ) ^ n"
    and γ: "0 < γ"
  shows "∃B. ∀x∈dyadic_cube lo hi. ∀y∈dyadic_cube lo hi. d x y ≤ B * norm (x - y) powr γ"

lemma (in prob_space) kolmogorov_dyadic_cube_holder:
  fixes d :: "'v::euclidean_space ⇒ 'v ⇒ 'a ⇒ real" and a β C γ lo hi :: real
  assumes meas: "⋀x y. d x y ∈ borel_measurable M"
    and nonneg: "⋀x y w. 0 ≤ d x y w" and sym: "⋀x y w. d x y w = d y x w"
    and tri: "⋀x y z w. d x z w ≤ d x y w + d y z w"
    and pos: "0 < a" "0 < β" "0 ≤ C"
    and moment: "⋀x y. x ∈ cbox (∑c∈Basis. lo *⇩R c) (∑c∈Basis. hi *⇩R c) ⟹
       y ∈ cbox (∑c∈Basis. lo *⇩R c) (∑c∈Basis. hi *⇩R c) ⟹
       (∫⇧+w. ennreal (d x y w powr a) ∂M) ≤ ennreal (C * norm (x - y) powr (real DIM('v) + β))"
    and γ: "0 < γ" "γ < β / a"
  shows "AE w in M. ∃B. ∀x∈dyadic_cube lo hi. ∀y∈dyadic_cube lo hi. d x y w ≤ B * norm (x - y) powr γ"
```

Sketches.
- **K2 (O).** Model the proof on `dyadic_chaining`. For `x` in the cube, the floors
  `x_k = dyadic_cube_floor k x` move each coordinate by 0 or 2^{-(k+1)} from level k to
  k+1. That is at most d neighbour steps, so
  `d(x_k, x_{k+1}) ≤ d·r^{k+1}`, with `r = (1/2) powr γ`. A dyadic point has a finite
  level, so `x_k = x` eventually. For `2^{-(n+1)} < ‖x−y‖ ≤ 2^{-n}` with n ≥ N, the
  floors `x_n` and `y_n` differ by at most one grid step per coordinate, so the
  bound is `(2d/(1−r) + d)·r^n`. Pairs with `‖x−y‖ > 2^{-N}` are bounded by a chain of
  at most `d·(hi−lo)·2^N` level-N steps.
- **Bounds caveat.** Floors stay in `[lo, hi]` only when lo and hi are dyadic. Either
  state K2 for integer `lo`/`hi`, or keep the coordinate-range premise; the only use
  is `lo = −n`, `hi = n`.
- **K3 (S).** Copy `kolmogorov_dyadic_holder`, with the event
  `E n = ⋃ {neighbour pairs at level n} {r^n ≤ d}`. There are at most
  `d·(|hi−lo|+1)^d·2^{nd}` pairs, and each has probability
  `≤ C·2^{-n(d+β)}·2^{nγa}`, so the sum is geometric with ratio `2^{-(β−γa)}`.
  Finish with Borel–Cantelli and K2.

### M1: the Lyapunov polynomial (`thys/Ito_Flow_Moments_Vector.thy`, imports `Ito_Dynkin_Vector_Extras`, `Ito_Param_Flow_Vector`)

```isabelle
definition md_pair_drift :: "('v ⇒ 'v) ⇒ 'v × 'v ⇒ 'v × 'v" where
  "md_pair_drift b z = (b (fst z), b (snd z))"

definition md_pair_dist_pow :: "nat ⇒ 'v::euclidean_space × 'v ⇒ real" where
  "md_pair_dist_pow m z = (norm (fst z - snd z))⇧2 ^ m"

lemma md_pair_dist_pow_c2:
  fixes m :: nat
  obtains Df D2f where "ito_c2_on_md UNIV (md_pair_dist_pow m :: 'v::euclidean_space × 'v ⇒ real) Df D2f"
    and "⋀(b :: 'v ⇒ 'v) (σ :: 'i::finite ⇒ 'v ⇒ 'v) Lb Lc z. Lb-lipschitz_on UNIV b ⟹
      (⋀i. (Lc i)-lipschitz_on UNIV (σ i)) ⟹
      ¦ito_generator_md (md_pair_drift b) (λi. md_pair_drift (σ i)) Df D2f z¦ ≤
        real m * (2 * Lb + (2 * real m - 1) * (∑i∈UNIV. (Lc i)⇧2)) * md_pair_dist_pow m z"
    and "⋀z. 0 ≤ md_pair_dist_pow m z" "⋀z. (md_pair_dist_pow m z)⇧2 = md_pair_dist_pow (2 * m) z"
```

Sketch (S, with O for the inequality). Write `h z = ‖fst z − snd z‖²`, which is C² with
`Dh z k = 2⟨Δ, fst k − snd k⟩` and the constant `D2h`. `q r = r^m` is C² on UNIV, with
`q' = m r^{m−1}` and `q'' = m(m−1) r^{m−2}` (nat powers; the coefficient vanishes when
m ≤ 1). Apply `ito_c2_on_md_compose_real_on`. Then
`𝓛f = 2m r^{m−1}⟨Δ, δb⟩ + Σᵢ[m r^{m−1}‖δσᵢ‖² + 2m(m−1) r^{m−2}⟨Δ, δσᵢ⟩²]`.
Cauchy–Schwarz and Lipschitz bound each term in absolute value by
`(2mL_b + m(2m−1)L_i²)·r^m`.

### M3: the pair process is a global lsde process (same theory)

```isabelle
context relative_multi_brownian begin
lemma ito_lsde_pair_global:
  fixes b :: "'v::euclidean_space ⇒ 'v" and σ :: "'i ⇒ 'v ⇒ 'v"
  assumes b: "Lb-lipschitz_on UNIV b" and σ: "⋀i. (Lc i)-lipschitz_on UNIV (σ i)"
    and Y: "ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. x) (λ_. b) (λi _. σ i) Y"
    and Z: "ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. y) (λ_. b) (λi _. σ i) Z"
  obtains P ζ where "ito_lsde_props_multi_md UNIV (md_pair_drift b) (λi. md_pair_drift (σ i)) (λ_. (x, y)) P ζ"
    "AE w in M. ζ w = ∞ ∧ (∀t≥0. P t w = (Y t w, Z t w))"
end
```

Sketch (O, then S).
- Get `P, ζ` from `ito_lsde_props_multi_md_exist` (G = UNIV, K = {(x, y)}).
- For each ball `U_R`, the clause `ito_lsde_solution_md` with the cutoff taken to be
  the pair coefficients themselves (globally Lipschitz) yields a global strong
  solution `Z_R` of the pair system. `P = Z_R` up to the exit from `U_R`.
- **M2** (projection, S): `fst ∘ Z_R` and `snd ∘ Z_R` are strong solutions of the
  `'v`-system. The witnesses are those of the basis vectors `(c, 0)` and `(0, c)` of
  `'v × 'v`.
- `brownian_multi_strong_solution_md_unique` (applied in the augmented copy
  `relative_multi_brownian_ito_augment`) then gives `Z_R = (Y, Z)` a.s. for all R at once.
- `(Y, Z)` is continuous on `[0, ∞)` a.s. Its exit times from `U_R` therefore tend to
  ∞, so `ζ = ⨆ exits = ∞` by the lifetime clause.

### M4/M5: the moment theorems (same theory)

```isabelle
theorem ito_flow_md_moment_pointwise:
  fixes b :: "'v::euclidean_space ⇒ 'v" and σ :: "'i ⇒ 'v ⇒ 'v" and m :: nat
  assumes b: "Lb-lipschitz_on UNIV b" and σ: "⋀i. (Lc i)-lipschitz_on UNIV (σ i)"
  obtains K where "0 ≤ K"
    "⋀x y Y Z t. ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. x) (λ_. b) (λi _. σ i) Y ⟹
      ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. y) (λ_. b) (λi _. σ i) Z ⟹ 0 ≤ t ⟹
      (∫⇧+w. ennreal (norm (Y t w - Z t w) ^ (2 * m)) ∂M) ≤ ennreal (exp (K * t) * norm (x - y) ^ (2 * m))"

theorem ito_flow_md_Lp_stability:
  fixes b :: "'v::euclidean_space ⇒ 'v" and σ :: "'i ⇒ 'v ⇒ 'v" and m :: nat
  assumes b: "Lb-lipschitz_on UNIV b" and σ: "⋀i. (Lc i)-lipschitz_on UNIV (σ i)" and T: "0 ≤ T"
  obtains C where "0 ≤ C"
    "⋀x y Y Z. ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. x) (λ_. b) (λi _. σ i) Y ⟹
      ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. y) (λ_. b) (λi _. σ i) Z ⟹
      (∫⇧+w. ennreal ((⨆t∈{0..T}. norm (Y t w - Z t w)) ^ (2 * m)) ∂M) ≤ ennreal (C * norm (x - y) ^ (2 * m))"
```

Each internal lemma should be stated for the **stopped** pair `P (ito_stop τ_R t w)`,
uniformly in R, because M5 needs M4 at exponent 4m in stopped form. The limit R → ∞
comes last: Fatou (`nn_integral_liminf`) for M4, and monotone convergence for M5.
- **M4 (O/S).** Expectation zero for `ito_dynkin_process` at time t (martingale value at
  0 is 0); `f ≥ 0`; `|𝓛f| ≤ K f`. Then
  `m(s) = E f(P_{s∧τ})` is bounded (f is bounded on the closed ball) and measurable
  in s (Tonelli), so `gronwall_monotone_set` applies.
- **M5 (O).** Use `ito_continuous_martingale_maximal` on the stopped Dynkin martingale:
  it is in L², being bounded on `[0, T]`. Then the decomposition argument of §2(i).

### F: the global flow (`thys/Ito_Flow_Vector.thy`)

```isabelle
definition (in relative_multi_brownian) ito_flow_md ::
  "('v::euclidean_space ⇒ 'v) ⇒ ('i ⇒ 'v ⇒ 'v) ⇒ ('v ⇒ real ⇒ 'a ⇒ 'v) ⇒ bool" where
  "ito_flow_md b σ Φ ⟷
    (∀x. ito_strong_solution_md M (ito_augment M F) X (λ_ t _. t) (λ_. x) (λ_. b) (λi _. σ i) (Φ x)) ∧
    (∀x w. Φ x 0 w = x) ∧ (∀w. continuous_on (UNIV × {0..}) (λ(x, t). Φ x t w))"

theorem (in relative_multi_brownian) ito_flow_md_exists:
  assumes "Lb-lipschitz_on UNIV b" "⋀i. (Lc i)-lipschitz_on UNIV (σ i)"
  obtains Φ where "ito_flow_md b σ Φ"
```

### L: the local flow (`thys/Ito_Local_Flow_Vector.thy`)

`ito_lsde_flow_multi_md G b σ Φ ζ` is the clause-for-clause analogue of the scalar
`ito_lsde_flow`, with `ito_lsde_props_multi_md` in place of `ito_lsde_props`, and
`ito_lsde_flow_multi_md_exists` assumes `open G` and `⋀i. ito_lsde_coeffs G b (σ i)`.
Both type-check.

---

## 4. Step plan

Tags: O = Opus (design, statements, research-level proofs), S = Sonnet (fill against
fixed statements). Each step lands sorry-free in a new theory kept **out of ROOT**
while it is developed (the AGENTS.md pitfall). Register the theories at the end of
each phase.

**Phase 1: global Lipschitz flow**
1. **S** K1 `Dyadic_Cube`: `dyadic_cube`, `dyadic_cube_floor`, countability, floor
   membership, floor error `≤ √d·2^{-k}`, eventual equality on dyadic points. (100)
2. **O** K2 `dyadic_chaining_cube` (statement above). (350: O 150, S 200)
3. **S** K3 `kolmogorov_dyadic_cube_holder` (statement above; template
   `kolmogorov_dyadic_holder`). (220)
4. **S** K4 `dyadic_path_extension_cube`, mirroring `dyadic_path_extension`, with
   `dyadic_cube_floor` and `'u::euclidean_space` values, plus a `'v` version of
   `jointly_measurable_continuous_xt`. (250)
5. **S/O** M1 `md_pair_dist_pow_c2` (statement above). (200: O 50)
6. **S** M2 pair projection, and Lipschitz and growth constants for the pair
   coefficients (`brownian_multi_picard_md` premises). (200)
7. **O** M3 `ito_lsde_pair_global` (statement above). (220: O 120)
8. **O/S** M4 `ito_flow_md_moment_pointwise`, stopped form first. (250: O 100)
9. **O** M5 `ito_flow_md_Lp_stability`. (300: O 150)
10. **S** F1–F4: an everywhere-continuous md solution (as `ito_lipschitz_solution_continuous`),
    `ito_flow_md` and its measurability, the AE limit along `dyadic_cube_floor`
    (deterministic starts, from M5 with m = 1), and `ito_flow_md_exists`, using
    `m = DIM('v)`, a = 2d, β = d, γ = 1/4. (560: O 60)
11. **S** Register `Dyadic_Cube`, `Ito_Flow_Moments_Vector` and `Ito_Flow_Vector` in
    ROOT and README; run the 2025-2 build.

**Phase 2: local flow**

12. **S** Generalise the real-typed helpers of `Ito_Local_Flow` in place: `ito_flow_tube`,
    `ito_flow_agree_extend`, `ito_exit_time_lsc`, `jointly_measurable_flow_trunc/_at`,
    `jointly_measurable_exit_le`, `ito_lsde_glue_joint_measurable`. Move the `x`
    type from `real` to `'x::{euclidean_space}` (the dedup preference); the
    scalar uses become instances. (150)
13. **O/S** `ito_lsde_flow_multi_md` and `_exists` via `ito_lsde_cutoff_md`,
    `ito_lsde_exhaust` and the scalar sketch (steps 1–6 of `ito_lsde_flow_exists`).
    (750: O 150)

**Phase 3 (optional): substitution** (`ito_flow_md_substitution`,
`ito_lsde_flow_multi_md_substitution`, F₀ pasting for md solutions). (400 S)

---

## 5. Cost estimate

| Layer | Content | Lines | O | S |
|---|---|---|---|---|
| K | cube chaining, cube Kolmogorov, cube path extension | 920 | 150 | 770 |
| M | Lyapunov polynomial, pair projection and identification, pointwise and sup moments | 1,170 | 320 | 850 |
| F | global vector flow | 560 | 60 | 500 |
| **Phase 1** | **globally Lipschitz flow** | **2,650** | **530** | **2,120** |
| L | local flow (helpers generalised in place, plus the new local flow) | 900 | 150 | 750 |
| **Phases 1–2** | **`ito_lsde_flow_multi_md`** | **3,550** | **680** | **2,870** |
| Phase 3 | substitution | 400 | 0 | 400 |
| Total | | about 3,950 | about 680 | about 3,270 |

These are consistent with, but above, the PLAN table's 2,000–3,000. The excess is
the local flow. Expect ±30%.

**Main risks.**
- (a) M3: exit-time bookkeeping for the pair under `ito_lsde_solution_md`.
- (b) M1: derivative algebra with blinfuns. `ito_c2_on_md_compose_real_on`
  removes most of it.
- (c) K2: grid bookkeeping in `'v` via `Basis`.

None needs new probability theory beyond what is listed in §2.

---

## 6. Recommendation and user decisions

**Recommendation.** No SdL theorem needs MD.9 (§1). Treat it as a library-completeness
item, not a milestone on SdL's critical path:
- If it is done, use route (i), staged as (iii). The key design choice is to get
  L^{2m} sup-moments from the polynomial Lyapunov function `‖u−v‖^{2m}` on the pair
  process, through the existing `dynkin_martingale_multi_md` and Doob L². This avoids
  BDG and Doob L^p entirely.
- Do Phase 1 first. It gives a self-contained, citable result (a continuous stochastic
  flow for globally Lipschitz multi-driver SDEs).
- Do Phase 2 only if a consumer appears.

**Decisions for the user.**
- **U1: do MD.9 at all?**
  - Options: (a) close MD.9 as "not needed by SdL; deferred indefinitely";
    (b) Phase 1 only (≈ 2,650 lines); (c) Phases 1–2 (≈ 3,550);
    (d) MD.9-lite, layer M only (≈ 1,150), which gives continuity in probability and
    Feller continuity.
  - Recommendation: (a), or (b) if the library should state a vector flow theorem.
- **U2: dedup.** Should Phase 2 generalise `Ito_Local_Flow`'s helpers in place
  (recommended)? A larger option is to re-derive the scalar `ito_flow` and
  `ito_lsde_flow` as the `'v = real`, `'i = unit` instance and delete the scalar
  Kolmogorov chain. Not recommended now: `Ito_Param_Flow` (about 40 references),
  `Param_Limit`, `Ito_Regular_Hitting` and SdL's scalar `SdL_SDE_sem` depend on the
  scalar internals.
- **U3: parametric continuous flow** (the vector analogue of `ito_lsde_param_flow`):
  out of scope unless asked.
