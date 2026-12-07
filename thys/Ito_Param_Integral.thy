theory Ito_Param_Integral
  imports Ito_Integral.Ito_Local_Flow Ito_Integral.Param_Limit
begin

section \<open>Itô integrals depending measurably on a parameter\<close>

text \<open>For a family of continuous integrands depending measurably on a parameter, the Itô
  integrals have versions that are jointly measurable in the parameter, time and outcome
  (Stricker and Yor). The integrands are truncated at level @{term k}; for each truncation
  the left Riemann sums along dyadic grids converge, uniformly on compacts in mean, to the
  integral, and @{thm [source] prob_space.param_limit_version} chooses a jointly measurable
  limit. A second application removes the truncation.\<close>

subsection \<open>Preliminaries\<close>

definition ito_clip :: "real \<Rightarrow> real \<Rightarrow> real" where
  "ito_clip c x = max (- c) (min c x)"

lemma ito_clip_bound: "0 \<le> c \<Longrightarrow> \<bar>ito_clip c x\<bar> \<le> c"
  by (simp add: ito_clip_def)

lemma ito_clip_err: "0 \<le> c \<Longrightarrow> \<bar>ito_clip c x - x\<bar> \<le> \<bar>x\<bar>"
  by (simp add: ito_clip_def)

lemma ito_clip_eq: "\<bar>x\<bar> \<le> c \<Longrightarrow> ito_clip c x = x"
  by (simp add: ito_clip_def)

lemma continuous_on_ito_clip [continuous_intros]:
  "continuous_on S f \<Longrightarrow> continuous_on S (\<lambda>x. ito_clip c (f x))"
  unfolding ito_clip_def by (intro continuous_intros)

lemma measurable_ito_clip [measurable]: "ito_clip c \<in> borel_measurable borel"
  unfolding ito_clip_def by measurable

lemma ito_clip_tendsto: "(\<lambda>k::nat. ito_clip (real k) x) \<longlonglongrightarrow> x"
proof -
  obtain N :: nat where "\<bar>x\<bar> \<le> real N" using real_arch_simple by blast
  then have "\<forall>k\<ge>N. ito_clip (real k) x = x"
    by (intro allI impI ito_clip_eq) (auto intro: order_trans)
  then show ?thesis by (intro tendsto_eventually) (auto simp: eventually_sequentially)
qed

lemma capped_dyadic_stieltjes_sum_zero:
  "0 \<le> T \<Longrightarrow> capped_dyadic_stieltjes_sum T g v n 0 = 0"
  unfolding capped_dyadic_stieltjes_sum_def Let_def by simp

lemma capped_dyadic_stieltjes_sum_freeze:
  "0 \<le> T \<Longrightarrow> T \<le> t \<Longrightarrow> capped_dyadic_stieltjes_sum T g v n t = capped_dyadic_stieltjes_sum T g v n T"
proof -
  assume T: "0 \<le> T" and t: "T \<le> t"
  have e: "min (max 0 t) (T * real k / 2 ^ n) = min (max 0 T) (T * real k / 2 ^ n)" if "k \<le> 2 ^ n" for k
  proof -
    have "T * real k / 2 ^ n \<le> T"
      using that T by (simp add: field_simps mult_left_le) (metis mult_left_mono of_nat_le_iff of_nat_numeral of_nat_power)
    then show ?thesis using T t by simp
  qed
  show ?thesis unfolding capped_dyadic_stieltjes_sum_def Let_def
  proof (intro sum.cong refl)
    fix x :: nat assume "x \<in> {..<2 ^ n}"
    then have "x \<le> 2 ^ n" "Suc x \<le> 2 ^ n" by auto
    note e1 = e[OF this(1)] and e2 = e[OF this(2)]
    show "g (min (max 0 t) (T * real x / 2 ^ n)) * (v (min (max 0 t) (T * real (Suc x) / 2 ^ n)) - v (min (max 0 t) (T * real x / 2 ^ n))) =
      g (min (max 0 T) (T * real x / 2 ^ n)) * (v (min (max 0 T) (T * real (Suc x) / 2 ^ n)) - v (min (max 0 T) (T * real x / 2 ^ n)))"
      by (simp only: e1 e2)
  qed
qed

context ito_horizon
begin

lemma ito_integral_at_diff:
  assumes H: "H \<in> ito_L2_space bracket_energy" and J: "J \<in> ito_L2_space bracket_energy"
    and t: "t \<in> {0..T}" and Y: "Y \<in> ito_integral_at H t" and Z: "Z \<in> ito_integral_at J t"
  shows "(\<lambda>w. Y w - Z w) \<in> ito_integral_at (\<lambda>z. H z - J z) t"
proof -
  have b: "0 \<le> t" "t \<le> T" using t by auto
  interpret small: ito_horizon M F X A t by unfold_locales (rule b(1))
  have HL: "H \<in> ito_L2_space small.bracket_energy" and JL: "J \<in> ito_L2_space small.bracket_energy"
    using horizon_input_L2[OF b H] horizon_input_L2[OF b J] by simp_all
  have YL: "Y \<in> ito_L2_space M" and ZL: "Z \<in> ito_L2_space M"
    using ito_integral_at_class[OF b H] ito_integral_at_class[OF b J] Y Z by (auto simp: ito_L2_class_def)
  have "small.ito_terminal_integral (ito_L2_class small.bracket_energy (1 *\<^sub>R H + (-1) *\<^sub>R J)) =
    ito_L2_class M (1 *\<^sub>R Y + (-1) *\<^sub>R Z)"
    by (rule small.ito_terminal_integral_linear[OF HL JL]) (use Y Z in simp_all)
  moreover have "1 *\<^sub>R H + (-1) *\<^sub>R J = (\<lambda>z. H z - J z)" "1 *\<^sub>R Y + (-1) *\<^sub>R Z = (\<lambda>w. Y w - Z w)"
    by (auto simp: fun_eq_iff)
  moreover have "(\<lambda>w. Y w - Z w) \<in> ito_L2_space M"
    using spaceN_diff[OF YL ZL] by (simp add: minus_fun_def)
  ultimately show ?thesis by (simp add: ito_L2_class_def)
qed

end

subsection \<open>Approximation for a single parameter value\<close>

context relative_brownian_motion
begin

text \<open>Bounded continuous integrands: the capped dyadic Riemann sums converge to the
  integral process uniformly in time, in mean.\<close>

lemma brownian_riemann_approx:
  assumes T: "0 \<le> T" and G: "adapted_on {0..T} F G borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> B"
    and Q: "predictable_process M F 0 Q"
    and QL: "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Q t w = G t w"
  obtains I D where "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T" "adapted F I borel"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at M F X (\<lambda>t _. t) (case_prod Q) t"
    "\<And>n. D n \<in> borel_measurable M"
    "\<And>n. AE w in M. \<forall>t\<ge>0. ennreal \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
    "(\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
proof -
  interpret B: brownian_horizon W F T by unfold_locales (rule T)
  obtain I where I: "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T" "progressive_process M F 0 I" "adapted F I borel"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)" "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> B.energy.ito_integral_at (case_prod Q) t"
    "martingale M F 0 I"
    by (rule B.energy.ito_integral_process_progressive_exists[OF QL]) blast
  obtain bs C where g: "\<And>n. B.energy.ito_energy_grid (bs n) (C n)"
    and a: "(\<lambda>n. ito_L2_dist B.energy.bracket_energy (case_prod (ito_step 0 (bs n) (C n))) (case_prod Q)) \<longlonglongrightarrow> 0"
    and rs: "\<And>n t w. t \<in> {0..T} \<Longrightarrow> ito_grid_sum X 0 (bs n) (C n) t w =
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t"
    by (rule B.energy.bounded_adapted_dyadic_grid_approximation[OF G cont bound QL eq]) blast
  let ?S = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n)"
  let ?Y = "\<lambda>n t w. ?S n t w - I t w"
  let ?Hn = "\<lambda>n z. case_prod (ito_step 0 (bs n) (C n)) z - case_prod Q z"
  note S = B.energy.ito_grid_sum_process[OF g]
  have gL: "case_prod (ito_step 0 (bs n) (C n)) \<in> ito_L2_space B.energy.bracket_energy" for n
    by (rule B.energy.ito_energy_grid_L2(1)[OF g])
  have HnL: "?Hn n \<in> ito_L2_space B.energy.bracket_energy" for n
    using spaceN_diff[OF gL QL] by (simp add: minus_fun_def)
  have Yint: "?Y n t \<in> B.energy.ito_integral_at (?Hn n) t" if t: "t \<in> {0..T}" for n t
    by (rule B.energy.ito_integral_at_diff[OF gL QL t _ I(6)[OF t]])
      (rule B.energy.ito_grid_sum_fixed_time_class[OF _ _ g], use t in auto)
  have Sad: "adapted F (?S n) borel" for n
    using S(3)[of n] unfolding martingale_def adapted_iff_afp_adapted_process by blast
  have Yad: "adapted F (?Y n) borel" for n
    unfolding adapted_def adapted_on_def
  proof
    fix t :: real assume "t \<in> {0..}"
    then have "?S n t \<in> borel_measurable (F t)" "I t \<in> borel_measurable (F t)"
      using Sad[of n] I(4) unfolding adapted_def adapted_on_def by blast+
    then show "?Y n t \<in> borel_measurable (F t)" by measurable
  qed
  have Yfr: "?Y n t = ?Y n T" if "T \<le> t" for n t
    using S(2)[OF that, of n] I(2)[OF that] by simp
  have Yc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Y n t w)" for n
    using S(5)[of n] I(5) by eventually_elim (auto intro!: continuous_intros intro: continuous_on_subset)
  have exD0: "\<exists>D. D \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D w) \<and> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y n t w\<bar> \<le> D w) \<and>
      (\<integral>w. (D w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hn n z)^2)" for n
  proof -
    obtain D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w" "AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y n t w\<bar> \<le> D w"
      "(\<integral>w. (D w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hn n z)^2)"
      by (rule B.energy.ito_integral_process_maximal[OF HnL[of n] Yad[of n] _ _ Yc[of n]]) (blast intro: Yfr Yint)+
    then show ?thesis by blast
  qed
  have exD: "\<forall>n. \<exists>D. D \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D w) \<and> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y n t w\<bar> \<le> D w) \<and>
      (\<integral>w. (D w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hn n z)^2)"
    by (intro allI exD0)
  from choice[OF exD] obtain D where Dall: "\<forall>n. D n \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D n w) \<and> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y n t w\<bar> \<le> D n w) \<and>
      (\<integral>w. (D n w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hn n z)^2)"
    ..
  have DL: "\<And>n. D n \<in> ito_L2_space M" and D0: "\<And>n w. 0 \<le> D n w"
    and Db: "\<And>n. AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y n t w\<bar> \<le> D n w"
    and D2: "\<And>n. (\<integral>w. (D n w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hn n z)^2)"
    using Dall by simp_all
  have Dm: "(\<lambda>w. ennreal (D n w)) \<in> borel_measurable M" for n
  proof -
    have [measurable]: "D n \<in> borel_measurable M" using DL[of n] by (simp add: ito_L2_space_iff)
    show ?thesis by measurable
  qed
  have bnd: "AE w in M. \<forall>t\<ge>0. ennreal \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> ennreal (D n w)" for n
    using Db[of n]
  proof eventually_elim
    fix w assume b: "\<forall>t\<in>{0..T}. \<bar>?Y n t w\<bar> \<le> D n w"
    show "\<forall>t\<ge>0. ennreal \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> ennreal (D n w)"
    proof (intro allI impI ennreal_leI)
      fix t :: real assume t: "0 \<le> t"
      show "\<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
      proof (cases "t \<le> T")
        case True
        then have tT: "t \<in> {0..T}" using t by simp
        have "\<bar>?Y n t w\<bar> \<le> D n w" using b tT by blast
        then show ?thesis using rs[OF tT, of n w] by simp
      next
        case False
        then have Tt: "T \<le> t" by simp
        have TT: "T \<in> {0..T}" using T by simp
        have "\<bar>?Y n T w\<bar> \<le> D n w" using b TT by blast
        then show ?thesis using rs[OF TT, of n w] capped_dyadic_stieltjes_sum_freeze[OF T Tt] I(2)[OF Tt] by simp
      qed
    qed
  qed
  have lim: "(\<lambda>n. \<integral>\<^sup>+w. ennreal (D n w) \<partial>M) \<longlonglongrightarrow> 0"
  proof -
    let ?d = "\<lambda>n. ito_L2_dist B.energy.bracket_energy (case_prod (ito_step 0 (bs n) (C n))) (case_prod Q)"
    have le: "(\<integral>\<^sup>+w. ennreal (D n w) \<partial>M) \<le> ennreal (2 * ?d n)" for n
    proof -
      have Di: "integrable M (D n)"
        using DL[of n] unfolding ito_L2_space_iff by (blast intro: natural.square_integrable_imp_integrable)
      have "(\<integral>w. \<bar>D n w\<bar> \<partial>M)^2 \<le> (\<integral>w. (D n w)^2 \<partial>M)"
        by (rule expectation_abs_square_le[OF DL])
      also have "\<dots> \<le> 4 * (?d n)^2"
        using D2[of n] ito_L2_dist_sq[OF gL QL, of n] by (simp add: case_prod_unfold)
      also have "\<dots> = (2 * ?d n)^2" by (simp add: power_mult_distrib)
      finally have "(\<integral>w. \<bar>D n w\<bar> \<partial>M) \<le> 2 * ?d n"
        by (rule power2_le_imp_le) (simp add: Norm_nonneg)
      then show ?thesis
        using D0 by (simp add: nn_integral_eq_integral[OF Di] ennreal_leI)
    qed
    have "(\<lambda>n. ennreal (2 * ?d n)) \<longlonglongrightarrow> ennreal (2 * 0)"
      by (intro tendsto_ennrealI tendsto_mult tendsto_const a)
    then have u: "(\<lambda>n. ennreal (2 * ?d n)) \<longlonglongrightarrow> 0" by simp
    show ?thesis
      by (rule tendsto_sandwich[OF always_eventually always_eventually tendsto_const u]) (simp_all add: le)
  qed
  show thesis
    by (rule that[OF I(1,2,4,5,6) Dm bnd lim])
qed

text \<open>Truncation: integrals of the truncated integrands converge to the integral (the
  hypotheses on the approximants are needed only from some index @{term K} on).\<close>

lemma brownian_clip_approx:
  assumes T: "0 \<le> T" and Q: "predictable_process M F 0 Q"
    and QL: "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)"
    and Z: "\<And>k t. K \<le> k \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      Z k t \<in> ito_horizon.ito_integral_at M F X (\<lambda>t _. t) (\<lambda>(s, w). ito_clip (real k) (Q s w)) t"
    and Zad: "\<And>k. adapted F (Z k) borel"
    and Zc: "\<And>k. AE w in M. continuous_on {0..T} (\<lambda>t. Z k t w)"
  obtains I D where "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at M F X (\<lambda>t _. t) (case_prod Q) t"
    "\<And>k. D k \<in> borel_measurable M"
    "\<And>k. K \<le> k \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Z k t w - I t w\<bar> \<le> D k w"
    "(\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0"
proof -
  interpret B: brownian_horizon W F T by unfold_locales (rule T)
  obtain I where I: "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T" "progressive_process M F 0 I" "adapted F I borel"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)" "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> B.energy.ito_integral_at (case_prod Q) t"
    "martingale M F 0 I"
    by (rule B.energy.ito_integral_process_progressive_exists[OF QL]) blast
  let ?Qk = "\<lambda>k::nat. \<lambda>(s, w). ito_clip (real k) (Q s w)"
  let ?Hk = "\<lambda>k z. ?Qk k z - case_prod Q z"
  have Qm [measurable]: "case_prod Q \<in> borel_measurable B.energy.bracket_energy"
    using QL by (simp add: ito_L2_space_iff)
  have Q2: "integrable B.energy.bracket_energy (\<lambda>z. (case_prod Q z)^2)"
    using QL by (simp add: ito_L2_space_iff)
  have HkL: "?Hk k \<in> ito_L2_space B.energy.bracket_energy" for k
  proof -
    have m: "?Hk k \<in> borel_measurable B.energy.bracket_energy"
      unfolding case_prod_unfold by measurable (use Qm in \<open>simp add: case_prod_unfold\<close>)+
    have "integrable B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2)"
    proof (rule Bochner_Integration.integrable_bound[OF Q2])
      show "(\<lambda>z. (?Hk k z)^2) \<in> borel_measurable B.energy.bracket_energy" using m by measurable
      show "AE z in B.energy.bracket_energy. norm ((?Hk k z)^2) \<le> norm ((case_prod Q z)^2)"
      proof (intro AE_I2)
        fix z
        have "\<bar>?Hk k z\<bar> \<le> \<bar>case_prod Q z\<bar>" using ito_clip_err[of "real k"] by (simp add: case_prod_unfold)
        then show "norm ((?Hk k z)^2) \<le> norm ((case_prod Q z)^2)"
          by (simp add: abs_le_square_iff)
      qed
    qed
    then show ?thesis using m by (simp add: ito_L2_space_iff)
  qed
  have QkL: "?Qk k \<in> ito_L2_space B.energy.bracket_energy" for k
  proof -
    have "?Qk k = (\<lambda>z. ?Hk k z + case_prod Q z)" by (auto simp: fun_eq_iff)
    then show ?thesis using spaceN_add[OF HkL[of k] QL] by (simp add: plus_fun_def)
  qed
  let ?Y = "\<lambda>k t w. Z k (min t T) w - I t w"
  have Yint: "?Y k t \<in> B.energy.ito_integral_at (?Hk k) t" if k: "K \<le> k" and t: "t \<in> {0..T}" for k t
    using B.energy.ito_integral_at_diff[OF QkL QL t Z[OF k t] I(6)[OF t]] t by simp
  have Yad: "adapted F (?Y k) borel" for k
    unfolding adapted_def adapted_on_def
  proof
    fix t :: real assume t: "t \<in> {0..}"
    have "Z k (min t T) \<in> borel_measurable (F (min t T))"
      using Zad[of k] T t unfolding adapted_def adapted_on_def by auto
    then have "Z k (min t T) \<in> borel_measurable (F t)"
      using measurable_from_subalg[OF filtration_subalgebra[of "min t T" t]] by simp
    moreover have "I t \<in> borel_measurable (F t)" using I(4) t unfolding adapted_def adapted_on_def by blast
    ultimately show "?Y k t \<in> borel_measurable (F t)" by measurable
  qed
  have Yfr: "?Y k t = ?Y k T" if "T \<le> t" for k t
    using I(2)[OF that] that by simp
  have Yc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Y k t w)" for k
    using Zc[of k] I(5)
  proof eventually_elim
    fix w assume z: "continuous_on {0..T} (\<lambda>t. Z k t w)" and i: "continuous_on {0..} (\<lambda>t. I t w)"
    have "continuous_on {0..T} (\<lambda>t. Z k (min t T) w)"
      using z by (rule continuous_on_eq) auto
    then show "continuous_on {0..T} (\<lambda>t. ?Y k t w)"
      using i by (auto intro!: continuous_intros intro: continuous_on_subset)
  qed
  have exD0: "\<exists>D. D \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D w) \<and> (K \<le> k \<longrightarrow> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y k t w\<bar> \<le> D w) \<and>
      (\<integral>w. (D w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2))" for k
  proof (cases "K \<le> k")
    case False
    then show ?thesis by (intro exI[of _ "\<lambda>_. 0"]) (simp add: ito_L2_space_iff)
  next
    case k: True
    obtain D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w" "AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y k t w\<bar> \<le> D w"
      "(\<integral>w. (D w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2)"
      by (rule B.energy.ito_integral_process_maximal[OF HkL[of k] Yad[of k] _ _ Yc[of k]]) (blast intro: Yfr Yint[OF k])+
    then show ?thesis by blast
  qed
  have exD: "\<forall>k. \<exists>D. D \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D w) \<and> (K \<le> k \<longrightarrow> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y k t w\<bar> \<le> D w) \<and>
      (\<integral>w. (D w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2))"
    by (intro allI exD0)
  from choice[OF exD] obtain D where Dall: "\<forall>k. D k \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D k w) \<and> (K \<le> k \<longrightarrow> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y k t w\<bar> \<le> D k w) \<and>
      (\<integral>w. (D k w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2))"
    ..
  have DL: "\<And>k. D k \<in> ito_L2_space M" and D0: "\<And>k w. 0 \<le> D k w"
    and Db: "\<And>k. K \<le> k \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. \<bar>?Y k t w\<bar> \<le> D k w"
    and D2: "\<And>k. K \<le> k \<Longrightarrow> (\<integral>w. (D k w)^2 \<partial>M) \<le> 4 * integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2)"
    using Dall by simp_all
  have Dm: "(\<lambda>w. ennreal (D k w)) \<in> borel_measurable M" for k
  proof -
    have [measurable]: "D k \<in> borel_measurable M" using DL[of k] by (simp add: ito_L2_space_iff)
    show ?thesis by measurable
  qed
  have bnd: "AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Z k t w - I t w\<bar> \<le> ennreal (D k w)" if k: "K \<le> k" for k
    using Db[OF k] by eventually_elim (auto intro: ennreal_leI)
  have hk0: "(\<lambda>k. integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2)) \<longlonglongrightarrow> integral\<^sup>L B.energy.bracket_energy (\<lambda>z. 0)"
  proof (rule integral_dominated_convergence[OF _ _ Q2])
    show "(\<lambda>z. 0::real) \<in> borel_measurable B.energy.bracket_energy" by simp
    show "(\<lambda>z. (?Hk k z)^2) \<in> borel_measurable B.energy.bracket_energy" for k
      using HkL[of k] unfolding ito_L2_space_iff by (auto dest: borel_measurable_integrable)
    show "AE z in B.energy.bracket_energy. (\<lambda>k. (?Hk k z)^2) \<longlonglongrightarrow> 0"
    proof (intro AE_I2)
      fix z
      have "(\<lambda>k. ?Hk k z) \<longlonglongrightarrow> case_prod Q z - case_prod Q z"
        by (intro tendsto_diff tendsto_const) (simp add: case_prod_unfold ito_clip_tendsto)
      from tendsto_power[OF this, of 2] show "(\<lambda>k. (?Hk k z)^2) \<longlonglongrightarrow> 0" by simp
    qed
    show "AE z in B.energy.bracket_energy. norm ((?Hk k z)^2) \<le> (case_prod Q z)^2" for k
    proof (intro AE_I2)
      fix z
      have "\<bar>?Hk k z\<bar> \<le> \<bar>case_prod Q z\<bar>" using ito_clip_err[of "real k"] by (simp add: case_prod_unfold)
      then show "norm ((?Hk k z)^2) \<le> (case_prod Q z)^2" by (simp add: abs_le_square_iff)
    qed
  qed
  have lim: "(\<lambda>k. \<integral>\<^sup>+w. ennreal (D k w) \<partial>M) \<longlonglongrightarrow> 0"
  proof -
    let ?e = "\<lambda>k. integral\<^sup>L B.energy.bracket_energy (\<lambda>z. (?Hk k z)^2)"
    have e0: "0 \<le> ?e k" for k by (simp add: integral_nonneg)
    have le: "(\<integral>\<^sup>+w. ennreal (D k w) \<partial>M) \<le> ennreal (2 * sqrt (?e k))" if k: "K \<le> k" for k
    proof -
      have Di: "integrable M (D k)"
        using DL[of k] unfolding ito_L2_space_iff by (blast intro: natural.square_integrable_imp_integrable)
      have "(\<integral>w. \<bar>D k w\<bar> \<partial>M)^2 \<le> (\<integral>w. (D k w)^2 \<partial>M)"
        by (rule expectation_abs_square_le[OF DL])
      also have "\<dots> \<le> 4 * ?e k" by (rule D2[OF k])
      also have "\<dots> = (2 * sqrt (?e k))^2" using e0[of k] by (simp add: power_mult_distrib)
      finally have "(\<integral>w. \<bar>D k w\<bar> \<partial>M) \<le> 2 * sqrt (?e k)"
        by (rule power2_le_imp_le) simp
      then show ?thesis
        using D0 by (simp add: nn_integral_eq_integral[OF Di] ennreal_leI)
    qed
    have "(\<lambda>k. ennreal (2 * sqrt (?e k))) \<longlonglongrightarrow> ennreal (2 * sqrt 0)"
      using hk0 by (intro tendsto_ennrealI tendsto_mult tendsto_const tendsto_real_sqrt) simp
    then have u: "(\<lambda>k. ennreal (2 * sqrt (?e k))) \<longlonglongrightarrow> 0" by simp
    show ?thesis
    proof (rule tendsto_sandwich[OF always_eventually _ tendsto_const u])
      show "\<forall>\<^sub>F k in sequentially. (\<integral>\<^sup>+w. ennreal (D k w) \<partial>M) \<le> ennreal (2 * sqrt (?e k))"
        unfolding eventually_sequentially by (blast intro: le)
    qed simp
  qed
  show thesis
    by (rule that[OF I(6) Dm bnd lim]) simp_all
qed

end

subsection \<open>The parametric integral\<close>

context relative_brownian_motion
begin

text \<open>A family of integrands is jointly progressive when, for each horizon, it is
  measurable on the parameter space times the time interval times the augmented algebra.\<close>

definition ito_param_progressive :: "'p measure \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'b::topological_space) \<Rightarrow> bool" where
  "ito_param_progressive P H \<longleftrightarrow> (\<forall>t\<ge>0. (\<lambda>(p, s, w). H p s w) \<in>
     borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t))"

lemma ito_param_progressive_section:
  assumes H: "ito_param_progressive P H" and p: "p \<in> space P"
  shows "progressive_process M (ito_augment M F) 0 (H p)"
    and "adapted (ito_augment M F) (H p) borel"
proof -
  interpret A: filtered_probability_space M "ito_augment M F" by (rule ito_augment_filtered_probability_space)
  have sec: "(\<lambda>(s, w). H p s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
    if t: "0 \<le> t" for t
    using measurable_Pair2[OF H[unfolded ito_param_progressive_def, rule_format, OF t] p]
    by (simp add: case_prod_beta')
  show "progressive_process M (ito_augment M F) 0 (H p)"
    unfolding progressive_process_def progressive_process_axioms_def
    using sec A.afp.filtered_measure_axioms by blast
  show "adapted (ito_augment M F) (H p) borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then have t: "0 \<le> t" by simp
    have "(\<lambda>w. (\<lambda>(s, w). H p s w) (t, w)) \<in> borel_measurable (ito_augment M F t)"
      by (rule measurable_Pair2[OF sec[OF t]]) (use t in \<open>simp add: space_restrict_space\<close>)
    then show "H p t \<in> borel_measurable (ito_augment M F t)" by simp
  qed
qed

theorem ito_integral_param:
  fixes P :: "'p measure" and H :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes H: "ito_param_progressive P H"
    and Hc: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>s. H p s w)"
    and Hb: "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H p s w)\<^sup>2) \<partial>M) \<partial>restrict_space lborel {0<..T}) < \<infinity>"
  obtains J where "ito_param_progressive P J"
    and "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
    and "\<And>p. p \<in> space P \<Longrightarrow> J p 0 = (\<lambda>_. 0)"
    and "\<And>p Q T t. p \<in> space P \<Longrightarrow> predictable_process M (ito_augment M F) 0 Q \<Longrightarrow>
      (AE w in M. \<forall>s\<in>{0..T}. Q s w = H p s w) \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      J p t \<in> ito_horizon.ito_integral_at M (ito_augment M F) X (\<lambda>t _. t) (case_prod Q) t"
proof -
  let ?A = "ito_augment M F"
  interpret AB: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  have subA: "subalgebra M (?A t)" for t by (rule AB.subalgebra_F)
  have Hs: "\<And>p. p \<in> space P \<Longrightarrow> adapted ?A (H p) borel"
    by (rule ito_param_progressive_section(2)[OF H])
  \<comment> \<open>Predictable versions of the integrands, and their square integrability.\<close>
  have exQ: "\<exists>Q. predictable_process M ?A 0 Q \<and> (AE w in M. \<forall>t\<ge>0. Q t w = H p t w)"
    if p: "p \<in> space P" for p
  proof -
    obtain Q where "predictable_process M ?A 0 Q" "AE w in M. \<forall>t\<ge>0. Q t w = H p t w"
      by (rule AB.AE_continuous_adapted_predictable_version[OF Hs[OF p] Hc[OF p]])
    then show ?thesis by blast
  qed
  define Qv where "Qv p = (SOME Q. predictable_process M ?A 0 Q \<and> (AE w in M. \<forall>t\<ge>0. Q t w = H p t w))" for p
  have Qp: "predictable_process M ?A 0 (Qv p)" and Qe: "AE w in M. \<forall>t\<ge>0. Qv p t w = H p t w"
    if p: "p \<in> space P" for p
    using someI_ex[OF exQ[OF p]] unfolding Qv_def[symmetric] by blast+
  have L2: "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M ?A (\<lambda>t _. t) T)"
    if p: "p \<in> space P" and Q: "predictable_process M ?A 0 Q"
      and e: "AE w in M. \<forall>s\<in>{0..T}. Q s w = H p s w" and T: "0 \<le> T" for p Q T
  proof -
    interpret B: brownian_horizon W ?A T
      by (intro brownian_horizon.intro AB.relative_brownian_motion_axioms brownian_horizon_axioms.intro T)
    have m: "case_prod Q \<in> borel_measurable B.energy.bracket_energy"
      by (rule B.energy.predictable_bracket_energy_square(1)[OF Q])
    have "(\<integral>\<^sup>+z. ennreal ((case_prod Q z)^2) \<partial>B.energy.bracket_energy) =
        (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((Q s w)^2) \<partial>M) \<partial>restrict_space lborel {0<..T})"
      by (rule B.brownian_predictable_square_prefix[OF Q])
    also have "\<dots> = (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H p s w)^2) \<partial>M) \<partial>restrict_space lborel {0<..T})"
    proof (rule nn_integral_cong)
      fix s assume "s \<in> space (restrict_space lborel {0<..T})"
      then have s: "s \<in> {0..T}" by (simp add: space_restrict_space)
      show "(\<integral>\<^sup>+w. ennreal ((Q s w)^2) \<partial>M) = (\<integral>\<^sup>+w. ennreal ((H p s w)^2) \<partial>M)"
      proof (rule nn_integral_cong_AE)
        show "AE w in M. ennreal ((Q s w)^2) = ennreal ((H p s w)^2)"
          using e by eventually_elim (use s in simp)
      qed
    qed
    also have "\<dots> < \<infinity>" by (rule Hb[OF p T])
    finally have fin: "(\<integral>\<^sup>+z. ennreal ((case_prod Q z)^2) \<partial>B.energy.bracket_energy) < \<infinity>" .
    have "integrable B.energy.bracket_energy (\<lambda>z. (case_prod Q z)^2)"
      by (rule integrableI_bounded) (use m fin in \<open>auto simp: power_abs\<close>)
    then show ?thesis using m by (simp add: ito_L2_space_iff)
  qed
  have QvL: "case_prod (Qv p) \<in> ito_L2_space (ito_horizon.bracket_energy M ?A (\<lambda>t _. t) T)"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
    by (rule L2[OF p Qp[OF p] _ T]) (use Qe[OF p] in \<open>eventually_elim, auto\<close>)
  \<comment> \<open>A modification of the Brownian motion with continuous paths everywhere.\<close>
  obtain N where N: "N \<in> null_sets M" "\<And>w. w \<in> space M - N \<Longrightarrow> continuous_on {0..} (\<lambda>t. X t w)"
  proof -
    from AE_E3[OF AB.driver.X_continuous] obtain N where
      "\<And>w. w \<in> space M - N \<Longrightarrow> continuous_on {0..} (\<lambda>t. X t w)" "N \<in> null_sets M" by blast
    then show thesis using that by blast
  qed
  define X' where "X' t w = (if w \<in> N then 0 else X t w)" for t w
  have X'c: "continuous_on {0..} (\<lambda>t. X' t w)" if "w \<in> space M" for w
    using N(2)[of w] that by (cases "w \<in> N") (simp_all add: X'_def)
  have X'ad: "adapted ?A X' borel"
    unfolding adapted_def adapted_on_def
  proof
    fix t :: real assume "t \<in> {0..}"
    have [measurable]: "X t \<in> borel_measurable (?A t)"
      using AB.adapted_W \<open>t \<in> {0..}\<close> by (auto simp: adapted_def adapted_on_def)
    have [measurable]: "N \<in> sets (?A t)" using null_sets_subset_ito_augment N(1) by blast
    show "X' t \<in> borel_measurable (?A t)" unfolding X'_def by measurable
  qed
  have X'p: "progressive_process M ?A 0 X'"
    by (rule AB.ito_continuous_adapted_progressive[OF X'ad X'c])
  have X'e: "AE w in M. \<forall>t. X' t w = X t w"
    using AE_not_in[OF N(1)] by eventually_elim (simp add: X'_def)
  \<comment> \<open>The truncated Riemann sums, jointly measurable in the parameter.\<close>
  define pt where "pt k n j s = min (max 0 s) (real k * real j / 2 ^ n)" for k n j :: nat and s :: real
  define R where "R k n p s w = capped_dyadic_stieltjes_sum (real k) (\<lambda>u. ito_clip (real k) (H p u w)) (\<lambda>u. X' u w) n s"
    for k n :: nat and p s w
  have R_eq: "R k n p s w = (\<Sum>j<2^n. ito_clip (real k) (H p (pt k n j s) w) * (X' (pt k n (Suc j) s) w - X' (pt k n j s) w))"
    for k n p s w
    by (simp add: R_def capped_dyadic_stieltjes_sum_def pt_def Let_def)
  have pt_m: "pt k n j \<in> restrict_space borel {0..t} \<rightarrow>\<^sub>M restrict_space borel {0..t}" if t: "0 \<le> t" for k n j t
  proof (rule measurable_restrict_space3)
    show "pt k n j \<in> borel \<rightarrow>\<^sub>M borel" unfolding pt_def by measurable
    show "pt k n j \<in> {0..t} \<rightarrow> {0..t}" using t by (auto simp: pt_def)
  qed
  have Hm: "(\<lambda>(p, s, w). H p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for t
    using H that unfolding ito_param_progressive_def by blast
  have X'm: "(\<lambda>(s, w). X' s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for t
    using progressive_process.progressive[OF X'p that] .
  have Rm: "(\<lambda>(p, s, w). R k n p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for k n t
  proof -
    let ?PS = "P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t"
    have h: "(\<lambda>(p, s, w). H p (pt k n j s) w) \<in> borel_measurable ?PS" for j
    proof -
      have "(\<lambda>(p, s, w). (p, pt k n j s, w)) \<in> ?PS \<rightarrow>\<^sub>M ?PS"
        using pt_m[OF t] by measurable
      from measurable_compose[OF this Hm[OF t]] show ?thesis by (simp add: case_prod_beta')
    qed
    have x: "(\<lambda>(p, s, w). X' (pt k n j s) w) \<in> borel_measurable ?PS" for j
    proof -
      have "(\<lambda>(p, s, w). (pt k n j s, w)) \<in> ?PS \<rightarrow>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t"
        using pt_m[OF t] by measurable
      from measurable_compose[OF this X'm[OF t]] show ?thesis by (simp add: case_prod_beta')
    qed
    show ?thesis unfolding R_eq
      using h x by (simp add: case_prod_beta') measurable
  qed
  have Rc: "AE w in M. continuous_on {0..} (\<lambda>s. R k n p s w)" if p: "p \<in> space P" for k n p
    using Hc[OF p] AE_space
  proof eventually_elim
    fix w assume c: "continuous_on {0..} (\<lambda>s. H p s w)" and w: "w \<in> space M"
    have cp: "continuous_on UNIV (pt k n j)" for j unfolding pt_def by (intro continuous_intros)
    have ip: "pt k n j ` UNIV \<subseteq> {0..}" for j by (auto simp: pt_def)
    have ch: "continuous_on UNIV (\<lambda>s. H p (pt k n j s) w)" for j
      using continuous_on_compose2[OF c cp ip] by simp
    have cx: "continuous_on UNIV (\<lambda>s. X' (pt k n j s) w)" for j
      using continuous_on_compose2[OF X'c[OF w] cp ip] by simp
    have "continuous_on UNIV (\<lambda>s. \<Sum>j<2^n. ito_clip (real k) (H p (pt k n j s) w) *
        (X' (pt k n (Suc j) s) w - X' (pt k n j s) w))"
      by (intro continuous_on_sum continuous_on_mult continuous_on_diff continuous_on_ito_clip ch cx)
    then show "continuous_on {0..} (\<lambda>s. R k n p s w)" unfolding R_eq
      by (rule continuous_on_subset) simp
  qed
  have R0: "R k n p 0 w = 0" for k n p w
    unfolding R_def by (rule capped_dyadic_stieltjes_sum_zero) simp
  \<comment> \<open>Truncated integrands.\<close>
  have Qk: "predictable_process M ?A 0 (\<lambda>s w. ito_clip (real k) (Qv p s w))" if p: "p \<in> space P" for k p
  proof -
    have "case_prod (\<lambda>s w. ito_clip (real k) (Qv p s w)) \<in> borel_measurable AB.afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF Qp[OF p]] by (simp add: case_prod_beta') measurable
    then show ?thesis
      using Qp[OF p] unfolding predictable_process_def predictable_process_axioms_def by blast
  qed
  have QkL: "(\<lambda>(s, w). ito_clip (real k) (Qv p s w)) \<in> ito_L2_space (ito_horizon.bracket_energy M ?A (\<lambda>t _. t) T)"
    if p: "p \<in> space P" and T: "0 \<le> T" for k p T
  proof -
    interpret B: brownian_horizon W ?A T
      by (intro brownian_horizon.intro AB.relative_brownian_motion_axioms brownian_horizon_axioms.intro T)
    show ?thesis
      by (rule B.brownian_predictable_L2_bound(1)[OF Qk[OF p], of "\<lambda>_. real k"]) (simp_all add: ito_clip_bound)
  qed
  \<comment> \<open>First level: for each truncation, the Riemann sums converge.\<close>
  define Pr1 where "Pr1 k p I D \<longleftrightarrow>
    (\<forall>t\<in>{0..real k}. I t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t) \<and>
    (\<forall>n. D n \<in> borel_measurable M) \<and>
    (\<forall>n. AE w in M. \<forall>t\<ge>0. ennreal \<bar>R k n p t w - I t w\<bar> \<le> D n w) \<and>
    (\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
    for k p and I :: "real \<Rightarrow> 'a \<Rightarrow> real" and D :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  have ex1: "\<exists>I D. Pr1 k p I D" if p: "p \<in> space P" for k p
  proof -
    let ?G = "\<lambda>s w. ito_clip (real k) (H p s w)" and ?Q = "\<lambda>s w. ito_clip (real k) (Qv p s w)"
    have k0: "0 \<le> real k" by simp
    have G: "adapted_on {0..real k} ?A ?G borel"
      using Hs[OF p] unfolding adapted_def adapted_on_def by (auto intro: measurable_compose[OF _ measurable_ito_clip])
    have cont: "AE w in M. continuous_on {0..real k} (\<lambda>u. ?G u w)"
      using Hc[OF p] by eventually_elim (auto intro: continuous_on_ito_clip continuous_on_subset)
    have bound: "AE w in M. \<forall>t\<in>{0..real k}. \<bar>?G t w\<bar> \<le> real k" by (intro AE_I2) (simp add: ito_clip_bound)
    have eq: "AE w in M. \<forall>t\<in>{0..real k}. ?Q t w = ?G t w" using Qe[OF p] by eventually_elim auto
    obtain I D where I: "\<And>t. t \<in> {0..real k} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod ?Q) t"
      and Dm: "\<And>n. D n \<in> borel_measurable M"
      and Db: "\<And>n. AE w in M. \<forall>t\<ge>0. ennreal \<bar>capped_dyadic_stieltjes_sum (real k) (\<lambda>s. ?G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
      and Dl: "(\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
      by (rule AB.brownian_riemann_approx[OF k0 G cont bound Qk[OF p] QkL[OF p k0] eq]) blast
    have "Pr1 k p I D"
      unfolding Pr1_def
    proof (intro conjI ballI allI Dl Dm)
      show "I t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t"
        if "t \<in> {0..real k}" for t
        using I[OF that] by (simp add: case_prod_beta')
      show "AE w in M. \<forall>t\<ge>0. ennreal \<bar>R k n p t w - I t w\<bar> \<le> D n w" for n
        using Db[of n] X'e
      proof eventually_elim
        fix w assume b: "\<forall>t\<ge>0. ennreal \<bar>capped_dyadic_stieltjes_sum (real k) (\<lambda>s. ?G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
          and x: "\<forall>t. X' t w = X t w"
        have "(\<lambda>u. X' u w) = (\<lambda>u. X u w)" using x by auto
        then show "\<forall>t\<ge>0. ennreal \<bar>R k n p t w - I t w\<bar> \<le> D n w" using b by (simp add: R_def)
      qed
    qed
    then show ?thesis by blast
  qed
  define Ik where "Ik k p = (SOME I. \<exists>D. Pr1 k p I D)" for k p
  have Ik: "\<exists>D. Pr1 k p (Ik k p) D" if p: "p \<in> space P" for k p
    unfolding Ik_def by (rule someI_ex[OF ex1[OF p]])
  have Ikm: "Ik k p t \<in> borel_measurable M" if p: "p \<in> space P" and t: "t \<in> {0..real k}" for k p t
  proof -
    obtain D where "Pr1 k p (Ik k p) D" using Ik[OF p] by blast
    then have "Ik k p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t"
      using t unfolding Pr1_def by blast
    then have "Ik k p t \<in> ito_L2_space M"
    proof -
      interpret B: brownian_horizon W ?A "real k"
        by (intro brownian_horizon.intro AB.relative_brownian_motion_axioms brownian_horizon_axioms.intro) simp
      assume i: "Ik k p t \<in> B.energy.ito_integral_at (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t"
      obtain Z where "Z \<in> ito_L2_space M" "B.energy.ito_integral_at (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t = ito_L2_class M Z"
        by (rule B.energy.ito_integral_at_class[OF _ _ QkL[OF p], of t]) (use t in auto)
      then show ?thesis using i by (auto simp: ito_L2_class_def)
    qed
    then show ?thesis by (simp add: ito_L2_space_iff)
  qed
  \<comment> \<open>Jointly measurable versions of the truncated integrals.\<close>
  define PJ1 where "PJ1 k J \<longleftrightarrow> ito_param_progressive P J \<and>
    (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. J p t w)) \<and>
    (\<forall>p\<in>space P. \<forall>t\<in>{0..real k}. AE w in M. J p t w = Ik k p t w) \<and>
    (\<forall>p w. J p 0 w = 0)" for k and J :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  have exJ1: "\<exists>J. PJ1 k J" for k
  proof -
    have conv: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal. (\<forall>n. D n \<in> borel_measurable M) \<and>
        (\<forall>n. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>R k n p t w - Ik k p t w\<bar> \<le> D n w) \<and>
        (\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0" if p: "p \<in> space P" and T: "0 \<le> T" for p T
    proof -
      obtain D where "Pr1 k p (Ik k p) D" using Ik[OF p] by blast
      then have Dm: "\<forall>n. D n \<in> borel_measurable M"
        and Db: "\<And>n. AE w in M. \<forall>t\<ge>0. ennreal \<bar>R k n p t w - Ik k p t w\<bar> \<le> D n w"
        and Dl: "(\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
        unfolding Pr1_def by blast+
      have "\<forall>n. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>R k n p t w - Ik k p t w\<bar> \<le> D n w"
      proof
        fix n show "AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>R k n p t w - Ik k p t w\<bar> \<le> D n w"
          using Db[of n] by eventually_elim auto
      qed
      then show ?thesis using Dm Dl by blast
    qed
    obtain J where Jm: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). J p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      and Jc: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
      and Ji: "\<And>p T t. p \<in> space P \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> AE w in M. J p t w = Ik k p t w"
      and J0: "\<And>p s w c. (\<And>n. R k n p s w = c) \<Longrightarrow> J p s w = c"
      by (rule natural.param_limit_version[where Z="\<lambda>n. R k n" and I="\<lambda>p T. Ik k p" and G="?A" and P=P,
            OF subA Rm Rc conv]) blast+
    have "PJ1 k J" unfolding PJ1_def ito_param_progressive_def
      using Jm Jc Ji[of _ _ "real k"] J0[OF R0] by blast
    then show ?thesis by blast
  qed
  define Jk where "Jk k = (SOME J. PJ1 k J)" for k
  have Jk: "PJ1 k (Jk k)" for k unfolding Jk_def by (rule someI_ex[OF exJ1])
  have Jkm: "(\<lambda>(p, s, w). Jk k p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for k t
    using Jk[of k] that unfolding PJ1_def ito_param_progressive_def by blast
  have Jkc: "AE w in M. continuous_on {0..} (\<lambda>t. Jk k p t w)" if "p \<in> space P" for k p
    using Jk[of k] that unfolding PJ1_def by blast
  have Jkad: "adapted ?A (Jk k p) borel" if "p \<in> space P" for k p
    by (rule ito_param_progressive_section(2)[OF _ that]) (use Jk[of k] in \<open>simp add: PJ1_def\<close>)
  have Jkt: "Jk k p t \<in> borel_measurable M" if "p \<in> space P" "0 \<le> t" for k p t
    using Jkad[OF that(1), of k] that(2) unfolding adapted_def adapted_on_def
    by (auto intro: measurable_from_subalg[OF subA])
  \<comment> \<open>Second level: removing the truncation.\<close>
  define Pr2 where "Pr2 p T I D \<longleftrightarrow>
    (\<forall>t\<in>{0..T}. I t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod (Qv p)) t) \<and>
    (\<forall>k. D k \<in> borel_measurable M) \<and>
    (\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Jk k p t w - I t w\<bar> \<le> D k w) \<and>
    (\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0"
    for p T and I :: "real \<Rightarrow> 'a \<Rightarrow> real" and D :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  have ex2: "\<exists>I D. Pr2 p T I D" if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    obtain K :: nat where K: "T \<le> real K" using real_arch_simple by blast
    have Zi: "Jk k p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t"
      if k: "K \<le> k" and t: "t \<in> {0..T}" for k t
    proof -
      have k0: "0 \<le> real k" by simp
      interpret B: brownian_horizon W ?A "real k"
        by (intro brownian_horizon.intro AB.relative_brownian_motion_axioms brownian_horizon_axioms.intro k0)
      have tk: "t \<in> {0..real k}" using t K k by auto
      obtain D where "Pr1 k p (Ik k p) D" using Ik[OF p] by blast
      then have i: "Ik k p t \<in> B.energy.ito_integral_at (\<lambda>(s, w). ito_clip (real k) (Qv p s w)) t"
        using tk unfolding Pr1_def by blast
      have e: "AE w in M. Ik k p t w = Jk k p t w"
      proof -
        have "AE w in M. Jk k p t w = Ik k p t w" using Jk[of k] p tk unfolding PJ1_def by blast
        then show ?thesis by eventually_elim simp
      qed
      show ?thesis
        by (rule B.energy.ito_integral_at_AE_cong[OF QkL[OF p k0] tk i Jkt[OF p] e]) (use tk in simp)
    qed
    have Zc: "AE w in M. continuous_on {0..T} (\<lambda>t. Jk k p t w)" for k
      using Jkc[OF p, of k] by eventually_elim (auto intro: continuous_on_subset)
    obtain I D where I: "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod (Qv p)) t"
      and Dm: "\<And>k. D k \<in> borel_measurable M"
      and Db: "\<And>k. K \<le> k \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Jk k p t w - I t w\<bar> \<le> D k w"
      and Dl: "(\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0"
      by (rule AB.brownian_clip_approx[where K=K, OF T Qp[OF p] QvL[OF p T] Zi Jkad[OF p] Zc]) blast+
    let ?D = "\<lambda>k. if K \<le> k then D k else (\<lambda>_. \<top>)"
    have "Pr2 p T I ?D" unfolding Pr2_def
    proof (intro conjI ballI allI I)
      show "?D k \<in> borel_measurable M" for k using Dm by simp
      show "AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Jk k p t w - I t w\<bar> \<le> ?D k w" for k
        by (cases "K \<le> k") (simp_all add: Db)
      have "\<forall>\<^sub>F k in sequentially. (\<integral>\<^sup>+w. D k w \<partial>M) = (\<integral>\<^sup>+w. ?D k w \<partial>M)"
        unfolding eventually_sequentially by (intro exI[of _ K]) simp
      then show "(\<lambda>k. \<integral>\<^sup>+w. ?D k w \<partial>M) \<longlonglongrightarrow> 0" using Dl by (rule Lim_transform_eventually[rotated])
    qed
    then show ?thesis by blast
  qed
  define I2 where "I2 p T = (SOME I. \<exists>D. Pr2 p T I D)" for p T
  have I2: "\<exists>D. Pr2 p T (I2 p T) D" if "p \<in> space P" "0 \<le> T" for p T
    unfolding I2_def by (rule someI_ex[OF ex2[OF that]])
  have conv2: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal. (\<forall>k. D k \<in> borel_measurable M) \<and>
      (\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Jk k p t w - I2 p T t w\<bar> \<le> D k w) \<and>
      (\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0" if p: "p \<in> space P" and T: "0 \<le> T" for p T
    using I2[OF p T] unfolding Pr2_def by blast
  obtain J where Jm: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). J p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    and Jc: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
    and Ji: "\<And>p T t. p \<in> space P \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> AE w in M. J p t w = I2 p T t w"
    and J0: "\<And>p s w c. (\<And>k. Jk k p s w = c) \<Longrightarrow> J p s w = c"
    by (rule natural.param_limit_version[where Z=Jk and I=I2 and G="?A" and P=P, OF subA Jkm Jkc conv2]) blast+
  have Jprog: "ito_param_progressive P J" unfolding ito_param_progressive_def using Jm by blast
  show thesis
  proof (rule that[OF Jprog Jc])
    fix p assume "p \<in> space P"
    show "J p 0 = (\<lambda>_. 0)"
      by (rule ext, rule J0) (use Jk in \<open>simp add: PJ1_def\<close>)
  next
    fix p Q' T t assume p: "p \<in> space P" and Q': "predictable_process M ?A 0 Q'"
      and e: "AE w in M. \<forall>s\<in>{0..T}. Q' s w = H p s w" and t: "t \<in> {0..T}"
    have T: "0 \<le> T" and tt: "0 \<le> t" "t \<le> T" using t by auto
    interpret B: brownian_horizon W ?A T
      by (intro brownian_horizon.intro AB.relative_brownian_motion_axioms brownian_horizon_axioms.intro T)
    obtain D where "Pr2 p T (I2 p T) D" using I2[OF p T] by blast
    then have i: "I2 p T t \<in> B.energy.ito_integral_at (case_prod (Qv p)) t" using t unfolding Pr2_def by blast
    have m: "J p t \<in> borel_measurable M"
      using ito_param_progressive_section(2)[OF Jprog p] tt(1) unfolding adapted_def adapted_on_def
      by (auto intro: measurable_from_subalg[OF subA])
    have j: "J p t \<in> B.energy.ito_integral_at (case_prod (Qv p)) t"
      by (rule B.energy.ito_integral_at_AE_cong[OF QvL[OF p T] t i m]) (use Ji[OF p t] in \<open>eventually_elim, simp\<close>)
    have Q'L: "case_prod Q' \<in> ito_L2_space B.energy.bracket_energy" by (rule L2[OF p Q' e T])
    interpret S: ito_horizon M ?A X "\<lambda>t _. t" t by unfold_locales (rule tt(1))
    have "AE z in S.bracket_energy. case_prod Q' z = case_prod (Qv p) z"
    proof (rule S.bracket_energy_AE_from_samples)
      have [measurable]: "case_prod Q' \<in> borel_measurable S.bracket_energy" "case_prod (Qv p) \<in> borel_measurable S.bracket_energy"
        by (rule S.predictable_bracket_energy_square(1)[OF Q'], rule S.predictable_bracket_energy_square(1)[OF Qp[OF p]])
      show "Measurable.pred S.bracket_energy (\<lambda>z. case_prod Q' z = case_prod (Qv p) z)" by measurable
      show "AE w in M. \<forall>s\<in>{0<..t}. case_prod Q' (s, w) = case_prod (Qv p) (s, w)"
        using e Qe[OF p] by eventually_elim (use tt in auto)
    qed
    then have "ito_L2_class S.bracket_energy (case_prod Q') = ito_L2_class S.bracket_energy (case_prod (Qv p))"
      by (rule ito_L2_class_eq_iff[THEN iffD2, OF B.energy.horizon_input_L2[OF tt Q'L] B.energy.horizon_input_L2[OF tt QvL[OF p T]]])
    then show "J p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q') t" using j by simp
  qed
qed

end

end
