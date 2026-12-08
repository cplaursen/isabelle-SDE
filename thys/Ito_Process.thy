theory Ito_Process
  imports Ito_L2 "doob/Doob_Inequality"
begin

section \<open>The continuous integral process\<close>

context filtered_probability_space
begin

lemma expectation_abs_square_le:
  fixes f :: "'a \<Rightarrow> real"
  assumes f: "f \<in> ito_L2_space M"
  shows "(expectation (\<lambda>w. \<bar>f w\<bar>))^2 \<le> expectation (\<lambda>w. (f w)^2)"
proof -
  from f have [measurable]: "f \<in> borel_measurable M" and sq: "integrable M (\<lambda>w. (f w)^2)"
    unfolding ito_L2_space_iff by blast+
  have i: "integrable M (\<lambda>w. \<bar>f w\<bar>)"
    by (rule integrable_abs, rule square_integrable_imp_integrable[OF _ sq]) measurable
  have power: "(ennreal \<bar>f w\<bar>)^2 = ennreal ((f w)^2)" for w
    using ennreal_power[of "\<bar>f w\<bar>" 2] by simp
  have "(\<integral>\<^sup>+w. ennreal \<bar>f w\<bar> \<partial>M)^2 \<le> (\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M)"
    using Cauchy_Schwarz_nn_integral[where f="\<lambda>w. ennreal \<bar>f w\<bar>" and g="\<lambda>w. 1" and M=M]
    by (simp add: emeasure_space_1 power)
  then show ?thesis
    by (simp only: nn_integral_eq_integral[OF i AE_I2[OF abs_ge_zero]]
        nn_integral_eq_integral[OF sq AE_I2[OF zero_le_power2]]
        ennreal_power[OF Bochner_Integration.integral_nonneg[OF abs_ge_zero]]
        ennreal_le_iff[OF Bochner_Integration.integral_nonneg[OF zero_le_power2]])
qed

lemma ae_summable_nonnegative:
  fixes D :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes D: "\<And>n. integrable M (D n)" "\<And>n w. 0 \<le> D n w"
    and s: "summable (\<lambda>n. expectation (D n))"
  shows "AE w in M. summable (\<lambda>n. D n w)"
proof -
  have [measurable]: "(\<lambda>w. ennreal (D n w)) \<in> borel_measurable M" for n
    using borel_measurable_integrable[OF D(1)] by measurable
  have eq: "(\<integral>\<^sup>+w. (\<Sum>n. ennreal (D n w)) \<partial>M) = (\<Sum>n. ennreal (expectation (D n)))"
    by (subst nn_integral_suminf; simp add: nn_integral_eq_integral[OF D(1) AE_I2[OF D(2)]])
  have fin: "(\<Sum>n. ennreal (expectation (D n))) \<noteq> top"
    by (rule ennreal_suminf_neq_top[OF s] Bochner_Integration.integral_nonneg D(2))+
  have "AE w in M. (\<Sum>n. ennreal (D n w)) \<noteq> top"
    by (rule nn_integral_noteq_infinite[unfolded infinity_ennreal_def]) (measurable, simp add: eq fin)
  then show ?thesis by eventually_elim (rule summable_suminf_not_top[OF D(2)])
qed

end

lemma uniform_limit_of_summable_increments:
  fixes f :: "nat \<Rightarrow> real \<Rightarrow> real" and d :: "nat \<Rightarrow> real"
  assumes d: "summable d" and dif: "\<And>n t. t \<in> U \<Longrightarrow> \<bar>f (Suc n) t - f n t\<bar> \<le> d n"
  shows "uniform_limit U f (\<lambda>t. lim (\<lambda>n. f n t)) sequentially"
proof -
  have "uniformly_Cauchy_on U f"
  proof (rule uniformly_Cauchy_onI')
    fix e :: real assume e: "0 < e"
    have c: "Cauchy (\<lambda>n. \<Sum>k<n. d k)"
      using summable_sums[OF d] unfolding sums_def by (blast intro: LIMSEQ_imp_Cauchy)
    obtain N where N: "\<And>m n. N \<le> m \<Longrightarrow> N \<le> n \<Longrightarrow> dist (\<Sum>k<m. d k) (\<Sum>k<n. d k) < e"
      using CauchyD[OF c e] unfolding dist_norm by blast
    have bound: "dist (f m t) (f n t) \<le> (\<Sum>k<n. d k) - (\<Sum>k<m. d k)"
      if "t \<in> U" "m \<le> n" for t m n
      using that(2)
    proof (induction rule: dec_induct)
      case base
      then show ?case by simp
    next
      case (step n)
      have "dist (f m t) (f (Suc n) t) \<le> dist (f m t) (f n t) + dist (f n t) (f (Suc n) t)"
        by (rule dist_triangle)
      also have "\<dots> \<le> ((\<Sum>k<n. d k) - (\<Sum>k<m. d k)) + d n"
        by (intro add_mono step.IH) (use dif[OF that(1), of n] in \<open>simp add: dist_real_def abs_minus_commute\<close>)
      also have "\<dots> = (\<Sum>k<Suc n. d k) - (\<Sum>k<m. d k)" by simp
      finally show ?case .
    qed
    show "\<exists>N. \<forall>t\<in>U. \<forall>m\<ge>N. \<forall>n>m. dist (f m t) (f n t) < e"
    proof (intro exI[of _ N] ballI allI impI)
      fix t m n assume t: "t \<in> U" and m: "N \<le> m" and n: "m < n"
      have "(\<Sum>k<n. d k) - (\<Sum>k<m. d k) < e"
        using N[OF m order_trans[OF m less_imp_le[OF n]]] by (simp add: dist_real_def abs_less_iff)
      then show "dist (f m t) (f n t) < e" using bound[OF t less_imp_le[OF n]] by linarith
    qed
  qed
  then show ?thesis by (rule Cauchy_uniformly_convergent[unfolded uniformly_convergent_uniform_limit_iff])
qed

text \<open>Doob's maximal inequality holds for any continuous square-integrable
  martingale on a compact time interval: its running maximum is dominated by a
  nonnegative square-integrable function equal almost surely to the exact
  supremum, and the second moment of that bound is at most four times the
  second moment of the terminal value.  Only terminal-time integrability on the
  compact is needed; freezing after the horizon supplies the global slices the
  dyadic grid argument uses.\<close>

lemma (in filtered_probability_space) ito_continuous_martingale_maximal:
  fixes u :: real and Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes u0: "0 \<le> u"
    and mY: "martingale M F 0 Y"
    and L2Y: "\<And>t. t \<in> {0..u} \<Longrightarrow> Y t \<in> ito_L2_space M"
    and cY: "AE w in M. continuous_on {0..u} (\<lambda>t. Y t w)"
  obtains D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..u}. \<bar>Y t w\<bar> \<le> D w"
    "AE w in M. D w = (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * expectation (\<lambda>w. (Y u w)^2)"
proof (cases "u = 0")
  case True
  have Y0: "Y 0 \<in> ito_L2_space M" using L2Y[of 0] u0 by simp
  let ?D = "\<lambda>w. \<bar>Y 0 w\<bar>"
  show thesis
    by (rule that[of ?D]) (use Y0 True in
      \<open>auto simp: ito_L2_space_iff intro!: AE_I2 integral_nonneg\<close>)
next
  case False
  have u: "0 < u" using False u0 by simp
  have P: "prob_space M" by unfold_locales
  let ?Z = "\<lambda>t w. Y (min t u) w"
  have mZ: "martingale M F 0 ?Z"
  proof -
    interpret Ym: martingale M F 0 Y by (rule mY)
    show ?thesis
    proof (rule afp.martingale_of_set_integral_eq)
      show "adapted_process M F 0 ?Z"
        unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
      proof (intro ballI)
        fix t :: real assume t: "t \<in> {0..}"
        show "Y (min t u) \<in> borel_measurable (F t)"
          by (rule measurable_F_mono[OF _ Ym.adapted]) (use t u0 in auto)
      qed
      show "integrable M (?Z t)" if "0 \<le> t" for t
        by (rule Ym.integrable) (use u0 that in simp)
      fix A s t assume s: "0 \<le> s" and st: "s \<le> t" and A: "A \<in> sets (F s)"
      show "set_lebesgue_integral M A (?Z s) = set_lebesgue_integral M A (?Z t)"
      proof (cases "s \<le> u")
        case True
        have "s \<le> min t u" using st True by simp
        from Ym.set_integral_eq[OF A s this] True show ?thesis by (simp only: min.absorb1)
      next
        case False
        with st show ?thesis by (simp add: min_def)
      qed
    qed
  qed
  have Zslice: "?Z t \<in> ito_L2_space M" if t: "0 \<le> t" for t
  proof -
    have m: "min t u \<in> {0..u}" using t u0 by (auto simp: min_def)
    show ?thesis using L2Y[OF m] by simp
  qed
  have Zcont: "AE w in M. continuous_on {0..u} (\<lambda>t. ?Z t w)"
    using cY
  proof eventually_elim
    fix w assume c: "continuous_on {0..u} (\<lambda>t. Y t w)"
    show "continuous_on {0..u} (\<lambda>t. Y (min t u) w)"
      by (rule continuous_on_cong[of "{0..u}" "{0..u}" "\<lambda>t. Y (min t u) w" "\<lambda>t. Y t w",
            THEN iffD2]) (use c u0 in \<open>auto simp: min_def\<close>)
  qed
  interpret d: horizon_sq_int_martingale M F ?Z u
    by (intro horizon_sq_int_martingale.intro mZ horizon_sq_int_martingale_axioms.intro u P)
      (use Zslice in \<open>simp add: ito_L2_space_iff\<close>)
  have dom: "AE w in M. \<forall>t\<in>{0..u}. \<bar>Y t w\<bar> \<le> d.Dsup w"
    using d.Dsup_dominates[OF Zcont] by eventually_elim (auto simp: min_def)
  have sup: "AE w in M. d.Dsup w = (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
    using dom d.Dsup_eq_AE
  proof eventually_elim
    fix w assume dom: "\<forall>t\<in>{0..u}. \<bar>Y t w\<bar> \<le> d.Dsup w"
      and eq: "ennreal (d.Dsup w) = d.esup w"
    let ?S = "(SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
    have ub: "bdd_above ((\<lambda>t. \<bar>Y t w\<bar>) ` {0..u})" using dom by (auto intro: bdd_aboveI)
    have S: "\<bar>Y t w\<bar> \<le> ?S" if "t \<in> {0..u}" for t by (rule cSUP_upper[OF that ub])
    have S0: "0 \<le> ?S" using S[of 0] u0 by auto
    have "d.esup w \<le> ennreal ?S"
      unfolding d.esup_def
    proof (intro SUP_least ennreal_leI)
      fix n
      obtain k where k: "k \<le> 2 ^ n" "d.gsup n w = \<bar>?Z (d.dy n k) w\<bar>"
        unfolding d.gsup_def using maxabs_attained
          [where Y="\<lambda>k. ?Z (d.dy n k)" and n="2 ^ n" and \<omega>=w] by blast
      have zk: "?Z (d.dy n k) w = Y (d.dy n k) w"
      proof -
        have m: "min (d.dy n k) u = d.dy n k" by (rule min.absorb1) (rule d.dy_le_u[OF k(1)])
        show ?thesis by (simp add: m)
      qed
      show "d.gsup n w \<le> ?S" unfolding k(2) zk
        by (rule S) (use d.dy_nonneg d.dy_le_u[OF k(1)] in auto)
    qed
    then have lo: "d.Dsup w \<le> ?S" unfolding eq[symmetric] using S0 by simp
    have hi: "?S \<le> d.Dsup w" using dom u0 by (intro cSUP_least) auto
    show "d.Dsup w = ?S" by (rule antisym[OF lo hi])
  qed
  have sq: "expectation (\<lambda>w. (d.Dsup w)^2) \<le> 4 * expectation (\<lambda>w. (Y u w)^2)"
  proof -
    have Zu: "(\<lambda>w. (?Z u w)^2) = (\<lambda>w. (Y u w)^2)" by (rule ext) simp
    have "ennreal (expectation (\<lambda>w. (d.Dsup w)^2)) = (\<integral>\<^sup>+w. (d.esup w)^2 \<partial>M)"
      unfolding nn_integral_eq_integral[OF d.Dsup_sq_integrable AE_I2[OF zero_le_power2], symmetric]
      by (rule nn_integral_cong_AE) (use d.Dsup_eq_AE in
        \<open>eventually_elim, simp add: ennreal_power[symmetric] d.Dsup_nonneg\<close>)
    also have "\<dots> \<le> ennreal (4 * expectation (\<lambda>w. (Y u w)^2))"
      using d.esup_sq_nn_integral_le Zu by simp
    finally show ?thesis by (simp add: integral_nonneg)
  qed
  show thesis by (rule that[OF _ allI[OF d.Dsup_nonneg] dom sup sq])
    (simp add: ito_L2_space_iff d.Dsup_sq_integrable)
qed

context ito_horizon
begin

context
begin

subsection \<open>Elementary integral martingales\<close>

private lemma grid_sum_stopped:
  assumes "ito_partition a U bs" "U \<le> t"
  shows "ito_grid_sum X a bs C t = ito_grid_sum X a bs C U"
proof (rule ext)
  fix w
  show "ito_grid_sum X a bs C t w = ito_grid_sum X a bs C U w"
    using assms
    by (induction bs arbitrary: a) (auto dest: ito_partition_bounds simp: min.absorb2)
qed

private lemma driver_slice_measurable:
  "0 \<le> u \<Longrightarrow> X u \<in> borel_measurable (F u)"
  using martingale.axioms(2)[OF X_martingale]
  by (blast intro: adapted_process.adapted)

private lemma grid_sum_terminal_measurable:
  assumes "0 \<le> a" "ito_partition a U bs" "ito_past_measurable F a bs C"
  shows "ito_grid_sum X a bs C U \<in> borel_measurable (F U)"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have ab: "a \<le> b" and p: "ito_partition b U bs" "ito_past_measurable F b bs C"
    and C: "C b \<in> borel_measurable (F a)" by auto
  have b: "0 \<le> b" using ab Cons.prems by linarith
  have bU: "b \<le> U" using ito_partition_bounds[OF p(1)] by blast
  have aU: "a \<le> U" using ab bU by linarith
  have [measurable]: "C b \<in> borel_measurable (F U)" "X a \<in> borel_measurable (F U)"
    "X b \<in> borel_measurable (F U)" "ito_grid_sum X b bs C U \<in> borel_measurable (F U)"
    by (rule measurable_F_mono[OF aU C], rule measurable_F_mono[OF aU driver_slice_measurable[OF Cons.prems(1)]],
        rule measurable_F_mono[OF bU driver_slice_measurable[OF b]], rule Cons.IH[OF b p])
  show ?case by (simp only: ito_grid_sum_Cons min.absorb2 bU aU) measurable
next
  case Nil
  have "ito_elementary_sum X [] U = (\<lambda>_. 0)" by (rule ext) simp
  then show ?case by simp
qed

private lemma grid_sum_continuous:
  assumes "0 \<le> a" "ito_partition a U bs" "continuous_on {0..} (\<lambda>t. X t w)"
  shows "continuous_on {0..} (\<lambda>t. ito_grid_sum X a bs C t w)"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have b: "0 \<le> b" and p: "ito_partition b U bs" by auto
  have c: "continuous_on {0..} (\<lambda>t. X (min t u) w)" if "0 \<le> u" for u
    by (rule continuous_on_compose2[OF Cons.prems(3)]) (intro continuous_intros, use that in auto)
  show ?case unfolding ito_grid_sum_Cons
    by (intro continuous_intros c[OF b] c[OF Cons.prems(1)] Cons.IH[OF b p Cons.prems(3)])
qed simp

private lemma grid_sum_set_increment_zero:
  assumes a: "0 \<le> a" and s: "0 \<le> s" "s \<le> U" "s \<le> a \<or> s \<in> set bs"
    and g: "ito_partition a U bs" "ito_past_measurable F a bs C" "ito_finite_energy M A a bs C"
    and B: "B \<in> sets (F s)"
  shows "integrable M (\<lambda>w. indicator B w * (ito_grid_sum X a bs C U w - ito_grid_sum X a bs C s w)) \<and>
    expectation (\<lambda>w. indicator B w * (ito_grid_sum X a bs C U w - ito_grid_sum X a bs C s w)) = 0"
  using a s(3) g
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have ab: "a \<le> b" and p: "ito_partition b U bs" "ito_past_measurable F b bs C"
    "ito_finite_energy M A b bs C" and C: "C b \<in> borel_measurable (F a)"
    "integrable M (\<lambda>w. (C b w)^2 * (A b w - A a w))" by auto
  have b: "0 \<le> b" using ab Cons.prems by linarith
  have bU: "b \<le> U" using ito_partition_bounds[OF p(1)] by blast
  have aU: "a \<le> U" using ab bU by linarith
  have knot: "s \<le> b \<or> s \<in> set bs" using ab Cons.prems(2) by auto
  note tail = Cons.IH[OF b knot p]
  let ?P = "indicator B :: 'a \<Rightarrow> real"
  let ?cell = "\<lambda>w. ?P w * (C b w * (X b w - X a w) - C b w * (X (min s b) w - X (min s a) w))"
  have cell: "integrable M ?cell \<and> expectation ?cell = 0"
  proof (cases "s \<le> a")
    case True
    have P: "?P \<in> borel_measurable (F a)"
      by (rule measurable_F_mono[OF True borel_measurable_indicator[OF B]])
    have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
    have sq_eq: "(?P w)^2 = ?P w" for w by (simp add: indicator_def)
    have sq: "integrable M (\<lambda>w. (?P w)^2)"
      unfolding sq_eq by (rule integrable_real_indicator[OF BM], simp add: emeasure_eq_measure)
    have sb: "s \<le> b" by (rule order_trans[OF True ab])
    show ?thesis using past_product_increment_zero[OF Cons.prems(1) ab C P sq]
      by (simp add: min.absorb1[OF True] min.absorb1[OF sb])
  next
    case False
    have bs: "b \<le> s" using False Cons.prems(2) ito_partition_bounds[OF p(1)] by auto
    have as: "a \<le> s" by (rule order_trans[OF ab bs])
    show ?thesis by (simp add: min.absorb2[OF bs] min.absorb2[OF as])
  qed
  have decomp: "?P w * (ito_grid_sum X a (b # bs) C U w - ito_grid_sum X a (b # bs) C s w) =
    ?cell w + ?P w * (ito_grid_sum X b bs C U w - ito_grid_sum X b bs C s w)" for w
    by (simp add: min.absorb2 bU aU algebra_simps)
  show ?case unfolding decomp using cell tail by simp
qed simp

private lemma grid_sum_prefix_before:
  assumes "ito_partition a U bs" "S = a \<or> S \<in> set bs" "s \<le> S"
  shows "ito_grid_sum X a (takeWhile (\<lambda>b. b \<le> S) bs) C s w = ito_grid_sum X a bs C s w"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have p: "ito_partition b U bs" and ab: "a < b" by simp_all
  show ?case
  proof (cases "S = a")
    case True
    with ab Cons.prems(3) show ?thesis
      using ito_grid_sum_before[OF Cons.prems(1), of s X C w] by simp
  next
    case False
    with Cons.prems(2) have "S = b \<or> S \<in> set bs" by auto
    moreover then have "b \<le> S" using ito_partition_bounds[OF p] by auto
    ultimately show ?thesis using Cons.IH[OF p _ Cons.prems(3)] by simp
  qed
qed simp

lemma ito_grid_sum_process:
  assumes g: "ito_energy_grid bs C"
  shows "ito_grid_sum X 0 bs C 0 = 0"
    and "T \<le> t \<Longrightarrow> ito_grid_sum X 0 bs C t = ito_grid_sum X 0 bs C T"
    and "martingale M F 0 (ito_grid_sum X 0 bs C)"
    and "0 \<le> t \<Longrightarrow> ito_grid_sum X 0 bs C t \<in> ito_L2_space M"
    and "AE w in M. continuous_on {0..} (\<lambda>t. ito_grid_sum X 0 bs C t w)"
proof -
  let ?J = "ito_grid_sum X 0 bs C"
  from g have p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C" "ito_finite_energy M A 0 bs C"
    unfolding ito_energy_grid_def by blast+
  show "?J 0 = 0" by (rule ext) (simp add: ito_elementary_at_zero(2)[OF p(1)])
  show stop: "T \<le> t \<Longrightarrow> ?J t = ?J T" for t by (rule grid_sum_stopped[OF p(1)])
  show "AE w in M. continuous_on {0..} (\<lambda>t. ?J t w)"
    using X_continuous by eventually_elim (rule grid_sum_continuous[OF order_refl p(1)])
  have slice: "?J u \<in> borel_measurable (F u) \<and> ?J u \<in> ito_L2_space M" if u: "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True
    interpret small: ito_horizon M F X A u by unfold_locales (rule u)
    note cut = ito_energy_grid_horizon_cut[OF u True g]
    from cut(1) have gr: "ito_partition 0 u (takeWhile (\<lambda>b. b \<le> u)
        (sorted_list_of_set (set bs \<union> (if u = 0 then {} else {u}))))"
      "ito_past_measurable F 0 (takeWhile (\<lambda>b. b \<le> u)
        (sorted_list_of_set (set bs \<union> (if u = 0 then {} else {u})))) (ito_step 0 bs C)"
      unfolding small.ito_energy_grid_def by blast+
    show ?thesis using grid_sum_terminal_measurable[OF order_refl gr] small.ito_energy_grid_L2(2)[OF cut(1)]
      by (simp only: cut(6))
  next
    case False
    then have "T \<le> u" by simp
    then show ?thesis unfolding stop[OF \<open>T \<le> u\<close>]
      using measurable_F_mono[OF \<open>T \<le> u\<close> grid_sum_terminal_measurable[OF order_refl p(1,2)]]
        ito_energy_grid_L2(2)[OF g] by blast
  qed
  show "?J t \<in> ito_L2_space M" if "0 \<le> t" using slice[OF that] by blast
  have integrable: "integrable M (?J u)" if "0 \<le> u" for u
    using slice[OF that] unfolding ito_L2_space_iff by (blast intro: square_integrable_imp_integrable)
  show "martingale M F 0 ?J"
  proof (rule afp.martingale_of_set_integral_eq[OF _ integrable])
    show "adapted_process M F 0 ?J"
      using slice unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def by blast
    fix B s t assume s: "0 \<le> s" "s \<le> t" and B: "B \<in> F s"
    show "set_lebesgue_integral M B (?J s) = set_lebesgue_integral M B (?J t)"
    proof (cases "T \<le> s")
      case True
      then show ?thesis by (simp only: stop[OF True] stop[OF order_trans[OF True s(2)]])
    next
      case False
      let ?u = "min t T"
      have u: "0 \<le> ?u" "?u \<le> T" "s \<le> ?u" using s False by auto
      interpret small: ito_horizon M F X A ?u by unfold_locales (rule u(1))
      let ?H = "ito_step 0 bs C"
      let ?ps = "takeWhile (\<lambda>b. b \<le> ?u)
        (sorted_list_of_set (set bs \<union> (if ?u = 0 then {} else {?u})))"
      note cut = ito_energy_grid_horizon_cut[OF u(1,2) g]
      have pg: "ito_partition 0 ?u ?ps" "ito_past_measurable F 0 ?ps ?H" "ito_finite_energy M A 0 ?ps ?H"
        using cut(1) unfolding small.ito_energy_grid_def by blast+
      let ?V = "if s = 0 then {} else {s}"
      let ?rs = "sorted_list_of_set (set ?ps \<union> ?V)"
      let ?C = "ito_step 0 ?ps ?H"
      have fin: "finite ?V" and bounds: "?V \<subseteq> {0<..?u}" using s u by auto
      note ref = ito_refine_step[OF pg(1,2) fin bounds]
      have en: "ito_finite_energy M A 0 ?rs ?C"
        using small.ito_grid_energy_refine(2)[OF pg(1,2) fin bounds order_refl] pg(3) by blast
      have knot: "s \<le> 0 \<or> s \<in> set ?rs" by simp
      have tst: "?J ?u = ?J t" using stop[of t] by (auto simp: min_def)
      have eq: "ito_grid_sum X 0 ?rs ?C ?u w = ?J t w"
        "ito_grid_sum X 0 ?rs ?C s w = ?J s w" for w
      proof -
        show "ito_grid_sum X 0 ?rs ?C ?u w = ?J t w"
          by (simp only: ref(4) cut(6) tst)
        let ?R = "sorted_list_of_set (set bs \<union> (if ?u = 0 then {} else {?u}))"
        have fin: "finite (if ?u = 0 then {} else {?u})"
          and bounds: "(if ?u = 0 then {} else {?u}) \<subseteq> {0<..T}" using u by auto
        note orig = ito_refine_step[OF p(1,2) fin bounds]
        have uk: "?u = 0 \<or> ?u \<in> set ?R" by simp
        have "ito_grid_sum X 0 ?ps ?H s w = ito_grid_sum X 0 bs C s w"
          by (simp only: grid_sum_prefix_before[OF orig(1) uk u(3)] orig(4))
        then show "ito_grid_sum X 0 ?rs ?C s w = ?J s w" by (simp only: ref(4))
      qed
      have zero: "expectation (\<lambda>w. indicator B w * (?J t w - ?J s w)) = 0"
        using grid_sum_set_increment_zero[OF order_refl s(1) u(3) knot ref(1,2) en B] by (simp only: eq)
      have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
      have "set_lebesgue_integral M B (\<lambda>w. ?J t w - ?J s w) = 0"
        using zero by (simp add: set_lebesgue_integral_def)
      moreover have "set_integrable M B (?J t)" "set_integrable M B (?J s)"
        unfolding set_integrable_def by (intro integrable_mult_indicator BM integrable order_trans[OF s] s(1))+
      ultimately show ?thesis by simp
    qed
  qed
qed

subsection \<open>Fixed-time classes and the maximal estimate\<close>

abbreviation ito_integral_at where
  "ito_integral_at H t \<equiv> ito_horizon.ito_terminal_integral M F X A t
    (ito_L2_class (ito_horizon.bracket_energy M F A t) H)"

private lemma horizon_carrier_in_sets:
  assumes "0 \<le> t" "t \<le> T"
  shows "{0<..t} \<times> space M \<in> sets bracket_energy"
proof -
  interpret small: ito_horizon M F X A t by unfold_locales (rule assms(1))
  show ?thesis unfolding sets_bracket_energy sets_restrict_space
    by (rule image_eqI[of _ _ "{0<..t} \<times> space M"])
      (use assms small.energy_carrier_predictable in auto)
qed

lemma horizon_input_L2:
  assumes t: "0 \<le> t" "t \<le> T" and H: "H \<in> ito_L2_space bracket_energy"
  shows "H \<in> ito_L2_space (ito_horizon.bracket_energy M F A t)"
  unfolding bracket_energy_restrict_horizon[OF t]
  by (rule ito_L2_restrict_spaceI[OF horizon_carrier_in_sets[OF t] H])

lemma ito_grid_sum_fixed_time_L2:
  assumes t: "0 \<le> t" "t \<le> T" and H: "H \<in> ito_L2_space bracket_energy"
    and g: "ito_energy_grid bs C" and Z: "Z \<in> ito_integral_at H t"
  shows "ito_L2_dist M (ito_grid_sum X 0 bs C t) Z \<le> ito_L2_dist bracket_energy (ito_grid_input bs C) H"
proof -
  interpret small: ito_horizon M F X A t by unfold_locales (rule t(1))
  let ?R = small.bracket_energy
  let ?ps = "takeWhile (\<lambda>b. b \<le> t) (sorted_list_of_set (set bs \<union> (if t = 0 then {} else {t})))"
  let ?C = "ito_step 0 bs C"
  let ?G = "ito_grid_input bs C"
  let ?P = "ito_grid_input ?ps ?C"
  let ?J = "ito_grid_sum X 0 ?ps ?C t"
  note cut = ito_energy_grid_horizon_cut[OF t g]
  note l2 = small.ito_energy_grid_L2[OF cut(1)]
  have rep: "?J \<in> small.ito_terminal_integral (ito_L2_class ?R ?P)"
    unfolding small.ito_terminal_integral_grid[OF cut(1)] using l2(2) by (simp add: ito_L2_class_def)
  have "ito_L2_dist M (ito_grid_sum X 0 bs C t) Z = ito_L2_dist ?R ?P H"
    using small.ito_terminal_integral_isometry[OF l2(1) horizon_input_L2[OF t H] rep Z]
    by (simp only: cut(6))
  also have "\<dots> = ito_L2_dist ?R ?G H"
    by (rule ito_L2_dist_cong_AE_left[OF l2(1) horizon_input_L2[OF t ito_energy_grid_L2(1)[OF g]]], rule AE_I2)
      (unfold small.space_bracket_energy, rule cut(3))
  also have "\<dots> \<le> ito_L2_dist bracket_energy ?G H"
    unfolding bracket_energy_restrict_horizon[OF t]
    by (rule ito_L2_restrict_dist_le[OF horizon_carrier_in_sets[OF t] ito_energy_grid_L2(1)[OF g] H])
  finally show ?thesis .
qed

text \<open>The supremum is represented by a measurable dyadic supremum;
  equality to the uncountable path supremum is only almost sure.\<close>

private lemma continuous_martingale_maximal:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" "\<And>t. 0 \<le> t \<Longrightarrow> Y t \<in> ito_L2_space M"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w"
    "AE w in M. D w = (SUP t\<in>{0..T}. \<bar>Y t w\<bar>)"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * expectation (\<lambda>w. (Y T w)^2)"
  by (rule ito_continuous_martingale_maximal[OF horizon_nonnegative Y(1) _ Y(3)])
    (use Y(2) in auto)

lemma ito_grid_sum_maximal_distance:
  assumes g: "ito_energy_grid bs C" "ito_energy_grid ps B"
  obtains D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>ito_grid_sum X 0 bs C t w - ito_grid_sum X 0 ps B t w\<bar> \<le> D w"
    "AE w in M. D w = (SUP t\<in>{0..T}. \<bar>ito_grid_sum X 0 bs C t w - ito_grid_sum X 0 ps B t w\<bar>)"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy (ito_grid_input bs C) (ito_grid_input ps B))^2"
proof -
  let ?J = "ito_grid_sum X 0 bs C" and ?K = "ito_grid_sum X 0 ps B"
  note J = ito_grid_sum_process[OF g(1)] and K = ito_grid_sum_process[OF g(2)]
  have m: "martingale M F 0 (\<lambda>t w. ?J t w - ?K t w)" by (rule martingale.diff[OF J(3) K(3)])
  have L2: "(\<lambda>w. ?J t w - ?K t w) \<in> ito_L2_space M" if "0 \<le> t" for t
    using spaceN_diff[OF J(4)[OF that] K(4)[OF that]] unfolding minus_fun_def .
  have c: "AE w in M. continuous_on {0..T} (\<lambda>t. ?J t w - ?K t w)"
    using J(5) K(5) by eventually_elim (auto intro!: continuous_intros intro: continuous_on_subset)
  obtain D where D: "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>?J t w - ?K t w\<bar> \<le> D w"
    "AE w in M. D w = (SUP t\<in>{0..T}. \<bar>?J t w - ?K t w\<bar>)"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * expectation (\<lambda>w. (?J T w - ?K T w)^2)"
    by (rule continuous_martingale_maximal[OF m L2 c]) blast
  show thesis by (rule that[OF D(1-4)])
    (use D(5) in \<open>simp only: ito_L2_dist_sq[OF J(4)[OF horizon_nonnegative] K(4)[OF horizon_nonnegative], symmetric]
      ito_energy_grid_distance[OF g]\<close>)
qed

subsection \<open>Construction by uniform convergence\<close>

lemma ito_integral_at_class:
  assumes t: "0 \<le> t" "t \<le> T" and H: "H \<in> ito_L2_space bracket_energy"
  obtains Z where "Z \<in> ito_L2_space M" "ito_integral_at H t = ito_L2_class M Z"
proof -
  interpret small: ito_horizon M F X A t by unfold_locales (rule t(1))
  show thesis using small.ito_terminal_integral_L2[OF horizon_input_L2[OF t H]] that by blast
qed

private lemma grid_approximants_fixed_time:
  assumes H: "H \<in> ito_L2_space bracket_energy" and g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and a: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    and t: "0 \<le> t" "t \<le> T" and Z: "Z \<in> ito_integral_at H t"
  shows "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) t) Z) \<longlonglongrightarrow> 0"
  by (rule tendsto_sandwich[OF _ _ tendsto_const a])
    (auto intro: always_eventually ito_grid_sum_fixed_time_L2[OF t H g Z])

lemma ito_integral_process_exists:
  assumes H: "H \<in> ito_L2_space bracket_energy"
  obtains Y where "Y 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
    "adapted F Y borel" "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
proof -
  let ?r = "\<lambda>n::nat. (1 / 2::real)^n"
  obtain ps B where p: "\<And>n. ito_energy_grid (ps n) (B n)"
    and a: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (ps n) (B n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_elementary_dense[OF H]) blast
  have "\<exists>bs C. ito_energy_grid bs C \<and> ito_L2_dist bracket_energy (ito_grid_input bs C) H \<le> ?r n" for n
  proof -
    have "0 < ?r n" by simp
    with LIMSEQ_D[OF a] obtain j where "norm (ito_L2_dist bracket_energy (ito_grid_input (ps j) (B j)) H - 0) < ?r n"
      by blast
    with p[of j] show ?thesis by (intro exI[of _ "ps j"] exI[of _ "B j"]) simp
  qed
  then obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and rate: "\<And>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H \<le> ?r n"
    by metis
  let ?J = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n)"
  let ?G = "\<lambda>n. ito_grid_input (bs n) (C n)"
  note J = ito_grid_sum_process[OF g]
  have r: "summable ?r" by (rule summable_geometric) simp
  have approx: "(\<lambda>n. ito_L2_dist bracket_energy (?G n) H) \<longlonglongrightarrow> 0"
    by (rule tendsto_sandwich[OF _ _ tendsto_const summable_LIMSEQ_zero[OF r]])
      (auto intro: always_eventually rate)
  have "\<forall>n. \<exists>D. D \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D w) \<and>
    (AE w in M. \<forall>t\<in>{0..T}. \<bar>?J (Suc n) t w - ?J n t w\<bar> \<le> D w) \<and>
    expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy (?G (Suc n)) (?G n))^2"
  proof (rule allI)
    fix n
    show "\<exists>D. D \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> D w) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. \<bar>?J (Suc n) t w - ?J n t w\<bar> \<le> D w) \<and>
      expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy (?G (Suc n)) (?G n))^2"
      by (rule ito_grid_sum_maximal_distance[OF g[of "Suc n"] g[of n]]) blast
  qed
  from choice[OF this] obtain D where D: "\<And>n. D n \<in> ito_L2_space M" "\<And>n w. 0 \<le> D n w"
    and dom: "\<And>n. AE w in M. \<forall>t\<in>{0..T}. \<bar>?J (Suc n) t w - ?J n t w\<bar> \<le> D n w"
    and sq: "\<And>n. expectation (\<lambda>w. (D n w)^2) \<le> 4 * (ito_L2_dist bracket_energy (?G (Suc n)) (?G n))^2"
    by blast
  have Di: "integrable M (D n)" for n
    using D(1)[of n] unfolding ito_L2_space_iff by (blast intro: square_integrable_imp_integrable)
  have mean: "expectation (D n) \<le> 2 * (?r (Suc n) + ?r n)" for n
  proof -
    let ?d = "ito_L2_dist bracket_energy (?G (Suc n)) (?G n)"
    have bound: "?d \<le> ?r (Suc n) + ?r n"
      using ito_L2_dist_triangle[OF ito_energy_grid_L2(1)[OF g[of "Suc n"]] H, of "?G n"]
        rate[of "Suc n"] rate[of n] ito_L2_dist_commute[of bracket_energy H "?G n"] by linarith
    have "expectation (D n) \<le> 2 * ?d"
    proof -
      have sq_le: "(expectation (D n))^2 \<le> (2 * ?d)^2"
        using expectation_abs_square_le[OF D(1)[of n], simplified abs_of_nonneg[OF D(2)]] sq[of n]
        by (simp add: power_mult_distrib; linarith)
      have "\<bar>expectation (D n)\<bar> \<le> 2 * ?d"
        by (rule power2_le_iff_abs_le[THEN iffD1, OF _ sq_le]) simp
      then show ?thesis by linarith
    qed
    then show ?thesis by (rule order_trans) (rule mult_left_mono[OF bound], simp)
  qed
  have means: "summable (\<lambda>n. expectation (D n))"
    by (rule summable_comparison_test'[where g="\<lambda>n. 2 * (?r (Suc n) + ?r n)" and N=0])
      (use r mean D(2) in \<open>auto simp: integral_nonneg intro!: summable_mult summable_add summable_Suc_iff[THEN iffD2]\<close>)
  have ae_sum: "AE w in M. summable (\<lambda>n. D n w)" by (rule ae_summable_nonnegative[OF Di D(2) means])
  have ae_dom: "AE w in M. \<forall>n. \<forall>t\<in>{0..T}. \<bar>?J (Suc n) t w - ?J n t w\<bar> \<le> D n w"
    by (simp add: AE_all_countable dom)
  let ?Y = "\<lambda>t w. lim (\<lambda>n. ?J n t w)"
  have ul: "AE w in M. uniform_limit {0..T} (\<lambda>n t. ?J n t w) (\<lambda>t. ?Y t w) sequentially"
    using ae_sum ae_dom by eventually_elim (blast intro: uniform_limit_of_summable_increments)
  have adap: "adapted F ?Y borel"
    unfolding adapted_def adapted_on_def
    by (intro ballI borel_measurable_lim_metric)
      (auto intro: adapted_process.adapted[OF martingale.axioms(2)[OF J(3)]])
  have stop: "?Y t = ?Y T" if "T \<le> t" for t by (simp only: J(2)[OF that])
  have cJ: "AE w in M. \<forall>n. continuous_on {0..T} (\<lambda>t. ?J n t w)"
    by (intro AE_all_countable[THEN iffD2] allI, rule eventually_mono[OF J(5)])
      (auto intro: continuous_on_subset)
  have cY: "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)"
    using ul cJ
  proof eventually_elim
    fix w assume u: "uniform_limit {0..T} (\<lambda>n t. ?J n t w) (\<lambda>t. ?Y t w) sequentially"
      and c: "\<forall>n. continuous_on {0..T} (\<lambda>t. ?J n t w)"
    have "continuous_on {0..T} (\<lambda>t. ?Y t w)"
      by (rule uniform_limit_theorem[OF _ u]) (use c in auto)
    then have cmin: "continuous_on {0..} (\<lambda>t. ?Y (min t T) w)"
      by (rule continuous_on_compose2) (intro continuous_intros, use horizon_nonnegative in auto)
    have eq: "(\<lambda>t. ?Y (min t T) w) = (\<lambda>t. ?Y t w)"
    proof (rule ext)
      fix t
      show "?Y (min t T) w = ?Y t w"
      proof (cases "t \<le> T")
        case True then show ?thesis by (simp only: min.absorb1)
      next
        case False
        then have Tt: "T \<le> t" by simp
        show ?thesis by (simp only: min.absorb2[OF Tt] fun_cong[OF stop[OF Tt]])
      qed
    qed
    show "continuous_on {0..} (\<lambda>t. ?Y t w)" using cmin unfolding eq .
  qed
  have rep: "?Y t \<in> ito_integral_at H t" if "t \<in> {0..T}" for t
  proof -
    have t: "0 \<le> t" "t \<le> T" using that by auto
    obtain Z where Z: "Z \<in> ito_L2_space M" and cls: "ito_integral_at H t = ito_L2_class M Z"
      by (rule ito_integral_at_class[OF t H]) blast
    have "Z \<in> ito_integral_at H t" unfolding cls using Z by (simp add: ito_L2_class_def)
    then have conv: "tendsto_in\<^sub>N (Lp_space 2 M) (\<lambda>n. ?J n t) Z"
      unfolding tendsto_in\<^sub>N_def by (rule grid_approximants_fixed_time[OF H g approx t])
    obtain r where r: "strict_mono r" "AE w in M. (\<lambda>n. ?J (r n) t w) \<longlonglongrightarrow> Z w"
      using Lp_tendsto_AE_subseq[of 2 M "\<lambda>n. ?J n t" Z] conv J(4)[OF t(1)] Z by auto
    have ae: "AE w in M. Z w = ?Y t w"
      using ul r(2)
    proof eventually_elim
      fix w assume u: "uniform_limit {0..T} (\<lambda>n t. ?J n t w) (\<lambda>t. ?Y t w) sequentially"
        and z: "(\<lambda>n. ?J (r n) t w) \<longlonglongrightarrow> Z w"
      have "(\<lambda>n. ?J (r n) t w) \<longlonglongrightarrow> ?Y t w"
        using LIMSEQ_subseq_LIMSEQ[OF tendsto_uniform_limitI[OF u that] r(1)] by (simp only: comp_def)
      then show "Z w = ?Y t w" by (rule LIMSEQ_unique[OF z])
    qed
    have Ym: "?Y t \<in> borel_measurable M" by (rule measurable_F_imp_M[OF adaptedD[OF adap t(1)]])
    have Zi: "integrable M (\<lambda>w. (Z w)^2)" using Z unfolding ito_L2_space_iff by blast
    have "integrable M (\<lambda>w. (?Y t w)^2)"
      by (rule integrable_cong_AE_imp[OF Zi borel_measurable_power[OF Ym]])
        (use ae in \<open>eventually_elim, simp\<close>)
    then show ?thesis using ae Ym unfolding cls
      unfolding ito_L2_class_def ito_L2_space_iff
      by (auto intro: AE_symmetric)
  qed
  show thesis by (rule that[OF _ stop adap cY rep]) (simp add: J(1) zero_fun_def)
qed

subsection \<open>Martingale and maximal estimate\<close>

private lemma set_integral_error_le_L2:
  assumes B: "B \<in> sets M" and fg: "f \<in> ito_L2_space M" "g \<in> ito_L2_space M"
  shows "\<bar>set_lebesgue_integral M B f - set_lebesgue_integral M B g\<bar> \<le> ito_L2_dist M f g"
proof -
  have int: "integrable M f" "integrable M g" using fg unfolding ito_L2_space_iff
    by (blast intro: square_integrable_imp_integrable)+
  have set_i: "set_integrable M B f" "set_integrable M B g"
    unfolding set_integrable_def by (rule integrable_mult_indicator[OF B int(1)], rule integrable_mult_indicator[OF B int(2)])
  have abs_i: "integrable M (\<lambda>w. \<bar>f w - g w\<bar>)" by (rule integrable_abs[OF Bochner_Integration.integrable_diff[OF int]])
  have "\<bar>set_lebesgue_integral M B f - set_lebesgue_integral M B g\<bar> =
      \<bar>expectation (\<lambda>w. indicator B w * (f w - g w))\<bar>"
    unfolding set_integral_diff(2)[OF set_i, symmetric]
    unfolding set_lebesgue_integral_def by simp
  also have "\<dots> \<le> expectation (\<lambda>w. \<bar>indicator B w * (f w - g w)\<bar>)"
    using Bochner_Integration.integral_norm_bound[of M "\<lambda>w. indicator B w * (f w - g w)"] by (simp only: real_norm_def)
  also have "\<dots> \<le> expectation (\<lambda>w. \<bar>f w - g w\<bar>)"
    by (intro Bochner_Integration.integral_mono abs_i integrable_abs)
      (use integrable_mult_indicator[OF B Bochner_Integration.integrable_diff[OF int]] in \<open>auto simp: indicator_def\<close>)
  also have "\<dots> \<le> ito_L2_dist M f g"
  proof -
    have sq: "(expectation (\<lambda>w. \<bar>f w - g w\<bar>))^2 \<le> (ito_L2_dist M f g)^2"
      using expectation_abs_square_le[OF spaceN_diff[OF fg]]
      unfolding ito_L2_dist_sq[OF fg] by (simp only: minus_fun_def)
    have "\<bar>expectation (\<lambda>w. \<bar>f w - g w\<bar>)\<bar> \<le> ito_L2_dist M f g"
      by (rule power2_le_iff_abs_le[THEN iffD1, OF Norm_nonneg sq])
    then show ?thesis by linarith
  qed
  finally show ?thesis .
qed

lemma ito_integral_process_martingale:
  assumes H: "H \<in> ito_L2_space bracket_energy"
    and Y: "adapted F Y borel" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
  shows "martingale M F 0 Y" and "0 \<le> t \<Longrightarrow> Y t \<in> ito_L2_space M"
proof -
  have cls: "Y u \<in> ito_L2_space M" if "u \<in> {0..T}" for u
    using ito_integral_at_class[OF _ _ H, of u] that Y(3)[OF that] by (auto simp: ito_L2_class_def)
  have L2: "Y u \<in> ito_L2_space M" if "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True with that show ?thesis by (intro cls) simp
  next
    case False
    then have Tu: "T \<le> u" by simp
    show ?thesis unfolding Y(2)[OF Tu] using horizon_nonnegative by (intro cls) simp
  qed
  then show "0 \<le> t \<Longrightarrow> Y t \<in> ito_L2_space M" by blast
  have i: "integrable M (Y u)" if "0 \<le> u" for u
    using L2[OF that] unfolding ito_L2_space_iff by (blast intro: square_integrable_imp_integrable)
  obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and a: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_elementary_dense[OF H]) blast
  let ?J = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n)"
  note J = ito_grid_sum_process[OF g]
  have conv: "(\<lambda>n. ito_L2_dist M (?J n u) (Y u)) \<longlonglongrightarrow> 0" if "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True
    show ?thesis by (rule grid_approximants_fixed_time[OF H g a that True Y(3)]) (simp add: that True)
  next
    case False
    then have Tu: "T \<le> u" by simp
    show ?thesis unfolding Y(2)[OF Tu] J(2)[OF Tu]
      by (rule grid_approximants_fixed_time[OF H g a horizon_nonnegative order_refl Y(3)])
        (simp add: horizon_nonnegative)
  qed
  show "martingale M F 0 Y"
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF Y(1)] i])
    fix B s t assume st: "0 \<le> s" "s \<le> t" and B: "B \<in> F s"
    have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
    have lim: "(\<lambda>n. set_lebesgue_integral M B (?J n u)) \<longlonglongrightarrow> set_lebesgue_integral M B (Y u)"
      if "0 \<le> u" for u
    proof -
      have "(\<lambda>n. \<bar>set_lebesgue_integral M B (?J n u) - set_lebesgue_integral M B (Y u)\<bar>) \<longlonglongrightarrow> 0"
        by (rule tendsto_sandwich[OF _ _ tendsto_const conv[OF that]])
          (auto intro!: always_eventually set_integral_error_le_L2[OF BM J(4)[OF that] L2[OF that]])
      then show ?thesis by (simp add: LIMSEQ_iff dist_real_def)
    qed
    have eq: "set_lebesgue_integral M B (?J n s) = set_lebesgue_integral M B (?J n t)" for n
      by (rule martingale.set_integral_eq[OF J(3) B st])
    show "set_lebesgue_integral M B (Y s) = set_lebesgue_integral M B (Y t)"
      by (rule LIMSEQ_unique[OF lim[OF st(1)]]) (simp only: eq lim[OF order_trans[OF st]])
  qed
qed

lemma ito_integral_at_AE_cong:
  assumes H: "H \<in> ito_L2_space bracket_energy" and t: "t \<in> {0..T}"
    and Y: "Y \<in> ito_integral_at H t" and Z: "Z \<in> borel_measurable M"
    and eq: "AE w in M. Y w = Z w"
  shows "Z \<in> ito_integral_at H t"
proof -
  have t0: "0 \<le> t" and tT: "t \<le> T" using t by auto
  obtain R where cls: "ito_integral_at H t = ito_L2_class M R"
    by (rule ito_integral_at_class[OF t0 tT H]) blast
  have Yi: "integrable M (\<lambda>w. (Y w)^2)" and yr: "AE w in M. Y w = R w"
    using Y unfolding cls by (auto simp: ito_L2_class_def ito_L2_space_iff)
  have "integrable M (\<lambda>w. (Z w)^2)"
    by (rule integrable_cong_AE_imp[OF Yi borel_measurable_power[OF Z]])
      (use eq in \<open>eventually_elim, simp\<close>)
  moreover have "AE w in M. Z w = R w" using eq yr by eventually_elim simp
  ultimately show ?thesis using Z unfolding cls by (simp add: ito_L2_class_def ito_L2_space_iff)
qed

lemma ito_integral_process_progressive_exists:
  assumes H: "H \<in> ito_L2_space bracket_energy"
  obtains J where "J 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
    "progressive_process M F 0 J" "adapted F J borel"
    "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at H t"
    "martingale M F 0 J"
proof -
  obtain Y where Y: "Y 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
    "adapted F Y borel" "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
    by (rule ito_integral_process_exists[OF H]) blast
  obtain P where P: "predictable_process M F 0 P" and pe: "AE w in M. \<forall>t\<ge>0. P t w = Y t w"
    by (rule AE_continuous_adapted_predictable_version[OF Y(3,4)]) blast
  interpret P: predictable_process M F 0 P by (rule P)
  let ?J = "\<lambda>t w. if T = 0 \<or> t = 0 then 0 else P (min t T) w"
  have zero: "?J 0 = 0" by (simp add: zero_fun_def)
  have freeze: "?J t = ?J T" if "T \<le> t" for t
    using that horizon_nonnegative by (auto simp: min.absorb2)
  have prog: "progressive_process M F 0 ?J"
  proof (unfold_locales)
    fix r :: real assume r: "0 \<le> r"
    let ?R = "restrict_space borel {0..r}"
    have cap: "(\<lambda>s::real. min s T) \<in> measurable ?R ?R"
      by (intro measurable_restrict_space2 measurable_restrict_space1)
        (use horizon_nonnegative in \<open>auto simp: space_restrict_space min_def intro!: borel_measurable_min\<close>)
    have f: "(\<lambda>z. (min (fst z) T, snd z)) \<in> measurable (?R \<Otimes>\<^sub>M F r) (?R \<Otimes>\<^sub>M F r)"
      by (intro measurable_Pair measurable_compose[OF measurable_fst cap]) simp
    have [measurable]: "(\<lambda>z. P (min (fst z) T) (snd z)) \<in> borel_measurable (?R \<Otimes>\<^sub>M F r)"
      using measurable_compose[OF f P.progressive[OF r]] by simp
    have [measurable]: "fst \<in> borel_measurable (?R \<Otimes>\<^sub>M F r)"
      by (rule measurable_compose[OF measurable_fst measurable_restrict_space1]) simp
    show "case_prod ?J \<in> borel_measurable (?R \<Otimes>\<^sub>M F r)"
      unfolding case_prod_unfold by measurable
  qed
  interpret J: progressive_process M F 0 ?J by (rule prog)
  have a: "adapted F ?J borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF J.adapted_process_axioms])
  have eq: "AE w in M. \<forall>t\<ge>0. Y t w = ?J t w"
    using pe
  proof eventually_elim
    fix w assume pe: "\<forall>t\<ge>0. P t w = Y t w"
    show "\<forall>t\<ge>0. Y t w = ?J t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "Y t w = ?J t w"
      proof (cases "T = 0 \<or> t = 0")
        case True
        then have "Y t = 0" using Y(1) Y(2)[of t] t by auto
        then show ?thesis using True by (simp add: zero_fun_def)
      next
        case False
        have "Y (min t T) = Y t"
          using Y(2)[of t] by (cases "t \<le> T") (auto simp: min_def)
        then show ?thesis using False pe t horizon_nonnegative by simp
      qed
    qed
  qed
  have c: "AE w in M. continuous_on {0..} (\<lambda>t. ?J t w)"
    using eq Y(4) by eventually_elim
      (subst continuous_on_cong[where g="\<lambda>t. Y t w"], auto)
  have cls: "?J t \<in> ito_integral_at H t" if t: "t \<in> {0..T}" for t
  proof -
    have "0 \<le> t" using t by simp
    show ?thesis
      by (rule ito_integral_at_AE_cong[OF H t Y(5)[OF t]
            measurable_F_imp_M[OF adaptedD[OF a \<open>0 \<le> t\<close>]]])
        (use eq in \<open>eventually_elim, auto intro: \<open>0 \<le> t\<close>\<close>)
  qed
  show thesis by (rule that[OF zero freeze prog a c cls ito_integral_process_martingale(1)[OF H a freeze cls]])
qed

lemma ito_integral_process_maximal:
  assumes H: "H \<in> ito_L2_space bracket_energy"
    and Y: "adapted F Y borel" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w"
    "AE w in M. D w = (SUP t\<in>{0..T}. \<bar>Y t w\<bar>)"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
proof -
  note m = ito_integral_process_martingale[OF H Y(1-3)]
  have eq: "expectation (\<lambda>w. (Y T w)^2) = integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
    using horizon_nonnegative by (intro ito_terminal_integral_second_moment[OF H] Y(3)) simp
  show thesis using continuous_martingale_maximal[OF m Y(4)] that unfolding eq by blast
qed

subsection \<open>Indistinguishability and horizon consistency\<close>

lemma ito_integral_process_unique:
  assumes H: "H \<in> ito_L2_space bracket_energy"
    and YZ: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> ito_integral_at H t"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  have eq: "AE w in M. Y t w = Z t w" if t: "t \<in> {0..T}" for t
  proof -
    obtain R where "ito_integral_at H t = ito_L2_class M R"
      using ito_integral_at_class[OF _ _ H, of t] t by auto
    with YZ[OF t] have "AE w in M. Y t w = R w" "AE w in M. Z t w = R w"
      by (auto simp: ito_L2_class_def)
    then show ?thesis by eventually_elim simp
  qed
  show ?thesis
  proof (cases "T = 0")
    case True
    with eq[of 0] show ?thesis by simp
  next
    case False
    obtain Q where Q: "countable Q" "Q \<subseteq> {0..T}" "{0..T} \<subseteq> closure Q" by (rule separable) blast
    let ?D = "insert 0 (insert T Q)"
    have sub: "?D \<subseteq> {0..T}" using Q(2) horizon_nonnegative by auto
    have eqD: "AE w in M. \<forall>t\<in>?D. Y t w = Z t w"
      by (intro AE_ball_countable[THEN iffD2] ballI eq) (use Q(1) sub in auto)
    show ?thesis using cont eqD
    proof eventually_elim
      fix w assume c: "continuous_on {0..T} (\<lambda>t. Y t w)" "continuous_on {0..T} (\<lambda>t. Z t w)"
        and ed: "\<forall>t\<in>?D. Y t w = Z t w"
      show "\<forall>t\<in>{0..T}. Y t w = Z t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        from subsetD[OF Q(3) t, unfolded closure_sequential]
        obtain q where q: "\<forall>n. q n \<in> Q" "q \<longlonglongrightarrow> t" by blast
        have yl: "(\<lambda>n. Y (q n) w) \<longlonglongrightarrow> Y t w" and zl: "(\<lambda>n. Z (q n) w) \<longlonglongrightarrow> Z t w"
          using c t q Q(2) unfolding continuous_on_sequentially comp_def by blast+
        have seq: "(\<lambda>n. Y (q n) w) = (\<lambda>n. Z (q n) w)" using ed q(1) by auto
        show "Y t w = Z t w" by (rule LIMSEQ_unique[OF yl zl[folded seq]])
      qed
    qed
  qed
qed

lemma ito_integral_process_restrict_horizon:
  assumes S: "0 \<le> S" "S \<le> T" and H: "H \<in> ito_L2_space bracket_energy"
    and YZ: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
      "\<And>t. t \<in> {0..S} \<Longrightarrow> Z t \<in> ito_integral_at H t"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      "AE w in M. continuous_on {0..S} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..S}. Y t w = Z t w"
proof -
  interpret small: ito_horizon M F X A S by unfold_locales (rule S(1))
  have cY: "AE w in M. continuous_on {0..S} (\<lambda>t. Y t w)"
    using cont(1) by eventually_elim (use S(2) in \<open>auto intro: continuous_on_subset\<close>)
  show ?thesis by (rule small.ito_integral_process_unique[OF horizon_input_L2[OF S H] _ YZ(2) cY cont(2)])
    (use S(2) in \<open>auto intro: YZ(1)\<close>)
qed

lemma ito_integral_at_zero:
  assumes "H \<in> ito_L2_space bracket_energy"
  shows "ito_integral_at H 0 = ito_L2_class M 0"
proof -
  interpret zero: ito_horizon M F X A 0 by unfold_locales simp
  show ?thesis by (rule zero.ito_terminal_integral_zero_horizon[OF refl
    horizon_input_L2[OF order_refl horizon_nonnegative assms]])
qed

lemma ito_grid_sum_fixed_time_class:
  assumes t: "0 \<le> t" "t \<le> T" and g: "ito_energy_grid bs C"
  shows "ito_grid_sum X 0 bs C t \<in> ito_integral_at (ito_grid_input bs C) t"
proof -
  interpret small: ito_horizon M F X A t by unfold_locales (rule t(1))
  let ?R = small.bracket_energy
  let ?ps = "takeWhile (\<lambda>b. b \<le> t) (sorted_list_of_set (set bs \<union> (if t = 0 then {} else {t})))"
  let ?C = "ito_step 0 bs C"
  note cut = ito_energy_grid_horizon_cut[OF t g]
  have "ito_L2_class ?R (ito_grid_input ?ps ?C) = ito_L2_class ?R (ito_grid_input bs C)"
    by (rule ito_L2_class_eq_iff[THEN iffD2, OF small.ito_energy_grid_L2(1)[OF cut(1)]
      horizon_input_L2[OF t ito_energy_grid_L2(1)[OF g]]], rule AE_I2)
      (unfold small.space_bracket_energy, rule cut(3))
  then have "ito_integral_at (ito_grid_input bs C) t = ito_L2_class M (ito_grid_sum X 0 bs C t)"
    using small.ito_terminal_integral_grid[OF cut(1)] by (simp only: cut(6))
  then show ?thesis using ito_grid_sum_process(4)[OF g t(1)] by (simp add: ito_L2_class_def)
qed

lemma ito_integral_process_grid:
  assumes g: "ito_energy_grid bs C"
    and Y: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at (ito_grid_input bs C) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = ito_grid_sum X 0 bs C t w"
proof (rule ito_integral_process_unique[OF ito_energy_grid_L2(1)[OF g] Y(1) _ Y(2)])
  fix t assume "t \<in> {0..T}"
  then show "ito_grid_sum X 0 bs C t \<in> ito_integral_at (ito_grid_input bs C) t"
    by (auto intro: ito_grid_sum_fixed_time_class[OF _ _ g])
next
  show "AE w in M. continuous_on {0..T} (\<lambda>t. ito_grid_sum X 0 bs C t w)"
    using ito_grid_sum_process(5)[OF g] by eventually_elim (auto intro: continuous_on_subset)
qed

lemma ito_integral_process_cong_energy_AE:
  assumes H: "H \<in> ito_L2_space bracket_energy" "K \<in> ito_L2_space bracket_energy"
    and ae: "AE z in bracket_energy. H z = K z"
    and YZ: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> ito_integral_at K t"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof (rule ito_integral_process_unique[OF H(1) YZ(1) _ cont])
  fix t assume t: "t \<in> {0..T}"
  then have b: "0 \<le> t" "t \<le> T" by auto
  let ?U = "{0<..t} \<times> space M"
  have U: "?U \<inter> space bracket_energy \<in> sets bracket_energy" by (rule sets.Int[OF horizon_carrier_in_sets[OF b] sets.top])
  have "AE z in ito_horizon.bracket_energy M F A t. H z = K z"
    unfolding bracket_energy_restrict_horizon[OF b] AE_restrict_space_iff[OF U]
    using ae by eventually_elim simp
  then have "ito_L2_class (ito_horizon.bracket_energy M F A t) H =
      ito_L2_class (ito_horizon.bracket_energy M F A t) K"
    by (rule ito_L2_class_eq_iff[THEN iffD2, OF horizon_input_L2[OF b H(1)] horizon_input_L2[OF b H(2)]])
  then show "Z t \<in> ito_integral_at H t" using YZ(2)[OF t] by simp
qed

end

end

subsection \<open>Linearity in the driver on prefixes\<close>

context
  fixes M F X A Y B c d D T
  assumes X: "ito_horizon M F X A T" and Y: "ito_horizon M F Y B T"
    and Z: "ito_horizon M F (\<lambda>t w. c * X t w + d * Y t w) D T"
begin

interpretation X: ito_horizon M F X A T by (rule X)
interpretation Y: ito_horizon M F Y B T by (rule Y)
interpretation Z: ito_horizon M F "\<lambda>t w. c * X t w + d * Y t w" D T by (rule Z)

lemma ito_integral_at_driver_linear:
  assumes H: "H \<in> ito_L2_space X.bracket_energy" "H \<in> ito_L2_space Y.bracket_energy"
    "H \<in> ito_L2_space Z.bracket_energy"
    and t: "t \<in> {0..T}" and U: "U \<in> X.ito_integral_at H t" and V: "V \<in> Y.ito_integral_at H t"
  shows "Z.ito_integral_at H t = ito_L2_class M (c *\<^sub>R U + d *\<^sub>R V)"
proof -
  from t have b: "0 \<le> t" "t \<le> T" by auto
  interpret Xt: ito_horizon M F X A t by unfold_locales (rule b(1))
  interpret Yt: ito_horizon M F Y B t by unfold_locales (rule b(1))
  interpret Zt: ito_horizon M F "\<lambda>t w. c * X t w + d * Y t w" D t by unfold_locales (rule b(1))
  show ?thesis by (rule ito_terminal_integral_driver_linear[OF Xt.ito_horizon_axioms Yt.ito_horizon_axioms Zt.ito_horizon_axioms
    X.horizon_input_L2[OF b H(1)] Y.horizon_input_L2[OF b H(2)] Z.horizon_input_L2[OF b H(3)] U V])
qed

lemma ito_integral_process_driver_linear:
  assumes H: "H \<in> ito_L2_space X.bracket_energy" "H \<in> ito_L2_space Y.bracket_energy"
      "H \<in> ito_L2_space Z.bracket_energy"
    and reps: "\<And>t. t \<in> {0..T} \<Longrightarrow> U t \<in> X.ito_integral_at H t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> Y.ito_integral_at H t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> W t \<in> Z.ito_integral_at H t"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. U t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. V t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. W t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. W t w = c * U t w + d * V t w"
proof (rule Z.ito_integral_process_unique[OF H(3) reps(3) _ cont(3)])
  fix t assume t: "t \<in> {0..T}"
  from t have b: "0 \<le> t" "t \<le> T" by auto
  obtain u v where eq: "X.ito_integral_at H t = ito_L2_class M u" "Y.ito_integral_at H t = ito_L2_class M v"
    using X.ito_integral_at_class[OF b H(1)] Y.ito_integral_at_class[OF b H(2)] by metis
  have l2: "U t \<in> ito_L2_space M" "V t \<in> ito_L2_space M"
    using reps(1,2)[OF t, unfolded eq] unfolding ito_L2_class_def by blast+
  have sum: "c *\<^sub>R U t + d *\<^sub>R V t \<in> ito_L2_space M" using l2 by simp
  show "(\<lambda>w. c * U t w + d * V t w) \<in> Z.ito_integral_at H t"
    unfolding ito_integral_at_driver_linear[OF H t reps(1,2)[OF t]]
    using sum by (simp add: ito_L2_class_def scaleR_fun_def plus_fun_def)

next
  show "AE w in M. continuous_on {0..T} (\<lambda>t. c * U t w + d * V t w)"
    using cont(1,2) by eventually_elim (intro continuous_intros)
qed

end

end
