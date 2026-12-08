theory Ito_Multi_Covariation
  imports Ito_Multi_Brownian
begin

section \<open>Covariation of integrals against orthogonal drivers\<close>

context ito_orthogonal_drivers
begin

text \<open>Conditional cancellation for two distinct drivers.\<close>

lemma conditional_mixed_increment_zero:
  assumes ij: "i \<noteq> j" and st: "0 \<le> s" "s \<le> t"
  shows "integrable M (\<lambda>w. (X i t w - X i s w) * (X j t w - X j s w))"
    and "AE w in M. cond_exp M (F s)
      (\<lambda>v. (X i t v - X i s v) * (X j t v - X j s v)) w = 0"
proof -
  interpret Di: ito_driver M F "X i" "A i" by (rule driver)
  interpret Dj: ito_driver M F "X j" "A j" by (rule driver)
  interpret Mi: martingale M F 0 "X i" by (rule Di.X_martingale)
  interpret Mj: martingale M F 0 "X j" by (rule Dj.X_martingale)
  interpret Pm: martingale M F 0 "\<lambda>t w. X i t w * X j t w" by (rule orthogonal[OF ij])
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF st(1)])
  have t: "0 \<le> t" by (rule order_trans[OF st])
  let ?Di = "\<lambda>w. X i t w - X i s w"
  let ?Dj = "\<lambda>w. X j t w - X j s w"
  let ?a = "\<lambda>w. X i s w * ?Dj w"
  let ?b = "\<lambda>w. X j s w * ?Di w"
  let ?c = "\<lambda>w. ?Di w * ?Dj w"
  let ?D = "\<lambda>w. X i t w * X j t w - X i s w * X j s w"
  let ?S = "\<lambda>w. ?a w + ?b w"
  have Fis: "X i s \<in> borel_measurable (F s)" using Mi.adapted[OF st(1)] .
  have Fjs: "X j s \<in> borel_measurable (F s)" using Mj.adapted[OF st(1)] .
  have [measurable]: "X i s \<in> borel_measurable M" using Fis by (rule measurable_F_imp_M)
  have [measurable]: "X j s \<in> borel_measurable M" using Fjs by (rule measurable_F_imp_M)
  have [measurable]: "X i t \<in> borel_measurable M" using Mi.adapted[OF t] by (rule measurable_F_imp_M)
  have [measurable]: "X j t \<in> borel_measurable M" using Mj.adapted[OF t] by (rule measurable_F_imp_M)
  have [measurable]: "?Di \<in> borel_measurable M" by measurable
  have [measurable]: "?Dj \<in> borel_measurable M" by measurable
  have sqDi: "integrable M (\<lambda>w. (?Di w)^2)" by (rule Di.integrable_squared_increment[OF st(1) t])
  have sqDj: "integrable M (\<lambda>w. (?Dj w)^2)" by (rule Dj.integrable_squared_increment[OF st(1) t])
  have a: "integrable M ?a"
    by (rule integrable_real_product_of_squares) (simp_all add: sqDj Di.X_square_integrable st)
  have b: "integrable M ?b"
    by (rule integrable_real_product_of_squares) (simp_all add: sqDi Dj.X_square_integrable st)
  have d: "integrable M ?D" using Pm.integrable[OF st(1)] Pm.integrable[OF t] by simp
  have ma: "AE w in M. cond_exp M (F s) ?a w = 0"
    by (rule Dj.weighted_increment_zero(1)[OF st(1) st(2) Fis a])
  have mb: "AE w in M. cond_exp M (F s) ?b w = 0"
    by (rule Di.weighted_increment_zero(1)[OF st(1) st(2) Fjs b])
  have mD: "AE w in M. cond_exp M (F s) ?D w = 0"
    by (rule Pm.cond_exp_diff_eq_zero[OF st])
  have lin: "AE w in M. cond_exp M (F s) ?S w = cond_exp M (F s) ?a w + cond_exp M (F s) ?b w"
    by (rule C.cond_exp_add[OF a b])
  have tot: "AE w in M. cond_exp M (F s) (\<lambda>w. ?D w - ?S w) w =
      cond_exp M (F s) ?D w - cond_exp M (F s) ?S w"
    by (rule C.cond_exp_diff[OF d Bochner_Integration.integrable_add[OF a b]])
  have split: "?c w = ?D w - ?S w" for w by (simp add: algebra_simps)
  show "integrable M ?c" by (rule integrable_real_product_of_squares) (simp_all add: sqDi sqDj)
  show "AE w in M. cond_exp M (F s) ?c w = 0"
  proof (simp only: split)
    show "AE w in M. cond_exp M (F s) (\<lambda>w. ?D w - ?S w) w = 0"
      using tot lin ma mb mD by eventually_elim simp
  qed
qed

context
begin

text \<open>On each grid cell, past coefficients preserve cancellation in conditional mean.\<close>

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
proof -
  interpret Di: ito_driver M F "X i" "A i" by (rule driver)
  interpret Dj: ito_driver M F "X j" "A j" by (rule driver)
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF st(1)])
  let ?dXi = "\<lambda>w. X i t w - X i s w"
  let ?dXj = "\<lambda>w. X j t w - X j s w"
  let ?U = "\<lambda>w. h w * ?dXi w"
  let ?V = "\<lambda>w. g w * ?dXj w"
  let ?W = "\<lambda>w. ?dXi w * ?dXj w"
  let ?E = "indicator B :: 'a \<Rightarrow> real"
  note U = Di.finite_energy_increment[OF st(1) st(2) past(3) en(1)]
  note V = Dj.finite_energy_increment[OF st(1) st(2) past(4) en(2)]
  have EB: "?E \<in> borel_measurable (F s)" by (rule borel_measurable_indicator[OF B])
  have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
  have [measurable]: "?E \<in> borel_measurable M" using EB by (rule measurable_F_imp_M)
  have [measurable]: "P \<in> borel_measurable M" using past(1) by (rule measurable_F_imp_M)
  have [measurable]: "Q \<in> borel_measurable M" using past(2) by (rule measurable_F_imp_M)
  have [measurable]: "h \<in> borel_measurable M" using past(3) by (rule measurable_F_imp_M)
  have [measurable]: "g \<in> borel_measurable M" using past(4) by (rule measurable_F_imp_M)
  have [measurable]: "?U \<in> borel_measurable M" using U(1) by (rule measurable_F_imp_M)
  have [measurable]: "?V \<in> borel_measurable M" using V(1) by (rule measurable_F_imp_M)
  have iPQ: "integrable M (\<lambda>w. P w * Q w)"
    by (rule integrable_real_product_of_squares) (simp_all add: sq)
  have iPV: "integrable M (\<lambda>w. P w * ?V w)"
    by (rule integrable_real_product_of_squares) (simp_all add: sq(1) V(2))
  have iQU: "integrable M (\<lambda>w. Q w * ?U w)"
    by (rule integrable_real_product_of_squares) (simp_all add: sq(2) U(2))
  have iUV: "integrable M (\<lambda>w. ?U w * ?V w)"
    by (rule integrable_real_product_of_squares) (simp_all add: U(2) V(2))
  have ePQ: "integrable M (\<lambda>w. ?E w * (P w * Q w))"
    using integrable_mult_indicator[OF BM iPQ] by (simp add: real_scaleR_def)
  have ePV: "integrable M (\<lambda>w. ?E w * (P w * ?V w))"
    using integrable_mult_indicator[OF BM iPV] by (simp add: real_scaleR_def)
  have eQU: "integrable M (\<lambda>w. ?E w * (Q w * ?U w))"
    using integrable_mult_indicator[OF BM iQU] by (simp add: real_scaleR_def)
  have eUV: "integrable M (\<lambda>w. ?E w * (?U w * ?V w))"
    using integrable_mult_indicator[OF BM iUV] by (simp add: real_scaleR_def)
  have eqPV: "(\<lambda>w. (?E w * P w * g w) * ?dXj w) = (\<lambda>w. ?E w * (P w * ?V w))"
    by (simp add: ac_simps fun_eq_iff)
  have pastPV: "(\<lambda>w. ?E w * P w * g w) \<in> borel_measurable (F s)" using EB past by measurable
  have intPV: "integrable M (\<lambda>w. (?E w * P w * g w) * ?dXj w)" using ePV eqPV by simp
  have zPV: "expectation (\<lambda>w. ?E w * (P w * ?V w)) = 0"
  proof -
    have "expectation (\<lambda>w. (?E w * P w * g w) * ?dXj w) = 0"
      by (rule Dj.weighted_increment_zero(2)[OF st(1) st(2) pastPV intPV])
    then show ?thesis using eqPV by simp
  qed
  have eqQU: "(\<lambda>w. (?E w * Q w * h w) * ?dXi w) = (\<lambda>w. ?E w * (Q w * ?U w))"
    by (simp add: ac_simps fun_eq_iff)
  have pastQU: "(\<lambda>w. ?E w * Q w * h w) \<in> borel_measurable (F s)" using EB past by measurable
  have intQU: "integrable M (\<lambda>w. (?E w * Q w * h w) * ?dXi w)" using eQU eqQU by simp
  have zQU: "expectation (\<lambda>w. ?E w * (Q w * ?U w)) = 0"
  proof -
    have "expectation (\<lambda>w. (?E w * Q w * h w) * ?dXi w) = 0"
      by (rule Di.weighted_increment_zero(2)[OF st(1) st(2) pastQU intQU])
    then show ?thesis using eqQU by simp
  qed
  have iW: "integrable M ?W" using conditional_mixed_increment_zero(1)[OF ij st] .
  have zW: "AE w in M. cond_exp M (F s) ?W w = 0"
    using conditional_mixed_increment_zero(2)[OF ij st] .
  have eqUV: "(\<lambda>w. (?E w * h w * g w) * ?W w) = (\<lambda>w. ?E w * (?U w * ?V w))"
    by (simp add: ac_simps fun_eq_iff)
  have pastUV: "(\<lambda>w. ?E w * h w * g w) \<in> borel_measurable (F s)" using EB past by measurable
  have intUV: "integrable M (\<lambda>w. (?E w * h w * g w) * ?W w)" using eUV eqUV by simp
  have multUV: "AE w in M. cond_exp M (F s) (\<lambda>x. (?E x * h x * g x) * ?W x) w =
      (?E w * h w * g w) * cond_exp M (F s) ?W w"
    by (rule C.cond_exp_measurable_mult(2)[OF intUV iW pastUV])
  have zeroUVexp: "AE w in M. cond_exp M (F s) (\<lambda>x. (?E x * h x * g x) * ?W x) w = 0"
    using multUV zW by eventually_elim simp
  have expUV0: "expectation (\<lambda>w. (?E w * h w * g w) * ?W w) = 0"
  proof -
    have top: "space M \<in> sets (F s)" using sets.top[of "F s"] by (simp add: space_F)
    have "expectation (\<lambda>w. (?E w * h w * g w) * ?W w) =
        expectation (cond_exp M (F s) (\<lambda>w. (?E w * h w * g w) * ?W w))"
      using C.cond_exp_set_integral[OF intUV top]
      by (simp only: set_integral_space[OF intUV] set_integral_space[OF integrable_cond_exp])
    then show ?thesis by (simp add: integral_eq_zero_AE[OF zeroUVexp])
  qed
  have splitEq: "(\<lambda>w. ?E w * ((P w + ?U w) * (Q w + ?V w))) =
      (\<lambda>w. ?E w * (P w * Q w) + (?E w * (P w * ?V w) + (?E w * (Q w * ?U w) + ?E w * (?U w * ?V w))))"
    by (simp add: fun_eq_iff algebra_simps)
  have iUV_sum: "integrable M (\<lambda>w. ?E w * (Q w * ?U w) + ?E w * (?U w * ?V w))"
    by (rule Bochner_Integration.integrable_add[OF eQU eUV])
  have iRest: "integrable M (\<lambda>w. ?E w * (P w * ?V w) + (?E w * (Q w * ?U w) + ?E w * (?U w * ?V w)))"
    by (rule Bochner_Integration.integrable_add[OF ePV iUV_sum])
  have zUV: "expectation (\<lambda>w. ?E w * (?U w * ?V w)) = 0" using expUV0 eqUV by simp
  have lin: "expectation (\<lambda>w. ?E w * ((P w + ?U w) * (Q w + ?V w))) = expectation (\<lambda>w. ?E w * (P w * Q w))"
  proof -
    have c1: "expectation (\<lambda>w. ?E w * ((P w + ?U w) * (Q w + ?V w))) =
        expectation (\<lambda>w. ?E w * (P w * Q w) + (?E w * (P w * ?V w) + (?E w * (Q w * ?U w) + ?E w * (?U w * ?V w))))"
      using splitEq by simp
    have c2: "expectation (\<lambda>w. ?E w * (P w * Q w) + (?E w * (P w * ?V w) + (?E w * (Q w * ?U w) + ?E w * (?U w * ?V w)))) =
        expectation (\<lambda>w. ?E w * (P w * Q w)) + expectation (\<lambda>w. ?E w * (P w * ?V w) + (?E w * (Q w * ?U w) + ?E w * (?U w * ?V w)))"
      by (rule Bochner_Integration.integral_add[OF ePQ iRest])
    have c3: "expectation (\<lambda>w. ?E w * (P w * ?V w) + (?E w * (Q w * ?U w) + ?E w * (?U w * ?V w))) =
        expectation (\<lambda>w. ?E w * (P w * ?V w)) + expectation (\<lambda>w. ?E w * (Q w * ?U w) + ?E w * (?U w * ?V w))"
      by (rule Bochner_Integration.integral_add[OF ePV iUV_sum])
    have c4: "expectation (\<lambda>w. ?E w * (Q w * ?U w) + ?E w * (?U w * ?V w)) =
        expectation (\<lambda>w. ?E w * (Q w * ?U w)) + expectation (\<lambda>w. ?E w * (?U w * ?V w))"
      by (rule Bochner_Integration.integral_add[OF eQU eUV])
    show ?thesis using c1 c2 c3 c4 zPV zQU zUV by simp
  qed
  have bF: "set_lebesgue_integral M B (\<lambda>w. (P w + ?U w) * (Q w + ?V w)) =
      expectation (\<lambda>w. ?E w * ((P w + ?U w) * (Q w + ?V w)))"
    unfolding set_lebesgue_integral_def by (simp add: real_scaleR_def)
  have bPQ: "set_lebesgue_integral M B (\<lambda>w. P w * Q w) = expectation (\<lambda>w. ?E w * (P w * Q w))"
    unfolding set_lebesgue_integral_def by (simp add: real_scaleR_def)
  show ?thesis using bF bPQ lin by simp
qed

text \<open>On an aligned grid we carry the two past sums through the cells.\<close>

end

end

context filtered_probability_space
begin

text \<open>Passing products to the limit in L1 from L2 convergence of their factors.\<close>

context
begin

private lemma ito_L2_expectation_abs_mult_le:
  fixes f g :: "'a \<Rightarrow> real"
  assumes "f \<in> ito_L2_space M" "g \<in> ito_L2_space M"
  shows "expectation (\<lambda>w. abs (f w * g w)) \<le>
    ito_L2_dist M f 0 * ito_L2_dist M g 0"
proof -
  from assms have [measurable]: "f \<in> borel_measurable M" "g \<in> borel_measurable M"
    and sq: "integrable M (\<lambda>w. (f w)^2)" "integrable M (\<lambda>w. (g w)^2)"
    unfolding ito_L2_space_iff by blast+
  have cs: "(\<integral>\<^sup>+w. ennreal (abs (f w * g w)) \<partial>M)^2 \<le>
      (\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) * (\<integral>\<^sup>+w. ennreal ((g w)^2) \<partial>M)"
    using Cauchy_Schwarz_nn_integral[of "\<lambda>w. ennreal (abs (f w))" M "\<lambda>w. ennreal (abs (g w))"]
    by (simp add: abs_mult ennreal_mult ennreal_power)
  have sq_eq: "(\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) = ennreal (integral\<^sup>L M (\<lambda>w. (f w)^2))"
              "(\<integral>\<^sup>+w. ennreal ((g w)^2) \<partial>M) = ennreal (integral\<^sup>L M (\<lambda>w. (g w)^2))"
    by (rule nn_integral_eq_integral[OF sq(1) AE_I2[OF zero_le_power2]],
        rule nn_integral_eq_integral[OF sq(2) AE_I2[OF zero_le_power2]])
  have fin: "(\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) * (\<integral>\<^sup>+w. ennreal ((g w)^2) \<partial>M) < top"
    by (simp add: sq_eq ennreal_mult_less_top)
  have bound: "(\<integral>\<^sup>+w. ennreal (abs (f w * g w)) \<partial>M) < top"
    using le_less_trans[OF cs fin] by (simp add: power_less_top_ennreal)
  have hi: "integrable M (\<lambda>w. abs (f w * g w))"
    using bound by (simp add: integrable_iff_bounded real_norm_def)
  have hn: "0 \<le> expectation (\<lambda>w. abs (f w * g w))"
    by (intro Bochner_Integration.integral_nonneg; simp)
  have nn_h: "(\<integral>\<^sup>+w. ennreal (abs (f w * g w)) \<partial>M) =
      ennreal (expectation (\<lambda>w. abs (f w * g w)))"
    by (rule nn_integral_eq_integral[OF hi AE_I2[OF abs_ge_zero]])
  have cs': "(ennreal (expectation (\<lambda>w. abs (f w * g w))))^2 \<le>
      ennreal (expectation (\<lambda>w. (f w)^2)) * ennreal (expectation (\<lambda>w. (g w)^2))"
    using cs by (simp only: nn_h sq_eq)
  have bn: "0 \<le> expectation (\<lambda>w. (f w)^2)" "0 \<le> expectation (\<lambda>w. (g w)^2)"
    by (intro Bochner_Integration.integral_nonneg; simp)+
  have e1: "(ennreal (expectation (\<lambda>w. abs (f w * g w))))^2 =
      ennreal ((expectation (\<lambda>w. abs (f w * g w)))^2)"
    by (rule ennreal_power[OF hn])
  have e2: "ennreal (expectation (\<lambda>w. (f w)^2)) * ennreal (expectation (\<lambda>w. (g w)^2)) =
      ennreal (expectation (\<lambda>w. (f w)^2) * expectation (\<lambda>w. (g w)^2))"
    by (rule ennreal_mult[OF bn(1) bn(2), symmetric])
  have cs'': "ennreal ((expectation (\<lambda>w. abs (f w * g w)))^2) \<le>
      ennreal (expectation (\<lambda>w. (f w)^2) * expectation (\<lambda>w. (g w)^2))"
    using cs' by (simp only: e1 e2)
  have real_cs: "(expectation (\<lambda>w. abs (f w * g w)))^2 \<le>
      expectation (\<lambda>w. (f w)^2) * expectation (\<lambda>w. (g w)^2)"
    using cs'' ennreal_le_iff[OF mult_nonneg_nonneg[OF bn(1) bn(2)]] by simp
  have z0: "(0 :: 'a \<Rightarrow> real) \<in> ito_L2_space M"
    by (simp add: ito_L2_space_iff)
  have df: "(ito_L2_dist M f 0)^2 = expectation (\<lambda>w. (f w)^2)"
    using ito_L2_dist_sq[OF assms(1) z0] by simp
  have dg: "(ito_L2_dist M g 0)^2 = expectation (\<lambda>w. (g w)^2)"
    using ito_L2_dist_sq[OF assms(2) z0] by simp
  have sbound: "(expectation (\<lambda>w. abs (f w * g w)))^2 \<le>
      (ito_L2_dist M f 0 * ito_L2_dist M g 0)^2"
    using real_cs df dg by (simp only: power_mult_distrib)
  show ?thesis
    using sbound hn by (simp add: power2_le_iff_abs_le)
qed

text \<open>Bound the product error by the two errors of the factors.\<close>

private lemma ito_L2_product_L1_limit:
  fixes f g :: "nat \<Rightarrow> 'a \<Rightarrow> real" and F0 G0 :: "'a \<Rightarrow> real"
  assumes f: "\<And>n. f n \<in> ito_L2_space M" and g: "\<And>n. g n \<in> ito_L2_space M"
    and lim: "F0 \<in> ito_L2_space M" "G0 \<in> ito_L2_space M"
    and conv: "(\<lambda>n. ito_L2_dist M (f n) F0) \<longlonglongrightarrow> 0"
      "(\<lambda>n. ito_L2_dist M (g n) G0) \<longlonglongrightarrow> 0"
  shows "(\<lambda>n. expectation (\<lambda>w. abs (f n w * g n w - F0 w * G0 w))) \<longlonglongrightarrow> 0"
proof -
  let ?d = "ito_L2_dist M"
  have z: "(0 :: 'a \<Rightarrow> real) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have gn0: "(\<lambda>n. ?d (g n) 0) \<longlonglongrightarrow> ?d G0 0"
    by (rule ito_L2_dist_tendsto[where f=g and g="\<lambda>_. 0" and F=G0 and G=0])
      (simp_all add: z g lim conv)
  have t1: "(\<lambda>n. ?d (f n) F0 * ?d (g n) 0) \<longlonglongrightarrow> 0"
    using tendsto_mult[OF conv(1) gn0] by simp
  have t2: "(\<lambda>n. ?d F0 0 * ?d (g n) G0) \<longlonglongrightarrow> 0"
    using tendsto_mult[OF tendsto_const conv(2)] by simp
  have tb: "(\<lambda>n. ?d (f n) F0 * ?d (g n) 0 + ?d F0 0 * ?d (g n) G0) \<longlonglongrightarrow> 0"
    using tendsto_add[OF t1 t2] by simp
  have bound: "expectation (\<lambda>w. abs (f n w * g n w - F0 w * G0 w)) \<le>
      ?d (f n) F0 * ?d (g n) 0 + ?d F0 0 * ?d (g n) G0" for n
  proof -
    have one: "(f n - F0) \<in> ito_L2_space M" using f lim by simp
    have two: "(g n - G0) \<in> ito_L2_space M" using g lim by simp
    have d1: "?d (f n - F0) 0 = ?d (f n) F0" by simp
    have d2: "?d (g n - G0) 0 = ?d (g n) G0" by simp
    have hA: "expectation (\<lambda>w. abs ((f n w - F0 w) * g n w)) \<le> ?d (f n) F0 * ?d (g n) 0"
      using ito_L2_expectation_abs_mult_le[OF one g[of n]] by (simp add: minus_fun_def d1)
    have hB: "expectation (\<lambda>w. abs (F0 w * (g n w - G0 w))) \<le> ?d F0 0 * ?d (g n) G0"
      using ito_L2_expectation_abs_mult_le[OF lim(1) two] by (simp add: minus_fun_def d2)
    have [measurable]: "f n \<in> borel_measurable M" "g n \<in> borel_measurable M"
      "F0 \<in> borel_measurable M" "G0 \<in> borel_measurable M"
      "(f n - F0) \<in> borel_measurable M" "(g n - G0) \<in> borel_measurable M"
      using f g lim one two unfolding ito_L2_space_iff by blast+
    have sqf: "integrable M (\<lambda>w. (f n w)^2)" and sqg: "integrable M (\<lambda>w. (g n w)^2)"
      using f[of n] g[of n] unfolding ito_L2_space_iff by blast+
    have sqF: "integrable M (\<lambda>w. (F0 w)^2)" and sqG: "integrable M (\<lambda>w. (G0 w)^2)"
      using lim unfolding ito_L2_space_iff by blast+
    have sqd1: "integrable M (\<lambda>w. (f n w - F0 w)^2)"
      using one[unfolded ito_L2_space_iff] by (simp add: minus_fun_def)
    have sqd2: "integrable M (\<lambda>w. (g n w - G0 w)^2)"
      using two[unfolded ito_L2_space_iff] by (simp add: minus_fun_def)
    have iA: "integrable M (\<lambda>w. abs ((f n w - F0 w) * g n w))"
      by (rule integrable_abs, rule integrable_real_product_of_squares; simp_all add: sqd1 sqg)
    have iB: "integrable M (\<lambda>w. abs (F0 w * (g n w - G0 w)))"
      by (rule integrable_abs, rule integrable_real_product_of_squares; simp_all add: sqF sqd2)
    have iFG: "integrable M (\<lambda>w. f n w * g n w)"
      by (rule integrable_real_product_of_squares; simp_all add: sqf sqg)
    have i0: "integrable M (\<lambda>w. F0 w * G0 w)"
      by (rule integrable_real_product_of_squares; simp_all add: sqF sqG)
    have iL: "integrable M (\<lambda>w. abs (f n w * g n w - F0 w * G0 w))"
      by (rule integrable_abs, rule Bochner_Integration.integrable_diff[OF iFG i0])
    have iS: "integrable M (\<lambda>w. abs ((f n w - F0 w) * g n w) + abs (F0 w * (g n w - G0 w)))"
      by (intro Bochner_Integration.integrable_add iA iB)
    have mono: "expectation (\<lambda>w. abs (f n w * g n w - F0 w * G0 w)) \<le>
        expectation (\<lambda>w. abs ((f n w - F0 w) * g n w) + abs (F0 w * (g n w - G0 w)))"
    proof (rule Bochner_Integration.integral_mono[OF iL iS])
      show "abs (f n w * g n w - F0 w * G0 w) \<le>
          abs ((f n w - F0 w) * g n w) + abs (F0 w * (g n w - G0 w))" for w
        by (simp add: algebra_simps abs_triangle_ineq)
    qed
    have add: "expectation (\<lambda>w. abs ((f n w - F0 w) * g n w) + abs (F0 w * (g n w - G0 w))) =
        expectation (\<lambda>w. abs ((f n w - F0 w) * g n w)) + expectation (\<lambda>w. abs (F0 w * (g n w - G0 w)))"
      by (rule Bochner_Integration.integral_add[OF iA iB])
    show ?thesis using mono add hA hB by linarith
  qed
  show ?thesis
  proof (rule tendsto_sandwich[where f="\<lambda>_. 0"
        and h="\<lambda>n. ?d (f n) F0 * ?d (g n) 0 + ?d F0 0 * ?d (g n) G0"])
    show "\<forall>\<^sub>F n in sequentially. 0 \<le> expectation (\<lambda>w. abs (f n w * g n w - F0 w * G0 w))"
      by (intro eventuallyI Bochner_Integration.integral_nonneg) simp
    show "\<forall>\<^sub>F n in sequentially. expectation (\<lambda>w. abs (f n w * g n w - F0 w * G0 w)) \<le>
        ?d (f n) F0 * ?d (g n) 0 + ?d F0 0 * ?d (g n) G0"
      by (intro eventuallyI bound)
    show "(\<lambda>n. 0 :: real) \<longlonglongrightarrow> 0" by simp
    show "(\<lambda>n. ?d (f n) F0 * ?d (g n) 0 + ?d F0 0 * ?d (g n) G0) \<longlonglongrightarrow> 0" by (rule tb)
  qed
qed

text \<open>Pass the past-event integral identities to the limit in L1.\<close>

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
proof -
  let ?P = "\<lambda>t w. J t w * K t w"
  have adP: "adapted F ?P borel" by (rule adapted_real_mult[OF ad])
  have intP: "integrable M (?P t)" if t: "0 \<le> t" for t
    using lim[OF t] unfolding ito_L2_space_iff
    by (intro integrable_real_product_of_squares) blast+
  have err: "\<bar>set_lebesgue_integral M B f - set_lebesgue_integral M B g\<bar>
      \<le> expectation (\<lambda>w. \<bar>f w - g w\<bar>)"
    if BM: "B \<in> sets M" and fi: "integrable M f" and gi: "integrable M g"
    for B :: "'a set" and f g :: "'a \<Rightarrow> real"
  proof -
    have si: "set_integrable M B f" "set_integrable M B g"
      unfolding set_integrable_def
      by (rule integrable_mult_indicator[OF BM fi], rule integrable_mult_indicator[OF BM gi])
    have di: "integrable M (\<lambda>w. f w - g w)" using fi gi by simp
    have ii': "integrable M (\<lambda>w. indicator B w *\<^sub>R (f w - g w))"
      by (rule integrable_mult_indicator[OF BM di])
    have ii: "integrable M (\<lambda>w. indicator B w * (f w - g w))"
      using ii' by (simp add: real_scaleR_def)
    have lin: "expectation (\<lambda>w. indicator B w * (f w - g w)) =
        expectation (\<lambda>w. indicator B w * f w) - expectation (\<lambda>w. indicator B w * g w)"
      using si unfolding set_integrable_def
      by (simp add: algebra_simps real_scaleR_def)
    have eq: "\<bar>set_lebesgue_integral M B f - set_lebesgue_integral M B g\<bar> =
        \<bar>expectation (\<lambda>w. indicator B w * (f w - g w))\<bar>"
      unfolding set_lebesgue_integral_def using lin by (simp add: real_scaleR_def)
    also have "\<dots> \<le> expectation (\<lambda>w. \<bar>indicator B w * (f w - g w)\<bar>)"
      using Bochner_Integration.integral_norm_bound[of M "\<lambda>w. indicator B w * (f w - g w)"]
      by (simp only: real_norm_def)
    also have "\<dots> \<le> expectation (\<lambda>w. \<bar>f w - g w\<bar>)"
    proof (rule Bochner_Integration.integral_mono)
      show "integrable M (\<lambda>w. \<bar>indicator B w * (f w - g w)\<bar>)" by (rule integrable_abs[OF ii])
      show "integrable M (\<lambda>w. \<bar>f w - g w\<bar>)" by (rule integrable_abs[OF di])
      show "\<bar>indicator B w * (f w - g w)\<bar> \<le> \<bar>f w - g w\<bar>" for w
        by (simp add: indicator_def)
    qed
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq
      [OF adapted_iff_afp_adapted_process[THEN iffD1, OF adP] intP])
    fix B s t assume st: "0 \<le> s" "s \<le> t" and B: "B \<in> F s"
    have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
    have prodint: "integrable M (\<lambda>w. U n u w * V n u w)" if u: "0 \<le> u" for n u
      using approx(1)[OF u] approx(2)[OF u] unfolding ito_L2_space_iff
      by (intro integrable_real_product_of_squares) blast+
    have bound: "\<bar>set_lebesgue_integral M B (\<lambda>w. U n u w * V n u w) -
        set_lebesgue_integral M B (\<lambda>w. J u w * K u w)\<bar>
        \<le> expectation (\<lambda>w. \<bar>U n u w * V n u w - J u w * K u w\<bar>)"
      if u: "0 \<le> u" for n u
      by (rule err[OF BM prodint[OF u] intP[OF u]])
    have convP: "(\<lambda>n. expectation (\<lambda>w. \<bar>U n u w * V n u w - J u w * K u w\<bar>))
        \<longlonglongrightarrow> 0" if u: "0 \<le> u" for u
    proof (rule ito_L2_product_L1_limit[OF _ _ _ _ conv(1)[OF u] conv(2)[OF u]])
      fix n show "U n u \<in> ito_L2_space M" using approx(1)[OF u] .
    next
      fix n show "V n u \<in> ito_L2_space M" using approx(2)[OF u] .
    next
      show "J u \<in> ito_L2_space M" using lim(1)[OF u] .
    next
      show "K u \<in> ito_L2_space M" using lim(2)[OF u] .
    qed
    have limu: "(\<lambda>n. set_lebesgue_integral M B (\<lambda>w. U n u w * V n u w)) \<longlonglongrightarrow>
        set_lebesgue_integral M B (\<lambda>w. J u w * K u w)" if u: "0 \<le> u" for u
    proof -
      have "(\<lambda>n. \<bar>set_lebesgue_integral M B (\<lambda>w. U n u w * V n u w) -
          set_lebesgue_integral M B (\<lambda>w. J u w * K u w)\<bar>) \<longlonglongrightarrow> 0"
        by (rule tendsto_sandwich[OF _ _ tendsto_const convP[OF u]])
          (auto intro!: always_eventually bound[OF u])
      then show ?thesis by (simp add: LIMSEQ_iff dist_real_def)
    qed
    have eq: "set_lebesgue_integral M B (\<lambda>w. U n s w * V n s w) =
        set_lebesgue_integral M B (\<lambda>w. U n t w * V n t w)" for n
      by (rule martingale.set_integral_eq[OF prod B st])
    show "set_lebesgue_integral M B (?P s) = set_lebesgue_integral M B (?P t)"
      by (rule LIMSEQ_unique[OF limu[OF st(1)]]) (simp only: eq limu[OF order_trans[OF st]])
  qed
qed

end

end

end
