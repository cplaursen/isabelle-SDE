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

end

end

end
