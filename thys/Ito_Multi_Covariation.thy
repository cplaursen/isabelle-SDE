theory Ito_Multi_Covariation
  imports Ito_Multi_Brownian Ito_Covariation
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
  using assms
proof (induction bs arbitrary: a P Q)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have ijn: "i \<noteq> j" and a0: "0 \<le> a" and s0: "0 \<le> s" and sT: "s \<le> T"
    and knot: "s \<le> a \<or> s \<in> set (b # bs)"
    and Bm: "B \<in> sets (F s)" and part: "ito_partition a T (b # bs)"
    and Cp: "ito_past_measurable F a (b # bs) C"
    and Cf: "ito_finite_energy M (A i) a (b # bs) C"
    and Dp: "ito_past_measurable F a (b # bs) D"
    and Df: "ito_finite_energy M (A j) a (b # bs) D"
    and Pm: "P \<in> borel_measurable (F a)" and Qm: "Q \<in> borel_measurable (F a)"
    and Psq: "integrable M (\<lambda>w. (P w)^2)" and Qsq: "integrable M (\<lambda>w. (Q w)^2)"
    using Cons.prems by auto
  have ab: "a < b" and tp: "ito_partition b T bs" using part by simp_all
  have ab_le: "a \<le> b" using ab by linarith
  have aT: "a \<le> T" and bT: "b \<le> T" using ito_partition_bounds[OF part] by auto
  have b0: "0 \<le> b" using a0 ab by linarith
  have Ch: "C b \<in> borel_measurable (F a)" and Ctp: "ito_past_measurable F b bs C"
    and Chf: "integrable M (\<lambda>w. (C b w)^2 * (A i b w - A i a w))"
    and Ctf: "ito_finite_energy M (A i) b bs C"
    using Cp Cf by auto
  have Dh: "D b \<in> borel_measurable (F a)" and Dtp: "ito_past_measurable F b bs D"
    and Dhf: "integrable M (\<lambda>w. (D b w)^2 * (A j b w - A j a w))"
    and Dtf: "ito_finite_energy M (A j) b bs D"
    using Dp Df by auto
  have knot': "s \<le> b \<or> s \<in> set bs"
  proof (cases "s \<le> a")
    case True
    with ab have "s \<le> b" by linarith
    then show ?thesis by blast
  next
    case False
    with knot have "s \<in> set (b # bs)" by blast
    then have "s = b \<or> s \<in> set bs" by simp
    then show ?thesis by auto
  qed
  interpret Di: ito_driver M F "X i" "A i" by (rule driver)
  interpret Dj: ito_driver M F "X j" "A j" by (rule driver)
  let ?U = "\<lambda>w. C b w * (X i b w - X i a w)"
  let ?V = "\<lambda>w. D b w * (X j b w - X j a w)"
  let ?P' = "\<lambda>w. P w + ?U w"
  let ?Q' = "\<lambda>w. Q w + ?V w"
  note U = Di.finite_energy_increment[OF a0 ab_le Ch Chf]
  note V = Dj.finite_energy_increment[OF a0 ab_le Dh Dhf]
  have Pb: "P \<in> borel_measurable (F b)" using measurable_F_mono[OF ab_le Pm] .
  have Qb: "Q \<in> borel_measurable (F b)" using measurable_F_mono[OF ab_le Qm] .
  have [measurable]: "P \<in> borel_measurable M" using Pm by (rule measurable_F_imp_M)
  have [measurable]: "Q \<in> borel_measurable M" using Qm by (rule measurable_F_imp_M)
  have [measurable]: "?U \<in> borel_measurable M" using U(1) by (rule measurable_F_imp_M)
  have [measurable]: "?V \<in> borel_measurable M" using V(1) by (rule measurable_F_imp_M)
  have PU: "integrable M (\<lambda>w. P w * ?U w)"
    by (rule integrable_real_product_of_squares) (simp_all add: Psq U(2))
  have QV: "integrable M (\<lambda>w. Q w * ?V w)"
    by (rule integrable_real_product_of_squares) (simp_all add: Qsq V(2))
  have Psq': "integrable M (\<lambda>w. (?P' w)^2)"
  proof -
    have e: "integrable M (\<lambda>w. (P w)^2 + (?U w)^2 + 2 * (P w * ?U w))"
      using Psq PU U(2) by simp
    show ?thesis using e by (simp only: power2_sum mult.assoc)
  qed
  have Qsq': "integrable M (\<lambda>w. (?Q' w)^2)"
  proof -
    have e: "integrable M (\<lambda>w. (Q w)^2 + (?V w)^2 + 2 * (Q w * ?V w))"
      using Qsq QV V(2) by simp
    show ?thesis using e by (simp only: power2_sum mult.assoc)
  qed
  have P'b: "?P' \<in> borel_measurable (F b)" using Pb U(1) by measurable
  have Q'b: "?Q' \<in> borel_measurable (F b)" using Qb V(1) by measurable
  show ?case
  proof (cases "b \<le> s")
    case True
    have as: "a \<le> s" using ab True by linarith
    have acc: "set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C s w) *
             (?Q' w + ito_grid_sum (X j) b bs D s w)) =
      set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C T w) *
             (?Q' w + ito_grid_sum (X j) b bs D T w))"
      by (rule Cons.IH[OF ijn b0 s0 sT knot' Bm tp Ctp Ctf Dtp Dtf P'b Q'b Psq' Qsq'])
    have lhs1: "set_lebesgue_integral M B
        (\<lambda>w. (P w + ito_grid_sum (X i) a (b # bs) C s w) *
             (Q w + ito_grid_sum (X j) a (b # bs) D s w)) =
      set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C s w) *
             (?Q' w + ito_grid_sum (X j) b bs D s w))"
      by (simp add: min_absorb2[OF True] min_absorb2[OF as] add.assoc)
    have rhs1: "set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C T w) *
             (?Q' w + ito_grid_sum (X j) b bs D T w)) =
      set_lebesgue_integral M B
        (\<lambda>w. (P w + ito_grid_sum (X i) a (b # bs) C T w) *
             (Q w + ito_grid_sum (X j) a (b # bs) D T w))"
      by (simp add: min_absorb2[OF bT] min_absorb2[OF aT] add.assoc)
    show ?thesis using lhs1 acc rhs1 by (simp only: )
  next
    case False
    have sb: "s < b" using False by simp
    have sb_le: "s \<le> b" using sb by linarith
    have mi: "s \<le> a"
    proof -
      have gt: "\<And>u. u \<in> set bs \<Longrightarrow> b < u"
        using ito_partition_bounds[OF tp] by auto
      have "s \<notin> set (b # bs)"
      proof
        assume "s \<in> set (b # bs)"
        then have "b \<le> s" using gt by (auto simp: le_less)
        with sb show False by linarith
      qed
      with knot show ?thesis by blast
    qed
    have lhs0: "set_lebesgue_integral M B
        (\<lambda>w. (P w + ito_grid_sum (X i) a (b # bs) C s w) *
             (Q w + ito_grid_sum (X j) a (b # bs) D s w)) =
      set_lebesgue_integral M B (\<lambda>w. P w * Q w)"
      by (simp only: ito_grid_sum_before[OF part mi] add_0_right)
    have onB: "B \<in> sets (F a)" using Bm sets_F_mono[OF mi] by blast
    have cell: "set_lebesgue_integral M B
        (\<lambda>w. (P w + C b w * (X i b w - X i a w)) *
             (Q w + D b w * (X j b w - X j a w))) =
      set_lebesgue_integral M B (\<lambda>w. P w * Q w)"
      by (rule ito_mixed_cell_product_set_integral
          [OF ijn a0 ab_le onB Pm Qm Ch Dh Psq Qsq Chf Dhf])
    have mid: "set_lebesgue_integral M B (\<lambda>w. P w * Q w) =
      set_lebesgue_integral M B (\<lambda>w. ?P' w * ?Q' w)"
      by (simp only: cell)
    have tails: "set_lebesgue_integral M B (\<lambda>w. ?P' w * ?Q' w) =
      set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C s w) *
             (?Q' w + ito_grid_sum (X j) b bs D s w))"
      by (simp only: ito_grid_sum_before[OF tp sb_le] add_0_right)
    have acc: "set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C s w) *
             (?Q' w + ito_grid_sum (X j) b bs D s w)) =
      set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C T w) *
             (?Q' w + ito_grid_sum (X j) b bs D T w))"
      by (rule Cons.IH[OF ijn b0 s0 sT knot' Bm tp Ctp Ctf Dtp Dtf P'b Q'b Psq' Qsq'])
    have rhs0: "set_lebesgue_integral M B
        (\<lambda>w. (?P' w + ito_grid_sum (X i) b bs C T w) *
             (?Q' w + ito_grid_sum (X j) b bs D T w)) =
      set_lebesgue_integral M B
        (\<lambda>w. (P w + ito_grid_sum (X i) a (b # bs) C T w) *
             (Q w + ito_grid_sum (X j) a (b # bs) D T w))"
      by (simp add: min_absorb2[OF bT] min_absorb2[OF aT] add.assoc)
    show ?thesis using lhs0 mid tails acc rhs0 by (simp only: )
  qed
qed

text \<open>Refine at the test times and pass to the common prefix.\<close>

private lemma ito_mem_takeWhile_le:
  assumes "sorted bs" "s \<in> set bs" "s \<le> u"
  shows "s \<in> set (takeWhile (\<lambda>b. b \<le> u) bs)"
  using assms
proof (induction bs)
  case (Cons b bs)
  show ?case
  proof (cases "s = b")
    case True
    with Cons.prems(3) show ?thesis by simp
  next
    case False
    have sb: "s \<in> set bs" using Cons.prems(2) False by simp
    have hb: "b \<le> s" using Cons.prems(1) sb by (auto simp: sorted_simps(2))
    have bs: "sorted bs" using Cons.prems(1) by (auto simp: sorted_simps(2))
    have u: "s \<le> u" using Cons.prems(3) .
    have bu: "b \<le> u" using hb u by (meson order.trans)
    show ?thesis using Cons.IH[OF bs sb u] bu hb by simp
  qed
qed simp

private lemma ito_grid_sum_prefix_below:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "ito_partition a U bs" "S = a \<or> S \<in> set bs" "s \<le> S"
  shows "ito_grid_sum Y a (takeWhile (\<lambda>b. b \<le> S) bs) C s w = ito_grid_sum Y a bs C s w"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have p: "ito_partition b U bs" and ab: "a < b" by simp_all
  show ?case
  proof (cases "S = a")
    case True
    with ab Cons.prems(3) show ?thesis
      using ito_grid_sum_before[OF Cons.prems(1), of s Y C w] by simp
  next
    case False
    with Cons.prems(2) have "S = b \<or> S \<in> set bs" by auto
    moreover then have "b \<le> S" using ito_partition_bounds[OF p] by auto
    ultimately show ?thesis using Cons.IH[OF p _ Cons.prems(3)] by simp
  qed
qed simp

text \<open>Two aligned elementary grid sums on distinct drivers have a martingale
  product, and at the terminal time the cross expectation vanishes while the
  expected square of the sum is the sum of the two own-clock energies.\<close>

lemma ito_aligned_grid_product_martingale:
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and C: "ito_horizon.ito_energy_grid M F (A i) T bs C"
    and D: "ito_horizon.ito_energy_grid M F (A j) T bs D"
  shows "martingale M F 0
    (\<lambda>t w. ito_grid_sum (X i) 0 bs C t w * ito_grid_sum (X j) 0 bs D t w)"
proof -
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro T)
  interpret J: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro T)
  let ?Si = "ito_grid_sum (X i) 0 bs C"
  let ?Sj = "ito_grid_sum (X j) 0 bs D"
  let ?P = "\<lambda>t w. ?Si t w * ?Sj t w"
  have mI: "martingale M F 0 ?Si" using C by (rule I.ito_grid_sum_process(3))
  have mJ: "martingale M F 0 ?Sj" using D by (rule J.ito_grid_sum_process(3))
  interpret SI: martingale M F 0 ?Si by (rule mI)
  interpret SJ: martingale M F 0 ?Sj by (rule mJ)
  have adI: "adapted F ?Si borel" using SI.adapted by (simp add: adapted_def adapted_on_def)
  have adJ: "adapted F ?Sj borel" using SJ.adapted by (simp add: adapted_def adapted_on_def)
  have adP: "adapted F ?P borel" using adI adJ by (rule adapted_real_mult)
  have intI: "?Si t \<in> ito_L2_space M" if t: "0 \<le> t" for t
    using C t by (rule I.ito_grid_sum_process(4))
  have intJ: "?Sj t \<in> ito_L2_space M" if t: "0 \<le> t" for t
    using D t by (rule J.ito_grid_sum_process(4))
  have intP: "integrable M (?P t)" if t: "0 \<le> t" for t
    using intI[OF t] intJ[OF t] unfolding ito_L2_space_iff
    by (intro integrable_real_product_of_squares) blast+
  note Ci = C[unfolded I.ito_energy_grid_def]
  note Di = D[unfolded J.ito_energy_grid_def]
  have gr: "ito_partition 0 T bs" using Ci by blast
  have pmC: "ito_past_measurable F 0 bs C" using Ci by blast
  have enC: "ito_finite_energy M (A i) 0 bs C" using Ci by blast
  have pmD: "ito_past_measurable F 0 bs D" using Di by blast
  have enD: "ito_finite_energy M (A j) 0 bs D" using Di by blast
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq
      [OF adapted_iff_afp_adapted_process[THEN iffD1, OF adP] intP])
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> F s"
    show "set_lebesgue_integral M B (?P s) = set_lebesgue_integral M B (?P t)"
    proof (cases "T \<le> s")
      case True
      have fsI: "?Si s = ?Si T" using C True by (rule I.ito_grid_sum_process(2))
      have ftI: "?Si t = ?Si T" using C order_trans[OF True st] by (rule I.ito_grid_sum_process(2))
      have fsJ: "?Sj s = ?Sj T" using D True by (rule J.ito_grid_sum_process(2))
      have ftJ: "?Sj t = ?Sj T" using D order_trans[OF True st] by (rule J.ito_grid_sum_process(2))
      show ?thesis using fsI ftI fsJ ftJ by simp
    next
      case False
      have sT: "s < T" using False by simp
      let ?u = "min t T"
      have u0: "0 \<le> ?u" using s st False by (auto simp: min_def)
      have uT: "?u \<le> T" by simp
      have su: "s \<le> ?u" using sT st by (auto simp: min_def)
      let ?V = "(if s = 0 then {} else {s}) \<union> (if ?u = 0 then {} else {?u})"
      let ?rs = "sorted_list_of_set (set bs \<union> ?V)"
      let ?Hi = "ito_step 0 bs C"
      let ?Hj = "ito_step 0 bs D"
      have finV: "finite ?V" by simp
      have bdV: "?V \<subseteq> {0<..T}" using s sT u0 uT by auto
      note ri = ito_refine_step[OF gr pmC finV bdV]
      note rj = ito_refine_step[OF gr pmD finV bdV]
      have enRi: "ito_finite_energy M (A i) 0 ?rs ?Hi"
        using I.ito_grid_energy_refine(2)[OF gr pmC finV bdV order_refl] enC by blast
      have enRj: "ito_finite_energy M (A j) 0 ?rs ?Hj"
        using J.ito_grid_energy_refine(2)[OF gr pmD finV bdV order_refl] enD by blast
      let ?ps = "takeWhile (\<lambda>b. b \<le> ?u) ?rs"
      have sk: "?u = 0 \<or> ?u \<in> set ?rs"
      proof (cases "?u = 0")
        case True then show ?thesis by simp
      next
        case False
        then have uz: "?u \<in> ?V" by simp
        have fin: "finite (set bs \<union> ?V)" by simp
        have "set ?rs = set bs \<union> ?V" using fin by (simp add: set_sorted_list_of_set)
        then show ?thesis using uz by simp
      qed
      have grP: "ito_partition 0 ?u ?ps" using I.ito_partition_prefix[OF ri(1) sk] .
      have pmPi: "ito_past_measurable F 0 ?ps ?Hi" using I.ito_prefix_past(1)[OF ri(2)] .
      have pmPj: "ito_past_measurable F 0 ?ps ?Hj" using I.ito_prefix_past(1)[OF rj(2)] .
      have enPi: "ito_finite_energy M (A i) 0 ?ps ?Hi" using I.ito_prefix_finite_energy(1)[OF enRi] .
      have enPj: "ito_finite_energy M (A j) 0 ?ps ?Hj" using J.ito_prefix_finite_energy(1)[OF enRj] .
      have knot: "s \<le> 0 \<or> s \<in> set ?ps"
      proof (cases "s \<le> 0")
        case True then show ?thesis by simp
      next
        case False
        then have s0: "0 < s" by simp
        have sV: "s \<in> ?V" using s0 by simp
        have srs: "s \<in> set ?rs" using sV by simp
        have srt: "sorted ?rs" using ito_partition_order[OF ri(1)] by blast
        have sps: "s \<in> set ?ps" by (rule ito_mem_takeWhile_le[OF srt srs su])
        show ?thesis using sps by simp
      qed
      have acc: "set_lebesgue_integral M B
          (\<lambda>w. (0 + ito_grid_sum (X i) 0 ?ps ?Hi s w) * (0 + ito_grid_sum (X j) 0 ?ps ?Hj s w)) =
        set_lebesgue_integral M B
          (\<lambda>w. (0 + ito_grid_sum (X i) 0 ?ps ?Hi ?u w) * (0 + ito_grid_sum (X j) 0 ?ps ?Hj ?u w))"
        by (rule ito_aligned_grid_product_set_integral[OF ij _ s su knot B grP pmPi enPi pmPj enPj]; simp)
      have sI: "ito_grid_sum (X i) 0 ?ps ?Hi s w = ?Si s w" for w
        by (simp only: ito_grid_sum_prefix_below[OF ri(1) sk su] ri(4))
      have sJ: "ito_grid_sum (X j) 0 ?ps ?Hj s w = ?Sj s w" for w
        by (simp only: ito_grid_sum_prefix_below[OF rj(1) sk su] rj(4))
      have uI: "ito_grid_sum (X i) 0 ?ps ?Hi ?u w = ?Si ?u w" for w
        by (simp only: I.ito_grid_sum_prefix_stopped[OF ri(1) sk] ri(4))
      have uJ: "ito_grid_sum (X j) 0 ?ps ?Hj ?u w = ?Sj ?u w" for w
        by (simp only: J.ito_grid_sum_prefix_stopped[OF rj(1) sk] rj(4))
      have tI: "?Si t w = ?Si ?u w" for w
      proof (cases "t \<le> T")
        case True
        then have "?u = t" by simp
        then show ?thesis by simp
      next
        case False
        then have Tt: "T \<le> t" by simp
        have "?Si t = ?Si T" using C Tt by (rule I.ito_grid_sum_process(2))
        with False show ?thesis by simp
      qed
      have tJ: "?Sj t w = ?Sj ?u w" for w
      proof (cases "t \<le> T")
        case True
        then have "?u = t" by simp
        then show ?thesis by simp
      next
        case False
        then have Tt: "T \<le> t" by simp
        have "?Sj t = ?Sj T" using D Tt by (rule J.ito_grid_sum_process(2))
        with False show ?thesis by simp
      qed
      let ?L = "\<lambda>w. (0 + ito_grid_sum (X i) 0 ?ps ?Hi s w) * (0 + ito_grid_sum (X j) 0 ?ps ?Hj s w)"
      let ?R = "\<lambda>w. (0 + ito_grid_sum (X i) 0 ?ps ?Hi ?u w) * (0 + ito_grid_sum (X j) 0 ?ps ?Hj ?u w)"
      have la: "set_lebesgue_integral M B ?L = set_lebesgue_integral M B (?P s)"
        by (simp only: sI sJ add_0)
      have lb: "set_lebesgue_integral M B ?R = set_lebesgue_integral M B (?P t)"
        by (simp only: uI uJ tI tJ add_0)
      show ?thesis using la acc lb by metis
    qed
  qed simp
qed

lemma ito_grid_distinct_drivers_product_martingale:
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and C: "ito_horizon.ito_energy_grid M F (A i) T bs C"
    and D: "ito_horizon.ito_energy_grid M F (A j) T cs D"
  shows "martingale M F 0
    (\<lambda>t w. ito_grid_sum (X i) 0 bs C t w * ito_grid_sum (X j) 0 cs D t w)"
proof -
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro T)
  interpret J: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro T)
  note Ci = C[unfolded I.ito_energy_grid_def]
  note Di = D[unfolded J.ito_energy_grid_def]
  have grC: "ito_partition 0 T bs" using Ci by blast
  have pmC: "ito_past_measurable F 0 bs C" using Ci by blast
  have enC: "ito_finite_energy M (A i) 0 bs C" using Ci by blast
  have grD: "ito_partition 0 T cs" using Di by blast
  have pmD: "ito_past_measurable F 0 cs D" using Di by blast
  have enD: "ito_finite_energy M (A j) 0 cs D" using Di by blast
  have bdC: "set cs \<subseteq> {0<..T}" using grD by (auto dest!: ito_partition_bounds)
  have bdD: "set bs \<subseteq> {0<..T}" using grC by (auto dest!: ito_partition_bounds)
  let ?rs = "sorted_list_of_set (set bs \<union> set cs)"
  let ?Hi = "ito_step 0 bs C"
  let ?Hj = "ito_step 0 cs D"
  have swap: "sorted_list_of_set (set cs \<union> set bs) = ?rs" by (simp add: Un_commute)
  note ri = ito_refine_step[OF grC pmC finite_set bdC]
  note rj = ito_refine_step[OF grD pmD finite_set bdD, unfolded swap]
  have enRi: "ito_finite_energy M (A i) 0 ?rs ?Hi"
    using I.ito_grid_energy_refine(2)[OF grC pmC finite_set bdC order_refl] enC by blast
  have enRj: "ito_finite_energy M (A j) 0 ?rs ?Hj"
    using J.ito_grid_energy_refine(2)[OF grD pmD finite_set bdD order_refl, unfolded swap] enD by blast
  have gridC: "ito_horizon.ito_energy_grid M F (A i) T ?rs ?Hi"
    using ri(1) ri(2) enRi unfolding I.ito_energy_grid_def by blast
  have gridD: "ito_horizon.ito_energy_grid M F (A j) T ?rs ?Hj"
    using rj(1) rj(2) enRj unfolding J.ito_energy_grid_def by blast
  have m: "martingale M F 0
      (\<lambda>t w. ito_grid_sum (X i) 0 ?rs ?Hi t w * ito_grid_sum (X j) 0 ?rs ?Hj t w)"
    by (rule ito_aligned_grid_product_martingale[OF ij T gridC gridD])
  have eqi: "ito_grid_sum (X i) 0 ?rs ?Hi t w = ito_grid_sum (X i) 0 bs C t w" for t w
    by (rule ri(4))
  have eqj: "ito_grid_sum (X j) 0 ?rs ?Hj t w = ito_grid_sum (X j) 0 cs D t w" for t w
    by (rule rj(4))
  show ?thesis using m[unfolded eqi eqj] .
qed

lemma ito_aligned_grid_distinct_drivers_isometry:
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and C: "ito_horizon.ito_energy_grid M F (A i) T bs C"
    and D: "ito_horizon.ito_energy_grid M F (A j) T bs D"
  shows "expectation (\<lambda>w. ito_grid_sum (X i) 0 bs C T w * ito_grid_sum (X j) 0 bs D T w) = 0"
    and "expectation (\<lambda>w. (ito_grid_sum (X i) 0 bs C T w + ito_grid_sum (X j) 0 bs D T w)^2) =
      integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T) (\<lambda>z. (case_prod (ito_step 0 bs C) z)^2) +
      integral\<^sup>L (ito_horizon.bracket_energy M F (A j) T) (\<lambda>z. (case_prod (ito_step 0 bs D) z)^2)"
proof -
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro T)
  interpret J: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro T)
  note Ci = C[unfolded I.ito_energy_grid_def]
  note Di = D[unfolded J.ito_energy_grid_def]
  have grC: "ito_partition 0 T bs" using Ci by blast
  have pmC: "ito_past_measurable F 0 bs C" using Ci by blast
  have enC: "ito_finite_energy M (A i) 0 bs C" using Ci by blast
  have grD: "ito_partition 0 T bs" using Di by blast
  have pmD: "ito_past_measurable F 0 bs D" using Di by blast
  have enD: "ito_finite_energy M (A j) 0 bs D" using Di by blast
  let ?Si = "ito_grid_sum (X i) 0 bs C"
  let ?Sj = "ito_grid_sum (X j) 0 bs D"
  have m: "martingale M F 0 (\<lambda>t w. ?Si t w * ?Sj t w)"
    by (rule ito_aligned_grid_product_martingale[OF ij T C D])
  interpret P: martingale M F 0 "\<lambda>t w. ?Si t w * ?Sj t w" by (rule m)
  have i0: "?Si 0 = 0" using C by (rule I.ito_grid_sum_process(1))
  have j0: "?Sj 0 = 0" using D by (rule J.ito_grid_sum_process(1))
  have si: "?Si T \<in> ito_L2_space M" using C T by (rule I.ito_grid_sum_process(4))
  have sj: "?Sj T \<in> ito_L2_space M" using D T by (rule J.ito_grid_sum_process(4))
  have im: "?Si T \<in> borel_measurable M" using si unfolding ito_L2_space_iff by blast
  have jm: "?Sj T \<in> borel_measurable M" using sj unfolding ito_L2_space_iff by blast
  have isq: "integrable M (\<lambda>w. (?Si T w)^2)" using si unfolding ito_L2_space_iff by blast
  have jsq: "integrable M (\<lambda>w. (?Sj T w)^2)" using sj unfolding ito_L2_space_iff by blast
  have icross: "integrable M (\<lambda>w. ?Si T w * ?Sj T w)"
    using im jm isq jsq by (rule integrable_real_product_of_squares)
  have B0: "space M \<in> sets (F 0)" using sets.top[of "F 0"] by (simp add: space_F)
  have eqT: "set_lebesgue_integral M (space M) (\<lambda>w. ?Si 0 w * ?Sj 0 w) =
      set_lebesgue_integral M (space M) (\<lambda>w. ?Si T w * ?Sj T w)"
    by (rule P.set_integral_eq[OF B0 order_refl T])
  have zero0: "set_lebesgue_integral M (space M) (\<lambda>w. ?Si 0 w * ?Sj 0 w) = 0"
    using i0 j0 by simp
  have zeroT: "expectation (\<lambda>w. ?Si T w * ?Sj T w) = 0"
  proof -
    have z: "set_lebesgue_integral M (space M) (\<lambda>w. ?Si T w * ?Sj T w) = 0"
      using eqT zero0 by simp
    have e: "expectation (\<lambda>w. ?Si T w * ?Sj T w) =
        set_lebesgue_integral M (space M) (\<lambda>w. ?Si T w * ?Sj T w)"
      by (rule set_integral_space[OF icross, symmetric])
    show ?thesis using e z by metis
  qed
  have bi: "expectation (\<lambda>w. (?Si T w)^2) =
      integral\<^sup>L I.bracket_energy (\<lambda>z. (ito_step 0 bs C (fst z) (snd z))^2)"
    using grC pmC enC by (rule I.ito_elementary_terminal_isometry(4))
  have bj: "expectation (\<lambda>w. (?Sj T w)^2) =
      integral\<^sup>L J.bracket_energy (\<lambda>z. (ito_step 0 bs D (fst z) (snd z))^2)"
    using grD pmD enD by (rule J.ito_elementary_terminal_isometry(4))
  have expand: "expectation (\<lambda>w. (?Si T w + ?Sj T w)^2) =
      expectation (\<lambda>w. (?Si T w)^2) + 2 * expectation (\<lambda>w. ?Si T w * ?Sj T w) +
      expectation (\<lambda>w. (?Sj T w)^2)"
  proof -
    have eq: "(\<lambda>w. (?Si T w + ?Sj T w)^2) =
        (\<lambda>w. (?Si T w)^2 + 2 * (?Si T w * ?Sj T w) + (?Sj T w)^2)"
      by (rule ext) (simp only: power2_sum mult.assoc)
    show ?thesis unfolding eq using isq icross jsq by simp
  qed
  show "expectation (\<lambda>w. ?Si T w * ?Sj T w) = 0" by (rule zeroT)
  show "expectation (\<lambda>w. (?Si T w + ?Sj T w)^2) =
      integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T) (\<lambda>z. (case_prod (ito_step 0 bs C) z)^2) +
      integral\<^sup>L (ito_horizon.bracket_energy M F (A j) T) (\<lambda>z. (case_prod (ito_step 0 bs D) z)^2)"
    using expand bi bj zeroT by (simp add: case_prod_unfold)
qed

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

text \<open>The product of two integrals against distinct drivers is a martingale,
  and at any prefix the two integrals are orthogonal with the expected square of
  their sum equal to the sum of the two own-clock energies.\<close>

context ito_orthogonal_drivers
begin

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
proof -
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro T)
  interpret L: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver[of j]] ito_horizon_axioms.intro T)
  obtain bs C where gC: "\<And>n. I.ito_energy_grid (bs n) (C n)"
    and aC: "(\<lambda>n. ito_L2_dist I.bracket_energy (I.ito_grid_input (bs n) (C n)) H)
      \<longlonglongrightarrow> 0"
    by (rule I.ito_elementary_dense[OF H]) blast
  obtain cs D where gD: "\<And>n. L.ito_energy_grid (cs n) (D n)"
    and aD: "(\<lambda>n. ito_L2_dist L.bracket_energy (L.ito_grid_input (cs n) (D n)) G)
      \<longlonglongrightarrow> 0"
    by (rule L.ito_elementary_dense[OF G]) blast
  have clsJ: "J u \<in> ito_L2_space M" if "u \<in> {0..T}" for u
    using I.ito_integral_at_class[OF _ _ H, of u] that J(3)[OF that]
    by (auto simp: ito_L2_class_def)
  have clsK: "K u \<in> ito_L2_space M" if "u \<in> {0..T}" for u
    using L.ito_integral_at_class[OF _ _ G, of u] that K(3)[OF that]
    by (auto simp: ito_L2_class_def)
  have L2J: "J u \<in> ito_L2_space M" if u: "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True with u show ?thesis by (intro clsJ) simp
  next
    case False
    then have Tu: "T \<le> u" by simp
    show ?thesis unfolding J(2)[OF Tu] by (rule clsJ) (simp add: T)
  qed
  have L2K: "K u \<in> ito_L2_space M" if u: "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True with u show ?thesis by (intro clsK) simp
  next
    case False
    then have Tu: "T \<le> u" by simp
    show ?thesis unfolding K(2)[OF Tu] by (rule clsK) (simp add: T)
  qed
  let ?U = "\<lambda>n t w. ito_grid_sum (X i) 0 (bs n) (C n) t w"
  let ?V = "\<lambda>n t w. ito_grid_sum (X j) 0 (cs n) (D n) t w"
  have approxU: "?U n t \<in> ito_L2_space M" if "0 \<le> t" for n t
    using I.ito_grid_sum_process(4)[OF gC[of n] that] .
  have approxV: "?V n t \<in> ito_L2_space M" if "0 \<le> t" for n t
    using L.ito_grid_sum_process(4)[OF gD[of n] that] .
  have conv_at: "(\<lambda>n. ito_L2_dist M (?U n t) (J t)) \<longlonglongrightarrow> 0"
    if t: "0 \<le> t" "t \<le> T" for t
  proof -
    have Ju: "J t \<in> I.ito_integral_at H t" using t J(3) by auto
    have b: "ito_L2_dist M (?U n t) (J t) \<le>
        ito_L2_dist I.bracket_energy (I.ito_grid_input (bs n) (C n)) H" for n
      using I.ito_grid_sum_fixed_time_L2[OF t(1) t(2) H gC[of n] Ju] .
    show ?thesis
    proof (rule tendsto_sandwich[where f="\<lambda>_::nat. 0"
        and h="\<lambda>n. ito_L2_dist I.bracket_energy (I.ito_grid_input (bs n) (C n)) H"])
      show "\<forall>\<^sub>F n in sequentially. (0::real) \<le> ito_L2_dist M (?U n t) (J t)"
        by (intro eventuallyI) simp
      show "\<forall>\<^sub>F n in sequentially. ito_L2_dist M (?U n t) (J t) \<le>
          ito_L2_dist I.bracket_energy (I.ito_grid_input (bs n) (C n)) H"
        by (intro eventuallyI b)
      show "(\<lambda>_::nat. (0::real)) \<longlonglongrightarrow> 0" by (rule tendsto_const)
      show "(\<lambda>n. ito_L2_dist I.bracket_energy (I.ito_grid_input (bs n) (C n)) H)
        \<longlonglongrightarrow> 0"
        by (rule aC)
    qed
  qed
  have convK_at: "(\<lambda>n. ito_L2_dist M (?V n t) (K t)) \<longlonglongrightarrow> 0"
    if t: "0 \<le> t" "t \<le> T" for t
  proof -
    have Ku: "K t \<in> L.ito_integral_at G t" using t K(3) by auto
    have b: "ito_L2_dist M (?V n t) (K t) \<le>
        ito_L2_dist L.bracket_energy (L.ito_grid_input (cs n) (D n)) G" for n
      using L.ito_grid_sum_fixed_time_L2[OF t(1) t(2) G gD[of n] Ku] .
    show ?thesis
    proof (rule tendsto_sandwich[where f="\<lambda>_::nat. 0"
        and h="\<lambda>n. ito_L2_dist L.bracket_energy (L.ito_grid_input (cs n) (D n)) G"])
      show "\<forall>\<^sub>F n in sequentially. (0::real) \<le> ito_L2_dist M (?V n t) (K t)"
        by (intro eventuallyI) simp
      show "\<forall>\<^sub>F n in sequentially. ito_L2_dist M (?V n t) (K t) \<le>
          ito_L2_dist L.bracket_energy (L.ito_grid_input (cs n) (D n)) G"
        by (intro eventuallyI b)
      show "(\<lambda>_::nat. (0::real)) \<longlonglongrightarrow> 0" by (rule tendsto_const)
      show "(\<lambda>n. ito_L2_dist L.bracket_energy (L.ito_grid_input (cs n) (D n)) G)
        \<longlonglongrightarrow> 0"
        by (rule aD)
    qed
  qed
  have convU: "(\<lambda>n. ito_L2_dist M (?U n u) (J u)) \<longlonglongrightarrow> 0" if u: "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True with u show ?thesis by (intro conv_at) simp
  next
    case False
    then have Tu: "T \<le> u" by simp
    have eq: "ito_L2_dist M (?U n u) (J u) = ito_L2_dist M (?U n T) (J T)" for n
      unfolding J(2)[OF Tu] I.ito_grid_sum_process(2)[OF gC[of n] Tu] ..
    show ?thesis unfolding eq by (intro conv_at) (simp_all add: T)
  qed
  have convK: "(\<lambda>n. ito_L2_dist M (?V n u) (K u)) \<longlonglongrightarrow> 0" if u: "0 \<le> u" for u
  proof (cases "u \<le> T")
    case True with u show ?thesis by (intro convK_at) simp
  next
    case False
    then have Tu: "T \<le> u" by simp
    have eq: "ito_L2_dist M (?V n u) (K u) = ito_L2_dist M (?V n T) (K T)" for n
      unfolding K(2)[OF Tu] L.ito_grid_sum_process(2)[OF gD[of n] Tu] ..
    show ?thesis unfolding eq by (intro convK_at) (simp_all add: T)
  qed
  have prod: "martingale M F 0 (\<lambda>t w. ?U n t w * ?V n t w)" for n
    by (rule ito_grid_distinct_drivers_product_martingale[OF ij T gC[of n] gD[of n]])
  show ?thesis
    by (rule ito_product_martingale_L2_limit
      [OF J(1) K(1) L2J L2K approxU approxV convU convK prod])
qed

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
proof -
  have t0: "0 \<le> t" using t by simp
  have tT2: "t \<le> T" using t by simp
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro T)
  interpret L: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver[of j]] ito_horizon_axioms.intro T)
  interpret It: ito_horizon M F "X i" "A i" t
    by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro t0)
  interpret Lt: ito_horizon M F "X j" "A j" t
    by (intro ito_horizon.intro[OF driver[of j]] ito_horizon_axioms.intro t0)
  have Ht: "H \<in> ito_L2_space It.bracket_energy" using I.horizon_input_L2[OF t0 tT2 H] .
  have Gt: "G \<in> ito_L2_space Lt.bracket_energy" using L.horizon_input_L2[OF t0 tT2 G] .
  have clsU: "U \<in> ito_L2_space M"
    using U unfolding It.ito_terminal_integral_rep[OF Ht] It.ito_terminal_approx_def by blast
  have clsV: "V \<in> ito_L2_space M"
    using V unfolding Lt.ito_terminal_integral_rep[OF Gt] Lt.ito_terminal_approx_def by blast
  have sqU: "integrable M (\<lambda>w. (U w)^2)" using clsU unfolding ito_L2_space_iff by blast
  have sqV: "integrable M (\<lambda>w. (V w)^2)" using clsV unfolding ito_L2_space_iff by blast
  have mU: "U \<in> borel_measurable M" using clsU unfolding ito_L2_space_iff by blast
  have mV: "V \<in> borel_measurable M" using clsV unfolding ito_L2_space_iff by blast
  have intUV: "integrable M (\<lambda>w. U w * V w)"
    by (rule integrable_real_product_of_squares) (simp_all add: sqU sqV mU mV)
  show "integrable M (\<lambda>w. U w * V w)" by (rule intUV)
  obtain J where J: "J 0 = 0" "\<And>s. T \<le> s \<Longrightarrow> J s = J T" "adapted F J borel"
      "AE w in M. continuous_on {0..} (\<lambda>s. J s w)"
      "\<And>s. s \<in> {0..T} \<Longrightarrow> J s \<in> I.ito_integral_at H s"
    by (rule I.ito_integral_process_exists[OF H]) blast
  obtain K where K: "K 0 = 0" "\<And>s. T \<le> s \<Longrightarrow> K s = K T" "adapted F K borel"
      "AE w in M. continuous_on {0..} (\<lambda>s. K s w)"
      "\<And>s. s \<in> {0..T} \<Longrightarrow> K s \<in> L.ito_integral_at G s"
    by (rule L.ito_integral_process_exists[OF G]) blast
  have m: "martingale M F 0 (\<lambda>s w. J s w * K s w)"
    by (rule ito_integral_process_distinct_drivers_product_martingale
      [OF ij T H G J(3) J(2) J(5) K(3) K(2) K(5)])
  have L2J: "J s \<in> ito_L2_space M" if "s \<in> {0..T}" for s
    using I.ito_integral_at_class[OF _ _ H, of s] that J(5)[OF that]
    by (auto simp: ito_L2_class_def)
  have L2K: "K s \<in> ito_L2_space M" if "s \<in> {0..T}" for s
    using L.ito_integral_at_class[OF _ _ G, of s] that K(5)[OF that]
    by (auto simp: ito_L2_class_def)
  have sqJ: "integrable M (\<lambda>w. (J t w)^2)" using L2J[OF t] unfolding ito_L2_space_iff by blast
  have sqK: "integrable M (\<lambda>w. (K t w)^2)" using L2K[OF t] unfolding ito_L2_space_iff by blast
  have mJ: "J t \<in> borel_measurable M" using L2J[OF t] unfolding ito_L2_space_iff by blast
  have mK: "K t \<in> borel_measurable M" using L2K[OF t] unfolding ito_L2_space_iff by blast
  have intP: "integrable M (\<lambda>w. J t w * K t w)"
    by (rule integrable_real_product_of_squares) (simp_all add: sqJ sqK mJ mK)
  have zeroP: "expectation (\<lambda>w. J t w * K t w) = 0"
  proof -
    have top: "space M \<in> F 0" using sets.top[of "F 0"] by (simp add: space_F)
    have eq: "set_lebesgue_integral M (space M) (\<lambda>w. J t w * K t w) =
        set_lebesgue_integral M (space M) (\<lambda>w. J 0 w * K 0 w)"
    proof (rule sym)
      show "set_lebesgue_integral M (space M) (\<lambda>w. J 0 w * K 0 w) =
          set_lebesgue_integral M (space M) (\<lambda>w. J t w * K t w)"
        by (rule martingale.set_integral_eq[OF m top order_refl t0])
    qed
    have z: "set_lebesgue_integral M (space M) (\<lambda>w. J 0 w * K 0 w) = 0"
      by (simp add: J(1) K(1))
    have sz: "set_lebesgue_integral M (space M) (\<lambda>w. J t w * K t w) = 0" using eq z by simp
    show ?thesis using set_integral_space[OF intP, symmetric] sz by simp
  qed
  have le: "t \<le> t" by simp
  obtain Z where Z: "Z \<in> ito_L2_space M" and clsZ: "It.ito_integral_at H t = ito_L2_class M Z"
    by (rule It.ito_integral_at_class[of t H, OF t0 le Ht]) blast
  obtain Y where Y: "Y \<in> ito_L2_space M" and clsY: "Lt.ito_integral_at G t = ito_L2_class M Y"
    by (rule Lt.ito_integral_at_class[of t G, OF t0 le Gt]) blast
  have aU: "AE w in M. U w = Z w" using U[unfolded clsZ] by (auto simp: ito_L2_class_def)
  have aJ: "AE w in M. J t w = Z w" using J(5)[OF t, unfolded clsZ]
    by (auto simp: ito_L2_class_def)
  have aV: "AE w in M. V w = Y w" using V[unfolded clsY] by (auto simp: ito_L2_class_def)
  have aK: "AE w in M. K t w = Y w" using K(5)[OF t, unfolded clsY]
    by (auto simp: ito_L2_class_def)
  have aUV: "AE w in M. U w * V w = J t w * K t w"
    using aU aJ aV aK by eventually_elim simp
  have e1: "expectation (\<lambda>w. U w * V w) = expectation (\<lambda>w. J t w * K t w)"
  proof (rule Bochner_Integration.integral_cong_AE)
    show "(\<lambda>w. U w * V w) \<in> borel_measurable M" using mU mV by measurable
    show "(\<lambda>w. J t w * K t w) \<in> borel_measurable M" using mJ mK by measurable
    show "AE w in M. U w * V w = J t w * K t w" by (rule aUV)
  qed
  show "expectation (\<lambda>w. U w * V w) = 0" using e1 zeroP by simp
  have eUV: "expectation (\<lambda>w. U w * V w) = 0" using e1 zeroP by simp
  note mU2 = It.ito_terminal_integral_second_moment[OF Ht U]
  note mV2 = Lt.ito_terminal_integral_second_moment[OF Gt V]
  have iU: "integrable M (\<lambda>w. (U w)^2)" using mU2(1) .
  have iV: "integrable M (\<lambda>w. (V w)^2)" using mV2(1) .
  have eU: "expectation (\<lambda>w. (U w)^2) = integral\<^sup>L It.bracket_energy (\<lambda>z. (H z)^2)"
    using mU2(2) .
  have eV: "expectation (\<lambda>w. (V w)^2) = integral\<^sup>L Lt.bracket_energy (\<lambda>z. (G z)^2)"
    using mV2(2) .
  have ex: "expectation (\<lambda>w. (U w + V w)^2) =
      expectation (\<lambda>w. (U w)^2 + ((U w * V w) + (U w * V w)) + (V w)^2)"
    by (rule Bochner_Integration.integral_cong, rule refl, algebra)
  have iAB: "integrable M (\<lambda>w. (U w * V w) + (U w * V w))"
    by (rule Bochner_Integration.integrable_add[OF intUV intUV])
  have iSum: "integrable M (\<lambda>w. (U w)^2 + ((U w * V w) + (U w * V w)))"
    by (rule Bochner_Integration.integrable_add[OF iU iAB])
  have t1: "expectation (\<lambda>w. (U w)^2 + ((U w * V w) + (U w * V w))) =
      expectation (\<lambda>w. (U w)^2) + expectation (\<lambda>w. (U w * V w) + (U w * V w))"
    by (rule Bochner_Integration.integral_add[OF iU iAB])
  have t2: "expectation (\<lambda>w. (U w)^2 + ((U w * V w) + (U w * V w)) + (V w)^2) =
      expectation (\<lambda>w. (U w)^2 + ((U w * V w) + (U w * V w))) + expectation (\<lambda>w. (V w)^2)"
    by (rule Bochner_Integration.integral_add[OF iSum iV])
  have t3: "expectation (\<lambda>w. (U w * V w) + (U w * V w)) =
      expectation (\<lambda>w. U w * V w) + expectation (\<lambda>w. U w * V w)"
    by (rule Bochner_Integration.integral_add[OF intUV intUV])
  show "expectation (\<lambda>w. (U w + V w)^2) = integral\<^sup>L It.bracket_energy (\<lambda>z. (H z)^2) +
      integral\<^sup>L Lt.bracket_energy (\<lambda>z. (G z)^2)"
    using ex t2 t1 t3 eU eV eUV by simp
qed

end

text \<open>Regressions: an unequal-grid unfinished prefix on two distinct drivers,
  and a zero horizon where the normalized witnesses are pointwise zero but
  arbitrary class members only vanish almost everywhere.\<close>

context relative_multi_brownian
begin

lemma ito_distinct_drivers_crossing_grid_prefix_example:
  fixes C D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines C_def: "C \<equiv> \<lambda>b w. if b = 1 then (2::real) else -1"
    and D_def: "D \<equiv> \<lambda>b w. if b = 2 then (3::real) else 1"
  assumes ij: "i \<noteq> j"
  shows "expectation (\<lambda>w. ito_grid_sum (X i) 0 [1,3] C (5/2) w *
      ito_grid_sum (X j) 0 [2,3] D (5/2) w) = 0"
    and "expectation (\<lambda>w. (ito_grid_sum (X i) 0 [1,3] C (5/2) w +
      ito_grid_sum (X j) 0 [2,3] D (5/2) w)^2) = 24"
proof -
  interpret I3: ito_horizon M F "X i" "\<lambda>t _. t" 3
    by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro) simp
  interpret J3: ito_horizon M F "X j" "\<lambda>t _. t" 3
    by (intro ito_horizon.intro[OF component_driver[of j]] ito_horizon_axioms.intro) simp
  interpret It: ito_horizon M F "X i" "\<lambda>t _. t" "(5/2)"
    by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro) linarith
  interpret Jt: ito_horizon M F "X j" "\<lambda>t _. t" "(5/2)"
    by (intro ito_horizon.intro[OF component_driver[of j]] ito_horizon_axioms.intro) linarith
  have lo: "(0::real) \<le> 5/2" by linarith
  have hi: "(5/2::real) \<le> 3" by linarith
  have three: "(0::real) \<le> 3" by linarith
  have t3: "(5/2::real) \<in> {0..3}" using lo hi by (simp only: atLeastAtMost_iff)
  have gC: "I3.ito_energy_grid [1,3] C"
  proof (rule I3.ito_energy_grid_bounded[where K="\<lambda>_. 2"])
    show "ito_partition 0 3 [1,3]" by simp
    show "ito_past_measurable F 0 [1,3] C" by (simp add: C_def)
    show "\<And>b w. b \<in> set [1,3] \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C b w\<bar> \<le> (\<lambda>_. 2) b" by (auto simp: C_def)
  qed
  have gD: "J3.ito_energy_grid [2,3] D"
  proof (rule J3.ito_energy_grid_bounded[where K="\<lambda>_. 3"])
    show "ito_partition 0 3 [2,3]" by simp
    show "ito_past_measurable F 0 [2,3] D" by (simp add: D_def)
    show "\<And>b w. b \<in> set [2,3] \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>D b w\<bar> \<le> (\<lambda>_. 3) b" by (auto simp: D_def)
  qed

  note cutC = I3.ito_energy_grid_horizon_cut[OF lo hi gC]
  let ?psC = "takeWhile (\<lambda>b. b \<le> (5/2::real)) (sorted_list_of_set (set [1,3] \<union> (if (5/2::real) = 0 then {} else {5/2})))"
  let ?JC = "ito_step 0 [1,3] C"
  have psC: "?psC = [1, 5/2]" by code_simp
  have smallC: "It.ito_energy_grid ?psC ?JC" using cutC(1) .
  have partC: "ito_partition 0 (5/2) ?psC" "ito_past_measurable F 0 ?psC ?JC"
      "ito_finite_energy M (\<lambda>t _. t) 0 ?psC ?JC"
    using smallC unfolding It.ito_energy_grid_def by blast+
  have intC: "integrable It.bracket_energy (\<lambda>z. (ito_step 0 ?psC ?JC (fst z) (snd z))^2)"
    using It.ito_elementary_terminal_isometry(5)[OF partC(1) partC(2) partC(3)] .
  have mC: "(\<lambda>z. (ito_step 0 ?psC ?JC (fst z) (snd z))^2) \<in> borel_measurable It.bracket_energy"
    by (rule borel_measurable_integrable[OF intC])
  have enC: "integral\<^sup>L It.bracket_energy (\<lambda>z. (ito_step 0 ?psC ?JC (fst z) (snd z))^2) =
      enn2real (ito_grid_energy M (\<lambda>t _. t) 0 ?psC ?JC)"
    by (subst integral_eq_nn_integral[OF mC])
      (simp, simp only: It.ito_step_energy_eq_grid_energy[OF order_refl partC(1) partC(2)])
  have valC: "ito_grid_energy M (\<lambda>t _. t) 0 ?psC ?JC = ennreal 4 + ennreal (3/2)"
    by (simp add: psC C_def nn_integral_const emeasure_space_1)
  have hbC: "(4::real) + 3/2 = 11/2" by linarith
  have hsumC: "ennreal ((4::real) + 3/2) = ennreal 4 + ennreal (3/2)"
    by (rule ennreal_plus; linarith)
  have enC11: "ito_grid_energy M (\<lambda>t _. t) 0 ?psC ?JC = ennreal (11/2)"
    using valC hsumC hbC by metis

  have brC: "integral\<^sup>L It.bracket_energy (\<lambda>z. (ito_step 0 [1,3] C (fst z) (snd z))^2) =
      integral\<^sup>L It.bracket_energy (\<lambda>z. (ito_step 0 ?psC ?JC (fst z) (snd z))^2)"
  proof (rule Bochner_Integration.integral_cong)
    show "It.bracket_energy = It.bracket_energy" by (rule refl)
    fix z assume z: "z \<in> space It.bracket_energy"
    have zc: "z \<in> {0<..(5/2::real)} \<times> space M" using z by (simp add: It.space_bracket_energy)
    have cc: "ito_step 0 ?psC ?JC (fst z) (snd z) = ito_step 0 [1,3] C (fst z) (snd z)"
      using cutC(3)[OF zc] by (simp only: split_beta)
    show "(ito_step 0 [1,3] C (fst z) (snd z))^2 = (ito_step 0 ?psC ?JC (fst z) (snd z))^2"
      using cc by simp
  qed
  have hd: "(0::real) \<le> 11/2" by linarith
  have val11: "integral\<^sup>L It.bracket_energy (\<lambda>z. (ito_step 0 [1,3] C (fst z) (snd z))^2) = 11/2"
    using brC enC enC11 hd by simp

  note cutD = J3.ito_energy_grid_horizon_cut[OF lo hi gD]
  let ?psD = "takeWhile (\<lambda>b. b \<le> (5/2::real)) (sorted_list_of_set (set [2,3] \<union> (if (5/2::real) = 0 then {} else {5/2})))"
  let ?JD = "ito_step 0 [2,3] D"
  have psD: "?psD = [2, 5/2]" by code_simp
  have smallD: "Jt.ito_energy_grid ?psD ?JD" using cutD(1) .
  have partD: "ito_partition 0 (5/2) ?psD" "ito_past_measurable F 0 ?psD ?JD"
      "ito_finite_energy M (\<lambda>t _. t) 0 ?psD ?JD"
    using smallD unfolding Jt.ito_energy_grid_def by blast+
  have intD: "integrable Jt.bracket_energy (\<lambda>z. (ito_step 0 ?psD ?JD (fst z) (snd z))^2)"
    using Jt.ito_elementary_terminal_isometry(5)[OF partD(1) partD(2) partD(3)] .
  have mD: "(\<lambda>z. (ito_step 0 ?psD ?JD (fst z) (snd z))^2) \<in> borel_measurable Jt.bracket_energy"
    by (rule borel_measurable_integrable[OF intD])
  have enD: "integral\<^sup>L Jt.bracket_energy (\<lambda>z. (ito_step 0 ?psD ?JD (fst z) (snd z))^2) =
      enn2real (ito_grid_energy M (\<lambda>t _. t) 0 ?psD ?JD)"
    by (subst integral_eq_nn_integral[OF mD])
      (simp, simp only: Jt.ito_step_energy_eq_grid_energy[OF order_refl partD(1) partD(2)])
  have valD: "ito_grid_energy M (\<lambda>t _. t) 0 ?psD ?JD = ennreal 18 + ennreal (1/2)"
    by (simp add: psD D_def nn_integral_const emeasure_space_1)
  have hbD: "(18::real) + 1/2 = 37/2" by linarith
  have hsumD: "ennreal ((18::real) + 1/2) = ennreal 18 + ennreal (1/2)"
    by (rule ennreal_plus; linarith)
  have enD37: "ito_grid_energy M (\<lambda>t _. t) 0 ?psD ?JD = ennreal (37/2)"
    using valD hsumD hbD by metis
  have brD: "integral\<^sup>L Jt.bracket_energy (\<lambda>z. (ito_step 0 [2,3] D (fst z) (snd z))^2) =
      integral\<^sup>L Jt.bracket_energy (\<lambda>z. (ito_step 0 ?psD ?JD (fst z) (snd z))^2)"
  proof (rule Bochner_Integration.integral_cong)
    show "Jt.bracket_energy = Jt.bracket_energy" by (rule refl)
    fix z assume z: "z \<in> space Jt.bracket_energy"
    have zc: "z \<in> {0<..(5/2::real)} \<times> space M" using z by (simp add: Jt.space_bracket_energy)
    have cc: "ito_step 0 ?psD ?JD (fst z) (snd z) = ito_step 0 [2,3] D (fst z) (snd z)"
      using cutD(3)[OF zc] by (simp only: split_beta)
    show "(ito_step 0 [2,3] D (fst z) (snd z))^2 = (ito_step 0 ?psD ?JD (fst z) (snd z))^2"
      using cc by simp
  qed
  have hd2: "(0::real) \<le> 37/2" by linarith
  have val37: "integral\<^sup>L Jt.bracket_energy (\<lambda>z. (ito_step 0 [2,3] D (fst z) (snd z))^2) = 37/2"
    using brD enD enD37 hd2 by simp

  have HC: "(\<lambda>z :: real \<times> 'a. ito_step 0 [1,3] C (fst z) (snd z)) \<in> ito_L2_space (I3.bracket_energy)"
    using I3.ito_energy_grid_L2(1)[OF gC, unfolded case_prod_unfold] .
  have HD: "(\<lambda>z :: real \<times> 'a. ito_step 0 [2,3] D (fst z) (snd z)) \<in> ito_L2_space (J3.bracket_energy)"
    using J3.ito_energy_grid_L2(1)[OF gD, unfolded case_prod_unfold] .
  have UC: "ito_grid_sum (X i) 0 [1,3] C (5/2) \<in>
      It.ito_integral_at (\<lambda>z :: real \<times> 'a. ito_step 0 [1,3] C (fst z) (snd z)) (5/2)"
    using I3.ito_grid_sum_fixed_time_class[OF lo hi gC, unfolded case_prod_unfold] .
  have VD: "ito_grid_sum (X j) 0 [2,3] D (5/2) \<in>
      Jt.ito_integral_at (\<lambda>z :: real \<times> 'a. ito_step 0 [2,3] D (fst z) (snd z)) (5/2)"
    using J3.ito_grid_sum_fixed_time_class[OF lo hi gD, unfolded case_prod_unfold] .

  show "expectation (\<lambda>w. ito_grid_sum (X i) 0 [1,3] C (5/2) w *
      ito_grid_sum (X j) 0 [2,3] D (5/2) w) = 0"
    by (rule orthogonal.ito_integral_at_distinct_drivers_orthogonal(2)
      [OF ij three t3 HC HD UC VD])
  have e3: "expectation (\<lambda>w. (ito_grid_sum (X i) 0 [1,3] C (5/2) w +
      ito_grid_sum (X j) 0 [2,3] D (5/2) w)^2) =
      integral\<^sup>L It.bracket_energy (\<lambda>z. (ito_step 0 [1,3] C (fst z) (snd z))^2) +
      integral\<^sup>L Jt.bracket_energy (\<lambda>z. (ito_step 0 [2,3] D (fst z) (snd z))^2)"
    by (rule orthogonal.ito_integral_at_distinct_drivers_orthogonal(3)
      [OF ij three t3 HC HD UC VD])
  show "expectation (\<lambda>w. (ito_grid_sum (X i) 0 [1,3] C (5/2) w +
      ito_grid_sum (X j) 0 [2,3] D (5/2) w)^2) = 24"
    using e3 val11 val37 by linarith
qed

end

context ito_orthogonal_drivers
begin

lemma ito_distinct_drivers_zero_horizon_example:
  fixes H G :: "real \<times> 'a \<Rightarrow> real"
  assumes ij: "i \<noteq> j"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) 0)"
    and G: "G \<in> ito_L2_space (ito_horizon.bracket_energy M F (A j) 0)"
  shows "\<exists>J K. progressive_process M F 0 J \<and> progressive_process M F 0 K \<and>
      (\<forall>t w. 0 \<le> t \<longrightarrow> J t w = 0) \<and> (\<forall>t w. 0 \<le> t \<longrightarrow> K t w = 0) \<and>
      (\<forall>t. t \<in> {0..0} \<longrightarrow> J t \<in> ito_horizon.ito_integral_at M F (X i) (A i) H t) \<and>
      (\<forall>t. t \<in> {0..0} \<longrightarrow> K t \<in> ito_horizon.ito_integral_at M F (X j) (A j) G t) \<and>
      martingale M F 0 (\<lambda>t w. J t w * K t w)"
    and "\<And>U V. U \<in> ito_horizon.ito_integral_at M F (X i) (A i) H 0 \<Longrightarrow>
        V \<in> ito_horizon.ito_integral_at M F (X j) (A j) G 0 \<Longrightarrow>
        U \<in> ito_L2_space M \<and> V \<in> ito_L2_space M \<and>
        (AE w in M. U w = 0) \<and> (AE w in M. V w = 0) \<and>
        integrable M (\<lambda>w. U w * V w) \<and> expectation (\<lambda>w. U w * V w) = 0 \<and>
        expectation (\<lambda>w. (U w + V w)^2) =
          integral\<^sup>L (ito_horizon.bracket_energy M F (A i) 0) (\<lambda>z. (H z)^2) +
          integral\<^sup>L (ito_horizon.bracket_energy M F (A j) 0) (\<lambda>z. (G z)^2)"
proof -
  interpret I: ito_horizon M F "X i" "A i" 0
    by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro) simp
  interpret L: ito_horizon M F "X j" "A j" 0
    by (intro ito_horizon.intro[OF driver[of j]] ito_horizon_axioms.intro) simp
  have le0: "(0::real) \<le> 0" by simp
  obtain J where J: "J 0 = 0" "\<And>t. 0 \<le> t \<Longrightarrow> J t = J 0"
      "progressive_process M F 0 J" "adapted F J borel"
      "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
      "\<And>t. t \<in> {0..0} \<Longrightarrow> J t \<in> I.ito_integral_at H t"
      "martingale M F 0 J"
    by (rule I.ito_integral_process_progressive_exists[OF H]) blast
  obtain K where K: "K 0 = 0" "\<And>t. 0 \<le> t \<Longrightarrow> K t = K 0"
      "progressive_process M F 0 K" "adapted F K borel"
      "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
      "\<And>t. t \<in> {0..0} \<Longrightarrow> K t \<in> L.ito_integral_at G t"
      "martingale M F 0 K"
    by (rule L.ito_integral_process_progressive_exists[OF G]) blast
  have zJ: "J t = 0" if t: "0 \<le> t" for t
    using J(2)[OF t] J(1) by simp
  have zK: "K t = 0" if t: "0 \<le> t" for t
    using K(2)[OF t] K(1) by simp
  have zJp: "J t w = 0" if t: "0 \<le> t" for t w
    using zJ[OF t] by simp
  have zKp: "K t w = 0" if t: "0 \<le> t" for t w
    using zK[OF t] by simp
  have mJK: "martingale M F 0 (\<lambda>t w. J t w * K t w)"
    by (rule ito_integral_process_distinct_drivers_product_martingale
      [OF ij le0 H G J(4) J(2) J(6) K(4) K(2) K(6)])

  have p1: "progressive_process M F 0 J" by (rule J(3))
  have p2: "progressive_process M F 0 K" by (rule K(3))
  have p3: "\<forall>t w. 0 \<le> t \<longrightarrow> J t w = 0" by (intro allI impI, rule zJp)
  have p4: "\<forall>t w. 0 \<le> t \<longrightarrow> K t w = 0" by (intro allI impI, rule zKp)
  have p5: "\<forall>t. t \<in> {0..0} \<longrightarrow> J t \<in> ito_horizon.ito_integral_at M F (X i) (A i) H t"
    by (intro allI impI, rule J(6))
  have p6: "\<forall>t. t \<in> {0..0} \<longrightarrow> K t \<in> ito_horizon.ito_integral_at M F (X j) (A j) G t"
    by (intro allI impI, rule K(6))
  show "\<exists>J K. progressive_process M F 0 J \<and> progressive_process M F 0 K \<and>
      (\<forall>t w. 0 \<le> t \<longrightarrow> J t w = 0) \<and> (\<forall>t w. 0 \<le> t \<longrightarrow> K t w = 0) \<and>
      (\<forall>t. t \<in> {0..0} \<longrightarrow> J t \<in> ito_horizon.ito_integral_at M F (X i) (A i) H t) \<and>
      (\<forall>t. t \<in> {0..0} \<longrightarrow> K t \<in> ito_horizon.ito_integral_at M F (X j) (A j) G t) \<and>
      martingale M F 0 (\<lambda>t w. J t w * K t w)"
    by (intro exI[of _ J] exI[of _ K] conjI p1 p2 p3 p4 p5 p6 mJK)

  show "\<And>U V. U \<in> ito_horizon.ito_integral_at M F (X i) (A i) H 0 \<Longrightarrow>
      V \<in> ito_horizon.ito_integral_at M F (X j) (A j) G 0 \<Longrightarrow>
      U \<in> ito_L2_space M \<and> V \<in> ito_L2_space M \<and>
      (AE w in M. U w = 0) \<and> (AE w in M. V w = 0) \<and>
      integrable M (\<lambda>w. U w * V w) \<and> expectation (\<lambda>w. U w * V w) = 0 \<and>
      expectation (\<lambda>w. (U w + V w)^2) =
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) 0) (\<lambda>z. (H z)^2) +
        integral\<^sup>L (ito_horizon.bracket_energy M F (A j) 0) (\<lambda>z. (G z)^2)"
  proof -
    fix U V
    assume U: "U \<in> ito_horizon.ito_integral_at M F (X i) (A i) H 0"
      and V: "V \<in> ito_horizon.ito_integral_at M F (X j) (A j) G 0"
    have z: "(0::real) = 0" by simp
    have clsU: "I.ito_integral_at H 0 = ito_L2_class M 0"
      using I.ito_terminal_integral_zero_horizon[OF z H] .
    have clsV: "L.ito_integral_at G 0 = ito_L2_class M 0"
      using L.ito_terminal_integral_zero_horizon[OF z G] .
    have inU: "U \<in> ito_L2_space M" using U clsU by (simp add: ito_L2_class_def)
    have aeU: "AE w in M. U w = 0" using U clsU by (simp add: ito_L2_class_def)
    have inV: "V \<in> ito_L2_space M" using V clsV by (simp add: ito_L2_class_def)
    have aeV: "AE w in M. V w = 0" using V clsV by (simp add: ito_L2_class_def)
    have intUV: "integrable M (\<lambda>w. U w * V w)"
      by (rule ito_integral_at_distinct_drivers_orthogonal(1)[OF ij le0 _ H G U V], simp)
    have eUV: "expectation (\<lambda>w. U w * V w) = 0"
      by (rule ito_integral_at_distinct_drivers_orthogonal(2)[OF ij le0 _ H G U V], simp)
    have eSq: "expectation (\<lambda>w. (U w + V w)^2) =
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) 0) (\<lambda>z. (H z)^2) +
        integral\<^sup>L (ito_horizon.bracket_energy M F (A j) 0) (\<lambda>z. (G z)^2)"
      by (rule ito_integral_at_distinct_drivers_orthogonal(3)[OF ij le0 _ H G U V], simp)
    show "U \<in> ito_L2_space M \<and> V \<in> ito_L2_space M \<and>
        (AE w in M. U w = 0) \<and> (AE w in M. V w = 0) \<and>
        integrable M (\<lambda>w. U w * V w) \<and> expectation (\<lambda>w. U w * V w) = 0 \<and>
        expectation (\<lambda>w. (U w + V w)^2) =
          integral\<^sup>L (ito_horizon.bracket_energy M F (A i) 0) (\<lambda>z. (H z)^2) +
          integral\<^sup>L (ito_horizon.bracket_energy M F (A j) 0) (\<lambda>z. (G z)^2)"
      by (intro conjI inU inV aeU aeV intUV eUV eSq)
  qed

qed

end

text \<open>The common past can be stopped: the stopped drivers of an orthogonal
  family are again orthogonal, their centred versions as well, and a local
  integral stage can be shrunk from a dominating clock to an exhausting one.\<close>

lemma (in filtered_probability_space) martingale_F0_weighted_driver:
  fixes X A :: "real \<Rightarrow> 'a \<Rightarrow> real" and h :: "'a \<Rightarrow> real"
  assumes D: "ito_driver M F X A"
    and hF: "h \<in> borel_measurable (F 0)"
    and hs: "integrable M (\<lambda>w. (h w)^2)"
  shows "martingale M F 0 (\<lambda>t w. h w * X t w)"
proof -
  interpret Di: ito_driver M F X A by (rule D)
  interpret Mi: martingale M F 0 X by (rule Di.X_martingale)
  let ?V = "\<lambda>t w. h w * X t w"
  have zero: "0 \<le> (0::real)" by simp
  have hm: "h \<in> borel_measurable M" by (rule measurable_F_imp_M[OF hF])
  have hconst: "adapted F (\<lambda>_ w. h w) borel"
  proof (unfold adapted_def adapted_on_def, intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then show "h \<in> borel_measurable (F t)" using measurable_F_mono[OF _ hF] by simp
  qed
  have adX: "adapted F X borel"
    using adapted_iff_afp_adapted_process[THEN iffD2, OF Mi.adapted_process_axioms] .
  have ad: "adapted F ?V borel" using hconst adX by (rule adapted_real_mult)
  have Vi: "integrable M (?V t)" if t: "0 \<le> t" for t
    by (rule integrable_real_product_of_squares
        [OF hm Mi.random_variable[OF t] hs Di.X_square_integrable[OF t]])
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF ad] Vi])
    fix E s t assume s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    have EM: "E \<in> sets M" using E subalgebra_F[of s] by (auto simp: subalgebra_def)
    let ?g = "\<lambda>w. indicator E w * h w"
    have g: "?g \<in> borel_measurable (F s)"
      by (intro borel_measurable_times borel_measurable_indicator E measurable_F_mono[OF s hF])
    have seti: "set_integrable M E (?V r)" if "0 \<le> r" for r
      unfolding set_integrable_def by (rule integrable_mult_indicator[OF EM Vi[OF that]])
    have diff: "?g w * (X t w - X s w) = indicator E w *\<^sub>R (?V t w - ?V s w)" for w
      by (simp add: algebra_simps)
    have "integrable M (\<lambda>w. ?g w * (X t w - X s w))"
      unfolding diff using set_integral_diff(1)[OF seti[OF t] seti[OF s]] by (simp only: set_integrable_def)
    from Di.weighted_increment_zero(2)[OF s st g this] show
      "set_lebesgue_integral M E (?V s) = set_lebesgue_integral M E (?V t)"
      unfolding diff using set_integral_diff(2)[OF seti[OF t] seti[OF s]]
      by (simp add: set_lebesgue_integral_def)
  qed
qed

lemma (in filtered_probability_space) ito_driver_centered_product_martingale:
  fixes X A Y B :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "ito_driver M F X A" and Y: "ito_driver M F Y B"
    and prod: "martingale M F 0 (\<lambda>t w. X t w * Y t w)"
  shows "martingale M F 0 (\<lambda>t w. (X t w - X 0 w) * (Y t w - Y 0 w))"
proof -
  interpret Xi: ito_driver M F X A by (rule X)
  interpret Yi: ito_driver M F Y B by (rule Y)
  interpret XM: martingale M F 0 X by (rule Xi.X_martingale)
  interpret YM: martingale M F 0 Y by (rule Yi.X_martingale)
  have zero: "0 \<le> (0::real)" by simp
  have X0: "X 0 \<in> borel_measurable (F 0)" using XM.adapted[OF zero] .
  have Y0: "Y 0 \<in> borel_measurable (F 0)" using YM.adapted[OF zero] .
  have X0s: "integrable M (\<lambda>w. (X 0 w)^2)" by (rule Xi.X_square_integrable[OF zero])
  have Y0s: "integrable M (\<lambda>w. (Y 0 w)^2)" by (rule Yi.X_square_integrable[OF zero])
  have mX0Y: "martingale M F 0 (\<lambda>t w. X 0 w * Y t w)"
    by (rule martingale_F0_weighted_driver[OF Y X0 X0s])
  have mY0X: "martingale M F 0 (\<lambda>t w. Y 0 w * X t w)"
    by (rule martingale_F0_weighted_driver[OF X Y0 Y0s])
  have mXY0: "martingale M F 0 (\<lambda>t w. X t w * Y 0 w)"
    using mY0X by (simp add: mult.commute)
  have X0Y0: "(\<lambda>w. X 0 w * Y 0 w) \<in> borel_measurable (F 0)"
    using X0 Y0 by (rule borel_measurable_times)
  have iX0Y0: "integrable M (\<lambda>w. X 0 w * Y 0 w)"
    by (rule integrable_real_product_of_squares
        [OF measurable_F_imp_M[OF X0] measurable_F_imp_M[OF Y0] X0s Y0s])
  have mX0Y0: "martingale M F 0 (\<lambda>t w. X 0 w * Y 0 w)"
  proof (intro afp.martingale_const_fun)
    show "integrable M (\<lambda>w. X 0 w * Y 0 w)" by (rule iX0Y0)
    show "(\<lambda>w. X 0 w * Y 0 w) \<in> borel_measurable (F 0)" by (rule X0Y0)
  qed
  have id: "(X t w - X 0 w) * (Y t w - Y 0 w) =
      ((X t w * Y t w - X 0 w * Y t w) - X t w * Y 0 w) + X 0 w * Y 0 w" for t w
    by (simp add: algebra_simps)
  show ?thesis
    using martingale.add[OF martingale.diff[OF martingale.diff[OF prod mX0Y] mXY0] mX0Y0]
    by (simp only: id)
qed

lemma (in filtered_probability_space) martingale_ito_stop_product_versions:
  fixes X Y U V :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>"
    and prod: "martingale M F 0 (\<lambda>t w. X t w * Y t w)"
    and cont: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
      "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and ad: "adapted F U borel" "adapted F V borel"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> V t w = Y (ito_stop \<tau> t w) w"
  shows "martingale M F 0 (\<lambda>t w. U t w * V t w)"
proof -
  have cprod: "AE w in M. continuous_on {0..} (\<lambda>t. X t w * Y t w)"
    using cont by eventually_elim (auto intro!: continuous_on_mult)
  obtain Z where Z: "martingale M F 0 (\<lambda>t w. Z (ito_stop \<tau> t w) w)"
    and Zc: "AE w in M. \<forall>t\<ge>0. Z (ito_stop \<tau> t w) w = X (ito_stop \<tau> t w) w * Y (ito_stop \<tau> t w) w"
    by (rule martingale_ito_stop_predictable_version[OF stop prod cprod]) blast
  have adP: "adapted F (\<lambda>t w. U t w * V t w) borel" using ad by (rule adapted_real_mult)
  show ?thesis
  proof (rule martingale_fixed_time_AE_cong[OF Z adP])
    fix t :: real assume t: "0 \<le> t"
    show "AE w in M. Z (ito_stop \<tau> t w) w = U t w * V t w"
      using Zc eq by eventually_elim (use t in auto)
  qed
qed

lemma (in ito_orthogonal_drivers) ito_orthogonal_drivers_stopped:
  assumes stop: "ito_stopping_time M F \<tau>"
  obtains U B where
    "ito_orthogonal_drivers M F U B"
    "ito_orthogonal_drivers M F (\<lambda>i t w. U i t w - U i 0 w) B"
    "\<And>i. AE w in M. \<forall>t\<ge>0.
      U i t w = X i (ito_stop \<tau> t w) w \<and> B i t w = A i (ito_stop \<tau> t w) w"
proof -
  have ex: "\<forall>i. \<exists>P. ito_driver M F (fst P) (snd P) \<and>
      (AE w in M. \<forall>t\<ge>0. fst P t w = X i (ito_stop \<tau> t w) w \<and> snd P t w = A i (ito_stop \<tau> t w) w)"
  proof (intro allI)
    fix i
    interpret Di: ito_driver M F "X i" "A i" by (rule driver)
    show "\<exists>P. ito_driver M F (fst P) (snd P) \<and>
        (AE w in M. \<forall>t\<ge>0. fst P t w = X i (ito_stop \<tau> t w) w \<and> snd P t w = A i (ito_stop \<tau> t w) w)"
    proof (rule Di.ito_stopped_driver[OF stop])
      fix U B assume U: "ito_driver M F U B"
        and agr: "AE w in M. \<forall>t\<ge>0. U t w = X i (ito_stop \<tau> t w) w \<and> B t w = A i (ito_stop \<tau> t w) w"
      show "\<exists>P. ito_driver M F (fst P) (snd P) \<and>
          (AE w in M. \<forall>t\<ge>0. fst P t w = X i (ito_stop \<tau> t w) w \<and> snd P t w = A i (ito_stop \<tau> t w) w)"
        by (rule exI[where x="(U, B)"]) (simp add: U agr)
    qed
  qed
  from choice[OF ex] obtain P where P: "\<And>i. ito_driver M F (fst (P i)) (snd (P i)) \<and>
      (AE w in M. \<forall>t\<ge>0. fst (P i) t w = X i (ito_stop \<tau> t w) w \<and> snd (P i) t w = A i (ito_stop \<tau> t w) w)"
    by blast
  define U where "U = (\<lambda>i. fst (P i))"
  define B where "B = (\<lambda>i. snd (P i))"
  have drvU: "\<And>i. ito_driver M F (U i) (B i)" using P unfolding U_def B_def by blast
  have agr: "\<And>i. AE w in M. \<forall>t\<ge>0.
      U i t w = X i (ito_stop \<tau> t w) w \<and> B i t w = A i (ito_stop \<tau> t w) w"
    using P unfolding U_def B_def by blast
  have prodU: "\<And>i j. i \<noteq> j \<Longrightarrow> martingale M F 0 (\<lambda>t w. U i t w * U j t w)"
  proof -
    fix i j :: 'i assume ij: "i \<noteq> j"
    interpret Oi: ito_driver M F "X i" "A i" by (rule driver)
    interpret Oj: ito_driver M F "X j" "A j" by (rule driver)
    interpret Di: ito_driver M F "U i" "B i" by (rule drvU)
    interpret Dj: ito_driver M F "U j" "B j" by (rule drvU)
    interpret Mi: martingale M F 0 "U i" by (rule Di.X_martingale)
    interpret Mj: martingale M F 0 "U j" by (rule Dj.X_martingale)
    have adi: "adapted F (U i) borel"
      using adapted_iff_afp_adapted_process[THEN iffD2, OF Mi.adapted_process_axioms] .
    have adj: "adapted F (U j) borel"
      using adapted_iff_afp_adapted_process[THEN iffD2, OF Mj.adapted_process_axioms] .
    have eq: "AE w in M. \<forall>t\<ge>0.
        U i t w = X i (ito_stop \<tau> t w) w \<and> U j t w = X j (ito_stop \<tau> t w) w"
      using agr[of i] agr[of j] by eventually_elim auto
    show "martingale M F 0 (\<lambda>t w. U i t w * U j t w)"
      by (rule martingale_ito_stop_product_versions
          [OF stop orthogonal[OF ij] Oi.X_continuous Oj.X_continuous adi adj eq])
  qed
  have orthU: "ito_orthogonal_drivers M F U B"
    by (intro ito_orthogonal_drivers.intro filtered_probability_space_axioms
        ito_orthogonal_drivers_axioms.intro drvU prodU)
  have drvC: "\<And>i. ito_driver M F (\<lambda>t w. U i t w - U i 0 w) (B i)"
  proof -
    fix i
    interpret Di: ito_driver M F "U i" "B i" by (rule drvU)
    show "ito_driver M F (\<lambda>t w. U i t w - U i 0 w) (B i)" by (rule Di.ito_driver_centered)
  qed
  have prodC: "\<And>i j. i \<noteq> j \<Longrightarrow>
      martingale M F 0 (\<lambda>t w. (U i t w - U i 0 w) * (U j t w - U j 0 w))"
  proof -
    fix i j :: 'i assume ij: "i \<noteq> j"
    show "martingale M F 0 (\<lambda>t w. (U i t w - U i 0 w) * (U j t w - U j 0 w))"
      by (rule ito_driver_centered_product_martingale[OF drvU[of i] drvU[of j] prodU[OF ij]])
  qed
  have orthC: "ito_orthogonal_drivers M F (\<lambda>i t w. U i t w - U i 0 w) B"
    by (intro ito_orthogonal_drivers.intro filtered_probability_space_axioms
        ito_orthogonal_drivers_axioms.intro drvC prodC)
  show ?thesis by (rule that[OF orthU orthC agr])
qed

lemma (in filtered_probability_space) local_ito_integral_stages_shrink:
  fixes X A H :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and a r :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
    and U B :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes st: "local_ito_integral_stages M F X A H a U B"
    and stop: "\<And>n. ito_stopping_time M F (r n)"
    and mono: "\<And>w. mono (\<lambda>n. r n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < r n w"
    and le: "\<And>n w. r n w \<le> a n w"
  obtains W D where "local_ito_integral_stages M F X A H r W D"
proof -
  note a = local_ito_integral_stagesD[OF st]
  let ?stage = "\<lambda>i (W, D). ito_driver M F W D \<and> (AE w in M. \<forall>t\<ge>0.
    W t w = U i (ito_stop (r i) t w) w \<and> D t w = B i (ito_stop (r i) t w) w)"
  have exists: "\<exists>p. ?stage i p" for i
    by (rule ito_driver.ito_stopped_driver[OF a(4) stop]) (intro exI[where x="(_, _)"], simp)
  have all_exists: "\<forall>i. \<exists>p. ?stage i p" by (intro allI exists)
  obtain p where p: "\<And>i. ?stage i (p i)" using choice[OF all_exists] by blast
  let ?W = "\<lambda>i. fst (p i)" and ?D = "\<lambda>i. snd (p i)"
  have driver: "\<And>i. ito_driver M F (?W i) (?D i)"
    and eq: "\<And>i. AE w in M. \<forall>t\<ge>0.
      ?W i t w = U i (ito_stop (r i) t w) w \<and> ?D i t w = B i (ito_stop (r i) t w) w"
    using p by (simp_all add: case_prod_unfold)
  have eq_a: "AE w in M. \<forall>i t. 0 \<le> t \<longrightarrow>
    ?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
  proof -
    have all: "AE w in M. \<forall>i. \<forall>t\<ge>0.
      ?W i t w = U i (ito_stop (r i) t w) w \<and> ?D i t w = B i (ito_stop (r i) t w) w"
      unfolding AE_all_countable by (intro allI eq)
    show ?thesis using all a(5)
    proof eventually_elim
      fix w assume e: "\<forall>i. \<forall>t\<ge>0.
          ?W i t w = U i (ito_stop (r i) t w) w \<and> ?D i t w = B i (ito_stop (r i) t w) w"
        and a': "\<forall>i t. 0 \<le> t \<longrightarrow>
          U i t w = X (ito_stop (a i) t w) w - X 0 w \<and> B i t w = A (ito_stop (a i) t w) w"
      show "\<forall>i t. 0 \<le> t \<longrightarrow>
        ?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
      proof (intro allI impI)
        fix i :: nat and t :: real assume t: "0 \<le> t"
        have compose: "ito_stop (a i) (ito_stop (r i) t w) w = ito_stop (r i) t w"
          by (rule ito_stop_compose_le) (simp add: le)
        show "?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
          using e[rule_format, of t i] a'[rule_format, of "ito_stop (r i) t w" i] t by (simp add: compose)
      qed
    qed
  qed
  have h2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (?D i) t)" if t: "0 \<le> t" for i t
  proof -
    interpret U: ito_horizon M F "U i" "B i" t
      by (intro ito_horizon.intro[OF a(4)] ito_horizon_axioms.intro t)
    show ?thesis by (rule U.stopped_bracket_energy_L2[OF stop driver _ a(6)[OF t]])
      (use eq[of i] in \<open>eventually_elim, blast\<close>)
  qed
  show ?thesis
  proof (rule that)
    show "local_ito_integral_stages M F X A H r ?W ?D"
      unfolding local_ito_integral_stages_def using stop mono exhaust driver eq_a h2 by blast
  qed
qed

text \<open>The local product: the two inputs are synchronised on a common stage
  clock, their sampled representatives multiply to a martingale, and the product
  of the two representatives has a raw local witness.\<close>

lemma (in filtered_probability_space) local_ito_integral_stages_synchronized:
  fixes X A H Y C G J K :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes contX: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and contY: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and J: "local_ito_integral_rep M F X A H J"
    and K: "local_ito_integral_rep M F Y C G K"
    and cross: "ito_raw_local_martingale_witness M F (\<lambda>t w. (X t w - X 0 w) * (Y t w - Y 0 w))"
  obtains r U B V D where
    "\<And>n::nat. ito_stopping_time M F (r n)"
    "\<And>w. mono (\<lambda>n. r n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < r n w"
    "local_ito_integral_stages M F X A H r U B"
    "local_ito_integral_stages M F Y C G r V D"
    "\<And>n::nat. martingale M F 0 (\<lambda>t w. U n t w * V n t w)"
proof -
  obtain a U\<^sub>0 B\<^sub>0 where stA: "local_ito_integral_stages M F X A H a U\<^sub>0 B\<^sub>0"
    using J unfolding local_ito_integral_rep_def by blast
  obtain b V\<^sub>0 D\<^sub>0 where stB: "local_ito_integral_stages M F Y C G b V\<^sub>0 D\<^sub>0"
    using K unfolding local_ito_integral_rep_def by blast
  obtain c P where cP1: "\<And>n::nat. ito_stopping_time M F (c n)"
    and cP2: "\<And>w. mono (\<lambda>n. c n w)"
    and cP3: "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < c n w"
    and cP4: "\<And>n::nat. martingale M F 0 (P n)"
    and cP5: "\<And>n::nat. AE w in M. \<forall>t\<ge>0.
      P n t w = (X (ito_stop (c n) t w) w - X 0 w) * (Y (ito_stop (c n) t w) w - Y 0 w)"
    by (rule ito_raw_local_martingale_witnessE[OF cross]) blast
  note aD = local_ito_integral_stagesD[OF stA]
  note bD = local_ito_integral_stagesD[OF stB]
  define r where "r = (\<lambda>n w. min (a n w) (min (b n w) (c n w)))"
  have stop: "ito_stopping_time M F (r n)" for n
    unfolding r_def by (rule ito_stopping_time_min[OF aD(1) ito_stopping_time_min[OF bD(1) cP1]])
  have inc: "mono (\<lambda>n. r n w)" for w
  proof (intro monoI)
    fix i j :: nat assume ij: "i \<le> j"
    have ai: "a i w \<le> a j w" by (rule monoD[OF aD(2) ij])
    have bi: "b i w \<le> b j w" by (rule monoD[OF bD(2) ij])
    have ci: "c i w \<le> c j w" by (rule monoD[OF cP2 ij])
    show "r i w \<le> r j w"
    proof (unfold r_def, rule min.mono[OF ai])
      show "min (b i w) (c i w) \<le> min (b j w) (c j w)" by (rule min.mono[OF bi ci])
    qed
  qed
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < r n w"
    using aD(3) bD(3) cP3
  proof eventually_elim
    fix w assume ae: "\<forall>t\<ge>0. \<exists>n. ennreal t < a n w"
      and be: "\<forall>t\<ge>0. \<exists>n. ennreal t < b n w"
      and ce: "\<forall>t\<ge>0. \<exists>n. ennreal t < c n w"
    show "\<forall>t\<ge>0. \<exists>n. ennreal t < r n w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain i j k where i: "ennreal t < a i w" and j: "ennreal t < b j w" and k: "ennreal t < c k w"
        using ae[rule_format, OF t] be[rule_format, OF t] ce[rule_format, OF t] by blast
      let ?m = "max i (max j k)"
      have am: "ennreal t < a ?m w" by (rule less_le_trans[OF i monoD[OF aD(2)]]) simp
      have bm: "ennreal t < b ?m w" by (rule less_le_trans[OF j monoD[OF bD(2)]]) simp
      have cm: "ennreal t < c ?m w" by (rule less_le_trans[OF k monoD[OF cP2]]) simp
      show "\<exists>n. ennreal t < r n w" unfolding r_def using am bm cm by (intro exI[of _ ?m]) simp
    qed
  qed
  have leA: "r n w \<le> a n w" for n w unfolding r_def by simp
  have leC: "r n w \<le> c n w" for n w
  proof -
    have 1: "min (a n w) (min (b n w) (c n w)) \<le> min (b n w) (c n w)" by (rule min.cobounded2)
    have 2: "min (b n w) (c n w) \<le> c n w" by (rule min.cobounded2)
    show ?thesis unfolding r_def using 1 2 by (rule order_trans)
  qed
  have leB: "r n w \<le> b n w" for n w
  proof -
    have 1: "min (a n w) (min (b n w) (c n w)) \<le> min (b n w) (c n w)" by (rule min.cobounded2)
    have 2: "min (b n w) (c n w) \<le> b n w" by (rule min.cobounded1)
    show ?thesis unfolding r_def using 1 2 by (rule order_trans)
  qed
  obtain U B where stgA: "local_ito_integral_stages M F X A H r U B"
    by (rule local_ito_integral_stages_shrink[OF stA stop inc ex leA]) blast
  obtain V D where stgB: "local_ito_integral_stages M F Y C G r V D"
    by (rule local_ito_integral_stages_shrink[OF stB stop inc ex leB]) blast
  note uD = local_ito_integral_stagesD[OF stgA]
  note vD = local_ito_integral_stagesD[OF stgB]
  have adU: "adapted F (U n) borel" for n
  proof -
    interpret Un: ito_driver M F "U n" "B n" by (rule uD(4))
    interpret Mn: martingale M F 0 "U n" by (rule Un.X_martingale)
    show ?thesis using adapted_iff_afp_adapted_process[THEN iffD2, OF Mn.adapted_process_axioms] .
  qed
  have adV: "adapted F (V n) borel" for n
  proof -
    interpret Vn: ito_driver M F "V n" "D n" by (rule vD(4))
    interpret Mn: martingale M F 0 "V n" by (rule Vn.X_martingale)
    show ?thesis using adapted_iff_afp_adapted_process[THEN iffD2, OF Mn.adapted_process_axioms] .
  qed
  have prod: "martingale M F 0 (\<lambda>t w. U n t w * V n t w)" for n
  proof -
    have contP: "AE w in M. continuous_on {0..} (\<lambda>t. P n t w)"
      using cP5[of n] contX contY
    proof eventually_elim
      fix w assume pag: "\<forall>t\<ge>0. P n t w =
          (X (ito_stop (c n) t w) w - X 0 w) * (Y (ito_stop (c n) t w) w - Y 0 w)"
        and xc: "continuous_on {0..} (\<lambda>t. X t w)"
        and yc: "continuous_on {0..} (\<lambda>t. Y t w)"
      have xcs: "continuous_on {0..} (\<lambda>t. X (ito_stop (c n) t w) w)"
        by (rule continuous_on_ito_stop[of X w "c n", OF xc])
      have ycs: "continuous_on {0..} (\<lambda>t. Y (ito_stop (c n) t w) w)"
        by (rule continuous_on_ito_stop[of Y w "c n", OF yc])
      have g: "continuous_on {0..} (\<lambda>t.
          (X (ito_stop (c n) t w) w - X 0 w) * (Y (ito_stop (c n) t w) w - Y 0 w))"
        using xcs ycs by (intro continuous_intros)
      show "continuous_on {0..} (\<lambda>t. P n t w)"
      proof (rule continuous_on_cong[where g="\<lambda>t.
          (X (ito_stop (c n) t w) w - X 0 w) * (Y (ito_stop (c n) t w) w - Y 0 w)", THEN iffD2, OF refl])
        show "\<And>x. x \<in> {0..} \<Longrightarrow> P n x w =
            (X (ito_stop (c n) x w) w - X 0 w) * (Y (ito_stop (c n) x w) w - Y 0 w)"
          using pag by auto
        show "continuous_on {0..} (\<lambda>t.
            (X (ito_stop (c n) t w) w - X 0 w) * (Y (ito_stop (c n) t w) w - Y 0 w))"
          by (rule g)
      qed
    qed
    obtain Z where Z: "martingale M F 0 (\<lambda>t w. Z (ito_stop (r n) t w) w)"
      and Zag: "AE w in M. \<forall>t\<ge>0. Z (ito_stop (r n) t w) w = P n (ito_stop (r n) t w) w"
      by (rule martingale_ito_stop_predictable_version[OF stop cP4[of n] contP]) blast
    have eqUV: "AE w in M. \<forall>t\<ge>0. Z (ito_stop (r n) t w) w = U n t w * V n t w"
      using Zag cP5[of n] uD(5) vD(5)
    proof eventually_elim
      fix w assume zag: "\<forall>t\<ge>0. Z (ito_stop (r n) t w) w = P n (ito_stop (r n) t w) w"
        and pag: "\<forall>t\<ge>0. P n t w =
          (X (ito_stop (c n) t w) w - X 0 w) * (Y (ito_stop (c n) t w) w - Y 0 w)"
        and uag: "\<forall>i t. 0 \<le> t \<longrightarrow>
          U i t w = X (ito_stop (r i) t w) w - X 0 w \<and> B i t w = A (ito_stop (r i) t w) w"
        and vag: "\<forall>i t. 0 \<le> t \<longrightarrow>
          V i t w = Y (ito_stop (r i) t w) w - Y 0 w \<and> D i t w = C (ito_stop (r i) t w) w"
      show "\<forall>t\<ge>0. Z (ito_stop (r n) t w) w = U n t w * V n t w"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        have compose: "ito_stop (c n) (ito_stop (r n) t w) w = ito_stop (r n) t w"
          by (rule ito_stop_compose_le) (rule leC)
        have step: "Z (ito_stop (r n) t w) w =
            (X (ito_stop (c n) (ito_stop (r n) t w) w) w - X 0 w) *
            (Y (ito_stop (c n) (ito_stop (r n) t w) w) w - Y 0 w)"
          using zag[rule_format, OF t] pag[rule_format, of "ito_stop (r n) t w"] by simp
        have un: "U n t w = X (ito_stop (r n) t w) w - X 0 w" using uag[rule_format, of t n] t by simp
        have vn: "V n t w = Y (ito_stop (r n) t w) w - Y 0 w" using vag[rule_format, of t n] t by simp
        show "Z (ito_stop (r n) t w) w = U n t w * V n t w" using step un vn compose by simp
      qed
    qed
    have adUV: "adapted F (\<lambda>t w. U n t w * V n t w) borel"
      by (rule adapted_real_mult[OF adU adV])
    show ?thesis
    proof (rule martingale_fixed_time_AE_cong[OF Z adUV])
      fix t :: real assume t: "0 \<le> t"
      show "AE w in M. Z (ito_stop (r n) t w) w = U n t w * V n t w"
        using eqUV by eventually_elim (use t in auto)
    qed
  qed
  show ?thesis by (rule that[OF stop inc ex stgA stgB prod])
qed


lemma (in filtered_probability_space) local_ito_integral_rep_stage_product_martingale:
  fixes X A H Y C G J K :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and r :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and U B V D :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes brA: "ito_bracket M F A" and brC: "ito_bracket M F C"
    and stop: "\<And>n::nat. ito_stopping_time M F (r n)"
    and J: "local_ito_integral_rep M F X A H J"
    and K: "local_ito_integral_rep M F Y C G K"
    and stgA: "local_ito_integral_stages M F X A H r U B"
    and stgB: "local_ito_integral_stages M F Y C G r V D"
    and prod: "\<And>n::nat. martingale M F 0 (\<lambda>t w. U n t w * V n t w)"
  shows "martingale M F 0 (\<lambda>t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)"
proof -
  note uD = local_ito_integral_stagesD[OF stgA]
  note vD = local_ito_integral_stagesD[OF stgB]
  have progJ: "progressive_process M F 0 J" and progK: "progressive_process M F 0 K"
    using J K unfolding local_ito_integral_rep_def by blast+
  have adP: "adapted F (\<lambda>t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w) borel"
    by (rule adapted_real_mult[OF progressive_ito_stop_adapted[OF stop progJ]
          progressive_ito_stop_adapted[OF stop progK]])
  have L2Jn: "(\<lambda>w. J (ito_stop (r n) t w) w) \<in> ito_L2_space M" if t: "0 \<le> t" for t
  proof -
    interpret HT: ito_horizon M F "U n" "B n" t
      by (intro ito_horizon.intro[OF uD(4)] ito_horizon_axioms.intro t)
    obtain Z where Z: "Z \<in> ito_L2_space M" and cls: "HT.ito_integral_at (case_prod H) t = ito_L2_class M Z"
      by (rule HT.ito_integral_at_class[OF t order_refl uD(6)[OF t]]) blast
    have "(\<lambda>w. J (ito_stop (r n) t w) w) \<in> HT.ito_integral_at (case_prod H) t"
      by (rule ito_bracket.local_ito_integral_rep_stopped(1)[OF brA J stgA t])
    then show ?thesis unfolding cls by (simp add: ito_L2_class_def)
  qed
  have L2Kn: "(\<lambda>w. K (ito_stop (r n) t w) w) \<in> ito_L2_space M" if t: "0 \<le> t" for t
  proof -
    interpret HT: ito_horizon M F "V n" "D n" t
      by (intro ito_horizon.intro[OF vD(4)] ito_horizon_axioms.intro t)
    obtain Z where Z: "Z \<in> ito_L2_space M" and cls: "HT.ito_integral_at (case_prod G) t = ito_L2_class M Z"
      by (rule HT.ito_integral_at_class[OF t order_refl vD(6)[OF t]]) blast
    have "(\<lambda>w. K (ito_stop (r n) t w) w) \<in> HT.ito_integral_at (case_prod G) t"
      by (rule ito_bracket.local_ito_integral_rep_stopped(1)[OF brC K stgB t])
    then show ?thesis unfolding cls by (simp add: ito_L2_class_def)
  qed
  have mJn: "(\<lambda>w. J (ito_stop (r n) t w) w) \<in> borel_measurable M" if t: "0 \<le> t" for t
    using L2Jn[OF t] unfolding ito_L2_space_iff by blast
  have mKn: "(\<lambda>w. K (ito_stop (r n) t w) w) \<in> borel_measurable M" if t: "0 \<le> t" for t
    using L2Kn[OF t] unfolding ito_L2_space_iff by blast
  have intP: "integrable M (\<lambda>w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)" if t: "0 \<le> t" for t
    using L2Jn[OF t] L2Kn[OF t] unfolding ito_L2_space_iff
    by (intro integrable_real_product_of_squares) blast+
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF adP] intP])
    fix E s t assume s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    have EM: "E \<in> sets M" using E subalgebra_F[of s] by (auto simp: subalgebra_def)
    interpret HTU: ito_horizon M F "U n" "B n" t
      by (intro ito_horizon.intro[OF uD(4)] ito_horizon_axioms.intro t)
    interpret HTV: ito_horizon M F "V n" "D n" t
      by (intro ito_horizon.intro[OF vD(4)] ito_horizon_axioms.intro t)
    obtain Ju where Ju: "adapted F Ju borel" "\<And>u. t \<le> u \<Longrightarrow> Ju u = Ju t"
        "AE w in M. continuous_on {0..} (\<lambda>u. Ju u w)"
        "\<And>u. u \<in> {0..t} \<Longrightarrow> Ju u \<in> ito_horizon.ito_integral_at M F (U n) (B n) (case_prod H) u"
      by (rule HTU.ito_integral_process_progressive_exists[OF uD(6)[OF t]]) blast
    obtain Jv where Jv: "adapted F Jv borel" "\<And>u. t \<le> u \<Longrightarrow> Jv u = Jv t"
        "AE w in M. continuous_on {0..} (\<lambda>u. Jv u w)"
        "\<And>u. u \<in> {0..t} \<Longrightarrow> Jv u \<in> ito_horizon.ito_integral_at M F (V n) (D n) (case_prod G) u"
      by (rule HTV.ito_integral_process_progressive_exists[OF vD(6)[OF t]]) blast
    have L2Ju: "Ju u \<in> ito_L2_space M" if u: "u \<in> {0..t}" for u
    proof -
      have u0: "0 \<le> u" and ut: "u \<le> t" using u by auto
      obtain Z where Z: "Z \<in> ito_L2_space M" and cls: "HTU.ito_integral_at (case_prod H) u = ito_L2_class M Z"
        by (rule HTU.ito_integral_at_class[OF u0 ut uD(6)[OF t]]) blast
      have "Ju u \<in> HTU.ito_integral_at (case_prod H) u" by (rule Ju(4)[OF u])
      then show ?thesis unfolding cls by (simp add: ito_L2_class_def)
    qed
    have L2Jv: "Jv u \<in> ito_L2_space M" if u: "u \<in> {0..t}" for u
    proof -
      have u0: "0 \<le> u" and ut: "u \<le> t" using u by auto
      obtain Z where Z: "Z \<in> ito_L2_space M" and cls: "HTV.ito_integral_at (case_prod G) u = ito_L2_class M Z"
        by (rule HTV.ito_integral_at_class[OF u0 ut vD(6)[OF t]]) blast
      have "Jv u \<in> HTV.ito_integral_at (case_prod G) u" by (rule Jv(4)[OF u])
      then show ?thesis unfolding cls by (simp add: ito_L2_class_def)
    qed
    have contJu: "AE w in M. continuous_on {0..t} (\<lambda>u. Ju u w)"
      using Ju(3) by eventually_elim (auto intro: continuous_on_subset)
    have contJv: "AE w in M. continuous_on {0..t} (\<lambda>u. Jv u w)"
      using Jv(3) by eventually_elim (auto intro: continuous_on_subset)
    have cmpU: "AE w in M. \<forall>u\<in>{0..t}. J (ito_stop (r n) u w) w = Ju u w"
      by (rule ito_bracket.local_ito_integral_rep_stopped_horizon[OF brA J stgA t Ju(4) contJu])
    have cmpV: "AE w in M. \<forall>u\<in>{0..t}. K (ito_stop (r n) u w) w = Jv u w"
      by (rule ito_bracket.local_ito_integral_rep_stopped_horizon[OF brC K stgB t Jv(4) contJv])
    have famDriver: "ito_driver M F (if k then U n else V n) (if k then B n else D n)" for k :: bool
      by (cases k) (simp_all add: uD(4) vD(4))
    have famOrth: "martingale M F 0
        (\<lambda>u w. (if k then U n else V n) u w * (if l then U n else V n) u w)" if kl: "k \<noteq> l"
      for k l :: bool
    proof -
      consider "k = True \<and> l = False" | "k = False \<and> l = True" using kl by (cases k; cases l) auto
      then show ?thesis
      proof cases
        case 1 then show ?thesis using prod[of n] by simp
      next
        case 2 then show ?thesis using prod[of n] by (simp add: mult.commute)
      qed
    qed
    have orth: "ito_orthogonal_drivers M F (\<lambda>k::bool. if k then U n else V n) (\<lambda>k. if k then B n else D n)"
      by (intro ito_orthogonal_drivers.intro filtered_probability_space_axioms
          ito_orthogonal_drivers_axioms.intro famDriver famOrth)
    interpret P: ito_orthogonal_drivers M F "\<lambda>k::bool. if k then U n else V n"
      "\<lambda>k. if k then B n else D n" by (rule orth)
    have frozen: "martingale M F 0 (\<lambda>u w. Ju u w * Jv u w)"
    proof (rule P.ito_integral_process_distinct_drivers_product_martingale)
      show "(True::bool) \<noteq> False" by simp
      show "0 \<le> t" by (rule t)
      show "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (if True then B n else D n) t)"
        by (simp add: uD(6)[OF t])
      show "case_prod G \<in> ito_L2_space (ito_horizon.bracket_energy M F (if False then B n else D n) t)"
        by (simp add: vD(6)[OF t])
      show "adapted F Ju borel" by (rule Ju(1))
      show "\<And>u. t \<le> u \<Longrightarrow> Ju u = Ju t" by (rule Ju(2))
      show "\<And>u. u \<in> {0..t} \<Longrightarrow> Ju u \<in> ito_horizon.ito_integral_at M F
          (if True then U n else V n) (if True then B n else D n) (case_prod H) u"
        by (simp add: Ju(4))
      show "adapted F Jv borel" by (rule Jv(1))
      show "\<And>u. t \<le> u \<Longrightarrow> Jv u = Jv t" by (rule Jv(2))
      show "\<And>u. u \<in> {0..t} \<Longrightarrow> Jv u \<in> ito_horizon.ito_integral_at M F
          (if False then U n else V n) (if False then B n else D n) (case_prod G) u"
        by (simp add: Jv(4))
    qed
    have ms: "(\<lambda>w. J (ito_stop (r n) s w) w * K (ito_stop (r n) s w) w) \<in> borel_measurable M"
      using mJn[OF s] mKn[OF s] by (intro borel_measurable_times)
    have smem: "s \<in> {0..t}" using s st by simp
    have tmem: "t \<in> {0..t}" using t by simp
    have mUs: "(\<lambda>w. Ju s w * Jv s w) \<in> borel_measurable M"
      using L2Ju[of s, OF smem] L2Jv[of s, OF smem] unfolding ito_L2_space_iff
      by (intro borel_measurable_times) blast+
    have mt: "(\<lambda>w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w) \<in> borel_measurable M"
      using mJn[OF t] mKn[OF t] by (intro borel_measurable_times)
    have mUt: "(\<lambda>w. Ju t w * Jv t w) \<in> borel_measurable M"
      using L2Ju[of t, OF tmem] L2Jv[of t, OF tmem] unfolding ito_L2_space_iff
      by (intro borel_measurable_times) blast+
    have e_s: "AE w in M. J (ito_stop (r n) s w) w * K (ito_stop (r n) s w) w = Ju s w * Jv s w"
      using cmpU cmpV by eventually_elim (use s st in auto)
    have e_t: "AE w in M. Ju t w * Jv t w = J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w"
      using cmpU cmpV by eventually_elim (use t in auto)
    have c1: "set_lebesgue_integral M E (\<lambda>w. J (ito_stop (r n) s w) w * K (ito_stop (r n) s w) w) =
        set_lebesgue_integral M E (\<lambda>w. Ju s w * Jv s w)"
      by (rule set_lebesgue_integral_cong_AE[OF EM ms mUs]) (use e_s in auto)
    have c2: "set_lebesgue_integral M E (\<lambda>w. Ju s w * Jv s w) =
        set_lebesgue_integral M E (\<lambda>w. Ju t w * Jv t w)"
      by (rule martingale.set_integral_eq[OF frozen E s st])
    have c3: "set_lebesgue_integral M E (\<lambda>w. Ju t w * Jv t w) =
        set_lebesgue_integral M E (\<lambda>w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)"
      by (rule set_lebesgue_integral_cong_AE[OF EM mUt mt]) (use e_t in auto)
    show "set_lebesgue_integral M E (\<lambda>w. J (ito_stop (r n) s w) w * K (ito_stop (r n) s w) w) =
        set_lebesgue_integral M E (\<lambda>w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)"
      using c1 c2 c3 by simp
  qed
qed


lemma (in filtered_probability_space) local_ito_integral_rep_product_martingale:
  fixes X A H Y C G J K :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes brA: "ito_bracket M F A" and brC: "ito_bracket M F C"
    and cont: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
      "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and J: "local_ito_integral_rep M F X A H J"
    and K: "local_ito_integral_rep M F Y C G K"
    and cross: "ito_raw_local_martingale_witness M F (\<lambda>t w. (X t w - X 0 w) * (Y t w - Y 0 w))"
  obtains r U B V D where
    "local_ito_integral_stages M F X A H r U B"
    "local_ito_integral_stages M F Y C G r V D"
    "\<And>n::nat. martingale M F 0
      (\<lambda>t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)"
    "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w * K t w)"
proof -
  obtain r U B V D where
    clock: "\<And>n::nat. ito_stopping_time M F (r n)"
      "\<And>w. mono (\<lambda>n. r n w)"
      "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < r n w"
    and stgA: "local_ito_integral_stages M F X A H r U B"
    and stgB: "local_ito_integral_stages M F Y C G r V D"
    and prod: "\<And>n::nat. martingale M F 0 (\<lambda>t w. U n t w * V n t w)"
    by (rule local_ito_integral_stages_synchronized[OF cont(1) cont(2) J K cross]) blast
  have mart: "\<And>n::nat. martingale M F 0
      (\<lambda>t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)"
    by (rule local_ito_integral_rep_stage_product_martingale
        [OF brA brC clock(1) J K stgA stgB prod])
  show ?thesis
  proof (rule that[OF stgA stgB mart])
    show "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w * K t w)"
      unfolding ito_raw_local_martingale_witness_def
    proof (intro exI[of _ r]
        exI[of _ "\<lambda>n t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w"] conjI)
      show "\<forall>n::nat. ito_stopping_time M F (r n)" by (intro allI clock(1))
      show "\<forall>w. mono (\<lambda>n. r n w)" by (intro allI clock(2))
      show "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < r n w" by (rule clock(3))
      show "\<forall>n::nat. martingale M F 0
          ((\<lambda>n t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w) n)"
        by (intro allI mart)
      show "\<forall>n::nat. AE w in M. \<forall>t\<ge>0.
          (\<lambda>n t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w) n t w =
          (\<lambda>t w. J t w * K t w) (ito_stop (r n) t w) w"
        by (intro allI AE_I2 allI impI) simp
    qed
  qed
qed

text \<open>Both signs of a pair of drivers share one bracket: the sum and the
  difference are drivers for the literal clock @{term "B + D"}, using the true
  product martingale as the only cross premise.\<close>

lemma (in filtered_probability_space) ito_driver_sum_diff_shared_bracket:
  fixes J K B D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes drvJ: "ito_driver M F J B" and drvK: "ito_driver M F K D"
    and prod: "martingale M F 0 (\<lambda>t w. J t w * K t w)"
  shows "ito_driver M F (\<lambda>t w. J t w + K t w) (\<lambda>t w. B t w + D t w)"
    and "ito_driver M F (\<lambda>t w. J t w - K t w) (\<lambda>t w. B t w + D t w)"
proof -
  interpret JD: ito_driver M F J B by (rule drvJ)
  interpret KD: ito_driver M F K D by (rule drvK)
  interpret MJ: martingale M F 0 J by (rule JD.X_martingale)
  interpret MK: martingale M F 0 K by (rule KD.X_martingale)
  let ?S = "\<lambda>t w. J t w + K t w"
  let ?R = "\<lambda>t w. J t w - K t w"
  let ?C = "\<lambda>t w. B t w + D t w"
  have L2J: "J t \<in> ito_L2_space M" if t: "0 \<le> t" for t
    by (simp only: ito_L2_space_iff JD.X_square_integrable[OF t] MJ.random_variable[OF t] conjI)
  have L2K: "K t \<in> ito_L2_space M" if t: "0 \<le> t" for t
    by (simp only: ito_L2_space_iff KD.X_square_integrable[OF t] MK.random_variable[OF t] conjI)
  have sqS: "integrable M (\<lambda>w. (?S t w)^2)" if t: "0 \<le> t" for t
    using spaceN_add[OF L2J[OF t] L2K[OF t]] by (simp add: ito_L2_space_iff plus_fun_def)
  have sqR: "integrable M (\<lambda>w. (?R t w)^2)" if t: "0 \<le> t" for t
    using spaceN_diff[OF L2J[OF t] L2K[OF t]] by (simp add: ito_L2_space_iff minus_fun_def)
  have contS: "AE w in M. continuous_on {0..} (\<lambda>t. ?S t w)"
    using JD.X_continuous KD.X_continuous by eventually_elim (auto intro: continuous_on_add)
  have contR: "AE w in M. continuous_on {0..} (\<lambda>t. ?R t w)"
    using JD.X_continuous KD.X_continuous by eventually_elim (auto intro: continuous_on_diff)
  have pred: "predictable_process M F 0 ?C"
    by (rule predictable_process.add_predictable[OF JD.A_predictable KD.A_predictable])
  have zeroC: "AE w in M. ?C 0 w = 0"
    using JD.A_paths KD.A_paths by eventually_elim simp
  have contC: "AE w in M. continuous_on {0..} (\<lambda>t. ?C t w)"
    using JD.A_paths KD.A_paths by eventually_elim (auto intro: continuous_on_add)
  have monoC: "AE w in M. \<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?C s w \<le> ?C t w"
    using JD.A_paths KD.A_paths by eventually_elim (auto intro: add_mono)
  have pathC: "AE w in M. ?C 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?C t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?C s w \<le> ?C t w)"
    using zeroC contC monoC by (simp only: AE_conj_iff)
  have intC: "integrable M (?C t)" if t: "0 \<le> t" for t
    by (rule Bochner_Integration.integrable_add[OF JD.A_integrable[OF t] KD.A_integrable[OF t]])
  have mS: "martingale M F 0 ?S"
    by (rule martingale.add[OF JD.X_martingale KD.X_martingale])
  have mR: "martingale M F 0 ?R"
    by (rule martingale.diff[OF JD.X_martingale KD.X_martingale])
  have squares: "martingale M F 0 (\<lambda>t w. ((J t w)^2 - B t w) + ((K t w)^2 - D t w))"
    by (rule martingale.add[OF JD.compensated_martingale KD.compensated_martingale])
  have cross: "martingale M F 0 (\<lambda>t w. 2 * (J t w * K t w))"
    by (rule martingale_scale[OF prod])
  have compS: "martingale M F 0 (\<lambda>t w. (?S t w)^2 - ?C t w)"
  proof -
    have eq: "(?S t w)^2 - ?C t w =
        ((J t w)^2 - B t w) + ((K t w)^2 - D t w) + 2 * (J t w * K t w)" for t w
      by (simp add: power2_eq_square algebra_simps)
    show ?thesis unfolding eq by (rule martingale.add[OF squares cross])
  qed
  have compR: "martingale M F 0 (\<lambda>t w. (?R t w)^2 - ?C t w)"
  proof -
    have eq: "(?R t w)^2 - ?C t w =
        ((J t w)^2 - B t w) + ((K t w)^2 - D t w) - 2 * (J t w * K t w)" for t w
      by (simp add: power2_eq_square algebra_simps)
    show ?thesis unfolding eq by (rule martingale.diff[OF squares cross])
  qed
  show "ito_driver M F ?S ?C"
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro
      mS sqS contS pred pathC intC compS)
  show "ito_driver M F ?R ?C"
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro
      mR sqR contR pred pathC intC compR)
qed

lemma (in filtered_probability_space) ito_cross_qvar_abs_sup_version:
  fixes J K :: "real \<Rightarrow> 'a \<Rightarrow> real" and T :: real
  assumes T: "0 \<le> T"
    and aJ: "adapted F J borel" and aK: "adapted F K borel"
    and cJ: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and cK: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
  obtains S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. S n \<in> borel_measurable M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
proof -
  let ?Z = "\<lambda>(_ :: real) (_ :: 'a). (0 :: real)"
  have Zm: "martingale M F 0 ?Z" by (rule afp.martingale_zero)
  have Zd: "ito_driver M F ?Z ?Z"
  proof (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro)
    show "predictable_process M F 0 ?Z" by (rule afp.predictable_process_const') simp
    show "martingale M F 0 (\<lambda>t w. (?Z t w)^2 - ?Z t w)" using Zm by simp
  qed (use Zm in auto)
  interpret H: ito_horizon M F ?Z ?Z T
    by (intro ito_horizon.intro[OF Zd] ito_horizon_axioms.intro T)
  show ?thesis
  proof (cases "T = 0")
    case True
    show ?thesis
    proof (rule that[of "\<lambda>_ _. 0"])
      show "AE w in M. \<forall>n. 0 = (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
        by (simp add: True H.ito_cross_qvar_def)
    qed simp_all
  next
    case False
    then have pos: "0 < T" using T by simp
    interpret G: horizon_sq_int_martingale M F ?Z T
      by (intro horizon_sq_int_martingale.intro[OF Zm]
          horizon_sq_int_martingale_axioms.intro pos prob_space_axioms) simp
    have qm: "ito_horizon.ito_cross_qvar J K T n t \<in> borel_measurable M" if t: "0 \<le> t" for n t
    proof -
      have pts: "0 \<le> min t (T * real k / 2^n)" for k :: nat using t T by simp
      have jm: "J (min t (T * real k / 2^n)) \<in> borel_measurable M" for k :: nat
        by (rule measurable_F_imp_M[OF adaptedD[OF aJ pts]])
      have km: "K (min t (T * real k / 2^n)) \<in> borel_measurable M" for k :: nat
        by (rule measurable_F_imp_M[OF adaptedD[OF aK pts]])
      show ?thesis unfolding H.ito_cross_qvar_def Let_def using jm km by measurable
    qed
    have qcont: "continuous_on {0..T} (\<lambda>t. ito_horizon.ito_cross_qvar J K T n t w)"
      if jc: "continuous_on {0..T} (\<lambda>t. J t w)"
      and kc: "continuous_on {0..T} (\<lambda>t. K t w)" for n w
    proof -
      have capJ: "continuous_on {0..T} (\<lambda>t. J (min t (T * real j / 2^n)) w)" for j :: nat
      proof -
        let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
        have "?c ` {0..T} \<subseteq> {0..T}" using T by auto
        then have "continuous_on (?c ` {0..T}) (\<lambda>t. J t w)"
          by (rule continuous_on_subset[OF jc])
        then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. J t w"]
          by (simp add: comp_def continuous_intros)
      qed
      have capK: "continuous_on {0..T} (\<lambda>t. K (min t (T * real j / 2^n)) w)" for j :: nat
      proof -
        let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
        have "?c ` {0..T} \<subseteq> {0..T}" using T by auto
        then have "continuous_on (?c ` {0..T}) (\<lambda>t. K t w)"
          by (rule continuous_on_subset[OF kc])
        then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. K t w"]
          by (simp add: comp_def continuous_intros)
      qed
      show ?thesis unfolding H.ito_cross_qvar_def Let_def
        by (intro continuous_intros capJ capK)
    qed
    let ?I = "{(l,k::nat). k \<le> 2^l}"
    let ?h = "\<lambda>n t w. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>"
    let ?S = "\<lambda>n w. enn2real (SUP (l,k)\<in>?I. ennreal (?h n (G.dy l k) w))"
    have dp: "G.dy l k \<in> {0..T}" if "k \<le> 2^l" for l k
      using G.dy_nonneg G.dy_le_u[OF that] by simp
    have Sm: "?S n \<in> borel_measurable M" for n
    proof (intro borel_measurable_enn2real borel_measurable_SUP)
      show "countable ?I" by simp
      fix z assume "z \<in> ?I"
      then obtain l k where z: "z = (l,k)" by (cases z) auto
      have t: "0 \<le> G.dy l k" by (rule G.dy_nonneg)
      show "(\<lambda>w. case z of (l,k) \<Rightarrow> ennreal (?h n (G.dy l k) w)) \<in> borel_measurable M"
        unfolding z case_prod_conv using qm[OF t] by measurable
    qed
    have S0: "0 \<le> ?S n w" for n w by simp
    have seq: "AE w in M. \<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
      using cJ cK
    proof eventually_elim
      fix w assume jc: "continuous_on {0..T} (\<lambda>t. J t w)"
        and kc: "continuous_on {0..T} (\<lambda>t. K t w)"
      show "\<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
      proof
        fix n
        have c: "continuous_on {0..T} (\<lambda>t. ?h n t w)"
          by (intro continuous_intros qcont[OF jc kc])
        have ne: "{0..T} \<noteq> {}" using T by simp
        from continuous_attains_sup[OF compact_Icc ne c]
        obtain t where t: "t \<in> {0..T}" and max: "\<And>u. u \<in> {0..T} \<Longrightarrow> ?h n u w \<le> ?h n t w" by blast
        let ?E = "SUP (l,k)\<in>?I. ennreal (?h n (G.dy l k) w)"
        have upper: "?E \<le> ennreal (?h n t w)" by (rule SUP_least) (auto intro: ennreal_leI max dp)
        let ?k = "\<lambda>l. nat \<lfloor>t * 2^l / T\<rfloor>"
        have idx: "?k l \<le> 2^l" for l using G.dy_floor_idx[of t l] t by simp
        have lim: "(\<lambda>l. ?h n (G.dy l (?k l)) w) \<longlonglongrightarrow> ?h n t w"
          using c t dp[OF idx] G.dy_floor_tendsto[of t]
          unfolding continuous_on_sequentially comp_def by simp
        have "ennreal (?h n (G.dy l (?k l)) w) \<le> ?E" for l
          by (rule SUP_upper2[where i="(l, ?k l)"]) (use idx in simp_all)
        then have "ennreal (?h n t w) \<le> ?E"
          by (intro LIMSEQ_le_const2[OF tendsto_ennrealI[OF lim]]) blast
        then have "?E = ennreal (?h n t w)" by (rule antisym[OF upper])
        moreover have "(SUP u\<in>{0..T}. ?h n u w) = ?h n t w"
          by (rule cSup_eq_maximum) (use t max in auto)
        ultimately show "?S n w = (SUP u\<in>{0..T}. ?h n u w)" by simp
      qed
    qed
    show ?thesis by (rule that[OF Sm S0 seq])
  qed
qed

lemma (in filtered_probability_space) ito_cross_qvar_zero_of_product_martingale:
  fixes J K B D :: "real \<Rightarrow> 'a \<Rightarrow> real" and T :: real
  assumes T: "0 \<le> T"
    and drvJ: "ito_driver M F J B" and drvK: "ito_driver M F K D"
    and prod: "martingale M F 0 (\<lambda>t w. J t w * K t w)"
  obtains S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. S n \<in> borel_measurable M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
    "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
proof -
  interpret JD: ito_driver M F J B by (rule drvJ)
  interpret KD: ito_driver M F K D by (rule drvK)
  interpret MJ: martingale M F 0 J by (rule JD.X_martingale)
  interpret MK: martingale M F 0 K by (rule KD.X_martingale)
  have adJ: "adapted F J borel"
    using adapted_iff_afp_adapted_process[THEN iffD2, OF MJ.adapted_process_axioms] .
  have adK: "adapted F K borel"
    using adapted_iff_afp_adapted_process[THEN iffD2, OF MK.adapted_process_axioms] .
  have cJ: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using JD.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have cK: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using KD.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  obtain S where Sm: "\<And>n. S n \<in> borel_measurable M" and S0: "\<And>n w. 0 \<le> S n w"
    and Ssup: "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
    by (rule ito_cross_qvar_abs_sup_version[OF T adJ adK cJ cK]) blast
  have sum_drv: "ito_driver M F (\<lambda>t w. J t w + K t w) (\<lambda>t w. B t w + D t w)"
    by (rule ito_driver_sum_diff_shared_bracket[OF drvJ drvK prod])
  have diff_drv: "ito_driver M F (\<lambda>t w. J t w - K t w) (\<lambda>t w. B t w + D t w)"
    by (rule ito_driver_sum_diff_shared_bracket(2)[OF drvJ drvK prod])
  interpret SP: ito_driver M F "\<lambda>t w. J t w + K t w" "\<lambda>t w. B t w + D t w" by (rule sum_drv)
  interpret SM: ito_driver M F "\<lambda>t w. J t w - K t w" "\<lambda>t w. B t w + D t w" by (rule diff_drv)
  interpret H: ito_horizon M F "\<lambda>t w. J t w + K t w" "\<lambda>t w. B t w + D t w" T
    by (intro ito_horizon.intro[OF sum_drv] ito_horizon_axioms.intro T)
  obtain Sp where Spm: "\<And>n. Sp n \<in> borel_measurable M" and Sp0: "\<And>n w. 0 \<le> Sp n w"
    and Spsup: "AE w in M. \<forall>n. Sp n w = (SUP t\<in>{0..T}.
      \<bar>capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w - (B t w + D t w)\<bar>)"
    and Sptail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < Sp n w}) \<longlonglongrightarrow> 0"
    by (rule SP.capped_dyadic_qvar_uniform_in_probability[OF T]) blast
  obtain Smx where Smxm: "\<And>n. Smx n \<in> borel_measurable M" and Smx0: "\<And>n w. 0 \<le> Smx n w"
    and Smxsup: "AE w in M. \<forall>n. Smx n w = (SUP t\<in>{0..T}.
      \<bar>capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w - (B t w + D t w)\<bar>)"
    and Smxtail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < Smx n w}) \<longlonglongrightarrow> 0"
    by (rule SM.capped_dyadic_qvar_uniform_in_probability[OF T]) blast
  have cSP: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w + K t w)"
    using SP.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have cSM: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w - K t w)"
    using SM.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have cC: "AE w in M. continuous_on {0..T} (\<lambda>t. B t w + D t w)"
    using SP.A_paths by eventually_elim (auto intro: continuous_on_subset)
  have bound: "AE w in M. \<forall>n. S n w \<le> (Sp n w + Smx n w) / 4"
    using Ssup Spsup Smxsup cSP cSM cC
  proof eventually_elim
    fix w
    assume se: "\<forall>n. S n w =
        (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
      and pe: "\<forall>n. Sp n w = (SUP t\<in>{0..T}.
        \<bar>capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w - (B t w + D t w)\<bar>)"
      and me: "\<forall>n. Smx n w = (SUP t\<in>{0..T}.
        \<bar>capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w - (B t w + D t w)\<bar>)"
      and sc: "continuous_on {0..T} (\<lambda>t. J t w + K t w)"
      and dc: "continuous_on {0..T} (\<lambda>t. J t w - K t w)"
      and bc: "continuous_on {0..T} (\<lambda>t. B t w + D t w)"
    have pbd: "\<bar>capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w - (B t w + D t w)\<bar>
        \<le> Sp n w" if t: "t \<in> {0..T}" for n t
      unfolding pe[rule_format]
      by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded
          compact_continuous_image compact_Icc continuous_intros
          capped_dyadic_qvar_continuous[where Y="\<lambda>s w. J s w + K s w" and w=w, OF T sc] bc)
    have mbd: "\<bar>capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w - (B t w + D t w)\<bar>
        \<le> Smx n w" if t: "t \<in> {0..T}" for n t
      unfolding me[rule_format]
      by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded
          compact_continuous_image compact_Icc continuous_intros
          capped_dyadic_qvar_continuous[where Y="\<lambda>s w. J s w - K s w" and w=w, OF T dc] bc)
    have point: "\<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar> \<le> (Sp n w + Smx n w) / 4"
      if t: "t \<in> {0..T}" for n t
    proof -
      have pol: "ito_horizon.ito_cross_qvar J K T n t w =
          (capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w -
           capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w) / 4"
        by (rule H.ito_cross_qvar_polarization)
      have tri: "\<bar>(a - b) / 4\<bar> \<le> (\<bar>a\<bar> + \<bar>b\<bar>) / 4" for a b :: real
        using abs_triangle_ineq4[of a b] by (simp add: abs_divide)
      have eq: "capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w -
          capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w =
          (capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w - (B t w + D t w)) -
          (capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w - (B t w + D t w))"
        by algebra
      have "\<bar>(capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w - (B t w + D t w) -
          (capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w - (B t w + D t w)))/4\<bar>
          \<le> (\<bar>capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w - (B t w + D t w)\<bar> +
            \<bar>capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w - (B t w + D t w)\<bar>)/4"
        by (rule tri)
      also have "\<dots> \<le> (Sp n w + Smx n w)/4"
        by (intro divide_right_mono add_mono pbd[OF t, of n] mbd[OF t, of n]) simp
      finally show ?thesis unfolding pol eq .
    qed
    show "\<forall>n. S n w \<le> (Sp n w + Smx n w) / 4"
    proof
      fix n
      have "(SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)
          \<le> (Sp n w + Smx n w) / 4"
        by (rule cSUP_least[OF _ point]) (use T in simp)
      then show "S n w \<le> (Sp n w + Smx n w) / 4" using se[rule_format, of n] by simp
    qed
  qed
  let ?E = "\<lambda>e n. {w\<in>space M. e < S n w}"
  let ?EP = "\<lambda>e n. {w\<in>space M. e < Sp n w}"
  let ?EM = "\<lambda>e n. {w\<in>space M. e < Smx n w}"
  have EPm: "?EP e n \<in> sets M" for e n using Spm by measurable
  have EMm: "?EM e n \<in> sets M" for e n using Smxm by measurable
  have sub: "AE w in M. w \<in> ?E e n \<longrightarrow> w \<in> ?EP (2*e) n \<union> ?EM (2*e) n" for e n
    using bound
  proof eventually_elim
    fix w assume b: "\<forall>n. S n w \<le> (Sp n w + Smx n w) / 4"
    show "w \<in> ?E e n \<longrightarrow> w \<in> ?EP (2*e) n \<union> ?EM (2*e) n"
    proof
      assume we: "w \<in> ?E e n"
      then have lt: "e < S n w" by simp
      have "2*e < Sp n w \<or> 2*e < Smx n w"
      proof (cases "2*e < Sp n w")
        case True then show ?thesis by simp
      next
        case False
        have sb: "4 * S n w \<le> Sp n w + Smx n w"
          using mult_left_mono[OF b[rule_format, of n], of 4] by simp
        have eb: "4 * e < 4 * S n w" by (rule mult_strict_left_mono[OF lt]) simp
        have sp: "Sp n w \<le> 2*e" using False by simp
        have "2*e < Smx n w" using sb eb sp by linarith
        then show ?thesis by simp
      qed
      then show "w \<in> ?EP (2*e) n \<union> ?EM (2*e) n" using we by auto
    qed
  qed
  have measure_bound: "measure M (?E e n) \<le>
      measure M (?EP (2*e) n) + measure M (?EM (2*e) n)" for e n
  proof -
    have "measure M (?E e n) \<le> measure M (?EP (2*e) n \<union> ?EM (2*e) n)"
      by (rule finite_measure_mono_AE[OF sub sets.Un[OF EPm EMm]])
    also have "\<dots> \<le> measure M (?EP (2*e) n) + measure M (?EM (2*e) n)"
      by (rule measure_subadditive[OF EPm EMm]) simp_all
    finally show ?thesis .
  qed
  have limit: "(\<lambda>n. measure M (?E e n)) \<longlonglongrightarrow> 0" if e: "0 < e" for e
  proof -
    have lp: "(\<lambda>n. measure M (?EP (2*e) n)) \<longlonglongrightarrow> 0" by (rule Sptail) (use e in simp)
    have lm: "(\<lambda>n. measure M (?EM (2*e) n)) \<longlonglongrightarrow> 0" by (rule Smxtail) (use e in simp)
    have ls: "(\<lambda>n. measure M (?EP (2*e) n) + measure M (?EM (2*e) n)) \<longlonglongrightarrow> 0"
      using tendsto_add[OF lp lm] by simp
    show ?thesis by (rule tendsto_sandwich[OF _ _ tendsto_const ls])
      (intro always_eventually allI measure_nonneg measure_bound)+
  qed
  show ?thesis by (rule that[OF Sm S0 Ssup])
    (use limit in blast)
qed

lemma (in ito_orthogonal_drivers) ito_integral_cross_qvar_zero_uniform_in_probability:
  fixes H G :: "real \<times> 'a \<Rightarrow> real"
  assumes ij: "i \<noteq> j" and T: "0 \<le> T"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and G: "G \<in> ito_L2_space (ito_horizon.bracket_energy M F (A j) T)"
    and J: "adapted F J borel" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at M F (X i) (A i) H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "adapted F K borel" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_horizon.ito_integral_at M F (X j) (A j) G t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
  obtains S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. S n \<in> borel_measurable M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
    "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
proof -
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro T)
  interpret L: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver[of j]] ito_horizon_axioms.intro T)
  have mJ: "martingale M F 0 J"
    by (rule I.ito_integral_process_martingale(1)[OF H J(1) J(2) J(3)])
  have mK: "martingale M F 0 K"
    by (rule L.ito_integral_process_martingale(1)[OF G K(1) K(2) K(3)])
  have sqJ: "integrable M (\<lambda>w. (J t w)^2)" if t: "0 \<le> t" for t
    using I.ito_integral_process_martingale(2)[OF H J(1) J(2) J(3) t]
    by (simp only: ito_L2_space_iff)
  have sqK: "integrable M (\<lambda>w. (K t w)^2)" if t: "0 \<le> t" for t
    using L.ito_integral_process_martingale(2)[OF G K(1) K(2) K(3) t]
    by (simp only: ito_L2_space_iff)
  have cJ: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    using J(4)
  proof eventually_elim
    fix w assume jc: "continuous_on {0..T} (\<lambda>t. J t w)"
    have fc: "continuous_on {0..} (\<lambda>t. J (min t T) w)"
    proof -
      let ?c = "\<lambda>t::real. min t T"
      have "?c ` {0..} \<subseteq> {0..T}" using T by auto
      then have "continuous_on (?c ` {0..}) (\<lambda>t. J t w)"
        by (rule continuous_on_subset[OF jc])
      then show ?thesis using continuous_on_compose[of "{0..}" ?c "\<lambda>t. J t w"]
        by (simp add: comp_def continuous_intros)
    qed
    have eq: "J t w = J (min t T) w" if "0 \<le> t" for t
    proof (cases "t \<le> T")
      case True then show ?thesis by simp
    next
      case False
      then have ht: "T \<le> t" by simp
      have mt: "min t T = T" using ht by (rule min.absorb2)
      show ?thesis unfolding mt by (simp only: J(2)[OF ht])
    qed
    show "continuous_on {0..} (\<lambda>t. J t w)"
      by (rule continuous_on_cong[THEN iffD2, OF refl _ fc]) (use eq in auto)
  qed
  have cK: "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    using K(4)
  proof eventually_elim
    fix w assume kc: "continuous_on {0..T} (\<lambda>t. K t w)"
    have fc: "continuous_on {0..} (\<lambda>t. K (min t T) w)"
    proof -
      let ?c = "\<lambda>t::real. min t T"
      have "?c ` {0..} \<subseteq> {0..T}" using T by auto
      then have "continuous_on (?c ` {0..}) (\<lambda>t. K t w)"
        by (rule continuous_on_subset[OF kc])
      then show ?thesis using continuous_on_compose[of "{0..}" ?c "\<lambda>t. K t w"]
        by (simp add: comp_def continuous_intros)
    qed
    have eq: "K t w = K (min t T) w" if "0 \<le> t" for t
    proof (cases "t \<le> T")
      case True then show ?thesis by simp
    next
      case False
      then have ht: "T \<le> t" by simp
      have mt: "min t T = T" using ht by (rule min.absorb2)
      show ?thesis unfolding mt by (simp only: K(2)[OF ht])
    qed
    show "continuous_on {0..} (\<lambda>t. K t w)"
      by (rule continuous_on_cong[THEN iffD2, OF refl _ fc]) (use eq in auto)
  qed
  obtain B where drvJ: "ito_driver M F J B"
    by (rule continuous_square_integrable_martingale_bracket[OF mJ sqJ cJ]) blast
  obtain D where drvK: "ito_driver M F K D"
    by (rule continuous_square_integrable_martingale_bracket[OF mK sqK cK]) blast
  have prod: "martingale M F 0 (\<lambda>t w. J t w * K t w)"
    by (rule ito_integral_process_distinct_drivers_product_martingale
        [OF ij T H G J(1) J(2) J(3) K(1) K(2) K(3)])
  obtain S where Sm: "\<And>n. S n \<in> borel_measurable M" and S0: "\<And>n w. 0 \<le> S n w"
    and Ssup: "AE w in M. \<forall>n. S n w =
      (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
    and Stail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
    by (rule ito_cross_qvar_zero_of_product_martingale[OF T drvJ drvK prod]) blast
  show ?thesis by (rule that[OF Sm S0 Ssup Stail])
qed

lemma (in filtered_probability_space) ito_cross_qvar_capped_cell_cong:
  fixes J K J' K' :: "real \<Rightarrow> 'a \<Rightarrow> real" and T t :: real and n :: nat
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}"
    and jc: "\<And>s. s \<in> {0..T} \<Longrightarrow> J' s w = J s w"
    and kc: "\<And>s. s \<in> {0..T} \<Longrightarrow> K' s w = K s w"
  shows "ito_horizon.ito_cross_qvar J' K' T n t w = ito_horizon.ito_cross_qvar J K T n t w"
proof -
  let ?Z = "\<lambda>(_ :: real) (_ :: 'a). (0 :: real)"
  have Zm: "martingale M F 0 ?Z" by (rule afp.martingale_zero)
  have Zd: "ito_driver M F ?Z ?Z"
  proof (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro)
    show "predictable_process M F 0 ?Z" by (rule afp.predictable_process_const') simp
    show "martingale M F 0 (\<lambda>t w. (?Z t w)^2 - ?Z t w)" using Zm by simp
  qed (use Zm in auto)
  interpret H: ito_horizon M F ?Z ?Z T
    by (intro ito_horizon.intro[OF Zd] ito_horizon_axioms.intro T)
  have dm0: "min t (T * real j / 2^n) \<in> {0..T}" for j :: nat
  proof -
    have jj: "(0::real) \<le> real j" by simp
    have pos: "(0::real) < 2^n" by simp
    have lb: "0 \<le> T * real j / 2^n" using T jj pos by simp
    show ?thesis using T t lb by (auto simp: atLeastAtMost_iff)
  qed
  have dm1: "min t (T * (1 + real j) / 2^n) \<in> {0..T}" for j :: nat
  proof -
    have jj: "(0::real) \<le> 1 + real j" by simp
    have pos: "(0::real) < 2^n" by simp
    have lb: "0 \<le> T * (1 + real j) / 2^n" using T jj pos by simp
    show ?thesis using T t lb by (auto simp: atLeastAtMost_iff)
  qed
  have cellgen: "(J' c1 w - J' c0 w) * (K' c1 w - K' c0 w) =
      (J c1 w - J c0 w) * (K c1 w - K c0 w)"
    if e0: "J' c0 w = J c0 w" and e1: "J' c1 w = J c1 w"
      and f0: "K' c0 w = K c0 w" and f1: "K' c1 w = K c1 w"
    for c0 c1 :: real
    by (simp only: e0 e1 f0 f1)
  show ?thesis
    unfolding H.ito_cross_qvar_def Let_def
    by (rule sum.cong[OF refl]) (intro allI impI cellgen jc kc dm0 dm1)
qed

lemma (in filtered_probability_space) local_ito_integral_cross_qvar_zero_uniform_in_probability:
  fixes X A H Y C G J K :: "real \<Rightarrow> 'a \<Rightarrow> real" and T :: real
  assumes T: "0 \<le> T"
    and brA: "ito_bracket M F A" and brC: "ito_bracket M F C"
    and contX: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
      and contY: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and J: "local_ito_integral_rep M F X A H J"
    and K: "local_ito_integral_rep M F Y C G K"
    and cross: "ito_raw_local_martingale_witness M F
      (\<lambda>t w. (X t w - X 0 w) * (Y t w - Y 0 w))"
  obtains S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. S n \<in> borel_measurable M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
    "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
proof -
  (* ---- (1) synchronised common stages and the ACTUAL stopped products -----
     local_ito_integral_rep_product_martingale (HEAD, verified):
       returns one shared stop r, both stage families, the true stage product
       martingales for the sampled representative product, and the raw witness
       for J*K.  No artificial freezing at T: the stage integrals are already
       stopped at r n, and every cross-qvar sample point lies in {0..T}.      *)
  obtain r U B V D where
      stgA: "local_ito_integral_stages M F X A H r U B"
    and stgB: "local_ito_integral_stages M F Y C G r V D"
    and prodm: "\<And>n::nat. martingale M F 0
      (\<lambda>t w. J (ito_stop (r n) t w) w * K (ito_stop (r n) t w) w)"
    and wit: "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w * K t w)"
    by (rule local_ito_integral_rep_product_martingale[OF brA brC contX contY J K cross]) blast
  note aD = local_ito_integral_stagesD[OF stgA]
  note bD = local_ito_integral_stagesD[OF stgB]
  (* aD(1) stop, aD(2) mono, aD(3) exhaust, aD(4) driver, aD(5) path/clock eq,
     aD(6) L2 of case_prod H against the stopped clock energy   (same for bD).
     NOTE: the 4th obtain premise `wit` is bound because the obtains-shape
     demands it; this lane does NOT need the raw witness of J*K (prodm already
     supplies the true stage products). *)
  have stopr: "\<And>n::nat. ito_stopping_time M F (r n)" by (rule aD(1))
  have monor: "\<And>w. mono (\<lambda>n::nat. r n w)" by (rule aD(2))
  have exh: "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < r n w" by (rule aD(3))

  (* ---- (2) facts of the two reps ----------------------------------------- *)
  have pJ: "progressive_process M F 0 J"
    using J unfolding local_ito_integral_rep_def by blast
  have pK: "progressive_process M F 0 K"
    using K unfolding local_ito_integral_rep_def by blast
  have cJ: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    using J unfolding local_ito_integral_rep_def by blast
  have cK: "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    using K unfolding local_ito_integral_rep_def by blast
  (* progressive_process is a sublocale of adapted_process (AFP
     Martingales. Stochastic_Process:373), cf. the checked idiom
     Ito_Brownian_Local_Uniqueness:743. *)
  have adJ: "adapted F J borel"
  proof -
    interpret PJ: progressive_process M F 0 J by (rule pJ)
    show ?thesis using PJ.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
  qed
  have adK: "adapted F K borel"
  proof -
    interpret PK: progressive_process M F 0 K by (rule pK)
    show ?thesis using PK.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
  qed
  have cJT: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using cJ by eventually_elim (auto intro: continuous_on_subset)
  have cKT: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using cK by eventually_elim (auto intro: continuous_on_subset)

  (* ---- (3) EXACT measurable compact supremum of the ORIGINAL paths --------
     (landed finite endpoint) 3 facts, no martingale premise on J/K.         *)
  obtain S where Sm: "\<And>n. S n \<in> borel_measurable M" and S0: "\<And>n w. 0 \<le> S n w"
    and Ssup: "AE w in M. \<forall>n. S n w =
      (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
    by (rule ito_cross_qvar_abs_sup_version[OF T adJ adK cJT cKT]) blast
  let ?E = "\<lambda>e n. {w\<in>space M. e < S n w}"

  (* ---- (4) stage-reach events: measurable, decreasing, null intersection --- *)
  let ?L = "\<lambda>m. {w\<in>space M. r m w \<le> ennreal T}"
  have L: "?L m \<in> sets M" for m
    using ito_stopping_timeD[OF stopr T, of m] subalgebra_F[of T]
    by (auto simp: subalgebra_def)
  (* verbatim tail idiom of Ito_Formula:2267-2276 *)
  have stop_tail: "(\<lambda>m. measure M (?L m)) \<longlonglongrightarrow> 0"
  proof -
    have dec: "decseq ?L"
      by (rule decseq_SucI) (auto intro: order_trans[OF monoD[OF monor le_SucI[OF order_refl]]])
    have ran: "range ?L \<subseteq> sets M" using L by blast
    have "AE w in M. \<not> (\<forall>m. r m w \<le> ennreal T)" using exh
      by eventually_elim (use T in \<open>auto simp: not_le\<close>)
    then have zero: "emeasure M {w\<in>space M. \<forall>m. r m w \<le> ennreal T} = 0"
      by (rule emeasure_eq_0_AE)
    have "(\<Inter>m. ?L m) = {w\<in>space M. \<forall>m. r m w \<le> ennreal T}" by auto
    then have "emeasure M (\<Inter>m. ?L m) = 0" by (simp only: zero)
    then have "measure M (\<Inter>m. ?L m) = 0" by (simp add: measure_def)
    then show ?thesis using finite_Lim_measure_decseq[OF ran dec] by simp
  qed

  (* ---- (5) per stage: exact stage error, bound by the reach event --------- *)
  have stage_tail: "\<exists>R. (\<lambda>n. measure M {w\<in>space M. e < R n w}) \<longlonglongrightarrow> 0 \<and>
      (\<forall>n. measure M (?E e n) \<le> measure M (?L m) + measure M {w\<in>space M. e < R n w})"
    if e: "0 < e" for e m
  proof -
    let ?Ju = "\<lambda>t w. J (ito_stop (r m) t w) w"
    let ?Kv = "\<lambda>t w. K (ito_stop (r m) t w) w"
    (* true martingales of the sampled stage integrals *)
    have mJu: "martingale M F 0 ?Ju"
      by (rule ito_bracket.local_ito_integral_rep_stopped(2)[OF brA J stgA])
    have mKv: "martingale M F 0 ?Kv"
      by (rule ito_bracket.local_ito_integral_rep_stopped(2)[OF brC K stgB])
    (* fixed slices are L2: stage class membership + stage clock L2 + class def *)
    have sqJu: "integrable M (\<lambda>w. (?Ju t w)^2)" if t: "0 \<le> t" for t
    proof -
      interpret Th: ito_horizon M F "U m" "B m" t
        by (intro ito_horizon.intro[OF aD(4)] ito_horizon_axioms.intro t)
      have h2: "case_prod H \<in> ito_L2_space Th.bracket_energy" using aD(6)[OF t] .
      have sl: "?Ju t \<in> Th.ito_integral_at (case_prod H) t"
        by (rule ito_bracket.local_ito_integral_rep_stopped(1)[OF brA J stgA t])
      have tt: "t \<le> t" by simp
      obtain Z where Zcls: "Th.ito_integral_at (case_prod H) t = ito_L2_class M Z"
        by (rule Th.ito_integral_at_class[OF t tt h2]) blast
      have "?Ju t \<in> ito_L2_space M" using sl Zcls by (auto simp: ito_L2_class_def)
      then show ?thesis by (simp only: ito_L2_space_iff)
    qed
    have sqKv: "integrable M (\<lambda>w. (?Kv t w)^2)" if t: "0 \<le> t" for t
    proof -
      interpret Th: ito_horizon M F "V m" "D m" t
        by (intro ito_horizon.intro[OF bD(4)] ito_horizon_axioms.intro t)
      have h2: "case_prod G \<in> ito_L2_space Th.bracket_energy" using bD(6)[OF t] .
      have sl: "?Kv t \<in> Th.ito_integral_at (case_prod G) t"
        by (rule ito_bracket.local_ito_integral_rep_stopped(1)[OF brC K stgB t])
      have tt: "t \<le> t" by simp
      obtain Z where Zcls: "Th.ito_integral_at (case_prod G) t = ito_L2_class M Z"
        by (rule Th.ito_integral_at_class[OF t tt h2]) blast
      have "?Kv t \<in> ito_L2_space M" using sl Zcls by (auto simp: ito_L2_class_def)
      then show ?thesis by (simp only: ito_L2_space_iff)
    qed
    (* paths: continuous on {0..} by composition of ito_stop with the rep paths *)
    have cJu: "AE w in M. continuous_on {0..} (\<lambda>t. ?Ju t w)"
      using cJ
    proof eventually_elim
      fix w assume jc: "continuous_on {0..} (\<lambda>t. J t w)"
      show "continuous_on {0..} (\<lambda>t. ?Ju t w)"
        by (rule continuous_on_ito_stop[of J w "r m", OF jc])
    qed
    have cKv: "AE w in M. continuous_on {0..} (\<lambda>t. ?Kv t w)"
      using cK
    proof eventually_elim
      fix w assume kc: "continuous_on {0..} (\<lambda>t. K t w)"
      show "continuous_on {0..} (\<lambda>t. ?Kv t w)"
        by (rule continuous_on_ito_stop[of K w "r m", OF kc])
    qed
    (* brackets for the stopped integrals (no predictable input needed here) *)
    obtain Bj where drvJu: "ito_driver M F ?Ju Bj"
      by (rule continuous_square_integrable_martingale_bracket[OF mJu sqJu cJu]) blast
    obtain Bk where drvKv: "ito_driver M F ?Kv Bk"
      by (rule continuous_square_integrable_martingale_bracket[OF mKv sqKv cKv]) blast
    have pm: "martingale M F 0 (\<lambda>t w. ?Ju t w * ?Kv t w)" using prodm[of m] .
    (* (landed finite endpoint) true-product qvar lemma at the SAME T:
       gives the exact measurable stage error and its probability tail *)
    obtain R where Rm: "\<And>n. R n \<in> borel_measurable M" and R0: "\<And>n w. 0 \<le> R n w"
      and Rsup: "AE w in M. \<forall>n. R n w =
        (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar ?Ju ?Kv T n t w\<bar>)"
      and Rtail: "\<And>c. 0 < c \<Longrightarrow>
        (\<lambda>n. measure M {w\<in>space M. c < R n w}) \<longlonglongrightarrow> 0"
      by (rule ito_cross_qvar_zero_of_product_martingale[OF T drvJu drvKv pm]) blast
    let ?EJ = "\<lambda>n. {w\<in>space M. e < R n w}"
    have EJm: "?EJ n \<in> sets M" for n using Rm by measurable
    (* outside ?L m the stop r m is unreached on all of {0..T}, so both staged
       paths agree with the originals at every sampled point *)
    have sub: "AE w in M. w \<in> ?E e n \<longrightarrow> w \<in> ?L m \<union> ?EJ n" for n
      using Ssup Rsup
    proof eventually_elim
      fix w assume se: "\<forall>n. S n w =
          (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>)"
        and re: "\<forall>n. R n w =
          (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar ?Ju ?Kv T n t w\<bar>)"
      show "w \<in> ?E e n \<longrightarrow> w \<in> ?L m \<union> ?EJ n"
      proof
        assume wE: "w \<in> ?E e n"
        show "w \<in> ?L m \<union> ?EJ n"
        proof (cases "r m w \<le> ennreal T")
          case True
          with wE show ?thesis by simp
        next
          case False
          have agreeJ: "?Ju s w = J s w" if s: "s \<in> {0..T}" for s
          proof -
            have le: "ennreal s \<le> r m w"
              using s False by (auto intro: order_trans[OF ennreal_leI])
            have sr: "0 \<le> s" using s by simp
            have st: "ito_stop (r m) s w = s" by (rule ito_stop_unreached) (rule sr, rule le)
            show ?thesis by (simp add: st)
          qed
          have agreeK: "?Kv s w = K s w" if s: "s \<in> {0..T}" for s
          proof -
            have le: "ennreal s \<le> r m w"
              using s False by (auto intro: order_trans[OF ennreal_leI])
            have sr: "0 \<le> s" using s by simp
            have st: "ito_stop (r m) s w = s" by (rule ito_stop_unreached) (rule sr, rule le)
            show ?thesis by (simp add: st)
          qed
          have cq: "\<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar> =
              \<bar>ito_horizon.ito_cross_qvar ?Ju ?Kv T n t w\<bar>" if t: "t \<in> {0..T}" for t
          proof -
            have "ito_horizon.ito_cross_qvar ?Ju ?Kv T n t w =
                ito_horizon.ito_cross_qvar J K T n t w"
            proof (rule ito_cross_qvar_capped_cell_cong
                [where J' = ?Ju and K' = ?Kv, OF T t])
              show "\<And>s. s \<in> {0..T} \<Longrightarrow> ?Ju s w = J s w" by (rule agreeJ)
              show "\<And>s. s \<in> {0..T} \<Longrightarrow> ?Kv s w = K s w" by (rule agreeK)
            qed
            then show ?thesis by simp
          qed
          (* same compact set {0..T}, same resolution n: only the integrands
             are exchanged, so the two exact suprema coincide *)
          have sup: "(SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar J K T n t w\<bar>) =
              (SUP t\<in>{0..T}. \<bar>ito_horizon.ito_cross_qvar ?Ju ?Kv T n t w\<bar>)"
            by (rule arg_cong[where f = Sup, OF image_cong]) (use cq in auto)
          have same: "S n w = R n w"
            using se[rule_format, of n] re[rule_format, of n] sup by simp
          with wE show ?thesis by simp
        qed
      qed
    qed
    have bound: "measure M (?E e n) \<le> measure M (?L m) + measure M (?EJ n)" for n
    proof -
      have "measure M (?E e n) \<le> measure M (?L m \<union> ?EJ n)"
        by (rule finite_measure_mono_AE[OF sub sets.Un[OF L EJm]])
      also have "\<dots> \<le> measure M (?L m) + measure M (?EJ n)"
        by (rule measure_subadditive[OF L EJm]) simp_all
      finally show ?thesis .
    qed
    have Rlim: "(\<lambda>n. measure M (?EJ n)) \<longlonglongrightarrow> 0" by (rule Rtail[OF e])
    with bound Rlim show ?thesis by blast
  qed

  (* ---- (6) first choose the stage, then the resolution -------------------- *)
  have limit: "(\<lambda>n. measure M (?E e n)) \<longlonglongrightarrow> 0" if e: "0 < e" for e
  proof (rule LIMSEQ_I)
    fix d :: real assume d: "0 < d"
    obtain m where m: "measure M (?L m) < d/2"
      using LIMSEQ_D[OF stop_tail half_gt_zero[OF d]] by force
    obtain R where R: "(\<lambda>n. measure M {w\<in>space M. e < R n w}) \<longlonglongrightarrow> 0"
      and bd: "\<And>n. measure M (?E e n)
        \<le> measure M (?L m) + measure M {w\<in>space M. e < R n w}"
      using stage_tail[OF e, of m] by blast
    obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> measure M {w\<in>space M. e < R n w} < d/2"
      using LIMSEQ_D[OF R half_gt_zero[OF d]] by force
    show "\<exists>N. \<forall>n\<ge>N. norm (measure M (?E e n) - 0) < d"
    proof (intro exI[of _ N] allI impI)
      fix n assume n: "N \<le> n"
      have "measure M (?E e n) < d" using bd[of n] m N[OF n] by linarith
      then show "norm (measure M (?E e n) - 0) < d" by simp
    qed
  qed
  show ?thesis by (rule that[OF Sm S0 Ssup limit])
qed

context ito_orthogonal_drivers
begin

text \<open>A finite coordinate sum of integrals against distinct own-clock drivers has
  the sum of the column energies as its prefix second moment.  Only the fixed
  horizon energy of each column is needed: distinct drivers cancel by
  orthogonality, and the diagonal is the scalar terminal isometry.\<close>

context begin

private lemma ito_finite_sum_square_expectation:
  fixes g :: "'j \<Rightarrow> 'a \<Rightarrow> real" and E :: "'j \<Rightarrow> real" and S :: "'j set"
  assumes fin: "finite S"
    and l2: "\<And>j. j \<in> S \<Longrightarrow> g j \<in> ito_L2_space M"
    and ez: "\<And>j. j \<in> S \<Longrightarrow> expectation (\<lambda>w. (g j w)^2) = E j"
    and cr: "\<And>i j. i \<in> S \<Longrightarrow> j \<in> S \<Longrightarrow> i \<noteq> j \<Longrightarrow>
      integrable M (\<lambda>w. g i w * g j w)"
    and cz: "\<And>i j. i \<in> S \<Longrightarrow> j \<in> S \<Longrightarrow> i \<noteq> j \<Longrightarrow>
      expectation (\<lambda>w. g i w * g j w) = 0"
  shows "integrable M (\<lambda>w. (\<Sum>j\<in>S. g j w)^2)"
    and "expectation (\<lambda>w. (\<Sum>j\<in>S. g j w)^2) = (\<Sum>j\<in>S. E j)"
proof -
  have meas: "g j \<in> borel_measurable M" if j: "j \<in> S" for j
    using l2[OF j] unfolding ito_L2_space_iff by blast
  have sq: "integrable M (\<lambda>w. (g j w)^2)" if j: "j \<in> S" for j
    using l2[OF j] unfolding ito_L2_space_iff by blast
  have pair: "integrable M (\<lambda>w. g i w * g j w)" if i: "i \<in> S" and j: "j \<in> S" for i j
  proof (cases "i = j")
    case True
    then show ?thesis using sq[OF i] by (simp add: power2_eq_square)
  next
    case False
    then show ?thesis using cr[OF i j] by simp
  qed
  have expand: "(\<Sum>j\<in>S. g j w)^2 = (\<Sum>i\<in>S. \<Sum>j\<in>S. g i w * g j w)" for w
    by (simp only: power2_eq_square sum_product)
  have int_inner: "integrable M (\<lambda>w. \<Sum>j\<in>S. g i w * g j w)" if i: "i \<in> S" for i
    by (rule Bochner_Integration.integrable_sum) (rule pair[OF i])
  have int_all: "integrable M (\<lambda>w. \<Sum>i\<in>S. \<Sum>j\<in>S. g i w * g j w)"
    by (rule Bochner_Integration.integrable_sum) (rule int_inner)
  have mf: "(\<lambda>w. (\<Sum>j\<in>S. g j w)^2) \<in> borel_measurable M"
    by (intro borel_measurable_power borel_measurable_sum meas)
  show "integrable M (\<lambda>w. (\<Sum>j\<in>S. g j w)^2)"
    by (rule integrable_cong_AE_imp[OF int_all mf], rule AE_I2, simp add: expand)
  have inner: "expectation (\<lambda>w. \<Sum>j\<in>S. g i w * g j w) = E i" if i: "i \<in> S" for i
  proof -
    have eq: "(\<Sum>j\<in>S. g i w * g j w) = g i w * g i w + (\<Sum>j\<in>S - {i}. g i w * g j w)" for w
      by (rule sum.remove[OF fin i])
    have ezP: "expectation (\<lambda>w. g i w * g i w) = E i"
    proof -
      have "(\<lambda>w. g i w * g i w) = (\<lambda>w. (g i w)^2)" by (rule ext) (simp add: power2_eq_square)
      then show ?thesis using ez[OF i] by simp
    qed
    have irest: "integrable M (\<lambda>w. \<Sum>j\<in>S - {i}. g i w * g j w)"
      by (rule Bochner_Integration.integrable_sum) (auto intro: pair[OF i])
    have erest: "expectation (\<lambda>w. \<Sum>j\<in>S - {i}. g i w * g j w) = 0"
    proof -
      have "expectation (\<lambda>w. \<Sum>j\<in>S - {i}. g i w * g j w) =
          (\<Sum>j\<in>S - {i}. expectation (\<lambda>w. g i w * g j w))"
        by (intro Bochner_Integration.integral_sum) (auto intro: pair[OF i])
      also have "\<dots> = 0" by (rule sum.neutral) (auto intro: cz[OF i])
      finally show ?thesis .
    qed
    have cg: "expectation (\<lambda>w. \<Sum>j\<in>S. g i w * g j w) =
        expectation (\<lambda>w. g i w * g i w + (\<Sum>j\<in>S - {i}. g i w * g j w))"
      by (rule Bochner_Integration.integral_cong, rule refl, rule eq)
    have add: "expectation (\<lambda>w. g i w * g i w + (\<Sum>j\<in>S - {i}. g i w * g j w)) =
        expectation (\<lambda>w. g i w * g i w) + expectation (\<lambda>w. \<Sum>j\<in>S - {i}. g i w * g j w)"
      by (rule Bochner_Integration.integral_add[OF pair[OF i i] irest])
    have "expectation (\<lambda>w. \<Sum>j\<in>S. g i w * g j w) =
        expectation (\<lambda>w. g i w * g i w) + expectation (\<lambda>w. \<Sum>j\<in>S - {i}. g i w * g j w)"
      by (rule trans[OF cg add])
    also have "\<dots> = E i" using erest ezP by simp
    finally show ?thesis .
  qed
  show "expectation (\<lambda>w. (\<Sum>j\<in>S. g j w)^2) = (\<Sum>j\<in>S. E j)"
  proof -
    have e1: "expectation (\<lambda>w. \<Sum>i\<in>S. \<Sum>j\<in>S. g i w * g j w) =
        (\<Sum>i\<in>S. expectation (\<lambda>w. \<Sum>j\<in>S. g i w * g j w))"
      by (intro Bochner_Integration.integral_sum) (rule int_inner)
    have "expectation (\<lambda>w. (\<Sum>j\<in>S. g j w)^2) =
        expectation (\<lambda>w. \<Sum>i\<in>S. \<Sum>j\<in>S. g i w * g j w)"
      by (rule Bochner_Integration.integral_cong, rule refl, rule expand)
    also have "\<dots> = (\<Sum>i\<in>S. E i)"
    proof (rule trans[OF e1])
      show "(\<Sum>i\<in>S. expectation (\<lambda>w. \<Sum>j\<in>S. g i w * g j w)) = (\<Sum>i\<in>S. E i)"
        by (rule sum.cong[OF refl]) (rule inner)
    qed
    finally show ?thesis .
  qed
qed

context
  fixes S :: "'i set" and u :: real
    and P :: "'i \<Rightarrow> 'v::euclidean_space \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes fin: "finite S" and u0: "0 \<le> u"
    and en: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      case_prod (P i c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
begin

lemma ito_vec_integral_at_prefix_isometry:
  fixes U :: "'i \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> real" and J :: "'a \<Rightarrow> 'v"
  assumes cls: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      U i c \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (P i c)) u"
    and coord: "\<And>c w. c \<in> Basis \<Longrightarrow> J w \<bullet> c = (\<Sum>i\<in>S. U i c w)"
  shows "integrable M (\<lambda>w. (norm (J w))^2)"
    and "expectation (\<lambda>w. (norm (J w))^2) =
      (\<Sum>i\<in>S. \<Sum>c\<in>Basis.
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))"
proof -
  have l2: "U i c \<in> ito_L2_space M" if i: "i \<in> S" and c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "A i" u
      by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro u0)
    have "Hi.ito_terminal_approx (case_prod (P i c)) (U i c)"
      by (rule Hi.ito_terminal_integral_rep[OF en[OF i c], THEN iffD1, OF cls[OF i c]])
    then show ?thesis unfolding Hi.ito_terminal_approx_def by blast
  qed
  have um: "U i c \<in> borel_measurable M" if i: "i \<in> S" and c: "c \<in> Basis" for i c
    using l2[OF i c] unfolding ito_L2_space_iff by blast
  have ez: "expectation (\<lambda>w. (U i c w)^2) =
      integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (P i c) z)^2)" if i: "i \<in> S" and c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "A i" u
      by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro u0)
    show ?thesis using Hi.ito_terminal_integral_second_moment[OF en[OF i c] cls[OF i c]] by simp
  qed
  have cr: "integrable M (\<lambda>w. U i c w * U j c w)"
    if i: "i \<in> S" and j: "j \<in> S" and ij: "i \<noteq> j" and c: "c \<in> Basis" for i j c
    by (rule ito_integral_at_distinct_drivers_orthogonal(1)
      [OF ij u0 _ en[OF i c] en[OF j c] cls[OF i c] cls[OF j c]]) (simp add: u0)
  have cz: "expectation (\<lambda>w. U i c w * U j c w) = 0"
    if i: "i \<in> S" and j: "j \<in> S" and ij: "i \<noteq> j" and c: "c \<in> Basis" for i j c
    by (rule ito_integral_at_distinct_drivers_orthogonal(2)
      [OF ij u0 _ en[OF i c] en[OF j c] cls[OF i c] cls[OF j c]]) (simp add: u0)
  have ci: "integrable M (\<lambda>w. (\<Sum>i\<in>S. U i c w)^2)" if c: "c \<in> Basis" for c
    by (rule ito_finite_sum_square_expectation(1)
      [OF fin l2[OF _ c] ez[OF _ c] cr[OF _ _ _ c] cz[OF _ _ _ c]])
  have ce: "expectation (\<lambda>w. (\<Sum>i\<in>S. U i c w)^2) =
      (\<Sum>i\<in>S. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (P i c) z)^2))" if c: "c \<in> Basis" for c
    by (rule ito_finite_sum_square_expectation(2)
      [OF fin l2[OF _ c] ez[OF _ c] cr[OF _ _ _ c] cz[OF _ _ _ c]])
  have nrm: "(norm (x::'v))^2 = (\<Sum>c\<in>Basis. (x \<bullet> c)^2)" for x
    by (simp add: power2_eq_square flip: euclidean_inner[of x x]) (simp add: dot_square_norm flip: power2_eq_square)
  have nsum: "(norm (J w))^2 = (\<Sum>c\<in>Basis. (\<Sum>i\<in>S. U i c w)^2)" for w
  proof -
    have "(norm (J w))^2 = (\<Sum>c\<in>Basis. (J w \<bullet> c)^2)" by (rule nrm)
    also have "\<dots> = (\<Sum>c\<in>Basis. (\<Sum>i\<in>S. U i c w)^2)"
      by (rule sum.cong[OF refl]) (auto simp: coord)
    finally show ?thesis .
  qed
  have mJ: "J \<in> borel_measurable M"
  proof (rule borel_measurable_euclidean_space[THEN iffD2], rule ballI)
    fix c :: 'v assume c: "c \<in> Basis"
    have eq: "(\<lambda>w. J w \<bullet> c) = (\<lambda>w. \<Sum>i\<in>S. U i c w)" by (rule ext) (rule coord[OF c])
    show "(\<lambda>w. J w \<bullet> c) \<in> borel_measurable M"
      unfolding eq by (intro borel_measurable_sum um[OF _ c])
  qed
  have mns: "(\<lambda>w. (norm (J w))^2) \<in> borel_measurable M"
    using mJ by measurable
  have int_sum: "integrable M (\<lambda>w. \<Sum>c\<in>Basis. (\<Sum>i\<in>S. U i c w)^2)"
    by (rule Bochner_Integration.integrable_sum) (rule ci)
  show "integrable M (\<lambda>w. (norm (J w))^2)"
    by (rule integrable_cong_AE_imp[OF int_sum mns], rule AE_I2, simp add: nsum)
  have e1: "expectation (\<lambda>w. \<Sum>c\<in>Basis. (\<Sum>i\<in>S. U i c w)^2) =
      (\<Sum>c\<in>Basis. expectation (\<lambda>w. (\<Sum>i\<in>S. U i c w)^2))"
    by (intro Bochner_Integration.integral_sum) (rule ci)
  have e2: "(\<Sum>c\<in>Basis. expectation (\<lambda>w. (\<Sum>i\<in>S. U i c w)^2)) =
      (\<Sum>c\<in>Basis. \<Sum>i\<in>S. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (P i c) z)^2))"
    by (rule sum.cong[OF refl]) (rule ce)
  show "expectation (\<lambda>w. (norm (J w))^2) =
      (\<Sum>i\<in>S. \<Sum>c\<in>Basis.
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))"
  proof -
    have a: "expectation (\<lambda>w. (norm (J w))^2) =
        expectation (\<lambda>w. \<Sum>c\<in>Basis. (\<Sum>i\<in>S. U i c w)^2)"
      by (rule Bochner_Integration.integral_cong, rule refl, rule nsum)
    have b: "expectation (\<lambda>w. \<Sum>c\<in>Basis. (\<Sum>i\<in>S. U i c w)^2) =
        (\<Sum>c\<in>Basis. \<Sum>i\<in>S. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))" by (rule trans[OF e1 e2])
    have d: "(\<Sum>c\<in>Basis. \<Sum>i\<in>S. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2)) =
        (\<Sum>i\<in>S. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))" by (rule sum.swap)
    show ?thesis by (rule trans[OF a trans[OF b d]])
  qed
qed

end

end

end

end
