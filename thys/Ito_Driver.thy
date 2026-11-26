theory Ito_Driver
  imports Ito_Filtration "Martingales.Martingale"
begin

section \<open>Parametric martingale integrators\<close>

text \<open>The bracket is supplied with the driver; existence of such a bracket
  is not asserted. Path regularity is required almost surely on the entire
  nonnegative time axis, whereas integrability is required at each fixed time.\<close>

locale ito_driver = filtered_probability_space M F
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure" +
  fixes X A :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X_martingale: "martingale M F 0 X"
    and X_square_integrable: "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (X t w)^2)"
    and X_continuous: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and A_predictable: "predictable_process M F 0 A"
    and A_paths: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    and A_integrable: "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (A t)"
    and compensated_martingale: "martingale M F 0 (\<lambda>t w. (X t w)^2 - A t w)"
begin

lemma conditional_increment_zero:
  assumes "0 \<le> s" "s \<le> t"
  shows "AE w in M. cond_exp M (F s) (\<lambda>v. X t v - X s v) w = 0"
  by (rule martingale.cond_exp_diff_eq_zero[OF X_martingale assms])

lemma conditional_compensated_increment_zero:
  assumes "0 \<le> s" "s \<le> t"
  shows "AE w in M. cond_exp M (F s)
    (\<lambda>v. ((X t v)^2 - A t v) - ((X s v)^2 - A s v)) w = 0"
  by (rule martingale.cond_exp_diff_eq_zero[OF compensated_martingale assms])

lemma integrable_squared_increment:
  assumes s: "0 \<le> s" and t: "0 \<le> t"
  shows "integrable M (\<lambda>w. (X t w - X s w)^2)"
proof -
  interpret D: martingale M F 0 X by (rule X_martingale)
  have [measurable]: "X s \<in> borel_measurable M" "X t \<in> borel_measurable M"
    using D.integrable[OF s] D.integrable[OF t] by (auto dest: borel_measurable_integrable)
  have bound: "(a - b)^2 \<le> 2 * (a^2 + b^2)" for a b :: real
    using zero_le_power2[of "a + b"] by (simp add: power2_eq_square algebra_simps)
  show ?thesis
    by (rule Bochner_Integration.integrable_bound[where f="\<lambda>w. 2 * ((X t w)^2 + (X s w)^2)"])
       (simp add: X_square_integrable s t, measurable, intro AE_I2, simp add: bound[simplified distrib_left])
qed

lemma conditional_squared_increment:
  assumes s: "0 \<le> s" and st: "s \<le> t"
  shows "AE w in M. cond_exp M (F s) (\<lambda>v. (X t v - X s v)^2) w =
    cond_exp M (F s) (\<lambda>v. A t v - A s v) w"
proof -
  interpret D: martingale M F 0 X by (rule X_martingale)
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF s])
  have t: "0 \<le> t" by (rule order_trans[OF s st])
  let ?d = "\<lambda>w. X t w - X s w"
  let ?q = "\<lambda>w. (?d w)^2"
  let ?a = "\<lambda>w. A t w - A s w"
  let ?c = "\<lambda>w. ((X t w)^2 - A t w) - ((X s w)^2 - A s w)"
  let ?k = "\<lambda>w. 2 * X s w * ?d w"
  have split: "?k w = (?c w + ?a w) - ?q w" for w by (simp add: power2_eq_square algebra_simps)
  have d: "integrable M ?d" using D.integrable[OF t] D.integrable[OF s] by simp
  have q: "integrable M ?q" by (rule integrable_squared_increment[OF s t])
  have a: "integrable M ?a" by (simp add: A_integrable s t)
  have c: "integrable M ?c" by (simp add: X_square_integrable A_integrable s t)
  have ca: "integrable M (\<lambda>w. ?c w + ?a w)" by (rule Bochner_Integration.integrable_add[OF c a])
  have k: "integrable M ?k" unfolding split by (rule Bochner_Integration.integrable_diff[OF ca q])
  have past: "(\<lambda>w. 2 * X s w) \<in> borel_measurable (F s)"
    using D.adapted[OF s] by measurable
  have zero: "AE w in M. cond_exp M (F s) ?k w = 0"
    using C.cond_exp_measurable_mult(2)[OF k d past] conditional_increment_zero[OF s st]
    by eventually_elim simp
  show ?thesis
    using zero[unfolded split] C.cond_exp_diff[OF ca q] C.cond_exp_add[OF c a]
      conditional_compensated_increment_zero[OF s st]
    by eventually_elim linarith
qed

lemma weighted_squared_increment:
  fixes h :: "'a \<Rightarrow> real"
  assumes s: "0 \<le> s" and st: "s \<le> t" and past: "h \<in> borel_measurable (F s)"
    and iq: "integrable M (\<lambda>w. h w * (X t w - X s w)^2)"
    and ia: "integrable M (\<lambda>w. h w * (A t w - A s w))"
  shows "expectation (\<lambda>w. h w * (X t w - X s w)^2) =
    expectation (\<lambda>w. h w * (A t w - A s w))"
proof -
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF s])
  let ?q = "\<lambda>w. (X t w - X s w)^2"
  let ?a = "\<lambda>w. A t w - A s w"
  have t: "0 \<le> t" by (rule order_trans[OF s st])
  have q: "integrable M ?q" by (rule integrable_squared_increment[OF s t])
  have a: "integrable M ?a" by (simp add: A_integrable s t)
  have "expectation (\<lambda>w. h w * real_cond_exp M (F s) ?q w) =
        expectation (\<lambda>w. h w * real_cond_exp M (F s) ?a w)"
    using conditional_squared_increment[OF s st] C.cond_exp_real[OF q] C.cond_exp_real[OF a]
    by (intro integral_cong_AE) (use measurable_F_imp_M[OF past] in measurable,
      use measurable_F_imp_M[OF past] in measurable, auto elim: eventually_elim2)
  then show ?thesis by (simp only: C.real_cond_exp_intg(2)[OF iq past borel_measurable_integrable[OF q]]
    C.real_cond_exp_intg(2)[OF ia past borel_measurable_integrable[OF a]])
qed

lemma bounded_weighted_squared_increment:
  fixes xi :: "'a \<Rightarrow> real"
  assumes s: "0 \<le> s" and st: "s \<le> t" and past: "xi \<in> borel_measurable (F s)"
    and bound: "AE w in M. \<bar>xi w\<bar> \<le> K"
  shows "expectation (\<lambda>w. (xi w)^2 * (X t w - X s w)^2) =
    expectation (\<lambda>w. (xi w)^2 * (A t w - A s w))"
proof -
  have [measurable]: "xi \<in> borel_measurable M" by (rule measurable_F_imp_M[OF past])
  have weighted: "integrable M (\<lambda>w. (xi w)^2 * g w)" if g: "integrable M g"
    for g :: "'a \<Rightarrow> real"
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>w. K^2 * g w"])
    show "integrable M (\<lambda>w. K^2 * g w)" using g by simp
    show "(\<lambda>w. (xi w)^2 * g w) \<in> borel_measurable M"
      using borel_measurable_integrable[OF g] by measurable
    show "AE w in M. norm ((xi w)^2 * g w) \<le> norm (K^2 * g w)"
      using bound by eventually_elim (simp add: abs_mult, intro mult_right_mono,
        metis abs_ge_zero power_mono power2_abs, simp)
  qed
  have t: "0 \<le> t" by (rule order_trans[OF s st])
  show ?thesis by (rule weighted_squared_increment[OF s st])
    (use past in measurable, rule weighted[OF integrable_squared_increment[OF s t]],
     rule weighted, simp add: A_integrable s t)
qed

end

text \<open>One-sided bracket-energy integrability for unbounded coefficients
  and construction of the predictable energy measure remain open.\<close>

end
