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

text \<open>Cut off the coefficient on past-measurable events. On the bracket
  side the given energy dominates the cutoffs; on the driver side monotone
  convergence then gives integrability as well as the value of the limit.\<close>

lemma finite_energy_squared_increment:
  fixes xi :: "'a \<Rightarrow> real"
  assumes s: "0 \<le> s" and st: "s \<le> t" and past: "xi \<in> borel_measurable (F s)"
    and energy: "integrable M (\<lambda>w. (xi w)^2 * (A t w - A s w))"
  shows "integrable M (\<lambda>w. (xi w)^2 * (X t w - X s w)^2)"
    and "expectation (\<lambda>w. (xi w)^2 * (X t w - X s w)^2) =
         expectation (\<lambda>w. (xi w)^2 * (A t w - A s w))"
proof -
  let ?q = "\<lambda>w. (X t w - X s w)^2"
  let ?u = "\<lambda>w. (xi w)^2 * ?q w"
  let ?v = "\<lambda>w. (xi w)^2 * (A t w - A s w)"
  let ?cut = "\<lambda>(n::nat) (g::'a \<Rightarrow> real) w. if \<bar>xi w\<bar> \<le> real n then g w else 0"
  have t: "0 \<le> t" by (rule order_trans[OF s st])
  have q: "integrable M ?q" by (rule integrable_squared_increment[OF s t])
  interpret D: martingale M F 0 X by (rule X_martingale)
  note [measurable] = measurable_F_imp_M[OF past] borel_measurable_integrable[OF D.integrable[OF s]]
    borel_measurable_integrable[OF D.integrable[OF t]] borel_measurable_integrable[OF A_integrable[OF s]]
    borel_measurable_integrable[OF A_integrable[OF t]]
  have lim: "(\<lambda>n. ?cut n g w) \<longlonglongrightarrow> g w" for g w
  proof -
    have "eventually (\<lambda>n. \<bar>xi w\<bar> \<le> real n) sequentially"
      by (meson eventually_sequentiallyI nat_ceiling_le_eq)
    then show ?thesis by (intro tendsto_eventually) (erule eventually_mono, simp)
  qed
  have eq: "expectation (?cut n ?u) = expectation (?cut n ?v)" for n
    using bounded_weighted_squared_increment[OF s st, of "?cut n xi" "real n"] past
    by (simp add: if_distrib if_distribR cong: if_cong split del: if_split; measurable)
  have ilim: "(\<lambda>n. expectation (?cut n ?u)) \<longlonglongrightarrow> expectation ?v"
    unfolding eq by (rule integral_dominated_convergence[where w="\<lambda>w. norm (?v w)"])
      (measurable, measurable, rule integrable_norm[OF energy], intro AE_I2 lim, intro AE_I2, auto)
  have icut: "integrable M (?cut n ?u)" for n
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>w. (real n)^2 * ?q w"])
    show "integrable M (\<lambda>w. (real n)^2 * ?q w)" using q by simp
    show "?cut n ?u \<in> borel_measurable M" by measurable
    show "AE w in M. norm (?cut n ?u w) \<le> norm ((real n)^2 * ?q w)"
      by (intro AE_I2) (auto intro!: mult_right_mono simp: abs_mult dest: power_mono[where n=2])
  qed
  have mono: "AE w in M. mono (\<lambda>n. ?cut n ?u w)"
    by (intro AE_I2 monoI) (auto intro: mult_nonneg_nonneg)
  have pos: "AE w in M. 0 \<le> ?cut n ?u w" for n
    by (intro AE_I2) (auto intro: mult_nonneg_nonneg)
  have conv: "AE w in M. (\<lambda>n. ?cut n ?u w) \<longlonglongrightarrow> ?u w" by (intro AE_I2 lim)
  show "integrable M ?u" "expectation ?u = expectation ?v"
    by (rule integral_monotone_convergence_nonneg[OF icut mono pos conv ilim], measurable)+
qed

lemma weighted_increment_zero:
  fixes h :: "'a \<Rightarrow> real"
  assumes s: "0 \<le> s" and st: "s \<le> t" and past: "h \<in> borel_measurable (F s)"
    and prod: "integrable M (\<lambda>w. h w * (X t w - X s w))"
  shows "AE w in M. cond_exp M (F s) (\<lambda>v. h v * (X t v - X s v)) w = 0"
    and "expectation (\<lambda>w. h w * (X t w - X s w)) = 0"
proof -
  interpret D: martingale M F 0 X by (rule X_martingale)
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF s])
  let ?d = "\<lambda>w. X t w - X s w"
  let ?Y = "\<lambda>w. h w * ?d w"
  have d: "integrable M ?d" using D.integrable[OF s] D.integrable[OF order_trans[OF s st]] by simp
  have zero: "AE w in M. cond_exp M (F s) ?Y w = 0"
    using C.cond_exp_measurable_mult(2)[OF prod d past] conditional_increment_zero[OF s st]
    by eventually_elim simp
  then show "AE w in M. cond_exp M (F s) ?Y w = 0" .
  have top: "space M \<in> sets (F s)" using sets.top[of "F s"] by (simp add: space_F)
  have "expectation ?Y = expectation (cond_exp M (F s) ?Y)"
    using C.cond_exp_set_integral[OF prod top]
    by (simp only: set_integral_space[OF prod] set_integral_space[OF integrable_cond_exp])
  then show "expectation ?Y = 0" by (simp add: integral_eq_zero_AE[OF zero])
qed

lemma finite_energy_increment:
  fixes h :: "'a \<Rightarrow> real"
  assumes s: "0 \<le> s" and st: "s \<le> t" and past: "h \<in> borel_measurable (F s)"
    and energy: "integrable M (\<lambda>w. (h w)^2 * (A t w - A s w))"
  shows "(\<lambda>w. h w * (X t w - X s w)) \<in> borel_measurable (F t)"
    and "integrable M (\<lambda>w. (h w * (X t w - X s w))^2)"
    and "integrable M (\<lambda>w. h w * (X t w - X s w))"
    and "expectation (\<lambda>w. (h w * (X t w - X s w))^2) =
         expectation (\<lambda>w. (h w)^2 * (A t w - A s w))"
    and "expectation (\<lambda>w. h w * (X t w - X s w)) = 0"
proof -
  interpret D: martingale M F 0 X by (rule X_martingale)
  let ?Y = "\<lambda>w. h w * (X t w - X s w)"
  have t: "0 \<le> t" by (rule order_trans[OF s st])
  show Y: "?Y \<in> borel_measurable (F t)"
    using measurable_F_mono[OF st past] measurable_F_mono[OF st D.adapted[OF s]]
      D.adapted[OF t] by measurable
  show sq: "integrable M (\<lambda>w. (?Y w)^2)"
    and "expectation (\<lambda>w. (?Y w)^2) = expectation (\<lambda>w. (h w)^2 * (A t w - A s w))"
    using finite_energy_squared_increment[OF s st past energy] by (simp_all only: power_mult_distrib)
  show i: "integrable M ?Y" by (rule square_integrable_imp_integrable[OF measurable_F_imp_M[OF Y] sq])
  show "expectation ?Y = 0" by (rule weighted_increment_zero(2)[OF s st past i])
qed

end

lemma integrable_real_product_of_squares:
  fixes f g :: "'a \<Rightarrow> real"
  assumes [measurable]: "f \<in> borel_measurable N" "g \<in> borel_measurable N"
    and sq: "integrable N (\<lambda>x. (f x)^2)" "integrable N (\<lambda>x. (g x)^2)"
  shows "integrable N (\<lambda>x. f x * g x)"
proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>x. (1/2) * ((f x)^2 + (g x)^2)"])
  show "integrable N (\<lambda>x. (1/2) * ((f x)^2 + (g x)^2))" using sq by simp
  show "(\<lambda>x. f x * g x) \<in> borel_measurable N" by measurable
  have bound: "\<bar>u * v\<bar> \<le> (1/2) * (u^2 + v^2)" for u v :: real
    using zero_le_power2[of "\<bar>u\<bar> - \<bar>v\<bar>"]
    by (simp add: power2_diff power2_abs abs_mult divide_le_eq; linarith)
  show "AE x in N. norm (f x * g x) \<le> norm ((1/2) * ((f x)^2 + (g x)^2))"
    using bound[of "f x" "g x" for x]
    by (intro AE_I2) (simp add: real_norm_def abs_of_nonneg add_nonneg_nonneg)
qed

context ito_driver
begin

lemma past_product_increment_zero:
  fixes P h :: "'a \<Rightarrow> real"
  assumes cell: "0 \<le> s" "s \<le> t" "h \<in> borel_measurable (F s)"
    "integrable M (\<lambda>w. (h w)^2 * (A t w - A s w))"
    and past: "P \<in> borel_measurable (F s)" and sq: "integrable M (\<lambda>w. (P w)^2)"
  shows "integrable M (\<lambda>w. P w * (h w * (X t w - X s w)))"
    and "expectation (\<lambda>w. P w * (h w * (X t w - X s w))) = 0"
proof -
  let ?Y = "\<lambda>w. h w * (X t w - X s w)"
  note Y = finite_energy_increment[OF cell]
  show i: "integrable M (\<lambda>w. P w * ?Y w)"
    by (rule integrable_real_product_of_squares[OF measurable_F_imp_M[OF past] measurable_F_imp_M[OF Y(1)] sq Y(2)])
  have "expectation (\<lambda>w. (P w * h w) * (X t w - X s w)) = 0"
  proof (rule weighted_increment_zero(2)[OF cell(1,2)])
    show "(\<lambda>w. P w * h w) \<in> borel_measurable (F s)" using past cell(3) by measurable
    show "integrable M (\<lambda>w. (P w * h w) * (X t w - X s w))" using i by (simp only: mult.assoc)
  qed
  then show "expectation (\<lambda>w. P w * ?Y w) = 0" by (simp only: mult.assoc)
qed

end

end
