theory Ito_S2_Vector
  imports Ito_Brownian_Picard Ito_Vector_Integral Ito_Multi_Covariation
begin

section \<open>Square-integrable uniform norms for vector processes\<close>

text \<open>A process with values in a Euclidean space lies in the vector S\<open>\<^sup>2\<close>
  space when each coordinate lies in the scalar space
  @{const filtered_probability_space.ito_S2_space}.  The vector moment is the sum
  of the coordinate moments.  It dominates the second moment of the norm at each time
  (\<open>ito_S2v_expectation_le\<close>) and is at most \<open>DIM('v)\<close> times the
  moment of the norm, so it gives the usual topology; every scalar result
  applies coordinatewise.\<close>

lemma norm_sq_Basis: "(norm (x::'v::euclidean_space))^2 = (\<Sum>c\<in>Basis. (x \<bullet> c)^2)"
  by (simp add: power2_eq_square flip: euclidean_inner[of x x]) (simp add: dot_square_norm flip: power2_eq_square)

lemma set_integrable_sum_finite:
  fixes f :: "'i \<Rightarrow> 'b \<Rightarrow> real"
  assumes "\<And>c. c \<in> B \<Longrightarrow> set_integrable M S (f c)"
  shows "set_integrable M S (\<lambda>s. \<Sum>c\<in>B. f c s)"
  using assms unfolding set_integrable_def real_scaleR_def sum_distrib_left
  by (intro Bochner_Integration.integrable_sum) simp

lemma set_integral_sum_finite:
  fixes f :: "'i \<Rightarrow> 'b \<Rightarrow> real"
  assumes "\<And>c. c \<in> B \<Longrightarrow> set_integrable M S (f c)"
  shows "(LINT s:S|M. \<Sum>c\<in>B. f c s) = (\<Sum>c\<in>B. LINT s:S|M. f c s)"
  using assms unfolding set_integrable_def set_lebesgue_integral_def real_scaleR_def sum_distrib_left
  by (intro Bochner_Integration.integral_sum) simp

definition ito_S2v_moment :: "'a measure \<Rightarrow> real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> real" where
  "ito_S2v_moment M u Y = (\<Sum>c\<in>Basis. ito_S2_moment M u (\<lambda>t w. Y t w \<bullet> c))"

definition ito_S2v_sup :: "real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_S2v_sup u Y w = sqrt (\<Sum>c\<in>Basis. (ito_S2_sup u (\<lambda>t w. Y t w \<bullet> c) w)^2)"

lemma ito_S2v_sup_nonneg [simp]: "0 \<le> ito_S2v_sup u Y w"
  unfolding ito_S2v_sup_def by (intro real_sqrt_ge_zero sum_nonneg) simp

lemma integrable_Basis_coordinates:
  fixes f :: "'b \<Rightarrow> 'v::euclidean_space"
  assumes "\<And>c. c \<in> Basis \<Longrightarrow> integrable M (\<lambda>x. f x \<bullet> c)"
  shows "integrable M f"
proof -
  have "integrable M (\<lambda>x. \<Sum>c\<in>Basis. (f x \<bullet> c) *\<^sub>R c)"
    using assms by (intro Bochner_Integration.integrable_sum integrable_scaleR_left)
  then show ?thesis by (simp add: euclidean_representation)
qed

lemma set_integrable_Basis_coordinates:
  fixes f :: "'b \<Rightarrow> 'v::euclidean_space"
  assumes "\<And>c. c \<in> Basis \<Longrightarrow> set_integrable M S (\<lambda>x. f x \<bullet> c)"
  shows "set_integrable M S f"
  unfolding set_integrable_def
proof (rule integrable_Basis_coordinates)
  fix c :: 'v assume "c \<in> Basis"
  from assms[OF this] show "integrable M (\<lambda>x. (indicat_real S x *\<^sub>R f x) \<bullet> c)"
    unfolding set_integrable_def inner_scaleR_left by simp
qed

lemma set_integral_inner_Basis:
  fixes f :: "'b \<Rightarrow> 'v::euclidean_space"
  assumes "set_integrable M S f"
  shows "(LINT x:S|M. f x) \<bullet> c = (LINT x:S|M. f x \<bullet> c)"
  using assms unfolding set_integrable_def set_lebesgue_integral_def
  by (simp add: integral_inner_left[symmetric] inner_scaleR_left)

lemma ito_S2v_moment_nonneg [simp]: "0 \<le> ito_S2v_moment M u Y"
  unfolding ito_S2v_moment_def ito_S2_moment_def by (intro sum_nonneg integral_nonneg) simp

subsection \<open>Iterated Volterra bounds\<close>

lemma ito_volterra_iterate:
  fixes f :: "nat \<Rightarrow> real \<Rightarrow> real"
  assumes C: "0 \<le> C"
    and int: "\<And>n u. u \<in> {0..T} \<Longrightarrow> set_integrable lborel {0..u} (f n)"
    and base: "\<And>u. u \<in> {0..T} \<Longrightarrow> f 0 u \<le> B"
    and step: "\<And>n u. u \<in> {0..T} \<Longrightarrow> f (Suc n) u \<le> C * (LINT s:{0..u}|lborel. f n s)"
    and u: "u \<in> {0..T}"
  shows "f n u \<le> B * (C * u)^n / fact n"
  using u
proof (induction n arbitrary: u)
  case 0
  then show ?case using base by simp
next
  case (Suc n)
  have u0: "0 \<le> u" and uT: "u \<le> T" using Suc.prems by auto
  let ?a = "B * C^n / fact n"
  have "(LINT s:{0..u}|lborel. f n s) \<le> (LINT s:{0..u}|lborel. ?a * s^n)"
  proof (rule set_integral_mono[OF int[OF Suc.prems]])
    show "set_integrable lborel {0..u} (\<lambda>s. ?a * s^n)"
      unfolding set_integrable_def
      by (simp only: real_scaleR_def mult.commute[of "indicator {0..u} _"];
          rule borel_integrable_atLeastAtMost; intro continuous_intros)
    fix s assume "s \<in> {0..u}"
    then have "s \<in> {0..T}" using uT by auto
    from Suc.IH[OF this] show "f n s \<le> ?a * s^n"
      by (simp add: power_mult_distrib divide_simps mult_ac)
  qed
  also have "(LINT s:{0..u}|lborel. ?a * s^n) = ?a * (u^Suc n / Suc n)"
  proof -
    have "(LINT s:{0..u}|lborel. s^n) = u^Suc n / Suc n"
      using integral_power[OF u0, of n] by (simp add: set_lebesgue_integral_def mult.commute)
    then show ?thesis by simp
  qed
  finally have "C * (LINT s:{0..u}|lborel. f n s) \<le> C * (?a * (u^Suc n / Suc n))"
    by (rule mult_left_mono[OF _ C])
  also have "\<dots> = B * (C * u)^Suc n / fact (Suc n)"
    by (simp add: power_mult_distrib field_simps)
  finally show ?case using step[OF Suc.prems, of n] by linarith
qed

lemma ito_volterra_zero:
  fixes f :: "real \<Rightarrow> real"
  assumes C: "0 \<le> C"
    and int: "\<And>u. u \<in> {0..T} \<Longrightarrow> set_integrable lborel {0..u} f"
    and bound: "\<And>u. u \<in> {0..T} \<Longrightarrow> f u \<le> B"
    and step: "\<And>u. u \<in> {0..T} \<Longrightarrow> f u \<le> C * (LINT s:{0..u}|lborel. f s)"
    and u: "u \<in> {0..T}"
  shows "f u \<le> 0"
proof -
  have le: "f u \<le> B * (C * u)^n / fact n" for n
    by (rule ito_volterra_iterate[where f="\<lambda>_. f", OF C int bound step u])
  have "(\<lambda>n. B * ((C * u)^n / fact n)) \<longlonglongrightarrow> B * 0"
    by (intro tendsto_mult tendsto_const)
      (use summable_LIMSEQ_zero[OF sums_summable[OF exp_converges[of "C * u"]]] in
        \<open>simp add: scaleR_conv_of_real divide_inverse mult.commute\<close>)
  then show ?thesis
    by (intro LIMSEQ_le_const[where X="\<lambda>n. B * ((C * u)^n / fact n)"]) (use le in \<open>simp_all add: mult.assoc\<close>)
qed

context filtered_probability_space
begin

subsection \<open>The vector space of processes\<close>

definition ito_S2v_space :: "real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) set" where
  "ito_S2v_space T = {Y. \<forall>c\<in>Basis. (\<lambda>t w. Y t w \<bullet> c) \<in> ito_S2_space T}"

lemma ito_S2v_spaceD:
  "Y \<in> ito_S2v_space T \<Longrightarrow> c \<in> Basis \<Longrightarrow> (\<lambda>t w. Y t w \<bullet> c) \<in> ito_S2_space T"
  by (simp add: ito_S2v_space_def)

lemma ito_S2v_spaceI:
  "(\<And>c. c \<in> Basis \<Longrightarrow> (\<lambda>t w. Y t w \<bullet> c) \<in> ito_S2_space T) \<Longrightarrow> Y \<in> ito_S2v_space T"
  by (simp add: ito_S2v_space_def)

lemma ito_S2v_adapted:
  assumes "Y \<in> ito_S2v_space T"
  shows "adapted_on {0..T} F Y borel"
  unfolding adapted_on_def
proof
  fix t assume t: "t \<in> {0..T}"
  have "(\<lambda>w. Y t w \<bullet> c) \<in> borel_measurable (F t)" if "c \<in> Basis" for c
    using adapted_onD[OF ito_S2_spaceD(1)[OF ito_S2v_spaceD[OF assms that]] t] by simp
  then show "Y t \<in> borel_measurable (F t)"
    by (subst borel_measurable_euclidean_space) blast
qed

lemma ito_S2v_continuous:
  assumes "Y \<in> ito_S2v_space T"
  shows "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
proof -
  have "AE w in M. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>t. Y t w \<bullet> c)"
    by (rule AE_finite_allI) (use ito_S2_spaceD(2)[OF ito_S2v_spaceD[OF assms]] in auto)
  then show ?thesis
    by eventually_elim (subst continuous_on_componentwise, blast)
qed

lemma ito_L2_space_inner_Basis:
  fixes f :: "'a \<Rightarrow> 'v::euclidean_space"
  assumes f: "f \<in> borel_measurable M" and n: "integrable M (\<lambda>w. (norm (f w))^2)"
    and c: "c \<in> Basis"
  shows "(\<lambda>w. f w \<bullet> c) \<in> ito_L2_space M"
proof -
  have "integrable M (\<lambda>w. (f w \<bullet> c)^2)"
  proof (rule Bochner_Integration.integrable_bound[OF n])
    show "(\<lambda>w. (f w \<bullet> c)^2) \<in> borel_measurable M" using f by measurable
    show "AE w in M. norm ((f w \<bullet> c)^2) \<le> norm ((norm (f w))^2)"
    proof (rule AE_I2)
      fix w
      have "\<bar>f w \<bullet> c\<bar>^2 \<le> (norm (f w))^2" by (rule power_mono[OF Basis_le_norm[OF c] abs_ge_zero])
      then show "norm ((f w \<bullet> c)^2) \<le> norm ((norm (f w))^2)" by simp
    qed
  qed
  moreover have "(\<lambda>w. f w \<bullet> c) \<in> borel_measurable M" using f by measurable
  ultimately show ?thesis unfolding ito_L2_space_iff by simp
qed

lemma ito_S2v_spaceI_bound:
  assumes T: "0 \<le> T" and Y: "adapted_on {0..T} F Y borel"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and g: "g \<in> ito_L2_space M"
    and bd: "AE w in M. \<forall>t\<in>{0..T}. norm (Y t w) \<le> g w"
  shows "Y \<in> ito_S2v_space T"
proof (rule ito_S2v_spaceI, rule ito_S2_spaceI_bound[OF T _ _ g])
  fix c :: 'b assume c: "c \<in> Basis"
  show "adapted_on {0..T} F (\<lambda>t w. Y t w \<bullet> c) borel"
    unfolding adapted_on_def
  proof
    fix t assume "t \<in> {0..T}"
    from adapted_onD[OF Y(1) this] show "(\<lambda>w. Y t w \<bullet> c) \<in> borel_measurable (F t)" by measurable
  qed
  show "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w \<bullet> c)"
    using Y(2) by eventually_elim (intro continuous_intros)
  show "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w \<bullet> c\<bar> \<le> g w"
    using bd by eventually_elim (meson Basis_le_norm[OF c] order_trans)
qed

lemma ito_S2v_diff:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T"
  shows "(\<lambda>t w. Y t w - Z t w) \<in> ito_S2v_space T"
  by (rule ito_S2v_spaceI)
    (simp add: inner_diff_left ito_S2_diff[OF T ito_S2v_spaceD[OF Y] ito_S2v_spaceD[OF Z]])

lemma ito_S2v_space_prefix:
  assumes u: "u \<in> {0..T}" and Y: "Y \<in> ito_S2v_space T"
  shows "Y \<in> ito_S2v_space u"
  by (rule ito_S2v_spaceI, rule ito_S2_space_prefix[OF u ito_S2v_spaceD[OF Y]])

lemma ito_S2v_const:
  assumes f: "f \<in> borel_measurable (F 0)" and n: "integrable M (\<lambda>w. (norm (f w))^2)"
  shows "(\<lambda>_. f) \<in> ito_S2v_space T"
proof (rule ito_S2v_spaceI)
  fix c :: 'b assume c: "c \<in> Basis"
  have fM: "f \<in> borel_measurable M" by (rule measurable_F_imp_M[OF f])
  show "(\<lambda>t w. f w \<bullet> c) \<in> ito_S2_space T"
    by (rule ito_S2_const) (use f ito_L2_space_inner_Basis[OF fM n c] in measurable)
qed

subsection \<open>Moments\<close>

lemma ito_S2v_moment_mono:
  assumes Y: "Y \<in> ito_S2v_space T" and s: "s \<in> {0..T}" and u: "u \<in> {0..T}" and su: "s \<le> u"
  shows "ito_S2v_moment M s Y \<le> ito_S2v_moment M u Y"
  unfolding ito_S2v_moment_def by (intro sum_mono ito_S2_moment_mono[OF ito_S2v_spaceD[OF Y] s u su])

lemma ito_S2v_moment_integrable:
  assumes Y: "Y \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
  shows "set_integrable lborel {0..u} (\<lambda>s. ito_S2v_moment M s Y)"
  unfolding ito_S2v_moment_def
  by (rule set_integrable_sum_finite, rule ito_S2_moment_integrable(1)[OF ito_S2v_spaceD[OF Y] u])

lemma ito_S2v_moment_closed_prefix:
  assumes Y: "Y \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
  shows "(LINT s:{0<..u}|lborel. ito_S2v_moment M s Y) = (LINT s:{0..u}|lborel. ito_S2v_moment M s Y)"
  unfolding ito_S2v_moment_def
  by (simp add: set_integral_sum_finite ito_S2_moment_integrable[OF ito_S2v_spaceD[OF Y] u]
      ito_S2_moment_closed_prefix[OF ito_S2v_spaceD[OF Y] u])

lemma ito_S2v_value_sq_le:
  assumes Y: "Y \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
  shows "AE w in M. \<forall>t\<in>{0..u}. (norm (Y t w))^2 \<le> (\<Sum>c\<in>Basis. (ito_S2_sup u (\<lambda>t w. Y t w \<bullet> c) w)^2)"
proof -
  have u0: "0 \<le> u" using u by simp
  have "AE w in M. \<forall>c\<in>Basis. continuous_on {0..u} (\<lambda>t. Y t w \<bullet> c)"
    by (rule AE_finite_allI)
      (use ito_S2_spaceD(2)[OF ito_S2_space_prefix[OF u ito_S2v_spaceD[OF Y]]] in auto)
  then show ?thesis
  proof eventually_elim
    fix w assume cont: "\<forall>c\<in>Basis. continuous_on {0..u} (\<lambda>t. Y t w \<bullet> c)"
    show "\<forall>t\<in>{0..u}. (norm (Y t w))^2 \<le> (\<Sum>c\<in>Basis. (ito_S2_sup u (\<lambda>t w. Y t w \<bullet> c) w)^2)"
    proof
      fix t assume t: "t \<in> {0..u}"
      have "(Y t w \<bullet> c)^2 \<le> (ito_S2_sup u (\<lambda>t w. Y t w \<bullet> c) w)^2" if c: "c \<in> Basis" for c
        using power_mono[OF ito_S2_value_le[where Y="\<lambda>t w. Y t w \<bullet> c", OF u0 bspec[OF cont c] t]
            abs_ge_zero, of 2] by simp
      then show "(norm (Y t w))^2 \<le> (\<Sum>c\<in>Basis. (ito_S2_sup u (\<lambda>t w. Y t w \<bullet> c) w)^2)"
        unfolding norm_sq_Basis by (rule sum_mono)
    qed
  qed
qed

lemma ito_S2v_expectation_le:
  assumes Y: "Y \<in> ito_S2v_space T" and s: "s \<in> {0..T}"
  shows "integrable M (\<lambda>w. (norm (Y s w))^2)"
    and "(\<integral>w. (norm (Y s w))^2 \<partial>M) \<le> ito_S2v_moment M s Y"
proof -
  have s0: "0 \<le> s" using s by simp
  let ?g = "\<lambda>w. \<Sum>c\<in>Basis. (ito_S2_sup s (\<lambda>t w. Y t w \<bullet> c) w)^2"
  have gi: "integrable M ?g"
    using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF s ito_S2v_spaceD[OF Y]]]
    by (intro Bochner_Integration.integrable_sum) (simp add: ito_L2_space_iff)
  have [measurable]: "Y s \<in> borel_measurable M"
    by (rule measurable_F_imp_M[OF adapted_onD[OF ito_S2v_adapted[OF Y] s]])
  have bd: "AE w in M. (norm (Y s w))^2 \<le> ?g w"
    using ito_S2v_value_sq_le[OF Y s] by eventually_elim (use s0 in auto)
  show yi: "integrable M (\<lambda>w. (norm (Y s w))^2)"
    by (rule Bochner_Integration.integrable_bound[OF gi]) (use bd in \<open>auto elim!: eventually_mono\<close>)
  have "(\<integral>w. (norm (Y s w))^2 \<partial>M) \<le> integral\<^sup>L M ?g"
    by (rule integral_mono_AE[OF yi gi bd])
  also have "\<dots> = ito_S2v_moment M s Y"
    unfolding ito_S2v_moment_def ito_S2_moment_def
    using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF s ito_S2v_spaceD[OF Y]]]
    by (intro Bochner_Integration.integral_sum) (simp add: ito_L2_space_iff)
  finally show "(\<integral>w. (norm (Y s w))^2 \<partial>M) \<le> ito_S2v_moment M s Y" .
qed

lemma ito_S2v_sup_L2:
  assumes Y: "Y \<in> ito_S2v_space T"
  shows "ito_S2v_sup T Y \<in> ito_L2_space M"
proof -
  have m: "ito_S2_sup T (\<lambda>t w. Y t w \<bullet> c) \<in> borel_measurable M" if "c \<in> Basis" for c
    using ito_S2_spaceD(3)[OF ito_S2v_spaceD[OF Y that]] by (simp add: ito_L2_space_iff)
  have i: "integrable M (\<lambda>w. (ito_S2_sup T (\<lambda>t w. Y t w \<bullet> c) w)^2)" if "c \<in> Basis" for c
    using ito_S2_spaceD(3)[OF ito_S2v_spaceD[OF Y that]] by (simp add: ito_L2_space_iff)
  have "ito_S2v_sup T Y \<in> borel_measurable M"
    unfolding ito_S2v_sup_def[abs_def] using m by measurable
  moreover have "integrable M (\<lambda>w. (ito_S2v_sup T Y w)^2)"
    unfolding ito_S2v_sup_def by (simp add: sum_nonneg) (intro Bochner_Integration.integrable_sum i)
  ultimately show ?thesis by (simp add: ito_L2_space_iff)
qed

lemma ito_S2v_value_le:
  assumes Y: "Y \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
  shows "AE w in M. \<forall>t\<in>{0..u}. norm (Y t w) \<le> ito_S2v_sup u Y w"
  using ito_S2v_value_sq_le[OF Y u]
  by eventually_elim (auto simp: ito_S2v_sup_def intro: real_le_rsqrt)

lemma ito_S2v_moment_sup:
  assumes Y: "Y \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
  shows "ito_S2v_moment M u Y = (\<integral>w. (ito_S2v_sup u Y w)^2 \<partial>M)"
  unfolding ito_S2v_moment_def ito_S2_moment_def ito_S2v_sup_def
  using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF u ito_S2v_spaceD[OF Y]]]
  by (simp add: sum_nonneg, intro Bochner_Integration.integral_sum[symmetric]) (simp add: ito_L2_space_iff)

lemma ito_S2v_moment_diff_commute:
  "ito_S2v_moment M u (\<lambda>t w. Y t w - Z t w) = ito_S2v_moment M u (\<lambda>t w. Z t w - Y t w)"
  unfolding ito_S2v_moment_def ito_S2_moment_def inner_diff_left
  by (simp only: ito_S2_sup_diff_commute[of u "\<lambda>t w. Y t w \<bullet> _"])

lemma ito_S2v_moment_triangle:
  assumes T: "0 \<le> T" and P: "P \<in> ito_S2v_space T" and Q: "Q \<in> ito_S2v_space T"
    and R: "R \<in> ito_S2v_space T"
  shows "ito_S2v_moment M T (\<lambda>t w. P t w - Q t w) \<le>
    2 * (ito_S2v_moment M T (\<lambda>t w. R t w - P t w) + ito_S2v_moment M T (\<lambda>t w. R t w - Q t w))"
proof -
  have sq: "ito_S2_moment M T (\<lambda>t w. (U t w - V t w) \<bullet> c) =
      (ito_S2_dist T (\<lambda>t w. U t w \<bullet> c) (\<lambda>t w. V t w \<bullet> c))^2"
    if "U \<in> ito_S2v_space T" "V \<in> ito_S2v_space T" "c \<in> Basis" for U V c
    unfolding ito_S2_dist_sq[OF T ito_S2v_spaceD[OF that(1,3)] ito_S2v_spaceD[OF that(2,3)]]
      ito_S2_moment_def by (simp add: inner_diff_left)
  have each: "ito_S2_moment M T (\<lambda>t w. (P t w - Q t w) \<bullet> c) \<le>
      2 * (ito_S2_moment M T (\<lambda>t w. (R t w - P t w) \<bullet> c) + ito_S2_moment M T (\<lambda>t w. (R t w - Q t w) \<bullet> c))"
    if c: "c \<in> Basis" for c
  proof -
    let ?d = "ito_S2_dist T"
    let ?p = "\<lambda>t w. P t w \<bullet> c" and ?q = "\<lambda>t w. Q t w \<bullet> c" and ?r = "\<lambda>t w. R t w \<bullet> c"
    have tri: "?d ?p ?q \<le> ?d ?r ?p + ?d ?r ?q"
      using ito_S2_dist_triangle[OF T ito_S2v_spaceD[OF P c] ito_S2v_spaceD[OF R c] ito_S2v_spaceD[OF Q c]]
        ito_S2_dist_commute[of T ?p ?r] by linarith
    have "(?d ?p ?q)^2 \<le> (?d ?r ?p + ?d ?r ?q)^2"
      by (rule power_mono[OF tri]) (simp add: ito_S2_dist_def)
    also have "\<dots> \<le> 2 * ((?d ?r ?p)^2 + (?d ?r ?q)^2)"
      using zero_le_power2[of "?d ?r ?p - ?d ?r ?q"] by (simp add: power2_eq_square algebra_simps)
    finally show ?thesis using sq[OF P Q c] sq[OF R P c] sq[OF R Q c] by simp
  qed
  show ?thesis unfolding ito_S2v_moment_def
    by (rule order_trans[OF sum_mono[OF each]]) (simp_all add: sum.distrib flip: sum_distrib_left)
qed

lemma ito_S2_moment_cong_AE:
  assumes Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T" and u: "u \<in> {0..T}"
    and eq: "AE w in M. \<forall>t\<in>{0..u}. Y t w = Z t w"
  shows "ito_S2_moment M u Y = ito_S2_moment M u Z"
proof -
  have u0: "0 \<le> u" using u by simp
  have [measurable]: "ito_S2_sup u Y \<in> borel_measurable M" "ito_S2_sup u Z \<in> borel_measurable M"
    by (rule ito_S2_sup_measurable[OF u ito_S2_spaceD(1)[OF Y]],
        rule ito_S2_sup_measurable[OF u ito_S2_spaceD(1)[OF Z]])
  have "AE w in M. ito_S2_sup u Y w = ito_S2_sup u Z w"
    using eq
  proof eventually_elim
    fix w assume e: "\<forall>t\<in>{0..u}. Y t w = Z t w"
    show "ito_S2_sup u Y w = ito_S2_sup u Z w"
      unfolding ito_S2_sup_def ito_S2_esup_def
      by (intro arg_cong[where f=enn2real] SUP_cong refl) (use ito_S2_grid_subset[OF u0] e in auto)
  qed
  then show ?thesis unfolding ito_S2_moment_def by (intro integral_cong_AE) auto
qed

lemma ito_S2v_moment_cong_AE:
  assumes Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
    and eq: "AE w in M. \<forall>t\<in>{0..u}. Y t w = Z t w"
  shows "ito_S2v_moment M u Y = ito_S2v_moment M u Z"
  unfolding ito_S2v_moment_def
proof (rule sum.cong[OF refl])
  fix c :: 'b assume c: "c \<in> Basis"
  show "ito_S2_moment M u (\<lambda>t w. Y t w \<bullet> c) = ito_S2_moment M u (\<lambda>t w. Z t w \<bullet> c)"
    by (rule ito_S2_moment_cong_AE[OF ito_S2v_spaceD[OF Y c] ito_S2v_spaceD[OF Z c] u])
      (use eq in \<open>eventually_elim, auto\<close>)
qed

lemma ito_S2v_moment_zero_iff:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T"
    and zero: "ito_S2v_moment M T (\<lambda>t w. Y t w - Z t w) = 0"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  have each: "AE w in M. \<forall>t\<in>{0..T}. Y t w \<bullet> c = Z t w \<bullet> c" if c: "c \<in> Basis" for c
  proof -
    note y = ito_S2v_spaceD[OF Y c] and z = ito_S2v_spaceD[OF Z c]
    have "ito_S2_moment M T (\<lambda>t w. Y t w \<bullet> c - Z t w \<bullet> c) = 0"
      using zero unfolding ito_S2v_moment_def
      by (subst (asm) sum_nonneg_eq_0_iff) (use c in \<open>auto simp: inner_diff_left ito_S2_moment_def\<close>)
    then have "(ito_S2_dist T (\<lambda>t w. Y t w \<bullet> c) (\<lambda>t w. Z t w \<bullet> c))^2 = 0"
      unfolding ito_S2_dist_sq[OF T y z] ito_S2_moment_def .
    then have "ito_S2_dist T (\<lambda>t w. Y t w \<bullet> c) (\<lambda>t w. Z t w \<bullet> c) = 0" by simp
    then show ?thesis
      unfolding ito_S2_dist_zero_iff[OF T y z] ito_S2_indistinguishable_def .
  qed
  have "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. Y t w \<bullet> c = Z t w \<bullet> c"
    by (rule AE_finite_allI) (use each in auto)
  then show ?thesis by eventually_elim (auto intro: euclidean_eqI)
qed

lemma ito_S2v_limit_unique:
  assumes T: "0 \<le> T" and Y: "\<And>n. Y n \<in> ito_S2v_space T"
    and P: "P \<in> ito_S2v_space T" and Q: "Q \<in> ito_S2v_space T"
    and lp: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. Y n t w - P t w)) \<longlonglongrightarrow> 0"
    and lq: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. Y n t w - Q t w)) \<longlonglongrightarrow> 0"
  shows "AE w in M. \<forall>t\<in>{0..T}. P t w = Q t w"
proof (rule ito_S2v_moment_zero_iff[OF T P Q])
  have lim: "(\<lambda>n. 2 * (ito_S2v_moment M T (\<lambda>t w. Y n t w - P t w) + ito_S2v_moment M T (\<lambda>t w. Y n t w - Q t w)))
      \<longlonglongrightarrow> 2 * (0 + 0)"
    by (intro tendsto_intros lp lq)
  have "ito_S2v_moment M T (\<lambda>t w. P t w - Q t w) \<le> 0"
    using LIMSEQ_le_const[OF lim, of "ito_S2v_moment M T (\<lambda>t w. P t w - Q t w)"]
      ito_S2v_moment_triangle[OF T P Q Y] by auto
  then show "ito_S2v_moment M T (\<lambda>t w. P t w - Q t w) = 0"
    using ito_S2v_moment_nonneg[of M T] by (meson antisym)
qed

subsection \<open>Completeness\<close>

lemma ito_S2_dist_le_moment:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T" and c: "c \<in> Basis"
  shows "ito_S2_dist T (\<lambda>t w. Y t w \<bullet> c) (\<lambda>t w. Z t w \<bullet> c) \<le>
    sqrt (ito_S2v_moment M T (\<lambda>t w. Y t w - Z t w))"
proof -
  let ?d = "ito_S2_dist T (\<lambda>t w. Y t w \<bullet> c) (\<lambda>t w. Z t w \<bullet> c)"
  have "?d^2 = ito_S2_moment M T (\<lambda>t w. (Y t w - Z t w) \<bullet> c)"
    unfolding ito_S2_dist_sq[OF T ito_S2v_spaceD[OF Y c] ito_S2v_spaceD[OF Z c]] ito_S2_moment_def
    by (simp add: inner_diff_left)
  also have "\<dots> \<le> ito_S2v_moment M T (\<lambda>t w. Y t w - Z t w)"
    unfolding ito_S2v_moment_def
    by (rule member_le_sum[OF c]) (simp_all add: ito_S2_moment_def)
  finally show ?thesis by (simp add: real_le_rsqrt)
qed

lemma ito_S2v_summable_limit:
  assumes T: "0 \<le> T" and Y: "\<And>n. Y n \<in> ito_S2v_space T"
    and summ: "summable (\<lambda>n. sqrt (ito_S2v_moment M T (\<lambda>t w. Y (Suc n) t w - Y n t w)))"
  obtains Z where "Z \<in> ito_S2v_space T"
    "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. Y n t w - Z t w)) \<longlonglongrightarrow> 0"
proof -
  let ?d = "\<lambda>n. sqrt (ito_S2v_moment M T (\<lambda>t w. Y (Suc n) t w - Y n t w))"
  let ?Yc = "\<lambda>c n t w. Y n t w \<bullet> c"
  let ?dist = "ito_S2_dist T"
  have tail: "(\<lambda>n. suminf (\<lambda>j. ?d (j + n))) \<longlonglongrightarrow> 0"
    by (rule suminf_exist_split2[OF summ])
  have lim: "\<exists>L. L \<in> ito_S2_space T \<and> (\<lambda>n. ?dist (?Yc c n) L) \<longlonglongrightarrow> 0" if c: "c \<in> Basis" for c
  proof -
    note Yc = ito_S2v_spaceD[OF Y c]
    have step: "?dist (?Yc c n) (?Yc c (Suc n)) \<le> ?d n" for n
      using ito_S2_dist_le_moment[OF T Y[of "Suc n"] Y[of n] c]
        ito_S2_dist_commute[of T "?Yc c n" "?Yc c (Suc n)"] by simp
    have chain: "?dist (?Yc c n) (?Yc c (n + k)) \<le> (\<Sum>j<k. ?d (j + n))" for n k
    proof (induction k)
      case 0
      have "?dist (?Yc c n) (?Yc c n) = 0"
        using ito_S2_dist_zero_iff[OF T Yc Yc] by (simp add: ito_S2_indistinguishable_def)
      then show ?case by simp
    next
      case (Suc k)
      have "?dist (?Yc c n) (?Yc c (n + Suc k)) \<le> ?dist (?Yc c n) (?Yc c (n + k)) + ?dist (?Yc c (n + k)) (?Yc c (Suc (n + k)))"
        using ito_S2_dist_triangle[OF T Yc[of n] Yc[of "n + k"] Yc[of "Suc (n + k)"]] by simp
      also have "\<dots> \<le> (\<Sum>j<k. ?d (j + n)) + ?d (k + n)"
        using Suc.IH step[of "n + k"] by (simp add: add.commute)
      finally show ?case by simp
    qed
    have tail_le: "?dist (?Yc c n) (?Yc c m) \<le> suminf (\<lambda>j. ?d (j + n))" if "n \<le> m" for n m
    proof -
      obtain k where m: "m = n + k" using \<open>n \<le> m\<close> le_Suc_ex by blast
      have "(\<Sum>j<k. ?d (j + n)) \<le> suminf (\<lambda>j. ?d (j + n))"
        by (rule sum_le_suminf) (use summable_iff_shift[of ?d n] summ in simp_all)
      then show ?thesis using chain[of n k] unfolding m by linarith
    qed
    have cauchy: "\<exists>N. \<forall>m n. N \<le> m \<longrightarrow> N \<le> n \<longrightarrow> ?dist (?Yc c m) (?Yc c n) < e" if e: "0 < e" for e
    proof -
      obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> \<bar>suminf (\<lambda>j. ?d (j + n))\<bar> < e / 2"
        using LIMSEQ_D[OF tail, of "e/2"] e by auto
      show ?thesis
      proof (intro exI allI impI)
        fix m n assume m: "N \<le> m" and n: "N \<le> n"
        have "?dist (?Yc c m) (?Yc c n) \<le> ?dist (?Yc c N) (?Yc c m) + ?dist (?Yc c N) (?Yc c n)"
          using ito_S2_dist_triangle[OF T Yc[of m] Yc[of N] Yc[of n]]
            ito_S2_dist_commute[of T "?Yc c m" "?Yc c N"] by linarith
        also have "\<dots> < e/2 + e/2"
          using tail_le[OF m] tail_le[OF n] N[of N] by (intro add_strict_mono) linarith+
        finally show "?dist (?Yc c m) (?Yc c n) < e" by simp
      qed
    qed
    obtain L where "L \<in> ito_S2_space T" "(\<lambda>n. ?dist (?Yc c n) L) \<longlonglongrightarrow> 0"
      by (rule ito_S2_complete[OF T Yc cauchy]) blast
    then show ?thesis by blast
  qed
  then obtain L where L: "\<And>c. c \<in> Basis \<Longrightarrow> L c \<in> ito_S2_space T"
    and Llim: "\<And>c. c \<in> Basis \<Longrightarrow> (\<lambda>n. ?dist (?Yc c n) (L c)) \<longlonglongrightarrow> 0"
    by metis
  let ?Z = "\<lambda>t w. \<Sum>c\<in>Basis. L c t w *\<^sub>R c"
  have Zc: "(\<lambda>t w. ?Z t w \<bullet> c) = L c" if "c \<in> Basis" for c
    using that by (simp add: inner_Basis_sum_scaleR)
  have Z: "?Z \<in> ito_S2v_space T" by (rule ito_S2v_spaceI) (simp add: Zc L)
  have "(\<lambda>n. \<Sum>c\<in>Basis. (?dist (?Yc c n) (L c))^2) \<longlonglongrightarrow> (\<Sum>c\<in>(Basis::'b set). 0^2)"
    by (intro tendsto_sum tendsto_power) (auto intro: Llim)
  moreover have "ito_S2v_moment M T (\<lambda>t w. Y n t w - ?Z t w) = (\<Sum>c\<in>Basis. (?dist (?Yc c n) (L c))^2)" for n
    unfolding ito_S2v_moment_def
  proof (rule sum.cong[OF refl])
    fix c :: 'b assume c: "c \<in> Basis"
    show "ito_S2_moment M T (\<lambda>t w. (Y n t w - ?Z t w) \<bullet> c) = (?dist (?Yc c n) (L c))^2"
      unfolding ito_S2_dist_sq[OF T ito_S2v_spaceD[OF Y c] L[OF c]] ito_S2_moment_def
      using Zc[OF c] by (simp add: inner_diff_left fun_eq_iff)
  qed
  ultimately show thesis by (intro that[OF Z]) simp
qed

end

context brownian_horizon
begin

text \<open>Energy estimate for a finite family of integrands whose squared Euclidean
  norm is dominated by @{term "L * norm (G t w)"} for a process @{term G} in the
  vector S2 space.  Driver-agnostic: the bracket energy is written with the
  explicit identity clock, so the lemma applies to every component of a
  @{locale relative_multi_brownian}.\<close>

lemma brownian_sq_energy_estimate:
  fixes G :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and H :: "'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and L :: real
  assumes G: "G \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
    and L0: "0 \<le> L"
    and H: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (H c)"
    and bd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2"
  shows "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    and "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
    and "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
proof -
  have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  interpret u: brownian_horizon W F u
    by (rule brownian_horizon.intro[OF brownian_horizon.axioms(1)[OF brownian_horizon_axioms]])
      (rule brownian_horizon_axioms.intro[OF u0])
  let ?C = "\<lambda>w. L * ito_S2v_sup u G w"
  note gu = ito_S2v_space_prefix[OF u G]
  have c2: "integrable M (\<lambda>w. (?C w)^2)"
    using ito_S2v_sup_L2[OF gu] by (simp add: ito_L2_space_iff power_mult_distrib)
  have le: "AE w in M. \<forall>t\<in>{0..u}. norm (G t w) \<le> ito_S2v_sup u G w"
    by (rule ito_S2v_value_le[OF gu]) (use u0 in simp)
  have each: "\<bar>H c t w\<bar> \<le> L * norm (G t w)"
    if c: "c \<in> Basis" and s: "(\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2" for c t w
  proof (rule power2_le_imp_le)
    have "(H c t w)^2 \<le> (\<Sum>c\<in>Basis. (H c t w)^2)"
      by (rule member_le_sum[OF c]) simp_all
    then show "\<bar>H c t w\<bar>^2 \<le> (L * norm (G t w))^2" using s by simp
    show "0 \<le> L * norm (G t w)" using L0 by simp
  qed
  show bnd: "AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> ?C w" if c: "c \<in> Basis" for c
    using bd le
  proof eventually_elim
    fix w assume e: "\<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2"
      and l: "\<forall>t\<in>{0..u}. norm (G t w) \<le> ito_S2v_sup u G w"
    show "\<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> ?C w"
    proof
      fix t assume t: "t \<in> {0..u}"
      have "\<bar>H c t w\<bar> \<le> L * norm (G t w)" using each[OF c] e t sub by blast
      also have "\<dots> \<le> ?C w" by (intro mult_left_mono L0 bspec[OF l t])
      finally show "\<bar>H c t w\<bar> \<le> ?C w" .
    qed
  qed
  show L2: "case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    if c: "c \<in> Basis" for c
    by (rule u.brownian_predictable_L2_bound(1)[OF H[OF c] c2 bnd[OF c]])
  have hsq: "AE w in M. \<forall>t\<in>{0..u}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> L^2 * (norm (G t w))^2"
    using bd by eventually_elim (use sub in \<open>auto simp: power_mult_distrib\<close>)
  have sq1: "set_integrable lborel {0<..u} (\<lambda>s. \<integral>w. (H c s w)^2 \<partial>M)"
    and sq3: "(\<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u) =
      (LINT s:{0<..u}|lborel. \<integral>w. (H c s w)^2 \<partial>M)" if c: "c \<in> Basis" for c
    using u.brownian_predictable_square_integrals[OF H[OF c] L2[OF c]] by blast+
  have mi: "set_integrable lborel {0<..u} (\<lambda>s. L^2 * ito_S2v_moment M s G)"
    by (rule set_integrable_subset[OF set_integrable_mult_right[OF ito_S2v_moment_integrable[OF G u]]]) auto
  have "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u) =
      (LINT s:{0<..u}|lborel. \<Sum>c\<in>Basis. \<integral>w. (H c s w)^2 \<partial>M)"
    by (simp add: sq3 set_integral_sum_finite[OF sq1])
  also have "\<dots> \<le> (LINT s:{0<..u}|lborel. L^2 * ito_S2v_moment M s G)"
  proof (rule set_integral_mono[OF set_integrable_sum_finite[OF sq1] mi])
    fix s assume s: "s \<in> {0<..u}"
    then have s0: "0 \<le> s" and su: "s \<in> {0..u}" and sT: "s \<in> {0..T}" using sub by auto
    have hm [measurable]: "H c s \<in> borel_measurable M" if c: "c \<in> Basis" for c
    proof -
      interpret Hc: predictable_process M F 0 "H c" by (rule H[OF c])
      have "adapted F (H c) borel" using Hc.adapted_process_axioms
        by (simp add: adapted_iff_afp_adapted_process)
      then show ?thesis by (rule measurable_F_imp_M[OF adaptedD[OF _ s0]])
    qed
    have ih: "integrable M (\<lambda>w. (H c s w)^2)" if c: "c \<in> Basis" for c
    proof (rule Bochner_Integration.integrable_bound[OF c2])
      show "(\<lambda>w. (H c s w)^2) \<in> borel_measurable M" using hm[OF c] by measurable
      show "AE w in M. norm ((H c s w)^2) \<le> norm ((?C w)^2)"
        using bnd[OF c] by eventually_elim
          (use su in \<open>auto simp: abs_le_square_iff[symmetric] real_norm_def abs_of_nonneg
            mult_nonneg_nonneg L0\<close>)
    qed
    note ex = ito_S2v_expectation_le[OF G sT]
    have "(\<Sum>c\<in>Basis. \<integral>w. (H c s w)^2 \<partial>M) = (\<integral>w. (\<Sum>c\<in>Basis. (H c s w)^2) \<partial>M)"
      by (rule Bochner_Integration.integral_sum[symmetric]) (rule ih)
    also have "\<dots> \<le> (\<integral>w. L^2 * (norm (G s w))^2 \<partial>M)"
      by (rule integral_mono_AE[OF Bochner_Integration.integrable_sum[OF ih]])
        (use ex(1) hsq su in \<open>auto elim: eventually_mono\<close>)
    also have "\<dots> \<le> L^2 * ito_S2v_moment M s G"
      using mult_left_mono[OF ex(2) zero_le_power2[of L]] by simp
    finally show "(\<Sum>c\<in>Basis. \<integral>w. (H c s w)^2 \<partial>M) \<le> L^2 * ito_S2v_moment M s G" .
  qed
  also have "\<dots> = L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
    by (simp add: set_integral_mult_right ito_S2v_moment_closed_prefix[OF G u])
  finally show "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)" .
qed

end

context ito_orthogonal_drivers
begin

text \<open>A finite coordinate sum of own-clock prefix integrals lies in the vector
  S\<open>\<^sup>2\<close> space, and its vector moment is at most four times the sum of the
  column energies.  Freezing each component at the horizon yields a martingale
  on all nonnegative times, Doob's maximal inequality is applied to the
  coordinate sums (not to the individual drivers), and the coordinate sup
  bounds are summed using the Euclidean norm-square identity and the
  own-clock prefix isometry.  No driver-count factor beyond the column sum
  appears, and no exact identity for @{const ito_S2v_sup} is used.\<close>

context
  fixes S :: "'i set" and u :: real
    and P :: "'i \<Rightarrow> 'v::euclidean_space \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes fin: "finite S" and u0: "0 \<le> u"
    and en: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      case_prod (P i c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
begin

lemma ito_vec_integral_process_prefix_S2:
  fixes I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and J :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes ad: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow> adapted_on {0..u} F (I i c) borel"
    and cont: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..u} (\<lambda>t. I i c t w)"
    and cls: "\<And>i c t. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow> t \<in> {0..u} \<Longrightarrow>
      I i c t \<in> ito_horizon.ito_integral_at M F (X i) (A i)
        (case_prod (P i c)) t"
    and coord: "\<And>c t w. c \<in> Basis \<Longrightarrow> t \<in> {0..u} \<Longrightarrow>
      J t w \<bullet> c = (\<Sum>i\<in>S. I i c t w)"
  shows "J \<in> ito_S2v_space u"
    and "ito_S2v_moment M u J \<le>
      4 * (\<Sum>i\<in>S. \<Sum>c\<in>Basis.
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))"
proof -
  let ?Ic = "\<lambda>i c t w. I i c (min t u) w"
  let ?G = "\<lambda>c t w. \<Sum>i\<in>S. ?Ic i c t w"
  have cap: "martingale M F 0 (?Ic i c) \<and> (\<forall>t. 0 \<le> t \<longrightarrow> ?Ic i c t \<in> ito_L2_space M)"
    if i: "i \<in> S" and c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "A i" u
      by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro u0)
    have dapt: "adapted F (?Ic i c) borel"
      unfolding adapted_def adapted_on_def
    proof (intro ballI)
      fix t :: real assume t: "t \<in> {0..}"
      have mt: "min t u \<in> {0..u}" using t u0 by (auto simp: min_def)
      have le: "min t u \<le> t" using t u0 by (auto simp: min_def)
      show "?Ic i c t \<in> measurable (F t) borel"
        by (rule measurable_F_mono[OF le adapted_onD[OF ad[OF i c] mt]])
    qed
    have frz: "u \<le> t \<Longrightarrow> ?Ic i c t = ?Ic i c u" for t
    proof -
      assume t: "u \<le> t"
      have "min t u = u" by (rule min.absorb2) (rule t)
      then show ?thesis by simp
    qed
    have cm: "t \<in> {0..u} \<Longrightarrow> ?Ic i c t \<in> Hi.ito_integral_at (case_prod (P i c)) t" for t
    proof -
      assume t: "t \<in> {0..u}"
      have tu: "t \<le> u" using t by simp
      have "min t u = t" by (rule min.absorb1) (rule tu)
      then show ?thesis using cls[OF i c t] by simp
    qed
    from Hi.ito_integral_process_martingale[OF en[OF i c] dapt frz cm]
    show ?thesis by blast
  qed

  have capm: "martingale M F 0 (?Ic i c)" if i: "i \<in> S" and c: "c \<in> Basis" for i c
    using cap[OF i c, THEN conjunct1] .
  have capL2: "?Ic i c t \<in> ito_L2_space M" if i: "i \<in> S" and c: "c \<in> Basis" and t: "0 \<le> t"
    for i c t
    using cap[OF i c, THEN conjunct2, rule_format, OF t] .
  have Gm: "martingale M F 0 (?G c)" if c: "c \<in> Basis" for c
  proof -
    have step: "martingale M F 0 (?Ic i c)" if i: "i \<in> S" for i
      by (rule capm[OF i c])
    show ?thesis by (rule martingale_sum[OF fin step])
  qed
  have GL2: "?G c t \<in> ito_L2_space M" if c: "c \<in> Basis" and t: "0 \<le> t" for c t
  proof -
    have sum: "?G c t = (\<Sum>i\<in>S. ?Ic i c t)" by (rule ext) (rule fun_sum_apply[symmetric])
    show ?thesis unfolding sum by (rule spaceN_sum) (auto intro: capL2[OF _ c t])
  qed
  have Gcont: "AE w in M. continuous_on {0..u} (\<lambda>t. ?G c t w)" if c: "c \<in> Basis" for c
  proof -
    have "AE w in M. \<forall>i\<in>S. continuous_on {0..u} (\<lambda>t. I i c t w)"
      by (rule AE_finite_allI[OF fin]) (auto intro: cont[OF _ c])
    then show ?thesis
    proof eventually_elim
      fix w assume w: "\<forall>i\<in>S. continuous_on {0..u} (\<lambda>t. I i c t w)"
      have cS: "continuous_on {0..u} (\<lambda>t. \<Sum>i\<in>S. I i c t w)"
        by (rule continuous_on_sum) (use w in auto)
      show "continuous_on {0..u} (\<lambda>t. ?G c t w)"
        by (rule continuous_on_cong[of "{0..u}" "{0..u}" "\<lambda>t. ?G c t w"
              "\<lambda>t. \<Sum>i\<in>S. I i c t w", THEN iffD2])
          (use cS in \<open>auto simp: min_def\<close>)
    qed
  qed

  have perco: "(\<lambda>t w. J t w \<bullet> c) \<in> ito_S2_space u \<and>
      ito_S2_moment M u (\<lambda>t w. J t w \<bullet> c) \<le> 4 * expectation (\<lambda>w. (?G c u w)^2)"
    if c: "c \<in> Basis" for c
  proof -
    have sl: "t \<in> {0..u} \<Longrightarrow> ?G c t \<in> ito_L2_space M" for t
    proof -
      assume t: "t \<in> {0..u}"
      show ?thesis by (rule GL2[OF c]) (use t in simp)
    qed
    obtain D where D1: "D \<in> ito_L2_space M" and D2: "\<forall>w. 0 \<le> D w"
      and D3: "AE w in M. \<forall>t\<in>{0..u}. \<bar>?G c t w\<bar> \<le> D w"
      and D4: "AE w in M. D w = (SUP t\<in>{0..u}. \<bar>?G c t w\<bar>)"
      and D5: "expectation (\<lambda>w. (D w)^2) \<le> 4 * expectation (\<lambda>w. (?G c u w)^2)"
      using ito_continuous_martingale_maximal[OF u0 Gm[OF c] sl Gcont[OF c]] by blast
    have eqG: "?G c t w = J t w \<bullet> c" if t: "t \<in> {0..u}" for t w
    proof -
      have tu: "t \<le> u" using t by simp
      have m: "min t u = t" by (rule min.absorb1) (rule tu)
      show ?thesis using coord[OF c t] m by simp
    qed
    have adJ: "adapted_on {0..u} F (\<lambda>t w. J t w \<bullet> c) borel"
      unfolding adapted_on_def
    proof
      fix t assume t: "t \<in> {0..u}"
      have eqt: "(\<lambda>w. J t w \<bullet> c) = (\<lambda>w. \<Sum>i\<in>S. I i c t w)"
        by (rule ext) (rule coord[OF c t])
      show "(\<lambda>w. J t w \<bullet> c) \<in> borel_measurable (F t)"
        unfolding eqt by (rule borel_measurable_sum) (auto intro: adapted_onD[OF ad[OF _ c] t])
    qed
    have contJ: "AE w in M. continuous_on {0..u} (\<lambda>t. J t w \<bullet> c)"
    proof -
      have "AE w in M. \<forall>i\<in>S. continuous_on {0..u} (\<lambda>t. I i c t w)"
        by (rule AE_finite_allI[OF fin]) (auto intro: cont[OF _ c])
      then show ?thesis
      proof eventually_elim
        fix w assume w: "\<forall>i\<in>S. continuous_on {0..u} (\<lambda>t. I i c t w)"
        have cS: "continuous_on {0..u} (\<lambda>t. \<Sum>i\<in>S. I i c t w)"
          by (rule continuous_on_sum) (use w in auto)
        show "continuous_on {0..u} (\<lambda>t. J t w \<bullet> c)"
          by (rule continuous_on_cong[of "{0..u}" "{0..u}" "\<lambda>t. J t w \<bullet> c"
                "\<lambda>t. \<Sum>i\<in>S. I i c t w", THEN iffD2])
            (use cS coord[OF c] in auto)
      qed
    qed
    have bdJ: "AE w in M. \<forall>t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar> \<le> D w"
      using D3
    proof eventually_elim
      fix w assume w: "\<forall>t\<in>{0..u}. \<bar>?G c t w\<bar> \<le> D w"
      have eqJ: "\<And>t. t \<in> {0..u} \<Longrightarrow> \<bar>J t w \<bullet> c\<bar> = \<bar>?G c t w\<bar>" using eqG by auto
      show "\<forall>t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar> \<le> D w" using w eqJ by auto
    qed
    have S2: "(\<lambda>t w. J t w \<bullet> c) \<in> ito_S2_space u"
      by (rule ito_S2_spaceI_bound[OF u0 adJ contJ D1 bdJ])
    have supD: "AE w in M. ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w = D w"
    proof -
      have s1: "AE w in M. ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w =
          (SUP t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar>)"
        using ito_S2_sup_eq_SUP_AE[where T=u and Y="\<lambda>t w. J t w \<bullet> c", OF contJ]
        by eventually_elim (use u0 in auto)
      have supJ: "(SUP t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar>) = (SUP t\<in>{0..u}. \<bar>?G c t w\<bar>)" for w
      proof (rule SUP_cong[OF refl])
        fix t assume t: "t \<in> {0..u}"
        show "\<bar>J t w \<bullet> c\<bar> = \<bar>?G c t w\<bar>" using eqG[OF t] by simp
      qed
      have s2: "AE w in M. (SUP t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar>) = D w"
        using D4 by eventually_elim (simp add: supJ)
      show ?thesis
        using s1 s2
      proof eventually_elim
        fix w assume a: "ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w = (SUP t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar>)"
          and b: "(SUP t\<in>{0..u}. \<bar>J t w \<bullet> c\<bar>) = D w"
        show "ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w = D w" using a b by simp
      qed
    qed
    have mom: "ito_S2_moment M u (\<lambda>t w. J t w \<bullet> c) \<le> 4 * expectation (\<lambda>w. (?G c u w)^2)"
    proof -
      have m1: "(\<lambda>w. (ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w)^2) \<in> borel_measurable M"
        using ito_S2_spaceD(3)[OF S2] unfolding ito_L2_space_iff by blast
      have m2: "(\<lambda>w. (D w)^2) \<in> borel_measurable M"
        using D1 unfolding ito_L2_space_iff by blast
      have eq: "(\<integral>w. (ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w)^2 \<partial>M) =
          (\<integral>w. (D w)^2 \<partial>M)"
      proof (rule integral_cong_AE[OF m1 m2])
        show "AE w in M. (ito_S2_sup u (\<lambda>t w. J t w \<bullet> c) w)^2 = (D w)^2"
          using supD by eventually_elim simp
      qed
      show ?thesis unfolding ito_S2_moment_def using eq D5 by simp
    qed
    show ?thesis by (intro conjI S2 mom)
  qed

  show "J \<in> ito_S2v_space u"
    by (rule ito_S2v_spaceI, rule perco[THEN conjunct1])
  have momsum: "ito_S2v_moment M u J =
      (\<Sum>c\<in>Basis. ito_S2_moment M u (\<lambda>t w. J t w \<bullet> c))"
    unfolding ito_S2v_moment_def ..
  have step1: "(\<Sum>c\<in>Basis. ito_S2_moment M u (\<lambda>t w. J t w \<bullet> c)) \<le>
      (\<Sum>c\<in>Basis. 4 * expectation (\<lambda>w. (?G c u w)^2))"
    by (rule sum_mono) (rule perco[THEN conjunct2])
  have step2: "(\<Sum>c\<in>Basis. 4 * expectation (\<lambda>w. (?G c u w)^2)) =
      4 * (\<Sum>c\<in>Basis. expectation (\<lambda>w. (?G c u w)^2))"
    by (rule sum_distrib_left[symmetric])
  have eqGu: "?G c u w = J u w \<bullet> c" if c: "c \<in> Basis" for c w
    using coord[OF c] u0 by simp
  have step3: "(\<Sum>c\<in>Basis. expectation (\<lambda>w. (?G c u w)^2)) =
      expectation (\<lambda>w. (norm (J u w))^2)"
  proof -
    have int: "integrable M (\<lambda>w. (?G c u w)^2)" if c: "c \<in> Basis" for c
      using GL2[OF c, of u] u0 unfolding ito_L2_space_iff by blast
    have "(\<Sum>c\<in>Basis. expectation (\<lambda>w. (?G c u w)^2)) =
        expectation (\<lambda>w. \<Sum>c\<in>Basis. (?G c u w)^2)"
      by (rule Bochner_Integration.integral_sum[symmetric]) (rule int)
    also have "\<dots> = expectation (\<lambda>w. (norm (J u w))^2)"
      by (rule Bochner_Integration.integral_cong, rule refl)
        (use u0 in \<open>auto simp: norm_sq_Basis[symmetric] coord[symmetric]\<close>)
    finally show ?thesis .
  qed
  have step4: "expectation (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>S. \<Sum>c\<in>Basis.
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))"
  proof (rule ito_vec_integral_at_prefix_isometry[OF fin u0 en])
    fix i c assume i: "i \<in> S" and c: "(c :: 'v) \<in> Basis"
    show "(\<lambda>w. I i c u w) \<in> ito_horizon.ito_integral_at M F (X i) (A i)
        (case_prod (P i c)) u"
      by (rule cls[OF i c]) (use u0 in simp)
  next
    fix c w assume c: "(c :: 'v) \<in> Basis"
    show "J u w \<bullet> c = (\<Sum>i\<in>S. I i c u w)" by (rule coord[OF c]) (use u0 in simp)
  qed
  show "ito_S2v_moment M u J \<le>
      4 * (\<Sum>i\<in>S. \<Sum>c\<in>Basis.
        integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
          (\<lambda>z. (case_prod (P i c) z)^2))"
    using momsum step1 step2 step3 step4 by simp
qed

end

end

end
