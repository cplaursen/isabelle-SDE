theory Ito_Param_Flow_Regular
  imports Ito_Integral.Ito_Param_Flow
begin

section \<open>A pathwise regular version of a parametric flow\<close>

text \<open>A parametric flow (@{const relative_brownian_motion.ito_lsde_param_flow}) is jointly
  measurable in the parameter, but for each parameter it is only indistinguishable from a
  flow: its paths need not be continuous for every outcome. Here every member is replaced by
  a version that is regular for every outcome on a good set, and that is still jointly
  measurable in the parameter, the initial value and the outcome.

  The path is read only at rational times. It is certified up to a time @{term u} when it is
  uniformly continuous on the rational times in @{term "{0..u}"} and starts at the initial
  value (@{const dyadic_certified}); the regularised path is its extension along dyadic floors
  (@{const dyadic_ext}). The good set asks that the lifetime is positive, and that before the
  lifetime the path is certified and stays in one set of the compact exhaustion of the domain,
  on each rational prefix. All conditions are countable, so the good set is jointly
  measurable. On the good set the regularised path is continuous before the lifetime and stays
  in the domain. For each parameter, almost every outcome is good for every initial value
  simultaneously, and the regularised path is then the flow.\<close>

subsection \<open>Definitions\<close>

definition pflow_cert :: "('p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
  "pflow_cert \<Phi> p x u w \<longleftrightarrow> dyadic_certified (\<lambda>q r. q - x + \<Phi> p x r w) u"

definition pflow_reg :: "('p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "pflow_reg \<Phi> p x t w = dyadic_ext (\<lambda>q r. q - x + \<Phi> p x r w) x t"

definition pflow_good :: "('p \<Rightarrow> real set) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    ('p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> 'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
  "pflow_good G \<Phi> \<zeta> p x w \<longleftrightarrow> 0 < \<zeta> p x w \<and>
    (\<forall>u\<in>\<rat>. 0 \<le> u \<longrightarrow> ennreal u < \<zeta> p x w \<longrightarrow> pflow_cert \<Phi> p x u w \<and>
       (\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> p x q w \<in> ito_lsde_exhaust (G p) n))"

text \<open>The value at the lifetime from the left, read along a sequence. It is the left limit
  whenever that exists (@{text pflow_left_eq}).\<close>

definition pflow_left :: "('p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow>
    'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "pflow_left \<Phi> \<zeta> p x w = Topological_Spaces.lim (\<lambda>n. pflow_reg \<Phi> p x (max 0 (enn2real (\<zeta> p x w) - 1 / real (Suc n))) w)"

definition pflow_has_left :: "('p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow>
    'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
  "pflow_has_left \<Phi> \<zeta> p x w \<longleftrightarrow> \<zeta> p x w < \<infinity> \<and>
    ((\<lambda>t. pflow_reg \<Phi> p x t w) \<longlongrightarrow> pflow_left \<Phi> \<zeta> p x w) (at_left (enn2real (\<zeta> p x w)))"

subsection \<open>Pathwise facts\<close>

lemma Rats_between:
  fixes t u :: real
  assumes "t < u"
  obtains q where "q \<in> \<rat>" "t < q" "q < u"
  using Rats_dense_in_real[of t u] assms by blast

lemma rat_below_lifetime:
  assumes "0 \<le> t" "ennreal t < z"
  obtains u where "u \<in> \<rat>" "t < u" "ennreal u < z"
proof -
  obtain t' where t': "t < t'" "ennreal t' < z" by (rule ennreal_less_between[OF assms(2,1)])
  obtain u where u: "u \<in> \<rat>" "t < u" "u < t'" by (rule Rats_between[OF t'(1)])
  have "ennreal u < ennreal t'" using u assms(1) by (simp add: ennreal_lessI)
  then show thesis using that u t'(2) by (meson less_trans)
qed

text \<open>A compact set covered by an increasing sequence of open sets lies in one of them.\<close>

lemma compact_incseq_open_cover:
  fixes U :: "nat \<Rightarrow> 'b::topological_space set"
  assumes "compact K" "\<And>n. open (U n)" "incseq U" "K \<subseteq> (\<Union>n. U n)"
  obtains n where "K \<subseteq> U n"
proof -
  obtain F where F: "finite F" "K \<subseteq> (\<Union>n\<in>F. U n)"
    by (rule compactE_image[OF assms(1), of UNIV U]) (use assms(2,4) in auto)
  define n where "n = Max (insert 0 F)"
  have "U m \<subseteq> U n" if "m \<in> F" for m
    using assms(3) that F(1) unfolding n_def by (auto simp: incseq_def)
  then have "K \<subseteq> U n" using F(2) by blast
  then show thesis by (rule that)
qed

context
  fixes G :: "'p \<Rightarrow> real set" and \<Phi> :: "'p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and \<zeta> :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal" and p :: 'p and x :: real and w :: 'a
begin

lemma pflow_good_cert:
  assumes "pflow_good G \<Phi> \<zeta> p x w" "0 \<le> t" "ennreal t < \<zeta> p x w"
  obtains u where "t < u" "ennreal u < \<zeta> p x w" "pflow_cert \<Phi> p x u w"
    "\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> p x q w \<in> ito_lsde_exhaust (G p) n"
proof -
  obtain u where u: "u \<in> \<rat>" "t < u" "ennreal u < \<zeta> p x w" by (rule rat_below_lifetime[OF assms(2,3)])
  then show thesis using assms(1,2) that unfolding pflow_good_def by auto
qed

lemma pflow_good_zero:
  assumes "pflow_good G \<Phi> \<zeta> p x w"
  shows "pflow_reg \<Phi> p x 0 w = x"
proof -
  have "pflow_cert \<Phi> p x 0 w" using assms unfolding pflow_good_def by auto
  then show ?thesis unfolding pflow_cert_def pflow_reg_def by (rule dyadic_ext_zero)
qed

lemma pflow_good_continuous:
  assumes "pflow_good G \<Phi> \<zeta> p x w"
  shows "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> p x w} (\<lambda>t. pflow_reg \<Phi> p x t w)"
  unfolding continuous_on_eq_continuous_within
proof
  let ?D = "{t. 0 \<le> t \<and> ennreal t < \<zeta> p x w}"
  fix t assume "t \<in> ?D"
  then obtain u where u: "t < u" "ennreal u < \<zeta> p x w" "pflow_cert \<Phi> p x u w"
    using pflow_good_cert[OF assms] by blast
  have c: "continuous_on {0..u} (\<lambda>t. pflow_reg \<Phi> p x t w)"
    using dyadic_ext_continuous_time[OF u(3)[unfolded pflow_cert_def]] by (simp add: pflow_reg_def)
  have tu: "t \<in> {0..u}" using \<open>t \<in> ?D\<close> u(1) by auto
  have "continuous (at t within ?D \<inter> {..<u}) (\<lambda>t. pflow_reg \<Phi> p x t w)"
    by (rule continuous_within_subset[OF c[unfolded continuous_on_eq_continuous_within, rule_format, OF tu]]) auto
  moreover have "at t within ?D = at t within ?D \<inter> {..<u}"
    by (rule at_within_nhd[of _ "{..<u}"]) (use u(1) in auto)
  ultimately show "continuous (at t within ?D) (\<lambda>t. pflow_reg \<Phi> p x t w)"
    unfolding continuous_within by simp
qed

lemma pflow_good_in_domain:
  assumes "open (G p)" "pflow_good G \<Phi> \<zeta> p x w" "0 \<le> t" "ennreal t < \<zeta> p x w"
  shows "pflow_reg \<Phi> p x t w \<in> G p"
proof -
  let ?Y = "\<lambda>t. pflow_reg \<Phi> p x t w"
  obtain u n where u: "t < u" "pflow_cert \<Phi> p x u w"
    and n: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> q \<le> u \<Longrightarrow> ?Y q \<in> ito_lsde_exhaust (G p) n"
    using pflow_good_cert[OF assms(2-4)] by metis
  have c: "continuous_on {0..u} ?Y"
    using dyadic_ext_continuous_time[OF u(2)[unfolded pflow_cert_def]] by (simp add: pflow_reg_def)
  have "?Y t \<in> closure (ito_lsde_exhaust (G p) n)"
  proof (rule ccontr)
    assume nin: "?Y t \<notin> closure (ito_lsde_exhaust (G p) n)"
    have "open (- closure (ito_lsde_exhaust (G p) n))" by (intro open_Compl closed_closure)
    then obtain e where e: "0 < e" "ball (?Y t) e \<subseteq> - closure (ito_lsde_exhaust (G p) n)"
      using nin by (meson ComplI open_contains_ball)
    have tu: "t \<in> {0..u}" using assms(3) u(1) by simp
    obtain d where d: "0 < d" "\<And>s. s \<in> {0..u} \<Longrightarrow> dist s t < d \<Longrightarrow> dist (?Y s) (?Y t) < e"
      using c tu e(1) unfolding continuous_on_iff by blast
    obtain q where q: "q \<in> \<rat>" "t < q" "q < min u (t + d)"
      using Rats_between[of t "min u (t + d)"] u(1) d(1) by auto
    have q0: "q \<in> {0..u}" using q assms(3) by auto
    have "dist (?Y q) (?Y t) < e" using d(2)[OF q0] q by (simp add: dist_real_def)
    then have "?Y q \<in> - closure (ito_lsde_exhaust (G p) n)" using e(2) by (auto simp: dist_commute)
    moreover have "?Y q \<in> ito_lsde_exhaust (G p) n" using n[OF q(1)] q0 by simp
    ultimately show False using closure_subset by blast
  qed
  then show ?thesis using ito_lsde_exhaust_closure_subset(1)[OF assms(1)] by blast
qed

text \<open>Conversely, if the given path is regular before its lifetime, the outcome is good and
  the regularised path is the given one.\<close>

lemma pflow_good_of_regular:
  fixes Y :: "real \<Rightarrow> real"
  assumes G: "open (G p)" and Y0: "Y 0 = x" and z: "0 < \<zeta> p x w"
    and c: "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> p x w} Y"
    and YG: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> p x w \<Longrightarrow> Y t \<in> G p"
    and \<Phi>Y: "\<And>t. 0 \<le> t \<Longrightarrow> \<Phi> p x t w = Y t"
  shows "pflow_good G \<Phi> \<zeta> p x w"
    and "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> p x w \<Longrightarrow> pflow_reg \<Phi> p x t w = Y t"
proof -
  let ?Z = "\<lambda>q r. q - x + \<Phi> p x r w"
  have cert: "pflow_cert \<Phi> p x u w" and eq: "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> u \<Longrightarrow> pflow_reg \<Phi> p x t w = Y t"
    if u: "0 \<le> u" "ennreal u < \<zeta> p x w" for u
  proof -
    have sub: "{0..u} \<subseteq> {t. 0 \<le> t \<and> ennreal t < \<zeta> p x w}"
      using u by (auto intro: le_less_trans[OF ennreal_leI])
    have cu: "continuous_on {0..u} Y" by (rule continuous_on_subset[OF c sub])
    have uc: "uniformly_continuous_on {0..u} Y"
      by (rule compact_uniformly_continuous[OF cu compact_Icc])
    show cert: "pflow_cert \<Phi> p x u w"
      unfolding pflow_cert_def dyadic_certified_def
    proof (intro conjI allI ballI)
      show "0 \<le> u" by (rule u(1))
      fix N :: nat and q assume "q \<in> dyadic_interval (- real N) (real N)"
      show "?Z q 0 = q" using \<Phi>Y[of 0] Y0 by simp
    next
      fix N k :: nat
      obtain d where d: "0 < d" "\<And>s s'. s \<in> {0..u} \<Longrightarrow> s' \<in> {0..u} \<Longrightarrow> dist s' s < d \<Longrightarrow>
          dist (Y s') (Y s) < inverse (2 * real (Suc k))"
      proof -
        have e: "0 < inverse (2 * real (Suc k))" by simp
        show thesis using uc e that unfolding uniformly_continuous_on_def by blast
      qed
      obtain j :: nat where j: "inverse (real (Suc j)) < min d (inverse (2 * real (Suc k)))"
        using reals_Archimedean[of "min d (inverse (2 * real (Suc k)))"] d(1) by auto
      show "\<exists>j. \<forall>q\<in>dyadic_interval (- real N) (real N). \<forall>q'\<in>dyadic_interval (- real N) (real N).
          \<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> min u (real N) \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> min u (real N) \<longrightarrow>
          \<bar>q - q'\<bar> < inverse (real (Suc j)) \<longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
          \<bar>?Z q r - ?Z q' r'\<bar> \<le> inverse (real (Suc k))"
      proof (intro exI[of _ j] ballI impI)
        fix q q' r r' assume r: "0 \<le> r" "r \<le> min u (real N)" "0 \<le> r'" "r' \<le> min u (real N)"
          and qq: "\<bar>q - q'\<bar> < inverse (real (Suc j))" and rr: "\<bar>r - r'\<bar> < inverse (real (Suc j))"
        have "dist (Y r) (Y r') < inverse (2 * real (Suc k))"
          using d(2)[of r' r] r rr j by (simp add: dist_real_def)
        then have "\<bar>Y r - Y r'\<bar> < inverse (2 * real (Suc k))" by (simp add: dist_real_def)
        moreover have "\<bar>q - q'\<bar> < inverse (2 * real (Suc k))" using qq j by linarith
        moreover have "inverse (2 * real (Suc k)) + inverse (2 * real (Suc k)) = inverse (real (Suc k))"
          by (simp add: field_simps)
        ultimately show "\<bar>?Z q r - ?Z q' r'\<bar> \<le> inverse (real (Suc k))"
          using \<Phi>Y[OF r(1)] \<Phi>Y[OF r(3)] by (simp add: abs_le_iff) linarith
      qed
    qed
    fix t assume t: "0 \<le> t" "t \<le> u"
    have l1: "(\<lambda>k. ?Z (dyadic_floor k x) (dyadic_floor k t)) \<longlonglongrightarrow> pflow_reg \<Phi> p x t w"
      using dyadic_ext_tendsto[OF cert[unfolded pflow_cert_def] t] by (simp add: pflow_reg_def)
    have ft: "dyadic_floor k t \<in> {0..u}" for k
      using dyadic_floor_nonneg[OF t(1)] dyadic_floor_le[of k t] t(2) by auto
    have "(\<lambda>k. Y (dyadic_floor k t)) \<longlonglongrightarrow> Y t"
    proof -
      have "continuous (at t within {0..u}) Y" using cu t by (simp add: continuous_on_eq_continuous_within)
      then show ?thesis using ft dyadic_floor_lim[of t]
        by (auto simp: continuous_within_sequentially comp_def)
    qed
    then have "(\<lambda>k. dyadic_floor k x - x + Y (dyadic_floor k t)) \<longlonglongrightarrow> x - x + Y t"
      by (intro tendsto_intros dyadic_floor_lim)
    moreover have "?Z (dyadic_floor k x) (dyadic_floor k t) = dyadic_floor k x - x + Y (dyadic_floor k t)" for k
      using \<Phi>Y[OF dyadic_floor_nonneg[OF t(1)]] by simp
    ultimately show "pflow_reg \<Phi> p x t w = Y t" using LIMSEQ_unique[OF l1] by simp
  qed
  show eqt: "pflow_reg \<Phi> p x t w = Y t" if t: "0 \<le> t" "ennreal t < \<zeta> p x w" for t
  proof -
    obtain u where "u \<in> \<rat>" "t < u" "ennreal u < \<zeta> p x w" by (rule rat_below_lifetime[OF t])
    then show ?thesis using eq[of u t] t by simp
  qed
  show "pflow_good G \<Phi> \<zeta> p x w"
    unfolding pflow_good_def
  proof (intro conjI ballI impI z)
    fix u assume u: "u \<in> \<rat>" "0 \<le> u" "ennreal u < \<zeta> p x w"
    show "pflow_cert \<Phi> p x u w" by (rule cert[OF u(2,3)])
    have sub: "{0..u} \<subseteq> {t. 0 \<le> t \<and> ennreal t < \<zeta> p x w}"
      using u by (auto intro: le_less_trans[OF ennreal_leI])
    have K: "compact (Y ` {0..u})"
      by (rule compact_continuous_image[OF continuous_on_subset[OF c sub] compact_Icc])
    have "Y ` {0..u} \<subseteq> (\<Union>n. ito_lsde_exhaust (G p) n)"
      using YG sub ito_lsde_exhaust_UN[OF G] by blast
    then obtain n where n: "Y ` {0..u} \<subseteq> ito_lsde_exhaust (G p) n"
      by (rule compact_incseq_open_cover[OF K open_ito_lsde_exhaust incseq_ito_lsde_exhaust])
    show "\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> p x q w \<in> ito_lsde_exhaust (G p) n"
      using n eq[OF u(2,3)] by (intro exI[of _ n]) auto
  qed
qed

text \<open>The value from the left is the left limit at the lifetime, when that exists.\<close>

lemma pflow_left_eq:
  assumes "0 < \<zeta> p x w" "\<zeta> p x w < \<infinity>"
    and "((\<lambda>t. pflow_reg \<Phi> p x t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> p x w)))"
  shows "pflow_left \<Phi> \<zeta> p x w = l"
proof -
  let ?z = "enn2real (\<zeta> p x w)"
  have z: "0 < ?z" using assms(1,2) by (simp add: enn2real_positive_iff)
  have "(\<lambda>n. max 0 (?z - 1 / real (Suc n))) \<longlonglongrightarrow> max 0 (?z - 0)"
    by (intro tendsto_intros LIMSEQ_Suc[OF lim_const_over_n])
  then have "(\<lambda>n. max 0 (?z - 1 / real (Suc n))) \<longlonglongrightarrow> ?z" using z by simp
  moreover have "\<forall>\<^sub>F n in sequentially. max 0 (?z - 1 / real (Suc n)) < ?z" using z by simp
  ultimately have "filterlim (\<lambda>n. max 0 (?z - 1 / real (Suc n))) (at_left ?z) sequentially"
    by (intro tendsto_imp_filterlim_at_left) simp_all
  from filterlim_compose[OF assms(3) this]
  show ?thesis unfolding pflow_left_def by (rule limI)
qed

end


subsection \<open>Left limits along rational times\<close>

text \<open>Left limits of a path that is continuous before @{term z} are tested along rational times.\<close>


lemma left_limit_rat_iff:
  fixes Y Ym :: "real \<Rightarrow> real"
  assumes z: "0 < z" and c: "continuous_on {0..<z} Y" and YY: "\<And>t. 0 \<le> t \<Longrightarrow> Ym t = Y t"
  shows "(Y \<longlongrightarrow> Ym z) (at_left z) \<longleftrightarrow>
    (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
       \<bar>Ym q - Ym z\<bar> \<le> 1 / real (Suc n))"
proof -
  have Ymz: "Ym z = Y z" using YY z by simp
  show ?thesis unfolding Ymz
  proof (intro iffI allI)
    fix n assume L: "(Y \<longlongrightarrow> Y z) (at_left z)"
    have "\<forall>\<^sub>F y in at_left z. dist (Y y) (Y z) < 1 / real (Suc n)"
      by (rule tendstoD[OF L]) simp
    then have "\<exists>b<z. \<forall>y>b. y < z \<longrightarrow> dist (Y y) (Y z) < 1 / real (Suc n)"
      by (simp add: eventually_at_left_field)
    then obtain b where b: "b < z" "\<And>y. b < y \<Longrightarrow> y < z \<Longrightarrow> dist (Y y) (Y z) < 1 / real (Suc n)"
      by blast
    obtain m where m: "inverse (real (Suc m)) < z - b"
      using reals_Archimedean[of "z - b"] b(1) by auto
    show "\<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
    proof (rule exI[of _ m], intro ballI impI)
      fix q assume "q \<in> \<rat>" and q: "z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q"
      then have "b < q" using m by (simp add: inverse_eq_divide)
      then show "\<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
        using b(2)[of q] q YY[of q] by (simp add: dist_real_def)
    qed
  next
    assume H: "\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
    show "(Y \<longlongrightarrow> Y z) (at_left z)"
      unfolding tendsto_iff
    proof (intro allI impI)
      fix e :: real assume e: "0 < e"
      obtain n where n: "inverse (real (Suc n)) < e" using reals_Archimedean[OF e] by blast
      obtain m where m: "\<And>q. q \<in> \<rat> \<Longrightarrow> z - 1 / real (Suc m) < q \<Longrightarrow> q < z \<Longrightarrow> 0 \<le> q \<Longrightarrow>
          \<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
        using H by blast
      define b where "b = max (z - 1 / real (Suc m)) 0"
      have bz: "b < z" using z by (simp add: b_def)
      have key: "\<bar>Y y - Y z\<bar> \<le> 1 / real (Suc n)" if y: "b < y" "y < z" for y
      proof (rule ccontr)
        assume "\<not> ?thesis"
        then have gt: "1 / real (Suc n) < \<bar>Y y - Y z\<bar>" by simp
        have yA: "y \<in> {0..<z}" using y by (auto simp: b_def)
        obtain d where d: "0 < d" "\<And>y'. y' \<in> {0..<z} \<Longrightarrow> dist y' y < d \<Longrightarrow>
            dist (Y y') (Y y) < \<bar>Y y - Y z\<bar> - 1 / real (Suc n)"
          using c yA gt unfolding continuous_on_iff by (metis diff_gt_0_iff_gt)
        obtain q where q: "q \<in> \<rat>" "max b (y - d) < q" "q < y"
          using Rats_dense_in_real[of "max b (y - d)" y] d(1) y(1) by auto
        have qb: "b < q" and qd: "y - d < q" using q by simp_all
        have q0: "0 \<le> q" using qb by (simp add: b_def)
        have "dist (Y q) (Y y) < \<bar>Y y - Y z\<bar> - 1 / real (Suc n)"
          using d(2)[of q] q0 q(3) y(2) qd by (auto simp: dist_real_def)
        moreover have "\<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
          using m[OF q(1)] qb q(3) y(2) q0 by (auto simp: b_def)
        ultimately show False
          using YY[OF q0] abs_triangle_ineq[of "Y y - Y q" "Y q - Y z"]
          by (simp add: dist_real_def abs_minus_commute)
      qed
      show "\<forall>\<^sub>F y in at_left z. dist (Y y) (Y z) < e"
        unfolding eventually_at_left_field
      proof (rule exI[of _ b], intro conjI allI impI)
        show "b < z" by (rule bz)
        fix y assume "b < y" "y < z"
        then show "dist (Y y) (Y z) < e"
          using key[of y] n by (simp add: dist_real_def inverse_eq_divide)
      qed
    qed
  qed
qed


subsection \<open>Measurability\<close>

text \<open>The family is assumed jointly measurable in the parameter, the initial value, time
  (on bounded intervals) and the outcome, on the whole product space; the lifetime is
  jointly measurable. @{text ito_lsde_param_flow_total} below
  provides such a version of a parametric flow.\<close>

context
  fixes P :: "'p measure" and A :: "'a measure" and \<Phi> :: "'p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes \<Phi>m: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((p, x), s, w). \<Phi> p x s w) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
begin

lemma pflow_Z_measurable:
  assumes t: "0 \<le> t"
  shows "(\<lambda>(z, s, w). snd z - snd (fst z) + \<Phi> (fst (fst z)) (snd (fst z)) s w) \<in>
    borel_measurable (((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
proof -
  have h: "(\<lambda>v. (fst (fst v), snd v)) \<in> ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A
      \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
    by measurable
  from measurable_compose[OF h \<Phi>m[OF t]]
  have [measurable]: "(\<lambda>v. \<Phi> (fst (fst (fst v))) (snd (fst (fst v))) (fst (snd v)) (snd (snd v))) \<in>
      borel_measurable (((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
    by (simp add: case_prod_unfold)
  show ?thesis unfolding case_prod_unfold by measurable
qed

lemma pflow_cert_measurable:
  assumes u: "0 \<le> u"
  shows "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A) (\<lambda>((p, x), w). pflow_cert \<Phi> p x u w)"
proof -
  have c: "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..u} \<Otimes>\<^sub>M A)
      (\<lambda>(z, s, w). dyadic_certified (\<lambda>q r. q - snd z + \<Phi> (fst z) (snd z) r w) s)"
    using dyadic_certified_param_measurable[OF pflow_Z_measurable[OF u] u] by simp
  have h: "(\<lambda>v. (fst v, u, snd v)) \<in> (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M
      (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..u} \<Otimes>\<^sub>M A"
    by (intro measurable_Pair measurable_fst measurable_snd measurable_restrict_space2) (use u in auto)
  from measurable_compose[OF h c] show ?thesis
    by (simp add: case_prod_unfold pflow_cert_def)
qed

lemma pflow_reg_measurable_le:
  assumes t: "0 \<le> t"
  shows "(\<lambda>((p, x), s, w). pflow_reg \<Phi> p x s w) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
proof -
  have e: "(\<lambda>(z, s, w). dyadic_ext (\<lambda>q r. q - snd (fst z) + \<Phi> (fst (fst z)) (snd (fst z)) r w) (snd z) s) \<in>
      borel_measurable (((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
    using dyadic_ext_param_measurable[OF pflow_Z_measurable[OF t]] by simp
  have h: "(\<lambda>v. ((fst v, snd (fst v)), snd v)) \<in> (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M
      ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
    by measurable
  from measurable_compose[OF h e] show ?thesis
    by (simp add: case_prod_unfold pflow_reg_def)
qed

lemma pflow_reg_measurable:
  "(\<lambda>((p, x), t, w). pflow_reg \<Phi> p x (max 0 t) w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M A)"
proof -
  have mp: "(\<lambda>v. (fst v, min (real n) (max 0 (fst (snd v))), snd (snd v))) \<in>
      (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..real n} \<Otimes>\<^sub>M A" for n :: nat
    by (intro measurable_Pair measurable_fst measurable_restrict_space2 measurable_compose[OF measurable_snd measurable_snd])
      (auto intro!: measurable_compose[OF measurable_snd measurable_fst])
  have fn: "(\<lambda>v. pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (min (real n) (max 0 (fst (snd v)))) (snd (snd v))) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M A)" for n :: nat
    using measurable_compose[OF mp pflow_reg_measurable_le[of "real n"]] by (simp add: case_prod_unfold)
  show ?thesis
    unfolding case_prod_unfold
  proof (rule borel_measurable_LIMSEQ_metric[OF fn])
    fix v :: "('p \<times> real) \<times> real \<times> 'a"
    obtain n0 :: nat where "max 0 (fst (snd v)) \<le> real n0" using real_arch_simple by blast
    then have "\<forall>n\<ge>n0. min (real n) (max 0 (fst (snd v))) = max 0 (fst (snd v))"
      by (auto simp: min_def)
    then show "(\<lambda>n. pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (min (real n) (max 0 (fst (snd v)))) (snd (snd v)))
        \<longlonglongrightarrow> pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 (fst (snd v))) (snd (snd v))"
      by (intro tendsto_eventually) (auto simp: eventually_sequentially intro!: exI[of _ n0])
  qed
qed

lemma pflow_reg_at_measurable:
  assumes T: "T \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)"
  shows "(\<lambda>v. pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 (T v)) (snd v)) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)"
proof -
  have h: "(\<lambda>v. (fst v, T v, snd v)) \<in> (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M A"
    using T by measurable
  from measurable_compose[OF h pflow_reg_measurable] show ?thesis by (simp add: case_prod_unfold)
qed

context
  fixes \<zeta> :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal" and G :: "'p \<Rightarrow> real set"
  assumes \<zeta>m: "(\<lambda>((p, x), w). \<zeta> p x w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)"
    and Um: "\<And>n. {(p, y). p \<in> space P \<and> y \<in> ito_lsde_exhaust (G p) n} \<in> sets (P \<Otimes>\<^sub>M borel)"
begin

lemma pflow_left_measurable:
  "(\<lambda>((p, x), w). pflow_left \<Phi> \<zeta> p x w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)"
proof -
  have [measurable]: "(\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)"
    using \<zeta>m by (simp add: case_prod_unfold)
  have "(\<lambda>v. pflow_reg \<Phi> (fst (fst v)) (snd (fst v))
      (max 0 (enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) - 1 / real (Suc n))) (snd v)) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)" for n
    by (rule pflow_reg_at_measurable) measurable
  then show ?thesis
    unfolding pflow_left_def case_prod_unfold by (rule borel_measurable_lim_metric)
qed

lemma pflow_good_measurable:
  "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A) (\<lambda>((p, x), w). pflow_good G \<Phi> \<zeta> p x w)"
proof -
  let ?X = "(P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A"
  have [measurable]: "(\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<in> borel_measurable ?X"
    using \<zeta>m by (simp add: case_prod_unfold)
  have regq: "(\<lambda>v. pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v)) \<in> borel_measurable ?X" if "0 \<le> q" for q
    using pflow_reg_at_measurable[of "\<lambda>_. q"] that by simp
  have exq: "Measurable.pred ?X (\<lambda>v. pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v) \<in> ito_lsde_exhaust (G (fst (fst v))) n)"
    if q: "0 \<le> q" for q n
  proof -
    have h: "(\<lambda>v. (fst (fst v), pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v))) \<in> ?X \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M borel"
      by (intro measurable_Pair regq[OF q]) measurable
    have "Measurable.pred ?X (\<lambda>v. (fst (fst v), pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v)) \<in>
        {(p, y). p \<in> space P \<and> y \<in> ito_lsde_exhaust (G p) n})"
      by (rule pred_sets2[OF Um h])
    then show ?thesis
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: space_pair_measure)
  qed
  have cert: "Measurable.pred ?X (\<lambda>v. pflow_cert \<Phi> (fst (fst v)) (snd (fst v)) u (snd v))" if "0 \<le> u" for u
    using pflow_cert_measurable[OF that] by (simp add: case_prod_unfold)
  have step: "Measurable.pred ?X (\<lambda>v. 0 \<le> u \<longrightarrow> ennreal u < \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<longrightarrow>
      pflow_cert \<Phi> (fst (fst v)) (snd (fst v)) u (snd v) \<and>
      (\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v) \<in> ito_lsde_exhaust (G (fst (fst v))) n))"
    for u
  proof (cases "0 \<le> u")
    case True
    have "Measurable.pred ?X (\<lambda>v. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow>
        pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v) \<in> ito_lsde_exhaust (G (fst (fst v))) n)" for n
    proof (rule measurable_pred_countable[OF countable_rat])
      fix q show "Measurable.pred ?X (\<lambda>v. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow>
          pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v) \<in> ito_lsde_exhaust (G (fst (fst v))) n)"
        by (cases "0 \<le> q") (use exq in auto)
    qed
    then show ?thesis using cert[OF True] by measurable
  qed simp
  have "Measurable.pred ?X (\<lambda>v. 0 < \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<and> (\<forall>u\<in>\<rat>. 0 \<le> u \<longrightarrow>
      ennreal u < \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<longrightarrow>
      pflow_cert \<Phi> (fst (fst v)) (snd (fst v)) u (snd v) \<and>
      (\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) q (snd v) \<in> ito_lsde_exhaust (G (fst (fst v))) n)))"
    using measurable_pred_countable[OF countable_rat step] by measurable
  then show ?thesis by (simp add: pflow_good_def case_prod_unfold)
qed

text \<open>On the good set, the existence of the left limit at the lifetime is decided along rational
  times.\<close>

lemma pflow_has_left_rat:
  assumes g: "pflow_good G \<Phi> \<zeta> p x w" and fin: "\<zeta> p x w < \<infinity>"
  shows "pflow_has_left \<Phi> \<zeta> p x w \<longleftrightarrow>
    (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. enn2real (\<zeta> p x w) - 1 / real (Suc m) < q \<and> q < enn2real (\<zeta> p x w) \<and> 0 \<le> q \<longrightarrow>
       \<bar>pflow_reg \<Phi> p x (max 0 q) w - pflow_left \<Phi> \<zeta> p x w\<bar> \<le> 1 / real (Suc n))"
proof -
  define z where "z = enn2real (\<zeta> p x w)"
  have \<zeta>z: "\<zeta> p x w = ennreal z" using fin unfolding z_def by (cases "\<zeta> p x w") auto
  have z0: "0 \<le> z" unfolding z_def by simp
  have zp: "0 < z" using g \<zeta>z unfolding pflow_good_def by (simp add: ennreal_less_zero_iff)
  define Y where "Y s = (if s = z then pflow_left \<Phi> \<zeta> p x w else pflow_reg \<Phi> p x s w)" for s
  have "{t. 0 \<le> t \<and> ennreal t < \<zeta> p x w} = {0..<z}" using \<zeta>z z0 by (auto simp: ennreal_less_iff)
  then have c0: "continuous_on {0..<z} (\<lambda>t. pflow_reg \<Phi> p x t w)"
    using pflow_good_continuous[OF g] by simp
  have c: "continuous_on {0..<z} Y"
    by (rule continuous_on_cong[THEN iffD1, OF refl _ c0]) (auto simp: Y_def)
  have ev: "eventually (\<lambda>s. pflow_reg \<Phi> p x s w = Y s) (at_left z)"
    unfolding eventually_at_filter by (auto simp: Y_def)
  have "pflow_has_left \<Phi> \<zeta> p x w \<longleftrightarrow> ((\<lambda>s. pflow_reg \<Phi> p x s w) \<longlongrightarrow> pflow_left \<Phi> \<zeta> p x w) (at_left z)"
    unfolding pflow_has_left_def z_def using fin by simp
  also have "\<dots> \<longleftrightarrow> (Y \<longlongrightarrow> Y z) (at_left z)"
    using tendsto_cong[OF ev, of "pflow_left \<Phi> \<zeta> p x w"] unfolding Y_def[abs_def] by simp
  also have "\<dots> \<longleftrightarrow> (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
       \<bar>Y q - Y z\<bar> \<le> 1 / real (Suc n))"
    by (rule left_limit_rat_iff[OF zp c]) simp
  also have "\<dots> \<longleftrightarrow> (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
       \<bar>pflow_reg \<Phi> p x (max 0 q) w - pflow_left \<Phi> \<zeta> p x w\<bar> \<le> 1 / real (Suc n))"
  proof -
    have "(z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow> \<bar>Y q - Y z\<bar> \<le> 1 / real (Suc n)) \<longleftrightarrow>
        (z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
         \<bar>pflow_reg \<Phi> p x (max 0 q) w - pflow_left \<Phi> \<zeta> p x w\<bar> \<le> 1 / real (Suc n))" for m n q
      by (auto simp: Y_def max_absorb2)
    then show ?thesis by simp
  qed
  finally show ?thesis unfolding z_def .
qed

lemma pflow_good_left_measurable:
  "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A) (\<lambda>((p, x), w). pflow_good G \<Phi> \<zeta> p x w \<and> pflow_has_left \<Phi> \<zeta> p x w)"
proof -
  let ?X = "(P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A"
  have [measurable]: "(\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<in> borel_measurable ?X"
    using \<zeta>m by (simp add: case_prod_unfold)
  have [measurable]: "(\<lambda>v. pflow_left \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<in> borel_measurable ?X"
    using pflow_left_measurable by (simp add: case_prod_unfold)
  have [measurable]: "(\<lambda>v. pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 q) (snd v)) \<in> borel_measurable ?X" for q
    using pflow_reg_at_measurable[of "\<lambda>_. q"] by simp
  have [measurable]: "Measurable.pred ?X (\<lambda>v. pflow_good G \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v))"
    using pflow_good_measurable by (simp add: case_prod_unfold)
  have C: "Measurable.pred ?X (\<lambda>v. \<forall>n. \<exists>m. \<forall>q\<in>\<rat>.
      enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) - 1 / real (Suc m) < q \<and>
      q < enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<and> 0 \<le> q \<longrightarrow>
      \<bar>pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 q) (snd v) - pflow_left \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v)\<bar>
        \<le> 1 / real (Suc n))"
    by (intro pred_intros_countable measurable_pred_countable[OF countable_rat]) measurable
  have "Measurable.pred ?X (\<lambda>v. pflow_good G \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<and>
      \<zeta> (fst (fst v)) (snd (fst v)) (snd v) < \<infinity> \<and> (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>.
      enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) - 1 / real (Suc m) < q \<and>
      q < enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<and> 0 \<le> q \<longrightarrow>
      \<bar>pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 q) (snd v) - pflow_left \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v)\<bar>
        \<le> 1 / real (Suc n)))"
    using C by measurable
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated])
      (use pflow_has_left_rat in \<open>auto simp: case_prod_unfold pflow_has_left_def\<close>)
qed

end

end


subsection \<open>Parametric flows\<close>

context relative_brownian_motion
begin

text \<open>A parametric flow that is jointly measurable on the whole product space, not only on the
  graph of the domain: off the domain the path is the initial value and the lifetime is 0.\<close>

theorem ito_lsde_param_flow_total:
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((p, x), s, w). \<Phi> p x s w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M)"
    and "(\<lambda>((p, x), w). \<zeta> p x w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M)"
    and "\<And>p x w. x \<notin> G p \<Longrightarrow> \<zeta> p x w = 0"
proof -
  let ?Gs = "{(p, x). p \<in> space P \<and> x \<in> G p}"
  let ?PB = "P \<Otimes>\<^sub>M (borel :: real measure)"
  let ?Q = "restrict_space ?PB ?Gs"
  obtain \<Phi> \<zeta> where fl: "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets (?Q \<Otimes>\<^sub>M ito_augment M F t)"
    by (rule ito_lsde_param_flow_stopping[OF coeffs]) blast
  have Gs: "?Gs \<in> sets ?PB" using coeffs unfolding ito_lsde_param_coeffs_def by blast
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have idA: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M ito_augment M F t" for t
    by (rule measurable_from_subalg[OF Aug.subalgebra_F measurable_ident_sets]) simp
  have pf: "\<And>p. p \<in> space P \<Longrightarrow> \<exists>\<Phi>' \<zeta>'. ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>' \<and>
       (AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w))"
    and jm: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((p, x), s, w). \<Phi> p x s w) \<in>
      borel_measurable (?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
    and lt: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t} \<in>
      sets (?Q \<Otimes>\<^sub>M ito_augment M F t)"
    using fl unfolding ito_lsde_param_flow_def by blast+
  define \<Phi>0 where "\<Phi>0 p x s w = (if x \<in> G p then \<Phi> p x s w else x)" for p x s w
  define \<zeta>0 where "\<zeta>0 p x w = (if x \<in> G p then \<zeta> p x w else 0)" for p x w
  show thesis
  proof (rule that[of \<Phi>0 \<zeta>0])
    show "ito_lsde_param_flow P G b \<sigma> \<Phi>0 \<zeta>0"
      unfolding ito_lsde_param_flow_def
    proof (intro conjI ballI allI impI)
      fix p assume "p \<in> space P"
      then obtain \<Phi>' \<zeta>' where "ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>'"
        and "AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w)"
        using pf by blast
      then show "\<exists>\<Phi>' \<zeta>'. ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>' \<and>
          (AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta>0 p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi>0 p x t w))"
        by (auto simp: \<Phi>0_def \<zeta>0_def)
    next
      fix t :: real assume t: "0 \<le> t"
      show "(\<lambda>((p, x), s, w). \<Phi>0 p x s w) \<in>
          borel_measurable (?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
        by (rule measurable_cong[THEN iffD1, OF _ jm[OF t]])
          (auto simp: space_pair_measure space_restrict_space \<Phi>0_def)
    next
      fix t :: real assume t: "0 \<le> t"
      have "{((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta>0 p x w < ennreal t} =
          {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t}"
        by (auto simp: \<zeta>0_def)
      then show "{((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta>0 p x w < ennreal t} \<in>
          sets (?Q \<Otimes>\<^sub>M ito_augment M F t)"
        using lt[OF t] by simp
    qed
  next
    fix t :: real assume t: "0 \<le> t"
    let ?X = "?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M"
    let ?C = "{v. fst v \<in> ?Gs}"
    have C: "{v \<in> space ?X. fst v \<in> ?Gs} \<in> sets ?X"
      by (rule pred_sets2[OF Gs measurable_fst, unfolded pred_def])
    have h: "(\<lambda>v. v) \<in> restrict_space ?X ?C \<rightarrow>\<^sub>M ?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t"
    proof (rule measurable_Pair[where f=fst and g=snd, simplified])
      show "fst \<in> restrict_space ?X ?C \<rightarrow>\<^sub>M ?Q"
        by (rule measurable_restrict_space3[OF measurable_fst]) auto
      have "(\<lambda>v. (fst (snd v), snd (snd v))) \<in> ?X \<rightarrow>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t"
        by (intro measurable_Pair measurable_compose[OF measurable_snd measurable_fst]
            measurable_compose[OF measurable_compose[OF measurable_snd measurable_snd] idA])
      then show "snd \<in> restrict_space ?X ?C \<rightarrow>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t"
        by (intro measurable_restrict_space1) simp
    qed
    have f: "(\<lambda>v. \<Phi> (fst (fst v)) (snd (fst v)) (fst (snd v)) (snd (snd v))) \<in> borel_measurable (restrict_space ?X ?C)"
      using measurable_compose[OF h jm[OF t]] by (simp add: case_prod_unfold)
    have g: "(\<lambda>v. snd (fst v)) \<in> borel_measurable (restrict_space ?X {v. fst v \<notin> ?Gs})"
      by (intro measurable_restrict_space1) measurable
    have "(\<lambda>v. if fst v \<in> ?Gs then \<Phi> (fst (fst v)) (snd (fst v)) (fst (snd v)) (snd (snd v)) else snd (fst v))
        \<in> borel_measurable ?X"
      using f g C by (subst measurable_If_restrict_space_iff) auto
    then show "(\<lambda>((p, x), s, w). \<Phi>0 p x s w) \<in> borel_measurable ?X"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: space_pair_measure space_restrict_space \<Phi>0_def split: if_splits)
  next
    let ?Y = "?PB \<Otimes>\<^sub>M M"
    have GM: "?Gs \<times> space M \<in> sets ?Y" using Gs by (intro pair_measureI) auto
    have hY: "(\<lambda>v. v) \<in> restrict_space ?Y (?Gs \<times> space M) \<rightarrow>\<^sub>M ?Q \<Otimes>\<^sub>M ito_augment M F r" for r
    proof (rule measurable_Pair[where f=fst and g=snd, simplified])
      show "fst \<in> restrict_space ?Y (?Gs \<times> space M) \<rightarrow>\<^sub>M ?Q"
        by (rule measurable_restrict_space3[OF measurable_fst]) auto
      show "snd \<in> restrict_space ?Y (?Gs \<times> space M) \<rightarrow>\<^sub>M ito_augment M F r"
        by (intro measurable_restrict_space1 measurable_compose[OF measurable_snd idA])
    qed
    show "(\<lambda>((p, x), w). \<zeta>0 p x w) \<in> borel_measurable ?Y"
    proof (rule borel_measurableI_le)
      fix y :: ennreal
      show "{v \<in> space ?Y. (\<lambda>((p, x), w). \<zeta>0 p x w) v \<le> y} \<in> sets ?Y"
      proof (cases y rule: ennreal_cases)
        case (real r)
        let ?S = "{((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal r}"
        have "(\<lambda>v. v) -` ?S \<inter> space (restrict_space ?Y (?Gs \<times> space M)) \<in> sets (restrict_space ?Y (?Gs \<times> space M))"
          by (rule measurable_sets[OF hY st[OF real(1)]])
        moreover have "(\<lambda>v. v) -` ?S \<inter> space (restrict_space ?Y (?Gs \<times> space M)) = ?S"
          by (auto simp: space_restrict_space space_pair_measure)
        ultimately have S: "?S \<in> sets ?Y"
          using GM by (simp add: sets_restrict_space_iff Int_absorb2 sets.sets_into_space)
        have [measurable]: "Measurable.pred ?Y (\<lambda>v. fst v \<in> ?Gs)" by (rule pred_sets2[OF Gs measurable_fst])
        have "Measurable.pred ?Y (\<lambda>v. fst v \<notin> ?Gs)" by measurable
        then have N: "{v \<in> space ?Y. fst v \<notin> ?Gs} \<in> sets ?Y" by (simp add: pred_def)
        have "{v \<in> space ?Y. (\<lambda>((p, x), w). \<zeta>0 p x w) v \<le> y} = ?S \<union> {v \<in> space ?Y. fst v \<notin> ?Gs}"
          using real by (auto simp: \<zeta>0_def space_pair_measure split: if_splits)
        then show ?thesis using S N by simp
      next
        case top
        then show ?thesis by simp
      qed
    qed
  next
    fix p x w assume "x \<notin> G p"
    then show "\<zeta>0 p x w = 0" by (simp add: \<zeta>0_def)
  qed
qed

text \<open>For each parameter, almost every outcome is good for every initial value of the
  domain at once, and the regularised path is then the flow of the per-parameter clause.\<close>

theorem ito_lsde_param_flow_good_AE:
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>" and fl: "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P"
  obtains \<Phi>' \<zeta>' where "ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>'"
    and "AE w in M. \<forall>x\<in>G p. pflow_good G \<Phi> \<zeta> p x w \<and> \<zeta> p x w = \<zeta>' x w \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta>' x w \<longrightarrow> pflow_reg \<Phi> p x t w = \<Phi>' x t w)"
proof -
  have op: "open (G p)" using coeffs p unfolding ito_lsde_param_coeffs_def by blast
  obtain \<Phi>' \<zeta>' where flow: "ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>'"
    and ae: "AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w)"
    using fl p unfolding ito_lsde_param_flow_def by blast
  have props: "\<And>x. x \<in> G p \<Longrightarrow> ito_lsde_props (G p) (b p) (\<sigma> p) (\<lambda>_. x) (\<Phi>' x) (\<zeta>' x)"
    using flow unfolding ito_lsde_flow_def by blast
  show thesis
  proof (rule that[OF flow])
    show "AE w in M. \<forall>x\<in>G p. pflow_good G \<Phi> \<zeta> p x w \<and> \<zeta> p x w = \<zeta>' x w \<and>
        (\<forall>t\<ge>0. ennreal t < \<zeta>' x w \<longrightarrow> pflow_reg \<Phi> p x t w = \<Phi>' x t w)"
      using ae
    proof eventually_elim
      case (elim w)
      show ?case
      proof (intro ballI conjI allI impI)
        fix x assume x: "x \<in> G p"
        have eq: "\<zeta> p x w = \<zeta>' x w" and \<Phi>eq: "\<And>t. 0 \<le> t \<Longrightarrow> \<Phi> p x t w = \<Phi>' x t w"
          using elim x by auto
        have Y0: "\<Phi>' x 0 w = x" and pos: "0 < \<zeta>' x w"
          and c: "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta>' x w} (\<lambda>t. \<Phi>' x t w)"
          and YG: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta>' x w \<Longrightarrow> \<Phi>' x t w \<in> G p"
          using props[OF x] unfolding ito_lsde_props_def by blast+
        note r = pflow_good_of_regular[of G p "\<lambda>t. \<Phi>' x t w" x \<zeta> w \<Phi>, OF op Y0]
        show "pflow_good G \<Phi> \<zeta> p x w" by (rule r(1)) (use eq pos c YG \<Phi>eq in simp_all)
        show "\<zeta> p x w = \<zeta>' x w" by (rule eq)
        fix t :: real assume "0 \<le> t" "ennreal t < \<zeta>' x w"
        then show "pflow_reg \<Phi> p x t w = \<Phi>' x t w" using r(2) eq pos c YG \<Phi>eq by simp
      qed
    qed
  qed
qed

end

end
