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
  uniformly continuous on the rational times in @{term "{0..u}"} (@{text time_certified}),
  with a separate check that it starts at the initial value. The regularised path is its
  extension along dyadic floors (@{text time_ext}). The good set asks that the lifetime is
  positive, and that before the lifetime the path is certified and stays in one set of the compact exhaustion of the domain,
  on each rational prefix. All conditions are countable, so the good set is jointly
  measurable. On the good set the regularised path is continuous before the lifetime and stays
  in the domain. For each parameter, almost every outcome is good for every initial value
  simultaneously, and the regularised path is then the flow.\<close>

subsection \<open>Certification in time\<close>

text \<open>A path is certified up to @{term u} when it is uniformly continuous on the rational times
  in @{term "{0..u}"}. Its extension along dyadic floors is then continuous on @{term "{0..u}"}
  and agrees with the path at rational times. Only countably many values of the path are read,
  so both notions are jointly measurable for jointly measurable families of paths.\<close>

definition time_certified :: "(real \<Rightarrow> 'v::metric_space) \<Rightarrow> real \<Rightarrow> bool" where
  "time_certified Y u \<longleftrightarrow> 0 \<le> u \<and>
    (\<forall>k::nat. \<exists>j::nat. \<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> u \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> u \<longrightarrow>
       \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow> dist (Y r) (Y r') \<le> inverse (real (Suc k)))"

definition time_ext :: "(real \<Rightarrow> 'v::metric_space) \<Rightarrow> real \<Rightarrow> 'v" where
  "time_ext Y t = Topological_Spaces.lim (\<lambda>k. Y (dyadic_floor k t))"

lemma time_certified_down:
  assumes "time_certified Y u" "0 \<le> s" "s \<le> u"
  shows "time_certified Y s"
  using assms unfolding time_certified_def by (meson order_trans)

lemma closure_Rats_Icc:
  assumes "0 \<le> u"
  shows "closure (\<rat> \<inter> {0..u}) = {0..(u::real)}"
proof
  show "closure (\<rat> \<inter> {0..u}) \<subseteq> {0..u}" by (rule closure_minimal) auto
  show "{0..u} \<subseteq> closure (\<rat> \<inter> {0..u})"
  proof
    fix t assume t: "t \<in> {0..u}"
    have "(\<lambda>k. dyadic_floor k t) \<longlonglongrightarrow> t" by (rule dyadic_floor_lim)
    moreover have "dyadic_floor k t \<in> \<rat> \<inter> {0..u}" for k
      using t dyadic_floor_rat[of k t] dyadic_floor_nonneg[of t k] dyadic_floor_le[of k t] by auto
    ultimately show "t \<in> closure (\<rat> \<inter> {0..u})"
      unfolding closure_sequential by (intro exI[of _ "\<lambda>k. dyadic_floor k t"]) simp
  qed
qed

lemma time_certified_uniformly_continuous:
  assumes "time_certified Y u"
  shows "uniformly_continuous_on (\<rat> \<inter> {0..u}) Y"
  unfolding uniformly_continuous_on_def
proof (intro allI impI)
  fix e :: real assume e: "0 < e"
  obtain k :: nat where k: "inverse (real (Suc k)) < e" using reals_Archimedean[OF e] by blast
  obtain j :: nat where j: "\<And>r r'. r \<in> \<rat> \<Longrightarrow> r' \<in> \<rat> \<Longrightarrow> 0 \<le> r \<Longrightarrow> r \<le> u \<Longrightarrow> 0 \<le> r' \<Longrightarrow> r' \<le> u \<Longrightarrow>
      \<bar>r - r'\<bar> < inverse (real (Suc j)) \<Longrightarrow> dist (Y r) (Y r') \<le> inverse (real (Suc k))"
    using assms unfolding time_certified_def by metis
  show "\<exists>d>0. \<forall>x\<in>\<rat> \<inter> {0..u}. \<forall>x'\<in>\<rat> \<inter> {0..u}. dist x' x < d \<longrightarrow> dist (Y x') (Y x) < e"
  proof (intro exI[of _ "inverse (real (Suc j))"] conjI ballI impI)
    fix x x' assume x: "x \<in> \<rat> \<inter> {0..u}" and x': "x' \<in> \<rat> \<inter> {0..u}"
      and d: "dist x' x < inverse (real (Suc j))"
    have "dist (Y x') (Y x) \<le> inverse (real (Suc k))"
      by (rule j) (use x x' d in \<open>auto simp: dist_real_def\<close>)
    then show "dist (Y x') (Y x) < e" using k by linarith
  qed simp
qed

lemma time_ext_cert:
  fixes Y :: "real \<Rightarrow> 'v::complete_space"
  assumes c: "time_certified Y u"
  shows "continuous_on {0..u} (time_ext Y)"
    and "\<And>r. r \<in> \<rat> \<Longrightarrow> 0 \<le> r \<Longrightarrow> r \<le> u \<Longrightarrow> time_ext Y r = Y r"
    and "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> u \<Longrightarrow> (\<lambda>k. Y (dyadic_floor k t)) \<longlonglongrightarrow> time_ext Y t"
proof -
  have u: "0 \<le> u" using c unfolding time_certified_def by blast
  obtain g where g: "uniformly_continuous_on (closure (\<rat> \<inter> {0..u})) g"
    and gY: "\<And>x. x \<in> \<rat> \<inter> {0..u} \<Longrightarrow> Y x = g x"
    by (rule uniformly_continuous_on_extension_on_closure[OF time_certified_uniformly_continuous[OF c]])
      blast
  have gc: "continuous_on {0..u} g"
    using uniformly_continuous_imp_continuous[OF g] closure_Rats_Icc[OF u] by simp
  have lim: "(\<lambda>k. Y (dyadic_floor k t)) \<longlonglongrightarrow> g t" if t: "0 \<le> t" "t \<le> u" for t
  proof -
    have ft: "dyadic_floor k t \<in> \<rat> \<inter> {0..u}" for k
      using t dyadic_floor_rat[of k t] dyadic_floor_nonneg[of t k] dyadic_floor_le[of k t] by auto
    have "continuous (at t within {0..u}) g" using gc t by (simp add: continuous_on_eq_continuous_within)
    then have "(\<lambda>k. g (dyadic_floor k t)) \<longlonglongrightarrow> g t"
      using ft dyadic_floor_lim[of t] by (auto simp: continuous_within_sequentially comp_def)
    then show ?thesis using gY[OF ft] by simp
  qed
  have eq: "time_ext Y t = g t" if "0 \<le> t" "t \<le> u" for t
    unfolding time_ext_def using lim[OF that] by (rule limI)
  show "continuous_on {0..u} (time_ext Y)"
    by (rule continuous_on_cong[THEN iffD1, OF refl _ gc]) (simp add: eq)
  show "time_ext Y r = Y r" if "r \<in> \<rat>" "0 \<le> r" "r \<le> u" for r
    using eq[OF that(2,3)] gY[of r] that by simp
  show "(\<lambda>k. Y (dyadic_floor k t)) \<longlonglongrightarrow> time_ext Y t" if "0 \<le> t" "t \<le> u" for t
    using lim[OF that] eq[OF that] by simp
qed

lemma time_certified_of_continuous:
  fixes Y f :: "real \<Rightarrow> 'v::complete_space"
  assumes u: "0 \<le> u" and f: "continuous_on {0..u} f"
    and Yf: "\<And>r. r \<in> \<rat> \<Longrightarrow> 0 \<le> r \<Longrightarrow> r \<le> u \<Longrightarrow> Y r = f r"
  shows "time_certified Y u" and "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> u \<Longrightarrow> time_ext Y t = f t"
proof -
  have uc: "uniformly_continuous_on {0..u} f" by (rule compact_uniformly_continuous[OF f compact_Icc])
  show c: "time_certified Y u"
    unfolding time_certified_def
  proof (intro conjI allI u)
    fix k :: nat
    obtain d where d: "0 < d" "\<And>s s'. s \<in> {0..u} \<Longrightarrow> s' \<in> {0..u} \<Longrightarrow> dist s' s < d \<Longrightarrow>
        dist (f s') (f s) < inverse (real (Suc k))"
    proof -
      have e: "0 < inverse (real (Suc k))" by simp
      show thesis using uc e that unfolding uniformly_continuous_on_def by blast
    qed
    obtain j :: nat where j: "inverse (real (Suc j)) < d" using reals_Archimedean[OF d(1)] by blast
    show "\<exists>j. \<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> u \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> u \<longrightarrow>
        \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow> dist (Y r) (Y r') \<le> inverse (real (Suc k))"
    proof (intro exI[of _ j] ballI impI)
      fix r r' assume "r \<in> \<rat>" "r' \<in> \<rat>" "0 \<le> r" "r \<le> u" "0 \<le> r'" "r' \<le> u"
        and rr: "\<bar>r - r'\<bar> < inverse (real (Suc j))"
      then have "dist (f r) (f r') < inverse (real (Suc k))"
        using d(2)[of r' r] j by (simp add: dist_real_def)
      then show "dist (Y r) (Y r') \<le> inverse (real (Suc k))"
        using Yf[of r] Yf[of r'] \<open>r \<in> \<rat>\<close> \<open>r' \<in> \<rat>\<close> \<open>0 \<le> r\<close> \<open>r \<le> u\<close> \<open>0 \<le> r'\<close> \<open>r' \<le> u\<close> by simp
    qed
  qed
  fix t assume t: "0 \<le> t" "t \<le> u"
  have ft: "dyadic_floor k t \<in> {0..u}" for k
    using dyadic_floor_nonneg[OF t(1)] dyadic_floor_le[of k t] t(2) by auto
  have "continuous (at t within {0..u}) f" using f t by (simp add: continuous_on_eq_continuous_within)
  then have "(\<lambda>k. f (dyadic_floor k t)) \<longlonglongrightarrow> f t"
    using ft dyadic_floor_lim[of t] by (auto simp: continuous_within_sequentially comp_def)
  moreover have "Y (dyadic_floor k t) = f (dyadic_floor k t)" for k
    using Yf[OF dyadic_floor_rat] ft by auto
  ultimately have "(\<lambda>k. Y (dyadic_floor k t)) \<longlonglongrightarrow> f t" by simp
  then show "time_ext Y t = f t" using LIMSEQ_unique[OF time_ext_cert(3)[OF c t]] by simp
qed

text \<open>For a family of paths jointly progressive in a parameter, the extension is jointly
  progressive and certification is a jointly progressive predicate.\<close>

lemma time_ext_param_measurable:
  fixes Y :: "'q \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::{banach,second_countable_topology}"
  assumes Ym: "(\<lambda>(q, s, w). Y q s w) \<in> borel_measurable (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
  shows "(\<lambda>(q, s, w). time_ext (\<lambda>r. Y q r w) s) \<in>
    borel_measurable (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
proof -
  let ?R = "Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
  have sm: "(\<lambda>v. fst (snd v)) \<in> ?R \<rightarrow>\<^sub>M (borel :: real measure)"
    by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
  have hm: "(\<lambda>v. (fst v, dyadic_floor k (fst (snd v)), snd (snd v))) \<in> ?R \<rightarrow>\<^sub>M ?R" for k
  proof (intro measurable_Pair measurable_restrict_space2)
    show "(\<lambda>v. dyadic_floor k (fst (snd v))) \<in> space ?R \<rightarrow> {0..t}"
      using dyadic_floor_le dyadic_floor_nonneg by (fastforce simp: space_pair_measure space_restrict_space intro: order_trans)
    show "(\<lambda>v. dyadic_floor k (fst (snd v))) \<in> borel_measurable ?R" using sm by measurable
  qed measurable
  have f: "(\<lambda>v. Y (fst v) (dyadic_floor k (fst (snd v))) (snd (snd v))) \<in> borel_measurable ?R" for k
    using measurable_compose[OF hm Ym] by (simp add: case_prod_unfold)
  show ?thesis
    unfolding time_ext_def case_prod_unfold by (rule borel_measurable_lim_metric[OF f])
qed

lemma time_certified_param_measurable:
  fixes Y :: "'q \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::{banach,second_countable_topology}"
  assumes Ym: "(\<lambda>(q, s, w). Y q s w) \<in> borel_measurable (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
  shows "Measurable.pred (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)
    (\<lambda>(q, s, w). time_certified (\<lambda>r. Y q r w) s)"
proof -
  let ?R = "Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
  let ?T = "\<rat> \<inter> {0..t}"
  have cT: "countable ?T" by (simp add: countable_rat)
  have sm: "(\<lambda>v. fst (snd v)) \<in> ?R \<rightarrow>\<^sub>M (borel :: real measure)"
    by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
  have Yat: "(\<lambda>v. Y (fst v) r (snd (snd v))) \<in> borel_measurable ?R" if r: "r \<in> {0..t}" for r
  proof -
    have "(\<lambda>v. (fst v, r, snd (snd v))) \<in> ?R \<rightarrow>\<^sub>M ?R"
      by (intro measurable_Pair measurable_restrict_space2) (use r in auto)
    from measurable_compose[OF this Ym] show ?thesis by simp
  qed
  let ?C = "\<lambda>v. 0 \<le> fst (snd v) \<and>
    (\<forall>k::nat. \<exists>j::nat. \<forall>r\<in>?T. \<forall>r'\<in>?T. r \<le> fst (snd v) \<longrightarrow> r' \<le> fst (snd v) \<longrightarrow>
       \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       dist (Y (fst v) r (snd (snd v))) (Y (fst v) r' (snd (snd v))) \<le> inverse (real (Suc k)))"
  have eq: "(\<lambda>(q, s, w). time_certified (\<lambda>r. Y q r w) s) v = ?C v" if "v \<in> space ?R" for v
  proof -
    have st: "fst (snd v) \<le> t" using that by (auto simp: space_pair_measure space_restrict_space)
    have key: "(\<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> m \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> m \<longrightarrow> Pr r r') \<longleftrightarrow>
        (\<forall>r\<in>?T. \<forall>r'\<in>?T. r \<le> m \<longrightarrow> r' \<le> m \<longrightarrow> Pr r r')" if "m \<le> t" for m and Pr :: "real \<Rightarrow> real \<Rightarrow> bool"
      using that by auto
    show ?thesis unfolding time_certified_def case_prod_unfold by (simp only: key[OF st])
  qed
  have atom: "Measurable.pred ?R (\<lambda>v. r \<le> fst (snd v) \<longrightarrow> r' \<le> fst (snd v) \<longrightarrow>
       \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       dist (Y (fst v) r (snd (snd v))) (Y (fst v) r' (snd (snd v))) \<le> inverse (real (Suc k)))"
    if "r \<in> ?T" "r' \<in> ?T" for r r' :: real and j k :: nat
  proof -
    have [measurable]: "(\<lambda>v. Y (fst v) r (snd (snd v))) \<in> borel_measurable ?R"
      "(\<lambda>v. Y (fst v) r' (snd (snd v))) \<in> borel_measurable ?R"
      using that by (auto intro: Yat)
    show ?thesis using sm by measurable
  qed
  have "Measurable.pred ?R ?C"
  proof (intro pred_intros_logic(3))
    show "Measurable.pred ?R (\<lambda>v. 0 \<le> fst (snd v))" using sm by measurable
    show "Measurable.pred ?R (\<lambda>v. \<forall>k::nat. \<exists>j::nat. \<forall>r\<in>?T. \<forall>r'\<in>?T. r \<le> fst (snd v) \<longrightarrow> r' \<le> fst (snd v) \<longrightarrow>
       \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       dist (Y (fst v) r (snd (snd v))) (Y (fst v) r' (snd (snd v))) \<le> inverse (real (Suc k)))"
      by (intro pred_intros_countable measurable_pred_countable(1) cT atom) auto
  qed
  then show ?thesis by (rule measurable_cong[THEN iffD1, rotated]) (use eq in auto)
qed

subsection \<open>Definitions\<close>

text \<open>The state space is a Euclidean space; the scalar flows are the instance @{typ real}.\<close>

definition pflow_cert :: "('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> 'p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
  "pflow_cert \<Phi> p x u w \<longleftrightarrow> \<Phi> p x 0 w = x \<and> time_certified (\<lambda>r. \<Phi> p x r w) u"

definition pflow_reg :: "('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> 'p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "pflow_reg \<Phi> p x t w = time_ext (\<lambda>r. \<Phi> p x r w) t"

definition pflow_good :: "('p \<Rightarrow> 'v set) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> 'p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> bool" where
  "pflow_good G \<Phi> \<zeta> p x w \<longleftrightarrow> 0 < \<zeta> p x w \<and>
    (\<forall>u\<in>\<rat>. 0 \<le> u \<longrightarrow> ennreal u < \<zeta> p x w \<longrightarrow> pflow_cert \<Phi> p x u w \<and>
       (\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> p x q w \<in> ito_lsde_exhaust (G p) n))"

text \<open>The value at the lifetime from the left, read along a sequence. It is the left limit
  whenever that exists (@{text pflow_left_eq}).\<close>

definition pflow_left :: "('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow>
    'p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> 'v" where
  "pflow_left \<Phi> \<zeta> p x w = Topological_Spaces.lim (\<lambda>n. pflow_reg \<Phi> p x (max 0 (enn2real (\<zeta> p x w) - 1 / real (Suc n))) w)"

definition pflow_has_left :: "('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow>
    'p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> bool" where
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
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set" and \<Phi> :: "'p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
    and \<zeta> :: "'p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal" and p :: 'p and x :: 'v and w :: 'a
begin

lemma pflow_good_cert:
  assumes "pflow_good G \<Phi> \<zeta> p x w" "0 \<le> t" "ennreal t < \<zeta> p x w"
  obtains u where "t < u" "ennreal u < \<zeta> p x w" "pflow_cert \<Phi> p x u w"
    "\<exists>n. \<forall>q\<in>\<rat>. 0 \<le> q \<longrightarrow> q \<le> u \<longrightarrow> pflow_reg \<Phi> p x q w \<in> ito_lsde_exhaust (G p) n"
proof -
  obtain u where u: "u \<in> \<rat>" "t < u" "ennreal u < \<zeta> p x w" by (rule rat_below_lifetime[OF assms(2,3)])
  then show thesis using assms(1,2) that unfolding pflow_good_def by auto
qed

lemma pflow_cert_continuous:
  assumes "pflow_cert \<Phi> p x u w"
  shows "continuous_on {0..u} (\<lambda>t. pflow_reg \<Phi> p x t w)"
  using time_ext_cert(1)[of "\<lambda>r. \<Phi> p x r w" u] assms unfolding pflow_cert_def pflow_reg_def by blast

lemma pflow_good_zero:
  assumes "pflow_good G \<Phi> \<zeta> p x w"
  shows "pflow_reg \<Phi> p x 0 w = x"
proof -
  have "pflow_cert \<Phi> p x 0 w" using assms unfolding pflow_good_def by auto
  then show ?thesis unfolding pflow_cert_def pflow_reg_def using time_ext_cert(2)[of "\<lambda>r. \<Phi> p x r w" 0 0] by simp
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
  have c: "continuous_on {0..u} (\<lambda>t. pflow_reg \<Phi> p x t w)" by (rule pflow_cert_continuous[OF u(3)])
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
  have c: "continuous_on {0..u} ?Y" by (rule pflow_cert_continuous[OF u(2)])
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
  fixes Y :: "real \<Rightarrow> 'v"
  assumes G: "open (G p)" and Y0: "Y 0 = x" and z: "0 < \<zeta> p x w"
    and c: "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> p x w} Y"
    and YG: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> p x w \<Longrightarrow> Y t \<in> G p"
    and \<Phi>Y: "\<And>t. 0 \<le> t \<Longrightarrow> \<Phi> p x t w = Y t"
  shows "pflow_good G \<Phi> \<zeta> p x w"
    and "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> p x w \<Longrightarrow> pflow_reg \<Phi> p x t w = Y t"
proof -
  have cert: "pflow_cert \<Phi> p x u w" and eq: "\<And>t. 0 \<le> t \<Longrightarrow> t \<le> u \<Longrightarrow> pflow_reg \<Phi> p x t w = Y t"
    if u: "0 \<le> u" "ennreal u < \<zeta> p x w" for u
  proof -
    have sub: "{0..u} \<subseteq> {t. 0 \<le> t \<and> ennreal t < \<zeta> p x w}"
      using u by (auto intro: le_less_trans[OF ennreal_leI])
    have cu: "continuous_on {0..u} Y" by (rule continuous_on_subset[OF c sub])
    note tc = time_certified_of_continuous[of u Y "\<lambda>r. \<Phi> p x r w", OF u(1) cu]
    show "pflow_cert \<Phi> p x u w"
      unfolding pflow_cert_def using tc(1) \<Phi>Y[of 0] Y0 \<Phi>Y by simp
    show "pflow_reg \<Phi> p x t w = Y t" if "0 \<le> t" "t \<le> u" for t
      unfolding pflow_reg_def using tc(2)[OF _ that] \<Phi>Y by simp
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
  fixes Y Ym :: "real \<Rightarrow> 'v::metric_space"
  assumes z: "0 < z" and c: "continuous_on {0..<z} Y" and YY: "\<And>t. 0 \<le> t \<Longrightarrow> Ym t = Y t"
  shows "(Y \<longlongrightarrow> Ym z) (at_left z) \<longleftrightarrow>
    (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
       dist (Ym q) (Ym z) \<le> 1 / real (Suc n))"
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
        dist (Ym q) (Y z) \<le> 1 / real (Suc n)"
    proof (rule exI[of _ m], intro ballI impI)
      fix q assume "q \<in> \<rat>" and q: "z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q"
      then have "b < q" using m by (simp add: inverse_eq_divide)
      then show "dist (Ym q) (Y z) \<le> 1 / real (Suc n)"
        using b(2)[of q] q YY[of q] by simp
    qed
  next
    assume H: "\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
        dist (Ym q) (Y z) \<le> 1 / real (Suc n)"
    show "(Y \<longlongrightarrow> Y z) (at_left z)"
      unfolding tendsto_iff
    proof (intro allI impI)
      fix e :: real assume e: "0 < e"
      obtain n where n: "inverse (real (Suc n)) < e" using reals_Archimedean[OF e] by blast
      obtain m where m: "\<And>q. q \<in> \<rat> \<Longrightarrow> z - 1 / real (Suc m) < q \<Longrightarrow> q < z \<Longrightarrow> 0 \<le> q \<Longrightarrow>
          dist (Ym q) (Y z) \<le> 1 / real (Suc n)"
        using H by blast
      define b where "b = max (z - 1 / real (Suc m)) 0"
      have bz: "b < z" using z by (simp add: b_def)
      have key: "dist (Y y) (Y z) \<le> 1 / real (Suc n)" if y: "b < y" "y < z" for y
      proof (rule ccontr)
        assume "\<not> ?thesis"
        then have gt: "1 / real (Suc n) < dist (Y y) (Y z)" by simp
        have yA: "y \<in> {0..<z}" using y by (auto simp: b_def)
        obtain d where d: "0 < d" "\<And>y'. y' \<in> {0..<z} \<Longrightarrow> dist y' y < d \<Longrightarrow>
            dist (Y y') (Y y) < dist (Y y) (Y z) - 1 / real (Suc n)"
          using c yA gt unfolding continuous_on_iff by (metis diff_gt_0_iff_gt)
        obtain q where q: "q \<in> \<rat>" "max b (y - d) < q" "q < y"
          using Rats_dense_in_real[of "max b (y - d)" y] d(1) y(1) by auto
        have qb: "b < q" and qd: "y - d < q" using q by simp_all
        have q0: "0 \<le> q" using qb by (simp add: b_def)
        have "dist (Y q) (Y y) < dist (Y y) (Y z) - 1 / real (Suc n)"
          using d(2)[of q] q0 q(3) y(2) qd by (auto simp: dist_real_def)
        moreover have "dist (Ym q) (Y z) \<le> 1 / real (Suc n)"
          using m[OF q(1)] qb q(3) y(2) q0 by (auto simp: b_def)
        ultimately show False
          using YY[OF q0] dist_triangle[of "Y y" "Y z" "Y q"] by (simp add: dist_commute)
      qed
      show "\<forall>\<^sub>F y in at_left z. dist (Y y) (Y z) < e"
        unfolding eventually_at_left_field
      proof (rule exI[of _ b], intro conjI allI impI)
        show "b < z" by (rule bz)
        fix y assume "b < y" "y < z"
        then show "dist (Y y) (Y z) < e"
          using key[of y] n by (simp add: inverse_eq_divide)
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
  fixes P :: "'p measure" and A :: "'a measure" and \<Phi> :: "'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes \<Phi>m: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((p, x), s, w). \<Phi> p x s w) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
begin

lemma pflow_cert_measurable:
  assumes u: "0 \<le> u"
  shows "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A) (\<lambda>((p, x), w). pflow_cert \<Phi> p x u w)"
proof -
  have Ym: "(\<lambda>(z, s, w). (\<lambda>z. \<Phi> (fst z) (snd z)) z s w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..u} \<Otimes>\<^sub>M A)"
    using \<Phi>m[OF u] by (simp add: case_prod_unfold)
  have c: "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..u} \<Otimes>\<^sub>M A)
      (\<lambda>(z, s, w). time_certified (\<lambda>r. \<Phi> (fst z) (snd z) r w) s)"
    using time_certified_param_measurable[OF Ym] by simp
  have h: "(\<lambda>v. (fst v, u, snd v)) \<in> (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M
      (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..u} \<Otimes>\<^sub>M A"
    by (intro measurable_Pair measurable_fst measurable_snd measurable_restrict_space2) (use u in auto)
  have c': "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A) (\<lambda>v. time_certified (\<lambda>r. \<Phi> (fst (fst v)) (snd (fst v)) r (snd v)) u)"
    using measurable_compose[OF h c] by (simp add: case_prod_unfold)
  have h0: "(\<lambda>v. (fst v, 0::real, snd v)) \<in> (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M
      (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..0} \<Otimes>\<^sub>M A"
    by (intro measurable_Pair measurable_fst measurable_snd measurable_restrict_space2) auto
  have [measurable]: "(\<lambda>v. \<Phi> (fst (fst v)) (snd (fst v)) 0 (snd v)) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A)"
    using measurable_compose[OF h0 \<Phi>m[of 0]] by (simp add: case_prod_unfold)
  have "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A) (\<lambda>v. \<Phi> (fst (fst v)) (snd (fst v)) 0 (snd v) = snd (fst v) \<and>
      time_certified (\<lambda>r. \<Phi> (fst (fst v)) (snd (fst v)) r (snd v)) u)"
    using c' by measurable
  then show ?thesis by (simp add: case_prod_unfold pflow_cert_def)
qed

lemma pflow_reg_measurable_le:
  assumes t: "0 \<le> t"
  shows "(\<lambda>((p, x), s, w). pflow_reg \<Phi> p x s w) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
proof -
  have Ym: "(\<lambda>(z, s, w). (\<lambda>z. \<Phi> (fst z) (snd z)) z s w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
    using \<Phi>m[OF t] by (simp add: case_prod_unfold)
  show ?thesis
    using time_ext_param_measurable[OF Ym] by (simp add: case_prod_unfold pflow_reg_def)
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
    fix v :: "('p \<times> 'v) \<times> real \<times> 'a"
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
  fixes \<zeta> :: "'p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal" and G :: "'p \<Rightarrow> 'v set"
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
       dist (pflow_reg \<Phi> p x (max 0 q) w) (pflow_left \<Phi> \<zeta> p x w) \<le> 1 / real (Suc n))"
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
       dist (Y q) (Y z) \<le> 1 / real (Suc n))"
    by (rule left_limit_rat_iff[OF zp c]) simp
  also have "\<dots> \<longleftrightarrow> (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
       dist (pflow_reg \<Phi> p x (max 0 q) w) (pflow_left \<Phi> \<zeta> p x w) \<le> 1 / real (Suc n))"
  proof -
    have "(z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow> dist (Y q) (Y z) \<le> 1 / real (Suc n)) \<longleftrightarrow>
        (z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
         dist (pflow_reg \<Phi> p x (max 0 q) w) (pflow_left \<Phi> \<zeta> p x w) \<le> 1 / real (Suc n))" for m n q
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
      dist (pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 q) (snd v)) (pflow_left \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v))
        \<le> 1 / real (Suc n))"
    by (intro pred_intros_countable measurable_pred_countable[OF countable_rat]) measurable
  have "Measurable.pred ?X (\<lambda>v. pflow_good G \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<and>
      \<zeta> (fst (fst v)) (snd (fst v)) (snd v) < \<infinity> \<and> (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>.
      enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) - 1 / real (Suc m) < q \<and>
      q < enn2real (\<zeta> (fst (fst v)) (snd (fst v)) (snd v)) \<and> 0 \<le> q \<longrightarrow>
      dist (pflow_reg \<Phi> (fst (fst v)) (snd (fst v)) (max 0 q) (snd v)) (pflow_left \<Phi> \<zeta> (fst (fst v)) (snd (fst v)) (snd v))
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
