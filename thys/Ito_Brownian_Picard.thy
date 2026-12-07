theory Ito_Brownian_Picard
  imports Ito_SDE
begin

section \<open>Predictable coefficients and Brownian Picard steps\<close>

lemma ito_coefficient_joint_borel:
  fixes c :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'w::euclidean_space"
  assumes time: "\<And>x. (\<lambda>t. c t x) \<in> borel_measurable borel"
    and state: "\<And>t. continuous_on UNIV (c t)"
  shows "case_prod c \<in> borel_measurable borel"
proof -
  have id: "(\<lambda>x::'v. x) \<in> borel_measurable borel" by measurable
  from borel_measurable_implies_sequence_metric[OF id, of 0]
  obtain q :: "nat \<Rightarrow> 'v \<Rightarrow> 'v" where q_all: "\<forall>n. simple_function borel (q n)"
    and lim_all: "\<forall>x. (\<lambda>n. q n x) \<longlonglongrightarrow> x"
    by auto
  note q = q_all[rule_format] and lim = lim_all[rule_format]
  show ?thesis
  proof (rule borel_measurable_LIMSEQ_metric[where f="\<lambda>n z. c (fst z) (q n (snd z))"])
    fix n
    have fin: "finite (range (q n))"
      using simple_functionD(1)[OF q[of n]] by simp
    have [measurable]: "q n \<in> borel_measurable borel"
      using q by (rule borel_measurable_simple_function)
    have eq: "(\<lambda>z. c (fst z) (q n (snd z))) =
        (\<lambda>z. \<Sum>x\<in>range (q n). if q n (snd z) = x then c (fst z) x else 0)"
    proof (rule ext, rule sym)
      fix z :: "real \<times> 'v"
      show "(\<Sum>x\<in>range (q n). if q n (snd z) = x then c (fst z) x else 0) =
          c (fst z) (q n (snd z))"
        by (simp add: sum.delta' fin)
    qed
    show "(\<lambda>z. c (fst z) (q n (snd z))) \<in> borel_measurable borel"
      by (subst borel_prod[symmetric]) (unfold eq, use time in measurable)
  next
    fix z :: "real \<times> 'v" assume "z \<in> space borel"
    have c: "isCont (c (fst z)) (snd z)" using state continuous_on_eq_continuous_at by blast
    show "(\<lambda>n. c (fst z) (q n (snd z))) \<longlonglongrightarrow> case_prod c z"
      using continuous_at_sequentially[THEN iffD1, OF c, rule_format, OF lim] by (simp add: case_prod_unfold comp_def)
  qed
qed

context filtered_probability_space
begin

lemma ito_predictable_state_on:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes T: "0 \<le> T" and Y: "adapted_on {0..T} F Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains V where "predictable_process M F 0 V" "AE w in M. \<forall>t\<in>{0..T}. V t w = Y t w"
proof -
  let ?Y = "\<lambda>t. Y (min t T)"
  have a: "adapted F ?Y borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then have t: "min t T \<in> {0..T}" by (simp add: T)
    show "?Y t \<in> borel_measurable (F t)"
      by (rule measurable_F_mono[OF min.cobounded1 adapted_onD[OF Y t]])
  qed
  have c: "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)"
    using cont
  proof eventually_elim
    fix w assume "continuous_on {0..T} (\<lambda>t. Y t w)"
    then show "continuous_on {0..} (\<lambda>t. ?Y t w)"
      by (rule continuous_on_compose2) (intro continuous_intros, auto simp: T)
  qed
  obtain V where V: "predictable_process M F 0 V" and eq: "AE w in M. \<forall>t\<ge>0. V t w = ?Y t w"
    by (rule AE_continuous_adapted_predictable_version[OF a c]) blast
  show thesis by (rule that[OF V]) (use eq in \<open>eventually_elim, auto simp: min.absorb1\<close>)
qed

lemma ito_S2_predictable_state:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T"
  obtains V where "predictable_process M F 0 V" "AE w in M. \<forall>t\<in>{0..T}. V t w = Y t w"
  using ito_predictable_state_on[OF T ito_S2_spaceD(1,2)[OF Y]] that by blast

lemma ito_S2_predictable_coefficients:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T"
    and joint: "case_prod b \<in> borel_measurable borel" "case_prod \<sigma> \<in> borel_measurable borel"
  obtains B P where "predictable_process M F 0 B" "predictable_process M F 0 P"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w) \<and> P t w = \<sigma> t (Y t w)"
proof -
  obtain V where V: "predictable_process M F 0 V" and eq: "AE w in M. \<forall>t\<in>{0..T}. V t w = Y t w"
    by (rule ito_S2_predictable_state[OF T Y]) blast
  note compose = predictable_process.compose_predictable[OF V afp.measurable_predictable_sigma_fst']
  show thesis by (rule that[OF compose[OF joint(1)] compose[OF joint(2)]]) (use eq in \<open>eventually_elim, auto\<close>)
qed

end

lemma ito_coefficient_joint_borel_on:
  fixes c :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes time: "\<And>x. (\<lambda>t. c t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. t \<in> {0..T} \<Longrightarrow> \<bar>c t x - c t y\<bar> \<le> L * \<bar>x - y\<bar>"
    and L: "0 \<le> L"
  shows "(\<lambda>(t,x). if t \<in> {0..T} then c t x else 0) \<in> borel_measurable borel"
proof (rule ito_coefficient_joint_borel[where c="\<lambda>t x. if t \<in> {0..T} then c t x else 0"])
  show "(\<lambda>t. if t \<in> {0..T} then c t x else 0) \<in> borel_measurable borel" for x
    using time by measurable
  fix t
  have "continuous_on UNIV (c t)" if t: "t \<in> {0..T}"
  proof (rule continuous_onI)
    fix x e :: real assume e: "0 < e" and "x \<in> UNIV"
    have pos: "0 < L + 1" using L by simp
    show "\<exists>d>0. \<forall>y\<in>UNIV. dist y x < d \<longrightarrow> dist (c t y) (c t x) \<le> e"
    proof (intro exI[of _ "e / (L+1)"] conjI ballI impI divide_pos_pos[OF e pos])
      fix y assume "y \<in> UNIV" and d: "dist y x < e / (L + 1)"
      have "dist (c t y) (c t x) \<le> L * dist y x" using lipschitz[OF t, of y x] by (simp add: dist_real_def)
      also have "\<dots> \<le> dist y x * (L + 1)" by (simp add: algebra_simps)
      also have "\<dots> < e" using d by (simp add: less_divide_eq pos)
      finally show "dist (c t y) (c t x) \<le> e" by simp
    qed
  qed
  then show "continuous_on UNIV (\<lambda>x. if t \<in> {0..T} then c t x else 0)" by (cases "t \<in> {0..T}") (auto intro: continuous_on_const)
qed

definition ito_drift_prefix :: "real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_drift_prefix T B t w = (LINT s:{0<..min t T}|lborel. B s w)"

lemma ito_drift_prefix_zero [simp]: "ito_drift_prefix T B 0 = 0"
proof -
  have empty: "{0<..min 0 (T::real)} = {}" by auto
  show ?thesis by (rule ext) (simp add: ito_drift_prefix_def zero_fun_def empty set_lebesgue_integral_def)
qed

context filtered_probability_space
begin

lemma ito_predictable_drift_adapted:
  assumes T: "0 \<le> T" and B: "predictable_process M F 0 B"
  shows "adapted F (ito_drift_prefix T B) borel"
proof (unfold adapted_def adapted_on_def, intro ballI)
  interpret B: predictable_process M F 0 B by (rule B)
  fix t :: real assume t: "t \<in> {0..}"
  let ?u = "min t T"
  have u0: "0 \<le> ?u" using T t by simp
  let ?R = "restrict_space borel {0.. ?u}"
  let ?L = "restrict_space lborel {0<.. ?u}"
  have incl: "id \<in> measurable ?L ?R"
    by (rule measurable_restrict_space2) (auto simp: space_restrict_space intro: measurable_restrict_space1)
  have swap: "(\<lambda>(w,s). (s,w)) \<in> measurable (F ?u \<Otimes>\<^sub>M ?L) (?R \<Otimes>\<^sub>M F ?u)"
    unfolding measurable_split_conv
  proof (rule measurable_Pair)
    show "snd \<in> measurable (F ?u \<Otimes>\<^sub>M ?L) ?R"
      using measurable_comp[OF measurable_snd incl] by simp
    show "fst \<in> measurable (F ?u \<Otimes>\<^sub>M ?L) (F ?u)" by measurable
  qed
  have m: "case_prod (\<lambda>w s. B s w) \<in> borel_measurable (F ?u \<Otimes>\<^sub>M ?L)"
    using measurable_comp[OF swap B.progressive[OF u0]] by (simp add: comp_def case_prod_unfold)
  interpret L: sigma_finite_measure ?L
    by (rule sigma_finite_measure_restrict_space[OF lborel.sigma_finite_measure_axioms]) measurable
  have "ito_drift_prefix T B t \<in> borel_measurable (F ?u)"
    using L.borel_measurable_lebesgue_integral[OF m]
    by (simp add: ito_drift_prefix_def[abs_def] set_lebesgue_integral_def integral_restrict_space)
  then show "ito_drift_prefix T B t \<in> borel_measurable (F t)"
    by (rule measurable_F_mono[OF min.cobounded1])
qed

lemma ito_predictable_section:
  assumes H: "predictable_process M F 0 H" and u0: "0 \<le> u" and w: "w \<in> space M"
  shows "(\<lambda>s. H s w) \<in> borel_measurable (restrict_space borel {0..u})"
proof -
  interpret H: predictable_process M F 0 H by (rule H)
  have "(\<lambda>s. (s,w)) \<in> measurable (restrict_space borel {0..u}) (restrict_space borel {0..u} \<Otimes>\<^sub>M F u)"
    using w by (measurable; simp add: space_F)
  from measurable_comp[OF this H.progressive[OF u0]] show ?thesis by (simp add: comp_def)
qed

end

lemma ito_bounded_time_integral:
  fixes h :: "real \<Rightarrow> real"
  assumes h: "h \<in> borel_measurable (restrict_space borel {0..T})"
    and a: "0 \<le> a" and ab: "a \<le> b" and b: "b \<le> T"
    and bound: "\<And>s. s \<in> {a<..b} \<Longrightarrow> \<bar>h s\<bar> \<le> C"
  shows "set_integrable lborel {a<..b} h"
    and "\<bar>LINT s:{a<..b}|lborel. h s\<bar> \<le> C * (b-a)"
proof -
  let ?L = "restrict_space lborel {a<..b}"
  interpret L: finite_measure ?L
    by (rule finite_measureI) (simp add: emeasure_restrict_space space_restrict_space ab)
  have sub: "{a<..b} \<subseteq> {0..T}" using a b by auto
  have "id \<in> measurable ?L (restrict_space borel {0..T})" using sub
    by (intro measurable_restrict_space2) (auto simp: space_restrict_space intro: measurable_restrict_space1)
  from measurable_comp[OF this h] have m: "h \<in> borel_measurable ?L" by simp
  have i: "integrable ?L h"
    by (rule L.integrable_const_bound[OF _ m, where B=C]) (use bound in \<open>auto simp: space_restrict_space\<close>)
  then show "set_integrable lborel {a<..b} h" by (simp add: set_integrable_eq)
  have "\<bar>integral\<^sup>L ?L h\<bar> \<le> (\<integral>s. C \<partial>?L)"
    by (rule integral_abs_bound_integral[OF i L.integrable_const]) (use bound in \<open>simp add: space_restrict_space\<close>)
  then show "\<bar>LINT s:{a<..b}|lborel. h s\<bar> \<le> C * (b-a)"
    by (simp add: integral_restrict_space set_lebesgue_integral_def measure_restrict_space ab mult.commute)
qed

context filtered_probability_space
begin

lemma ito_predictable_drift_prefix:
  assumes T: "0 \<le> T" and B: "predictable_process M F 0 B"
    and bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>B s w\<bar> \<le> C w"
  shows "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B s w) \<and>
    continuous_on {0..T} (\<lambda>t. ito_drift_prefix T B t w) \<and>
    (\<forall>t\<in>{0..T}. \<bar>ito_drift_prefix T B t w\<bar> \<le> C w * t)"
proof -
  have "AE w in M. w \<in> space M" by simp
  from this bd show ?thesis
  proof eventually_elim
    fix w assume w: "w \<in> space M" and bd: "\<forall>s\<in>{0..T}. \<bar>B s w\<bar> \<le> C w"
    let ?D = "\<lambda>t. ito_drift_prefix T B t w"
    have C: "0 \<le> C w" using bspec[OF bd, of 0] T abs_ge_zero by force
    have bnd: "set_integrable lborel {a<..b} (\<lambda>s. B s w)"
      "\<bar>LINT s:{a<..b}|lborel. B s w\<bar> \<le> C w * (b-a)"
      if a: "0 \<le> a" "a \<le> b" "b \<le> T" for a b
      by (rule ito_bounded_time_integral[OF ito_predictable_section[OF B T w] a]; use bd a in auto)+
    have d: "?D t = (LINT s:{0<..t}|lborel. B s w)" if "t \<in> {0..T}" for t
      using that by (simp add: ito_drift_prefix_def min.absorb1)
    have diff: "\<bar>?D t - ?D v\<bar> \<le> C w * (t-v)"
      if v: "v \<in> {0..T}" and t: "t \<in> {0..T}" and vt: "v \<le> t" for v t
    proof -
      have split: "{0<..v} \<union> {v<..t} = {0<..t}" using v vt by auto
      have disj: "{0<..v} \<inter> {v<..t} = {}" by auto
      have v0: "0 \<le> v" and tT: "t \<le> T" and vT: "v \<le> T" using v t by auto
      have "?D t - ?D v = (LINT s:{v<..t}|lborel. B s w)"
        using set_integral_Un[OF disj bnd(1)[OF order_refl v0 vT] bnd(1)[OF v0 vt tT]]
        unfolding split d[OF v] d[OF t] by simp
      then show ?thesis using bnd(2)[OF v0 vt tT] by simp
    qed
    have lip: "dist (?D t) (?D v) \<le> C w * dist t v" if "v \<in> {0..T}" "t \<in> {0..T}" for v t
      using diff[OF that] diff[OF that(2,1)] by (cases "v \<le> t") (simp_all add: dist_real_def abs_minus_commute[of "?D t" "?D v"])
    have cont: "continuous_on {0..T} ?D"
    proof (rule continuous_onI)
      fix v e :: real assume e: "0 < e" and v: "v \<in> {0..T}"
      have pos: "0 < C w + 1" using C by simp
      show "\<exists>d>0. \<forall>t\<in>{0..T}. dist t v < d \<longrightarrow> dist (?D t) (?D v) \<le> e"
      proof (intro exI[of _ "e / (C w + 1)"] conjI ballI impI divide_pos_pos[OF e pos])
        fix t assume t: "t \<in> {0..T}" and near: "dist t v < e / (C w + 1)"
        have "dist (?D t) (?D v) \<le> C w * dist t v" by (rule lip[OF v t])
        also have "\<dots> \<le> dist t v * (C w + 1)" by (simp add: algebra_simps)
        also have "\<dots> < e" using near by (simp add: less_divide_eq pos)
        finally show "dist (?D t) (?D v) \<le> e" by simp
      qed
    qed
    show "set_integrable lborel {0<..T} (\<lambda>s. B s w) \<and> continuous_on {0..T} ?D \<and>
      (\<forall>t\<in>{0..T}. \<bar>?D t\<bar> \<le> C w * t)"
      using T cont diff[of 0] bnd(1)[of 0 T] by (simp add: zero_fun_def)
  qed
qed

end

lemma ito_prefix_gronwall:
  fixes g h :: "real \<Rightarrow> real"
  assumes T: "0 \<le> T" and K: "0 \<le> K" and cont: "continuous_on {0..T} g"
    and growth: "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>h s\<bar> \<le> K * g s"
    and integrable: "\<And>s. s \<in> {0..T} \<Longrightarrow> set_integrable lborel {0<..s} h"
    and bound: "\<And>s. s \<in> {0..T} \<Longrightarrow> g s \<le> c + \<bar>LINT u:{0<..s}|lborel. h u\<bar>"
    and t: "t \<in> {0..T}"
  shows "g t \<le> c * exp (K * t)"
proof -
  let ?q = "\<lambda>s. g s / exp (K * s)"
  have q: "continuous_on {0..T} ?q" by (intro continuous_intros cont) simp
  obtain p where p: "p \<in> {0..T}" and max: "\<forall>s\<in>{0..T}. ?q s \<le> ?q p"
    using continuous_attains_sup[OF compact_Icc _ q] T by auto
  let ?m = "?q p"
  have le: "g s \<le> ?m * exp (K * s)" if "s \<in> {0..T}" for s
    using max that by (simp add: pos_divide_le_eq)
  have p0: "0 \<le> p" using p by simp
  let ?f = "\<lambda>s. ?m * K * exp (K * s)"
  let ?R = "restrict_space lborel {0<..p}"
  have f: "continuous_on {0..p} ?f" by (intro continuous_intros)
  have "set_integrable lborel {0<..p} ?f"
    by (rule set_integrable_subset[OF borel_integrable_atLeastAtMost'[OF f]]) auto
  then have fi: "integrable ?R ?f" by (simp add: set_integrable_eq)
  have hi: "integrable ?R h" using integrable[OF p] by (simp add: set_integrable_eq)
  have "\<bar>integral\<^sup>L ?R h\<bar> \<le> integral\<^sup>L ?R ?f"
  proof (rule integral_abs_bound_integral[OF hi fi])
    fix s assume "s \<in> space ?R"
    then have s: "s \<in> {0..T}" using p by (auto simp: space_restrict_space)
    have "\<bar>h s\<bar> \<le> K * g s" by (rule growth[OF s])
    also have "\<dots> \<le> K * (?m * exp (K * s))" by (rule mult_left_mono[OF le[OF s] K])
    finally show "\<bar>h s\<bar> \<le> ?f s" by (simp add: algebra_simps)
  qed
  then have "\<bar>LINT s:{0<..p}|lborel. h s\<bar> \<le> (LINT s:{0<..p}|lborel. ?f s)"
    by (simp add: integral_restrict_space set_lebesgue_integral_def)
  moreover have "(LINT s:{0<..p}|lborel. ?f s) = g p - ?m"
  proof -
    have "(LBINT s=ereal 0..ereal p. ?f s) = ?m * exp (K * p) - ?m * exp (K * 0)"
    proof (rule interval_integral_FTC_finite[where F="\<lambda>s. ?m * exp (K * s)"])
      show "continuous_on {min 0 p..max 0 p} ?f" using f p0 by (simp add: min.absorb1 max.absorb2)
      fix s :: real
      show "((\<lambda>s. ?m * exp (K * s)) has_vector_derivative ?f s) (at s within {min 0 p..max 0 p})"
        by (auto intro!: derivative_eq_intros simp: has_vector_derivative_def algebra_simps)
    qed
    then show ?thesis by (simp only: interval_integral_Ioc[OF p0]) (simp add: exp_not_eq_zero)
  qed
  ultimately have "?m \<le> c" using bound[OF p] by linarith
  then have "?m * exp (K * t) \<le> c * exp (K * t)" by (intro mult_right_mono) simp_all
  from le[OF t] this show ?thesis by (rule order_trans)
qed

lemma ito_drift_prefix_square_bound:
  fixes H :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes t: "t \<in> {0..u}" and m: "(\<lambda>s. H s w) \<in> borel_measurable (restrict_space borel {0..u})"
    and i: "set_integrable lborel {0<..u} (\<lambda>s. (H s w)^2)"
  shows "(ito_drift_prefix u H t w)^2 \<le> u * (LINT s:{0<..u}|lborel. (H s w)^2)"
proof -
  let ?R = "restrict_space lborel {0<..t}"
  let ?h = "\<lambda>s. H s w"
  have t0: "0 \<le> t" and tu: "t \<le> u" using t by auto
  have mass: "emeasure ?R (space ?R) = ennreal t"
    by (simp add: space_restrict_space emeasure_restrict_space t0)
  interpret R: finite_measure ?R by (rule finite_measureI) (unfold mass, simp)
  have incl: "id \<in> measurable ?R (restrict_space borel {0..u})"
    by (rule measurable_restrict_space2) (use tu in \<open>auto simp: space_restrict_space intro: measurable_restrict_space1\<close>)
  have hm [measurable]: "?h \<in> borel_measurable ?R" using measurable_comp[OF incl m] by simp
  have it: "set_integrable lborel {0<..t} (\<lambda>s. (?h s)^2)"
    by (rule set_integrable_subset[OF i]) (use tu in auto)
  have hs: "integrable ?R (\<lambda>s. (?h s)^2)" using it by (simp add: set_integrable_eq)
  have hi: "integrable ?R ?h" by (rule R.square_integrable_imp_integrable[OF hm hs])
  let ?a = "\<integral>s. \<bar>?h s\<bar> \<partial>?R"
  let ?b = "\<integral>s. (?h s)^2 \<partial>?R"
  have "(\<integral>\<^sup>+s. ennreal \<bar>?h s\<bar> \<partial>?R)^2 \<le> (\<integral>\<^sup>+s. ennreal ((?h s)^2) \<partial>?R) * ennreal t"
    using Cauchy_Schwarz_nn_integral[where f="\<lambda>s. ennreal \<bar>?h s\<bar>" and g="\<lambda>_. 1" and M="?R"]
    by (simp add: ennreal_power mass emeasure_restrict_space t0)
  then have cs: "?a^2 \<le> ?b * t"
    by (simp add: nn_integral_eq_integral[OF integrable_abs[OF hi]] nn_integral_eq_integral[OF hs]
        ennreal_power ennreal_mult[symmetric] mult_nonneg_nonneg t0)
  have "(ito_drift_prefix u H t w)^2 = \<bar>integral\<^sup>L ?R ?h\<bar>^2"
    by (simp add: ito_drift_prefix_def min.absorb1[OF tu] set_lebesgue_integral_def integral_restrict_space)
  also have "\<dots> \<le> ?a^2"
    by (rule power_mono) (use integral_norm_bound[of "?R" "?h"] in \<open>simp_all add: real_norm_def\<close>)
  also have "\<dots> \<le> ?b * t" by (rule cs)
  also have "\<dots> \<le> (LINT s:{0<..u}|lborel. (?h s)^2) * u"
  proof (rule mult_mono[OF _ tu _ t0])
    show "0 \<le> (LINT s:{0<..u}|lborel. (?h s)^2)"
      by (auto simp: set_lebesgue_integral_def indicator_def intro!: integral_nonneg)
    have "(LINT s:{0<..t}|lborel. (?h s)^2) \<le> (LINT s:{0<..u}|lborel. (?h s)^2)"
      unfolding set_lebesgue_integral_def
    proof (rule integral_mono)
      show "integrable lborel (\<lambda>s. indicat_real {0<..t} s *\<^sub>R (?h s)^2)"
        using it by (simp add: set_integrable_def)
      show "integrable lborel (\<lambda>s. indicat_real {0<..u} s *\<^sub>R (?h s)^2)"
        using i by (simp add: set_integrable_def)
      show "\<And>s. s \<in> space lborel \<Longrightarrow> indicat_real {0<..t} s *\<^sub>R (?h s)^2 \<le> indicat_real {0<..u} s *\<^sub>R (?h s)^2"
        using tu by (auto simp: indicator_def)
    qed
    then show "?b \<le> (LINT s:{0<..u}|lborel. (?h s)^2)"
      by (simp add: integral_restrict_space set_lebesgue_integral_def)
  qed
  finally show ?thesis by (simp add: mult.commute)
qed

context brownian_horizon
begin

lemma brownian_predictable_square_cut:
  fixes cut :: "real \<times> 'a \<Rightarrow> real"
  assumes H: "predictable_process M F 0 H"
  defines "h \<equiv> \<lambda>z. (case_prod H z)^2"
  defines "cut \<equiv> \<lambda>z. h z * indicator energy.energy_carrier z"
  shows "cut \<in> borel_measurable (lborel \<Otimes>\<^sub>M M)"
    and "(\<integral>\<^sup>+z. ennreal (h z) \<partial>energy.bracket_energy) =
         (\<integral>\<^sup>+z. ennreal (cut z) \<partial>(lborel \<Otimes>\<^sub>M M))"
proof -
  let ?C = "energy.energy_carrier"
  let ?Pr = "lborel \<Otimes>\<^sub>M M"
  have carrier: "?C \<inter> space ?Pr \<in> sets ?Pr"
    by (simp add: space_pair_measure pair_measureI)
  have sp: "space energy.predictable_trace = ?C"
    using sets_eq_imp_space_eq[OF energy.sets_bracket_energy] energy.space_bracket_energy by simp
  have alg: "subalgebra product_on_horizon energy.predictable_trace"
    unfolding subalgebra_def using energy.trace_in_product sets.sets_into_space[of _ energy.predictable_trace]
    by (auto simp: space_restrict_space space_pair_measure sets_restrict_space_iff[OF carrier] sp)
  have "h \<in> borel_measurable energy.bracket_energy" unfolding h_def
    using energy.predictable_bracket_energy_square(1)[OF H] by measurable
  then have h: "h \<in> borel_measurable energy.predictable_trace"
    by (simp cong: measurable_cong_sets add: energy.sets_bracket_energy)
  have "h \<in> borel_measurable product_on_horizon" by (rule measurable_from_subalg[OF alg h])
  then show "cut \<in> borel_measurable ?Pr"
    unfolding cut_def borel_measurable_restrict_space_iff[OF carrier] by (simp add: mult.commute)
  have "(\<integral>\<^sup>+z. ennreal (h z) \<partial>energy.bracket_energy) = (\<integral>\<^sup>+z. ennreal (h z) \<partial>product_on_horizon)"
    unfolding brownian_energy_eq_product_trace by (rule nn_integral_subalgebra2[OF alg]) (use h in measurable)
  also have "\<dots> = (\<integral>\<^sup>+z. ennreal (cut z) \<partial>?Pr)"
    unfolding nn_integral_restrict_space[OF carrier] cut_def
    by (intro nn_integral_cong) (simp add: indicator_def)
  finally show "(\<integral>\<^sup>+z. ennreal (h z) \<partial>energy.bracket_energy) = (\<integral>\<^sup>+z. ennreal (cut z) \<partial>?Pr)" .
qed

lemma brownian_predictable_square_prefix:
  assumes H: "predictable_process M F 0 H"
  shows "(\<integral>\<^sup>+z. ennreal ((case_prod H z)^2) \<partial>energy.bracket_energy) =
    (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H s w)^2) \<partial>M) \<partial>restrict_space lborel {0<..T})"
proof -
  let ?h = "\<lambda>z. (case_prod H z)^2 * indicator energy.energy_carrier z"
  have sf: "sigma_finite_measure M" by unfold_locales
  have m: "(\<lambda>z. ennreal (?h z)) \<in> borel_measurable (lborel \<Otimes>\<^sub>M M)"
    using brownian_predictable_square_cut(1)[OF H] by measurable
  have "(\<integral>\<^sup>+z. ennreal ((case_prod H z)^2) \<partial>energy.bracket_energy) =
        (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal (?h (s,w)) \<partial>M) \<partial>lborel)"
    by (rule trans[OF brownian_predictable_square_cut(2)[OF H] sigma_finite_measure.nn_integral_fst[OF sf m, symmetric]])
  also have "\<dots> = (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H s w)^2) \<partial>M) \<partial>restrict_space lborel {0<..T})"
  proof -
    have r: "{0<..T} \<inter> space lborel \<in> sets lborel" by measurable
    show ?thesis unfolding nn_integral_restrict_space[OF r]
      by (intro nn_integral_cong) (auto simp: indicator_def intro!: nn_integral_cong)
  qed
  finally show ?thesis .
qed

lemma brownian_predictable_square_integrals:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space energy.bracket_energy"
  shows "set_integrable lborel {0<..T} (\<lambda>s. \<integral>w. (H s w)^2 \<partial>M)"
    and "integrable M (\<lambda>w. LINT s:{0<..T}|lborel. (H s w)^2)"
    and "(\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy) = (LINT s:{0<..T}|lborel. \<integral>w. (H s w)^2 \<partial>M)"
    and "(\<integral>w. (LINT s:{0<..T}|lborel. (H s w)^2) \<partial>M) = (\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy)"
    and "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. (H s w)^2)"
proof -
  let ?cut = "\<lambda>s w. (H s w)^2 * indicator energy.energy_carrier (s,w)"
  let ?Pr = "lborel \<Otimes>\<^sub>M M"
  interpret P: pair_sigma_finite lborel M by unfold_locales
  have m: "case_prod ?cut \<in> borel_measurable ?Pr"
    using brownian_predictable_square_cut(1)[OF H] by (simp add: case_prod_unfold)
  have i: "integrable energy.bracket_energy (\<lambda>z. (case_prod H z)^2)"
    using L2 by (simp add: ito_L2_space_iff)
  have cut_nn: "AE z in ?Pr. 0 \<le> case_prod ?cut z" by (auto simp: case_prod_unfold indicator_def)
  have n: "(\<integral>\<^sup>+z. ennreal ((case_prod H z)^2) \<partial>energy.bracket_energy) =
      (\<integral>\<^sup>+z. ennreal (case_prod ?cut z) \<partial>?Pr)"
    using brownian_predictable_square_cut(2)[OF H] by (simp add: case_prod_unfold)
  have j: "integrable ?Pr (case_prod ?cut)"
    by (rule integrableI_nonneg[OF m cut_nn])
      (unfold n[symmetric] nn_integral_eq_integral[OF i AE_I2[OF zero_le_power2]], simp)
  have eq: "(\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy) = integral\<^sup>L ?Pr (case_prod ?cut)"
    using n unfolding nn_integral_eq_integral[OF i AE_I2[OF zero_le_power2]] nn_integral_eq_integral[OF j cut_nn]
    by (simp add: integral_nonneg_AE[OF cut_nn])
  have fst: "(\<integral>w. ?cut s w \<partial>M) = indicator {0<..T} s *\<^sub>R (\<integral>w. (H s w)^2 \<partial>M)" for s
  proof (cases "s \<in> {0<..T}")
    case True
    show ?thesis unfolding indicator_simps(1)[OF True] scaleR_one
      by (rule Bochner_Integration.integral_cong) (use True in \<open>auto simp: indicator_def\<close>)
  next
    case False
    have "(\<lambda>w. ?cut s w) = (\<lambda>_. 0)" by (rule ext) (use False in \<open>auto simp: indicator_def\<close>)
    then show ?thesis using False by simp
  qed
  have snd: "(\<integral>s. ?cut s w \<partial>lborel) = (LINT s:{0<..T}|lborel. (H s w)^2)" if w: "w \<in> space M" for w
    unfolding set_lebesgue_integral_def by (rule Bochner_Integration.integral_cong) (use w in \<open>auto simp: indicator_def\<close>)
  show "set_integrable lborel {0<..T} (\<lambda>s. \<integral>w. (H s w)^2 \<partial>M)"
    unfolding set_integrable_def fst[symmetric] by (rule P.integrable_fst[OF j])
  show "integrable M (\<lambda>w. LINT s:{0<..T}|lborel. (H s w)^2)"
    using P.integrable_snd[OF j] by (subst Bochner_Integration.integrable_cong[where g="\<lambda>w. \<integral>s. ?cut s w \<partial>lborel"]) (auto simp: snd)
  show "(\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy) = (LINT s:{0<..T}|lborel. \<integral>w. (H s w)^2 \<partial>M)"
    unfolding eq set_lebesgue_integral_def fst[symmetric] by (rule P.integral_fst[OF j, symmetric])
  show "(\<integral>w. (LINT s:{0<..T}|lborel. (H s w)^2) \<partial>M) = (\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy)"
    unfolding eq P.integral_snd[OF j, symmetric] by (rule Bochner_Integration.integral_cong) (simp_all add: snd)
  show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. (H s w)^2)"
    using P.AE_integrable_snd[OF j] AE_space
    by eventually_elim (simp add: set_integrable_def indicator_def mult.commute)
qed

lemma brownian_predictable_L2_bound:
  assumes H: "predictable_process M F 0 H" and C: "integrable M (\<lambda>w. (C w)^2)"
    and bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>H s w\<bar> \<le> C w"
  shows "case_prod H \<in> ito_L2_space energy.bracket_energy"
    and "(\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy) \<le> T * integral\<^sup>L M (\<lambda>w. (C w)^2)"
proof -
  let ?R = "restrict_space lborel {0<..T}"
  let ?h = "\<lambda>z. (case_prod H z)^2"
  let ?c = "integral\<^sup>L M (\<lambda>w. (C w)^2)"
  have e: "emeasure ?R (space ?R) = ennreal T"
    by (simp add: space_restrict_space emeasure_restrict_space horizon_nonnegative)
  have c0: "0 \<le> ?c" by simp
  have eq: "(\<integral>\<^sup>+ w. ennreal ((C w)^2) \<partial>M) = ennreal ?c"
    by (rule nn_integral_eq_integral[OF C]) simp
  have bound: "(\<integral>\<^sup>+z. ennreal (?h z) \<partial>energy.bracket_energy) \<le> ennreal (T * ?c)"
    unfolding brownian_predictable_square_prefix[OF H]
  proof -
    have "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H s w)^2) \<partial>M) \<partial>?R) \<le>
      (\<integral>\<^sup>+s. ennreal ?c \<partial>?R)"
    proof (rule nn_integral_mono)
      fix s assume "s \<in> space ?R"
      then have s: "s \<in> {0..T}" by (auto simp: space_restrict_space)
      have "AE w in M. ennreal ((H s w)^2) \<le> ennreal ((C w)^2)"
        using bd by eventually_elim (auto simp: abs_le_square_iff[symmetric] intro!: ennreal_leI order_trans[OF _ abs_ge_self] dest: bspec[OF _ s])
      then show "(\<integral>\<^sup>+w. ennreal ((H s w)^2) \<partial>M) \<le> ennreal ?c"
        unfolding eq[symmetric] by (rule nn_integral_mono_AE)
    qed
    then show "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H s w)^2) \<partial>M) \<partial>?R) \<le> ennreal (T * ?c)"
      by (simp only: nn_integral_const e ennreal_mult[OF horizon_nonnegative c0] mult.commute)
  qed
  have m: "case_prod H \<in> borel_measurable energy.bracket_energy"
    by (rule energy.predictable_bracket_energy_square(1)[OF H])
  have sq: "?h \<in> borel_measurable energy.bracket_energy" using m by measurable
  have i: "integrable energy.bracket_energy ?h"
    unfolding integrable_iff_bounded
    using sq le_less_trans[OF bound ennreal_less_top] by (simp add: real_norm_def)
  then show "case_prod H \<in> ito_L2_space energy.bracket_energy" using m by (simp add: ito_L2_space_iff)
  show "integral\<^sup>L energy.bracket_energy ?h \<le> T * ?c"
  proof -
    have eq: "(\<integral>\<^sup>+z. ennreal (?h z) \<partial>energy.bracket_energy) = ennreal (integral\<^sup>L energy.bracket_energy ?h)"
      by (rule nn_integral_eq_integral[OF i]) simp
    show ?thesis using bound unfolding eq by (simp add: ennreal_le_iff mult_nonneg_nonneg horizon_nonnegative c0)
  qed
qed

lemma brownian_predictable_drift_moment:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space energy.bracket_energy"
    and bound: "AE w in M. \<forall>s\<in>{0..T}. \<bar>H s w\<bar> \<le> C w"
  shows "ito_drift_prefix T H \<in> filtered_probability_space.ito_S2_space M F T"
    and "ito_S2_moment M T (ito_drift_prefix T H) \<le> T * (\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy)"
proof -
  let ?D = "ito_drift_prefix T H"
  let ?g = "\<lambda>w. T * (LINT s:{0<..T}|lborel. (H s w)^2)"
  note sq = brownian_predictable_square_integrals[OF H L2]
  have gi: "integrable M ?g" using sq(2) by simp
  have g0: "0 \<le> ?g w" for w
    by (intro mult_nonneg_nonneg horizon_nonnegative) (auto simp: set_lebesgue_integral_def indicator_def intro!: integral_nonneg)
  have gm [measurable]: "?g \<in> borel_measurable M" by (rule borel_measurable_integrable[OF gi])
  have sm: "(\<lambda>w. sqrt (?g w)) \<in> borel_measurable M" by measurable
  have g: "(\<lambda>w. sqrt (?g w)) \<in> ito_L2_space M"
    using sm gi by (simp add: ito_L2_space_iff g0)
  have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>?D t w\<bar> \<le> sqrt (?g w)"
    using AE_space sq(5)
  proof eventually_elim
    fix w assume w: "w \<in> space M" and i: "set_integrable lborel {0<..T} (\<lambda>s. (H s w)^2)"
    show "\<forall>t\<in>{0..T}. \<bar>?D t w\<bar> \<le> sqrt (?g w)"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "(?D t w)^2 \<le> ?g w"
        by (rule ito_drift_prefix_square_bound[where H=H and w=w, OF t ito_predictable_section[OF H horizon_nonnegative w] i])
      then show "\<bar>?D t w\<bar> \<le> sqrt (?g w)"
        using g0[of w] by (simp add: power2_le_iff_abs_le[symmetric])
    qed
  qed
  have a: "adapted_on {0..T} F ?D borel"
    using ito_predictable_drift_adapted[OF horizon_nonnegative H] unfolding adapted_def by (rule adapted_on_mono) auto
  have c: "AE w in M. continuous_on {0..T} (\<lambda>t. ?D t w)"
    using ito_predictable_drift_prefix[OF horizon_nonnegative H bound] by eventually_elim blast
  show d: "?D \<in> filtered_probability_space.ito_S2_space M F T"
    by (rule ito_S2_spaceI_bound[OF horizon_nonnegative a c g bd])
  have di: "integrable M (\<lambda>w. (ito_S2_sup T ?D w)^2)"
    using ito_S2_spaceD(3)[OF d] by (simp add: ito_L2_space_iff)
  have "ito_S2_moment M T ?D \<le> integral\<^sup>L M ?g"
    unfolding ito_S2_moment_def
  proof (rule integral_mono_AE[OF di gi])
    show "AE w in M. (ito_S2_sup T ?D w)^2 \<le> ?g w"
      using bd
    proof eventually_elim
      fix w assume "\<forall>t\<in>{0..T}. \<bar>?D t w\<bar> \<le> sqrt (?g w)"
      then have "ito_S2_sup T ?D w \<le> sqrt (?g w)"
        by (intro ito_S2_sup_le[OF horizon_nonnegative real_sqrt_ge_zero[OF g0]]) blast
      then have "(ito_S2_sup T ?D w)^2 \<le> (sqrt (?g w))^2"
        by (rule power_mono[OF _ ito_S2_sup_nonneg])
      then show "(ito_S2_sup T ?D w)^2 \<le> ?g w" by (simp add: g0)
    qed
  qed
  then show "ito_S2_moment M T ?D \<le> T * (\<integral>z. (case_prod H z)^2 \<partial>energy.bracket_energy)"
    by (simp add: sq(4))
qed


end

context ito_horizon
begin

lemma ito_integral_process_S2_diff_prefix:
  assumes H: "H \<in> ito_L2_space bracket_energy" and K: "K \<in> ito_L2_space bracket_energy"
    and a: "adapted F J borel" "adapted F I borel"
    and c: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)" "AE w in M. continuous_on {0..T} (\<lambda>t. I t w)"
    and r: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at H t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at K t"
    and u: "u \<in> {0..T}"
  shows "(\<lambda>t w. J t w - I t w) \<in> ito_S2_space u"
    and "expectation (\<lambda>w. (ito_S2_sup u (\<lambda>t w. J t w - I t w) w)^2) \<le>
      4 * (\<integral>z. ((H - K) z)^2 \<partial>ito_horizon.bracket_energy M F A u)"
proof -
  let ?D = "\<lambda>t w. J t w - I t w"
  let ?E = "\<lambda>t. ?D (min t u)"
  have u0: "0 \<le> u" and uT: "u \<le> T" using u by auto
  interpret U: ito_horizon M F X A u by unfold_locales (rule u0)
  have L2: "G \<in> ito_L2_space (ito_horizon.bracket_energy M F A s)"
    if s: "0 \<le> s" "s \<le> T" and G: "G \<in> ito_L2_space bracket_energy" for G s
  proof -
    interpret S: ito_horizon M F X A s by unfold_locales (rule s(1))
    have "S.energy_carrier \<in> sets bracket_energy"
      unfolding sets_bracket_energy sets_restrict_space
      by (rule image_eqI[of _ _ S.energy_carrier]) (use s S.energy_carrier_predictable in auto)
    then show ?thesis unfolding bracket_energy_restrict_horizon[OF s]
      by (rule ito_L2_restrict_spaceI[OF _ G])
  qed
  have cls: "?D s \<in> ito_integral_at (H - K) s" if s: "s \<in> {0..T}" for s
  proof -
    have s': "0 \<le> s" "s \<le> T" using s by auto
    interpret S: ito_horizon M F X A s by unfold_locales (rule s'(1))
    note HS = L2[OF s' H] and KS = L2[OF s' K]
    have ji: "J s \<in> ito_L2_space M" "I s \<in> ito_L2_space M"
      using r[OF s] unfolding S.ito_terminal_integral_rep[OF HS] S.ito_terminal_integral_rep[OF KS]
        S.ito_terminal_approx_def by blast+
    have "ito_integral_at (H - K) s = ito_L2_class M (J s - I s)"
      using S.ito_terminal_integral_linear[OF HS KS r[OF s], of 1 "-1"] by simp
    then show ?thesis using spaceN_diff[OF ji] by (simp add: ito_L2_class_def minus_fun_def)
  qed
  have ad: "adapted F ?D borel" by (rule adapted_real_diff[OF a])
  have ea: "adapted F ?E borel" unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then have v: "0 \<le> min t u" using u0 by simp
    show "?E t \<in> borel_measurable (F t)"
      by (rule measurable_F_mono[OF min.cobounded1 adaptedD[OF ad v]])
  qed
  have dc: "AE w in M. continuous_on {0..u} (\<lambda>t. ?D t w)"
  proof -
    have sub: "{0..u} \<subseteq> {0..T}" using uT by auto
    show ?thesis using c by eventually_elim (intro continuous_intros continuous_on_subset[OF _ sub]; assumption)
  qed
  have ec: "AE w in M. continuous_on {0..u} (\<lambda>t. ?E t w)"
    using dc by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. ?D t _"], auto simp: min.absorb1)
  have e2: "?E \<in> ito_S2_space u" and bound: "(ito_S2_norm u ?E)^2 \<le> 4 * (\<integral>z. ((H - K) z)^2 \<partial>U.bracket_energy)"
    by (rule U.ito_integral_process_S2[OF spaceN_diff[OF L2[OF u0 uT H] L2[OF u0 uT K]] ea _ _ ec];
        use cls uT in \<open>auto simp: min.absorb1 min.absorb2\<close>)+
  have sup: "ito_S2_sup u ?E = ito_S2_sup u ?D"
    unfolding ito_S2_sup_def ito_S2_esup_def
    by (intro ext arg_cong[where f=enn2real] SUP_cong)
      (use ito_S2_grid_subset[OF u0] in \<open>auto simp: min.absorb1\<close>)
  have "adapted_on {0..u} F ?D borel" using ad unfolding adapted_def by (rule adapted_on_mono) auto
  then show "?D \<in> ito_S2_space u" by (rule ito_S2_spaceI[OF _ dc]) (use ito_S2_spaceD(3)[OF e2] in \<open>simp only: sup\<close>)
  show "expectation (\<lambda>w. (ito_S2_sup u ?D w)^2) \<le> 4 * (\<integral>z. ((H - K) z)^2 \<partial>U.bracket_energy)"
    using bound unfolding ito_S2_norm_sq[OF u0 e2] sup .
qed

end

locale brownian_picard = brownian_horizon W F T
  for W :: "(real, 'a, real) stochastic_process" and F T +
  fixes \<xi> :: "'a \<Rightarrow> real" and b \<sigma> :: "real \<Rightarrow> real \<Rightarrow> real" and L K :: real
  assumes initial_measurable: "\<xi> \<in> borel_measurable (F 0)"
    and initial_L2: "\<xi> \<in> ito_L2_space (proc_source W)"
    and constants_nonnegative: "0 \<le> L" "0 \<le> K"
    and time_borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel" "\<And>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel"
    and state_lipschitz:
      "\<And>t x y. t \<in> {0..T} \<Longrightarrow> \<bar>b t x - b t y\<bar> \<le> L * \<bar>x-y\<bar>"
      "\<And>t x y. t \<in> {0..T} \<Longrightarrow> \<bar>\<sigma> t x - \<sigma> t y\<bar> \<le> L * \<bar>x-y\<bar>"
    and state_growth:
      "\<And>t x. t \<in> {0..T} \<Longrightarrow> \<bar>b t x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
      "\<And>t x. t \<in> {0..T} \<Longrightarrow> \<bar>\<sigma> t x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
begin

definition brownian_picard_rep where
  "brownian_picard_rep Y U \<longleftrightarrow>
    (\<exists>B P J. predictable_process M F 0 B \<and>
      (AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w)) \<and>
      ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J \<and>
      U = (\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w))"

lemma brownian_picard_coefficients:
  assumes Y: "Y \<in> filtered_probability_space.ito_S2_space M F T"
  obtains B P where "predictable_process M F 0 B" "predictable_process M F 0 P"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w) \<and> P t w = \<sigma> t (Y t w)"
proof -
  let ?b = "\<lambda>t x. if t \<in> {0..T} then b t x else 0"
  let ?p = "\<lambda>t x. if t \<in> {0..T} then \<sigma> t x else 0"
  have mb: "case_prod ?b \<in> borel_measurable borel"
    by (rule ito_coefficient_joint_borel_on[OF time_borel(1) state_lipschitz(1) constants_nonnegative(1)])
  have mp: "case_prod ?p \<in> borel_measurable borel"
    by (rule ito_coefficient_joint_borel_on[OF time_borel(2) state_lipschitz(2) constants_nonnegative(1)])
  obtain B P where BP: "predictable_process M F 0 B" "predictable_process M F 0 P"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. B t w = ?b t (Y t w) \<and> P t w = ?p t (Y t w)"
    by (rule ito_S2_predictable_coefficients[OF horizon_nonnegative Y mb mp]) blast
  show thesis by (rule that[OF BP]) (use eq in \<open>eventually_elim, fastforce\<close>)
qed

lemma brownian_picard_growth_dominator:
  assumes Y: "Y \<in> filtered_probability_space.ito_S2_space M F T"
  shows "(\<lambda>w. K * (1 + ito_S2_sup T Y w)) \<in> ito_L2_space M"
proof -
  have one: "(\<lambda>_::'a. 1) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have "K *\<^sub>R ((\<lambda>_::'a. 1) + ito_S2_sup T Y) \<in> ito_L2_space M"
    by (intro spaceN_cmult spaceN_add one ito_S2_spaceD(3)[OF Y])
  then show ?thesis by (simp add: scaleR_fun_def plus_fun_def)
qed

lemma brownian_picard_input_bound:
  assumes Y: "Y \<in> filtered_probability_space.ito_S2_space M F T"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. H t w = c t (Y t w)"
    and growth: "\<And>t x. t \<in> {0..T} \<Longrightarrow> \<bar>c t x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
  shows "AE w in M. \<forall>t\<in>{0..T}. \<bar>H t w\<bar> \<le> K * (1 + ito_S2_sup T Y w)"
  using eq ito_S2_spaceD(2)[OF Y]
proof eventually_elim
  fix w assume eq: "\<forall>t\<in>{0..T}. H t w = c t (Y t w)"
    and cont: "continuous_on {0..T} (\<lambda>t. Y t w)"
  show "\<forall>t\<in>{0..T}. \<bar>H t w\<bar> \<le> K * (1 + ito_S2_sup T Y w)"
  proof
    fix t assume t: "t \<in> {0..T}"
    have "\<bar>H t w\<bar> \<le> K * (1 + \<bar>Y t w\<bar>)" using bspec[OF eq t] growth[OF t] by simp
    also have "\<dots> \<le> K * (1 + ito_S2_sup T Y w)"
      by (intro mult_left_mono add_left_mono constants_nonnegative(2) ito_S2_value_le[where Y=Y and w=w, OF horizon_nonnegative cont t])
    finally show "\<bar>H t w\<bar> \<le> K * (1 + ito_S2_sup T Y w)" .
  qed
qed

lemma brownian_picard_rep_exists:
  assumes Y: "Y \<in> filtered_probability_space.ito_S2_space M F T"
  obtains U where "brownian_picard_rep Y U"
proof -
  obtain B P where BP: "predictable_process M F 0 B" "predictable_process M F 0 P"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w) \<and> P t w = \<sigma> t (Y t w)"
    by (rule brownian_picard_coefficients[OF Y]) blast
  have B: "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w)"
    using eq by eventually_elim auto
  have P: "AE w in M. \<forall>t\<in>{0..T}. P t w = \<sigma> t (Y t w)"
    using eq by eventually_elim auto
  have i: "integrable M (\<lambda>w. (K * (1 + ito_S2_sup T Y w))^2)"
    using brownian_picard_growth_dominator[OF Y] by (simp add: ito_L2_space_iff)
  have L2: "case_prod P \<in> ito_L2_space energy.bracket_energy"
    by (rule brownian_predictable_L2_bound(1)[OF BP(2) i brownian_picard_input_bound[where H=P and c=\<sigma>, OF Y P state_growth(2)]])
  obtain J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    by (rule energy.ito_sde_integral_witness_exists[where Y=Y and \<sigma>=\<sigma>, OF BP(2) P L2]) blast
  show thesis
    by (rule that[of "\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w"], unfold brownian_picard_rep_def)
      (intro exI[of _ B] exI[of _ P] exI[of _ J] conjI BP B J refl)
qed

lemma brownian_picard_rep_initial:
  assumes "brownian_picard_rep Y U"
  shows "U 0 = \<xi>"
  using assms unfolding brownian_picard_rep_def ito_sde_integral_witness_def
  by (auto simp: zero_fun_def)

lemma brownian_picard_rep_S2:
  assumes Y: "Y \<in> filtered_probability_space.ito_S2_space M F T" and U: "brownian_picard_rep Y U"
  shows "U \<in> filtered_probability_space.ito_S2_space M F T"
proof -
  obtain B P J where B: "predictable_process M F 0 B"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w)"
    and J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Ueq: "U = (\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w)"
    using U unfolding brownian_picard_rep_def by blast
  note Jd = energy.ito_sde_integral_witnessD[OF J]
  let ?D = "ito_drift_prefix T B"
  let ?C = "\<lambda>w. K * (1 + ito_S2_sup T Y w)"
  have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B t w\<bar> \<le> ?C w"
    by (rule brownian_picard_input_bound[where c=b, OF Y B(2)]) (rule state_growth(1))
  note D = ito_predictable_drift_prefix[OF horizon_nonnegative B(1) bd]
  have da: "adapted F ?D borel" by (rule ito_predictable_drift_adapted[OF horizon_nonnegative B(1)])
  interpret J: progressive_process M F 0 J by (rule Jd(5))
  have ja: "adapted F J borel" using J.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
  have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
  have j2: "J \<in> filtered_probability_space.ito_S2_space M F T"
    by (rule energy.ito_integral_process_S2(1)[OF Jd(2) ja Jd(4) Jd(7) jc])
  let ?g = "\<lambda>w. \<bar>\<xi> w\<bar> + ?C w * T + ito_S2_sup T J w"
  have xi: "(\<lambda>w. \<bar>\<xi> w\<bar>) \<in> ito_L2_space M" using initial_L2 by (auto simp: ito_L2_space_iff)
  have "((\<lambda>w. \<bar>\<xi> w\<bar>) + T *\<^sub>R ?C + ito_S2_sup T J) \<in> ito_L2_space M"
    by (intro spaceN_add spaceN_cmult xi brownian_picard_growth_dominator[OF Y] ito_S2_spaceD(3)[OF j2])
  then have g: "?g \<in> ito_L2_space M" by (simp add: scaleR_fun_def plus_fun_def mult.commute)
  show ?thesis
  proof (rule ito_S2_spaceI_bound[OF horizon_nonnegative _ _ g])
    show "adapted_on {0..T} F U borel" unfolding Ueq adapted_on_def
      by (intro ballI borel_measurable_add measurable_F_mono[OF _ initial_measurable] adaptedD[OF da] adaptedD[OF ja]) auto
    show "AE w in M. continuous_on {0..T} (\<lambda>t. U t w)"
      using D jc unfolding Ueq by eventually_elim (auto intro!: continuous_intros)
    show "AE w in M. \<forall>t\<in>{0..T}. \<bar>U t w\<bar> \<le> ?g w"
      using D jc
    proof eventually_elim
      fix w assume d: "set_integrable lborel {0<..T} (\<lambda>s. B s w) \<and> continuous_on {0..T} (\<lambda>t. ?D t w) \<and>
        (\<forall>t\<in>{0..T}. \<bar>?D t w\<bar> \<le> ?C w * t)" and j: "continuous_on {0..T} (\<lambda>t. J t w)"
      show "\<forall>t\<in>{0..T}. \<bar>U t w\<bar> \<le> ?g w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have c: "0 \<le> ?C w" by (intro mult_nonneg_nonneg constants_nonnegative(2)) simp
        have "\<bar>U t w\<bar> \<le> \<bar>\<xi> w\<bar> + \<bar>?D t w\<bar> + \<bar>J t w\<bar>"
          unfolding Ueq by (rule order_trans[OF abs_triangle_ineq add_right_mono[OF abs_triangle_ineq]])
        also have "\<dots> \<le> ?g w"
          by (intro add_mono order_refl ito_S2_value_le[where Y=J and w=w, OF horizon_nonnegative j t])
            (meson d t atLeastAtMost_iff c mult_left_mono order_trans)
        finally show "\<bar>U t w\<bar> \<le> ?g w" .
      qed
    qed
  qed
qed

lemma brownian_picard_rep_equation:
  assumes Y: "Y \<in> filtered_probability_space.ito_S2_space M F T" and U: "brownian_picard_rep Y U"
  obtains P J where "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
proof -
  obtain B P J where B: "predictable_process M F 0 B"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w)"
    and J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Ueq: "U = (\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w)"
    using U unfolding brownian_picard_rep_def by blast
  have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B t w\<bar> \<le> K * (1 + ito_S2_sup T Y w)"
    by (rule brownian_picard_input_bound[where c=b, OF Y B(2)]) (rule state_growth(1))
  have ib: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B s w)"
    using ito_predictable_drift_prefix[OF horizon_nonnegative B(1) bd] by eventually_elim blast
  show thesis
  proof (rule that[OF J])
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
      using B(2) ib by eventually_elim (subst set_integrable_cong[where f'="\<lambda>s. B s _"], auto)
    show "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
      using B(2)
    proof eventually_elim
      fix w assume eq: "\<forall>t\<in>{0..T}. B t w = b t (Y t w)"
      show "\<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(LINT s:{0<..t}|lborel. B s w) = (LINT s:{0<..t}|lborel. b s (Y s w))"
          by (rule set_lebesgue_integral_cong) (use eq t in auto)
        then show "U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
          using t by (simp add: Ueq ito_drift_prefix_def min.absorb1)
      qed
    qed
  qed
qed

lemma brownian_picard_rep_compare:
  assumes P: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Q: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
    and U: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    and V: "AE w in M. \<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + I t w"
  shows "AE w in M. \<forall>t\<in>{0..T}. U t w = V t w"
proof -
  have j: "AE w in M. \<forall>t\<in>{0..T}. J t w = I t w"
    by (rule energy.ito_sde_integral_witness_unique[OF P Q]) (use eq in \<open>eventually_elim, simp\<close>)
  from eq U V j show ?thesis
  proof eventually_elim
    fix w assume eq: "\<forall>t\<in>{0..T}. Y t w = Z t w"
      and U: "\<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
      and V: "\<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + I t w"
      and j: "\<forall>t\<in>{0..T}. J t w = I t w"
    show "\<forall>t\<in>{0..T}. U t w = V t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "(LINT s:{0<..t}|lborel. b s (Y s w)) = (LINT s:{0<..t}|lborel. b s (Z s w))"
        by (rule set_lebesgue_integral_cong) (use eq t in auto)
      then show "U t w = V t w" using bspec[OF U t] bspec[OF V t] bspec[OF j t] by simp
    qed
  qed
qed

abbreviation picard_S2_class where
  "picard_S2_class \<equiv> filtered_probability_space.ito_S2_class M F T"

abbreviation picard_S2_space where
  "picard_S2_space \<equiv> filtered_probability_space.ito_S2_space M F T"

abbreviation picard_initial_space where
  "picard_initial_space \<equiv> filtered_probability_space.ito_S2_initial_space M F T \<xi>"

definition brownian_picard_class where
  "brownian_picard_class A = (THE C. \<exists>Y\<in>A. \<exists>U. brownian_picard_rep Y U \<and> C = picard_S2_class U)"

lemma brownian_picard_class_eq:
  assumes Y: "Y \<in> picard_S2_space" and U: "brownian_picard_rep Y U"
  shows "brownian_picard_class (picard_S2_class Y) = picard_S2_class U"
  unfolding brownian_picard_class_def
proof (rule the_equality)
  show "\<exists>Z\<in>picard_S2_class Y. \<exists>V. brownian_picard_rep Z V \<and> picard_S2_class U = picard_S2_class V"
    using Y U by (auto simp: ito_S2_class_def ito_S2_indistinguishable_def)
next
  fix C assume "\<exists>Z\<in>picard_S2_class Y. \<exists>V. brownian_picard_rep Z V \<and> C = picard_S2_class V"
  then obtain Z V where Z: "Z \<in> picard_S2_class Y" and V: "brownian_picard_rep Z V" and C: "C = picard_S2_class V" by blast
  have Z2: "Z \<in> picard_S2_space" and eq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y t w"
    using Z by (simp_all add: ito_S2_class_def ito_S2_indistinguishable_def)
  obtain P J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Ueq: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    by (rule brownian_picard_rep_equation[OF Y U]) blast
  obtain Q I where I: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
    and Veq: "AE w in M. \<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + I t w"
    by (rule brownian_picard_rep_equation[OF Z2 V]) blast
  have "AE w in M. \<forall>t\<in>{0..T}. V t w = U t w" by (rule brownian_picard_rep_compare[OF I J eq Veq Ueq])
  then show "C = picard_S2_class U"
    unfolding C ito_S2_class_eq_iff[OF brownian_picard_rep_S2[OF Z2 V] brownian_picard_rep_S2[OF Y U]]
    by (simp add: ito_S2_indistinguishable_def)
qed

lemma brownian_picard_class_initial_space:
  "brownian_picard_class \<in> picard_initial_space \<rightarrow> picard_initial_space"
proof (intro funcsetI)
  fix A assume "A \<in> picard_initial_space"
  then obtain Y where Y: "Y \<in> picard_S2_space" and A: "A = picard_S2_class Y"
    by (auto simp: ito_S2_initial_space_def ito_S2_quotient_def)
  obtain U where U: "brownian_picard_rep Y U" by (rule brownian_picard_rep_exists[OF Y]) blast
  show "brownian_picard_class A \<in> picard_initial_space"
    unfolding A brownian_picard_class_eq[OF Y U]
      ito_S2_initial_class_iff[OF horizon_nonnegative brownian_picard_rep_S2[OF Y U] initial_L2]
    by (simp add: brownian_picard_rep_initial[OF U])
qed

lemma brownian_picard_fixed_iff:
  assumes Y: "Y \<in> picard_S2_space"
  shows "brownian_picard_class (picard_S2_class Y) = picard_S2_class Y \<longleftrightarrow>
    ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
proof -
  obtain U where U: "brownian_picard_rep Y U" by (rule brownian_picard_rep_exists[OF Y]) blast
  obtain P J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and b: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and Ueq: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    by (rule brownian_picard_rep_equation[OF Y U]) blast
  show ?thesis unfolding brownian_picard_class_eq[OF Y U]
    ito_S2_class_eq_iff[OF brownian_picard_rep_S2[OF Y U] Y] ito_S2_indistinguishable_def
  proof
    assume eq: "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
    show "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
      by (rule energy.ito_strong_solution_onI[OF initial_measurable ito_S2_spaceD(1,2)[OF Y] b J])
        (use eq Ueq in \<open>eventually_elim, auto\<close>)
  next
    assume "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    then obtain Q I where I: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y Q I"
      and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + I t w"
      unfolding ito_strong_solution_on_def by blast
    show "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
      by (rule brownian_picard_rep_compare[OF J I _ Ueq Yeq]) simp
  qed
qed

lemma brownian_picard_diff_prefix_volterra:
  assumes Y: "Y \<in> picard_S2_space" and Z: "Z \<in> picard_S2_space"
    and U: "brownian_picard_rep Y U" and V: "brownian_picard_rep Z V" and u: "u \<in> {0..T}"
  shows "ito_S2_moment M u (\<lambda>t w. U t w - V t w) \<le>
    2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ito_S2_moment M s (\<lambda>t w. Y t w - Z t w))"
proof -
  have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  interpret u: brownian_horizon W F u
    by (rule brownian_horizon.intro[OF brownian_horizon.axioms(1)[OF brownian_horizon_axioms]])
      (rule brownian_horizon_axioms.intro[OF u0])
  obtain B P J where B: "predictable_process M F 0 B"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w)"
    and J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Ueq: "U = (\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w)"
    using U unfolding brownian_picard_rep_def by blast
  obtain E Q I where E: "predictable_process M F 0 E"
    "AE w in M. \<forall>t\<in>{0..T}. E t w = b t (Z t w)"
    and I: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
    and Veq: "V = (\<lambda>t w. \<xi> w + ito_drift_prefix T E t w + I t w)"
    using V unfolding brownian_picard_rep_def by blast
  note Jd = energy.ito_sde_integral_witnessD[OF J] and Id = energy.ito_sde_integral_witnessD[OF I]
  let ?G = "\<lambda>t w. Y t w - Z t w"
  let ?C = "\<lambda>w. L * ito_S2_sup u ?G w"
  let ?S = "\<lambda>t w. J t w - I t w"
  let ?R = "\<lambda>t w. U t w - V t w"
  let ?H = "\<lambda>t w. B t w - E t w"
  let ?P = "\<lambda>t w. P t w - Q t w"
  let ?D = "ito_drift_prefix u ?H"
  let ?m = "\<lambda>s. ito_S2_moment M s ?G"
  let ?E = "L^2 * (LINT s:{0<..u}|lborel. ?m s)"
  have g2: "?G \<in> picard_S2_space" by (rule ito_S2_diff[OF horizon_nonnegative Y Z])
  have c2: "integrable M (\<lambda>w. (?C w)^2)"
    using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF u g2]] by (simp add: ito_L2_space_iff power_mult_distrib)
  have lip: "AE w in M. \<forall>t\<in>{0..u}. \<bar>H t w - G t w\<bar> \<le> L * \<bar>?G t w\<bar>"
    if He: "AE w in M. \<forall>t\<in>{0..T}. H t w = c t (Y t w)"
      and Ge: "AE w in M. \<forall>t\<in>{0..T}. G t w = c t (Z t w)"
      and lip: "\<And>t x y. t \<in> {0..T} \<Longrightarrow> \<bar>c t x - c t y\<bar> \<le> L * \<bar>x-y\<bar>" for H G c
    using He Ge
  proof eventually_elim
    fix w assume h: "\<forall>t\<in>{0..T}. H t w = c t (Y t w)" and g: "\<forall>t\<in>{0..T}. G t w = c t (Z t w)"
    show "\<forall>t\<in>{0..u}. \<bar>H t w - G t w\<bar> \<le> L * \<bar>?G t w\<bar>"
    proof
      fix t assume t: "t \<in> {0..u}"
      note tT = subsetD[OF sub t]
      show "\<bar>H t w - G t w\<bar> \<le> L * \<bar>?G t w\<bar>"
        unfolding bspec[OF h tT] bspec[OF g tT] by (rule lip[OF tT])
    qed
  qed
  have bp: "predictable_process M F 0 ?H" by (rule predictable_process.diff_predictable[OF B(1) E(1)])
  have pq: "predictable_process M F 0 ?P"
    by (rule predictable_process.diff_predictable) (use J I in \<open>auto simp: ito_sde_integral_witness_def\<close>)
  have estimates: "case_prod H \<in> ito_L2_space u.energy.bracket_energy \<and>
      (\<integral>z. (case_prod H z)^2 \<partial>u.energy.bracket_energy) \<le> ?E \<and>
      (AE w in M. \<forall>t\<in>{0..u}. \<bar>H t w\<bar> \<le> ?C w)"
    if H: "predictable_process M F 0 H" and lip: "AE w in M. \<forall>t\<in>{0..u}. \<bar>H t w\<bar> \<le> L * \<bar>?G t w\<bar>" for H
  proof -
    interpret H: predictable_process M F 0 H by (rule H)
    have ad: "adapted F H borel" using H.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    have cmp: "AE w in M. \<forall>t\<in>{0..u}. \<bar>H t w\<bar> \<le> ?C w"
      using lip ito_S2_spaceD(2)[OF ito_S2_space_prefix[OF u g2]]
    proof eventually_elim
      fix w assume h: "\<forall>t\<in>{0..u}. \<bar>H t w\<bar> \<le> L * \<bar>?G t w\<bar>"
        and c: "continuous_on {0..u} (\<lambda>t. ?G t w)"
      show "\<forall>t\<in>{0..u}. \<bar>H t w\<bar> \<le> ?C w"
      proof
        fix t assume t: "t \<in> {0..u}"
        show "\<bar>H t w\<bar> \<le> ?C w"
          by (rule order_trans[OF bspec[OF h t] mult_left_mono[OF
                ito_S2_value_le[where Y="?G" and w=w, OF u0 c t] constants_nonnegative(1)]])
      qed
    qed
    have L2: "case_prod H \<in> ito_L2_space u.energy.bracket_energy"
      by (rule u.brownian_predictable_L2_bound(1)[OF H c2 cmp])
    note sq = u.brownian_predictable_square_integrals[OF H L2]
    have "(\<integral>z. (case_prod H z)^2 \<partial>u.energy.bracket_energy) \<le> (LINT s:{0<..u}|lborel. L^2 * ?m s)"
      unfolding sq(3)
    proof (rule set_integral_mono[OF sq(1)])
      show "set_integrable lborel {0<..u} (\<lambda>s. L^2 * ?m s)"
        using ito_S2_moment_integrable(2)[OF g2 u] by simp
      fix s assume s: "s \<in> {0<..u}"
      then have s0: "0 \<le> s" and su: "s \<in> {0..u}" and sT: "s \<in> {0..T}" using sub by auto
      have hm [measurable]: "H s \<in> borel_measurable M"
        by (rule measurable_F_imp_M[OF adaptedD[OF ad s0]])
      have ih: "integrable M (\<lambda>w. (H s w)^2)"
      proof (rule Bochner_Integration.integrable_bound[OF c2])
        show "(\<lambda>w. (H s w)^2) \<in> borel_measurable M" by measurable
        have ae: "AE w in M. \<bar>H s w\<bar> \<le> ?C w"
          using cmp by eventually_elim (erule bspec[OF _ su])
        show "AE w in M. norm ((H s w)^2) \<le> norm ((?C w)^2)"
          using ae by eventually_elim
            (simp add: abs_le_square_iff[symmetric] real_norm_def abs_of_nonneg mult_nonneg_nonneg constants_nonnegative(1))
      qed
      have ig: "integrable M (\<lambda>w. (ito_S2_sup s ?G w)^2)"
        using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF sT g2]] by (simp add: ito_L2_space_iff)
      have "(\<integral>w. (H s w)^2 \<partial>M) \<le> (\<integral>w. L^2 * (ito_S2_sup s ?G w)^2 \<partial>M)"
      proof (rule integral_mono_AE[OF ih])
        show "integrable M (\<lambda>w. L^2 * (ito_S2_sup s ?G w)^2)" using ig by simp
        show "AE w in M. (H s w)^2 \<le> L^2 * (ito_S2_sup s ?G w)^2"
          using lip ito_S2_spaceD(2)[OF ito_S2_space_prefix[OF sT g2]]
        proof eventually_elim
          fix w assume h: "\<forall>t\<in>{0..u}. \<bar>H t w\<bar> \<le> L * \<bar>?G t w\<bar>"
            and c: "continuous_on {0..s} (\<lambda>t. ?G t w)"
          have "\<bar>H s w\<bar> \<le> L * ito_S2_sup s ?G w"
            by (rule order_trans[OF bspec[OF h su] mult_left_mono[OF _ constants_nonnegative(1)]])
              (rule ito_S2_value_le[where Y="?G" and w=w, OF s0 c], use s0 in simp)
          then have "\<bar>H s w\<bar>^2 \<le> (L * ito_S2_sup s ?G w)^2"
            by (rule power_mono) simp
          then show "(H s w)^2 \<le> L^2 * (ito_S2_sup s ?G w)^2" by (simp add: power_mult_distrib)
        qed
      qed
      then show "(\<integral>w. (H s w)^2 \<partial>M) \<le> L^2 * ?m s" by (simp add: ito_S2_moment_def)
    qed
    then show ?thesis using L2 cmp by (simp add: set_integral_mult_right)
  qed
  have hb: "case_prod ?H \<in> ito_L2_space u.energy.bracket_energy \<and>
      (\<integral>z. (case_prod ?H z)^2 \<partial>u.energy.bracket_energy) \<le> ?E \<and>
      (AE w in M. \<forall>t\<in>{0..u}. \<bar>?H t w\<bar> \<le> ?C w)"
    by (rule estimates[OF bp lip[OF B(2) E(2) state_lipschitz(1)]])
  have pe: "(\<integral>z. ((case_prod P - case_prod Q) z)^2 \<partial>u.energy.bracket_energy) \<le> ?E"
    using estimates[OF pq lip[OF Jd(1) Id(1) state_lipschitz(2)]] by (simp add: case_prod_unfold minus_fun_def)
  note d = u.brownian_predictable_drift_moment[OF bp hb[THEN conjunct1] hb[THEN conjunct2, THEN conjunct2]]
  have db: "ito_S2_moment M u ?D \<le> u * ?E"
    by (rule order_trans[OF d(2) mult_left_mono[OF hb[THEN conjunct2, THEN conjunct1] u0]])
  have s2: "?S \<in> filtered_probability_space.ito_S2_space M F u"
    and se: "(\<integral>w. (ito_S2_sup u ?S w)^2 \<partial>M) \<le> 4 * (\<integral>z. ((case_prod P - case_prod Q) z)^2 \<partial>u.energy.bracket_energy)"
  proof -
    interpret J: progressive_process M F 0 J by (rule Jd(5))
    interpret I: progressive_process M F 0 I by (rule Id(5))
    have a: "adapted F J borel" "adapted F I borel"
      using J.adapted_process_axioms I.adapted_process_axioms by (simp_all add: adapted_iff_afp_adapted_process)
    have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
      using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
    have ic: "AE w in M. continuous_on {0..T} (\<lambda>t. I t w)"
      using Id(6) by eventually_elim (auto intro: continuous_on_subset)
    note bound = energy.ito_integral_process_S2_diff_prefix[OF Jd(2) Id(2) a jc ic Jd(7) Id(7) u]
    show "?S \<in> filtered_probability_space.ito_S2_space M F u" by (rule bound(1))
    show "(\<integral>w. (ito_S2_sup u ?S w)^2 \<partial>M) \<le> 4 * (\<integral>z. ((case_prod P - case_prod Q) z)^2 \<partial>u.energy.bracket_energy)"
      by (rule bound(2))
  qed
  have dB: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B s w)"
  proof -
    have "AE w in M. \<forall>t\<in>{0..T}. \<bar>B t w\<bar> \<le> K * (1 + ito_S2_sup T Y w)"
      by (rule brownian_picard_input_bound[where c=b, OF Y B(2)]) (rule state_growth(1))
    from ito_predictable_drift_prefix[OF horizon_nonnegative B(1) this]
    show ?thesis by eventually_elim blast
  qed
  have dE: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. E s w)"
  proof -
    have "AE w in M. \<forall>t\<in>{0..T}. \<bar>E t w\<bar> \<le> K * (1 + ito_S2_sup T Z w)"
      by (rule brownian_picard_input_bound[where c=b, OF Z E(2)]) (rule state_growth(1))
    from ito_predictable_drift_prefix[OF horizon_nonnegative E(1) this]
    show ?thesis by eventually_elim blast
  qed
  have bd: "AE w in M. (ito_S2_sup u ?R w)^2 \<le> 2 * ((ito_S2_sup u ?D w)^2 + (ito_S2_sup u ?S w)^2)"
    using dB dE ito_S2_spaceD(2)[OF d(1)] ito_S2_spaceD(2)[OF s2]
  proof eventually_elim
    fix w assume dB: "set_integrable lborel {0<..T} (\<lambda>s. B s w)"
      and dE: "set_integrable lborel {0<..T} (\<lambda>s. E s w)"
      and dc: "continuous_on {0..u} (\<lambda>t. ?D t w)"
      and sc: "continuous_on {0..u} (\<lambda>t. ?S t w)"
    let ?d = "ito_S2_sup u ?D w"
    let ?s = "ito_S2_sup u ?S w"
    have "ito_S2_sup u ?R w \<le> ?d + ?s"
    proof (rule ito_S2_sup_le[OF u0 add_nonneg_nonneg[OF ito_S2_sup_nonneg ito_S2_sup_nonneg]])
      fix t assume t: "t \<in> {0..u}"
      have tu: "t \<le> u" using t by simp
      have tT: "t \<le> T" using subsetD[OF sub t] by simp
      have b: "set_integrable lborel {0<..t} (\<lambda>s. B s w)" and e: "set_integrable lborel {0<..t} (\<lambda>s. E s w)"
        by (rule set_integrable_subset[OF dB], use tT in auto, rule set_integrable_subset[OF dE], use tT in auto)
      have eq: "?R t w = ?D t w + ?S t w"
        unfolding Ueq Veq ito_drift_prefix_def min.absorb1[OF tu] min.absorb1[OF tT] set_integral_diff[OF b e]
        by (simp add: algebra_simps)
      show "\<bar>?R t w\<bar> \<le> ?d + ?s" unfolding eq
        by (rule order_trans[OF abs_triangle_ineq add_mono[OF ito_S2_value_le[where Y="?D" and w=w, OF u0 dc t]
              ito_S2_value_le[where Y="?S" and w=w, OF u0 sc t]]])
    qed
    then have "(ito_S2_sup u ?R w)^2 \<le> (?d + ?s)^2" by (rule power_mono[OF _ ito_S2_sup_nonneg])
    also have "\<dots> \<le> 2 * (?d^2 + ?s^2)"
      using zero_le_power2[of "?d - ?s"] by (simp add: power2_eq_square algebra_simps; linarith)
    finally show "(ito_S2_sup u ?R w)^2 \<le> 2 * (?d^2 + ?s^2)" .
  qed
  have r2: "?R \<in> filtered_probability_space.ito_S2_space M F u"
    by (rule ito_S2_diff[OF u0 ito_S2_space_prefix[OF u brownian_picard_rep_S2[OF Y U]]
        ito_S2_space_prefix[OF u brownian_picard_rep_S2[OF Z V]]])
  have iR: "integrable M (\<lambda>w. (ito_S2_sup u ?R w)^2)"
    and iD: "integrable M (\<lambda>w. (ito_S2_sup u ?D w)^2)"
    and iS: "integrable M (\<lambda>w. (ito_S2_sup u ?S w)^2)"
    using ito_S2_spaceD(3)[OF r2] ito_S2_spaceD(3)[OF d(1)] ito_S2_spaceD(3)[OF s2] by (simp_all add: ito_L2_space_iff)
  have "ito_S2_moment M u ?R \<le> (\<integral>w. 2 * ((ito_S2_sup u ?D w)^2 + (ito_S2_sup u ?S w)^2) \<partial>M)"
    unfolding ito_S2_moment_def by (rule integral_mono_AE[OF iR _ bd]) (use iD iS in simp)
  also have "\<dots> = 2 * (ito_S2_moment M u ?D + ito_S2_moment M u ?S)"
    unfolding ito_S2_moment_def by (simp only: Bochner_Integration.integral_mult_right_zero Bochner_Integration.integral_add[OF iD iS])
  also have "\<dots> \<le> 2 * (u * ?E + 4 * ?E)" using db se pe unfolding ito_S2_moment_def by simp
  also have "\<dots> = 2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ?m s)"
    unfolding ito_S2_moment_closed_prefix[OF g2 u] by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma brownian_picard_diff_prefix_sup:
  assumes Y: "Y \<in> picard_S2_space" and Z: "Z \<in> picard_S2_space"
    and U: "brownian_picard_rep Y U" and V: "brownian_picard_rep Z V" and u: "u \<in> {0..T}"
  shows "(\<integral>w. (ito_S2_sup u (\<lambda>t w. U t w - V t w) w)^2 \<partial>M) \<le>
    2 * L^2 * u * (u + 4) * (\<integral>w. (ito_S2_sup u (\<lambda>t w. Y t w - Z t w) w)^2 \<partial>M)"
proof -
  let ?G = "\<lambda>t w. Y t w - Z t w"
  let ?m = "\<lambda>s. ito_S2_moment M s ?G"
  note g2 = ito_S2_diff[OF horizon_nonnegative Y Z]
  have u0: "0 \<le> u" using u by simp
  interpret R: finite_measure "restrict_space lborel {0..u}"
    by (rule finite_measureI) (simp add: space_restrict_space emeasure_restrict_space u0)
  have c: "set_integrable lborel {0..u} (\<lambda>_. ?m u)"
    by (simp add: set_integrable_eq R.integrable_const)
  have "(LINT s:{0..u}|lborel. ?m s) \<le> (LINT s:{0..u}|lborel. ?m u)"
  proof (rule set_integral_mono[OF ito_S2_moment_integrable(1)[OF g2 u] c])
    fix s assume "s \<in> {0..u}"
    then show "?m s \<le> ?m u" by (intro ito_S2_moment_mono[OF g2 _ u]) (use u in auto)
  qed
  then have le: "(LINT s:{0..u}|lborel. ?m s) \<le> u * ?m u"
    by (simp add: set_integral_const u0 mult.commute)
  have k: "0 \<le> 2 * L^2 * (u + 4)" using u0 by (intro mult_nonneg_nonneg) auto
  from order_trans[OF brownian_picard_diff_prefix_volterra[OF Y Z U V u] mult_left_mono[OF le k]]
  show ?thesis unfolding ito_S2_moment_def by (simp add: algebra_simps)
qed

lemma brownian_picard_class_volterra:
  assumes A: "A \<in> picard_initial_space" and B: "B \<in> picard_initial_space" and u: "u \<in> {0..T}"
  shows "ito_S2_class_error T (brownian_picard_class A) (brownian_picard_class B) u \<le>
    2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ito_S2_class_error T A B s)"
proof -
  obtain Y Z where Y: "Y \<in> picard_S2_space" and Z: "Z \<in> picard_S2_space"
    and cls: "A = picard_S2_class Y" "B = picard_S2_class Z"
    using A B by (auto simp: ito_S2_initial_space_def ito_S2_quotient_def)
  obtain U where U: "brownian_picard_rep Y U" by (rule brownian_picard_rep_exists[OF Y]) blast
  obtain V where V: "brownian_picard_rep Z V" by (rule brownian_picard_rep_exists[OF Z]) blast
  note U2 = brownian_picard_rep_S2[OF Y U] and V2 = brownian_picard_rep_S2[OF Z V]
  have eq: "(LINT s:{0..u}|lborel. ito_S2_class_error T A B s) =
      (LINT s:{0..u}|lborel. ito_S2_moment M s (\<lambda>t w. Y t w - Z t w))"
    by (rule set_lebesgue_integral_cong) (use u in \<open>auto simp: cls intro: ito_S2_class_error_eq[OF _ Y Z]\<close>)
  show ?thesis unfolding eq unfolding cls brownian_picard_class_eq[OF Y U] brownian_picard_class_eq[OF Z V]
    unfolding ito_S2_class_error_eq[OF u U2 V2] by (rule brownian_picard_diff_prefix_volterra[OF Y Z U V u])
qed

lemma brownian_picard_growth_prefix:
  assumes Y: "Y \<in> picard_S2_space" and U: "brownian_picard_rep Y U" and u: "u \<in> {0..T}"
  shows "ito_S2_moment M u U \<le> 3 * (\<integral>w. (\<xi> w)^2 \<partial>M) +
    6 * K^2 * (u + 4) * (LINT s:{0<..u}|lborel. 1 + ito_S2_moment M s Y)"
proof -
  have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  interpret u: brownian_horizon W F u
    by (rule brownian_horizon.intro[OF brownian_horizon.axioms(1)[OF brownian_horizon_axioms]])
      (rule brownian_horizon_axioms.intro[OF u0])
  obtain B P J where B: "predictable_process M F 0 B"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w)"
    and J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Ueq: "U = (\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w)"
    using U unfolding brownian_picard_rep_def by blast
  note Jd = energy.ito_sde_integral_witnessD[OF J]
  have P: "predictable_process M F 0 P" using J by (simp add: ito_sde_integral_witness_def)
  let ?C = "\<lambda>w. K * (1 + ito_S2_sup T Y w)"
  let ?m = "\<lambda>s. 1 + ito_S2_moment M s Y"
  let ?E = "2 * K^2 * (LINT s:{0<..u}|lborel. ?m s)"
  have c2: "integrable M (\<lambda>w. (?C w)^2)"
    using brownian_picard_growth_dominator[OF Y] by (simp add: ito_L2_space_iff)
  have i: "set_integrable lborel {0<..u} ?m"
    by (rule set_integral_add(1)[OF energy.ito_sde_constant_drift(1) ito_S2_moment_integrable(2)[OF Y u]])
  have estimate: "case_prod H \<in> ito_L2_space u.energy.bracket_energy \<and>
      (\<integral>z. (case_prod H z)^2 \<partial>u.energy.bracket_energy) \<le> ?E \<and>
      (AE w in M. \<forall>s\<in>{0..u}. \<bar>H s w\<bar> \<le> ?C w)"
    if H: "predictable_process M F 0 H" and eq: "AE w in M. \<forall>s\<in>{0..T}. H s w = c s (Y s w)"
      and growth: "\<And>s x. s \<in> {0..T} \<Longrightarrow> \<bar>c s x\<bar> \<le> K * (1 + \<bar>x\<bar>)" for H c
  proof -
    have bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>H s w\<bar> \<le> ?C w"
      by (rule brownian_picard_input_bound[OF Y eq growth])
    have bu: "AE w in M. \<forall>s\<in>{0..u}. \<bar>H s w\<bar> \<le> ?C w" using bd by eventually_elim (use sub in auto)
    have L2: "case_prod H \<in> ito_L2_space u.energy.bracket_energy"
      by (rule u.brownian_predictable_L2_bound(1)[OF H c2 bu])
    note fubini = u.brownian_predictable_square_integrals[OF H L2]
    have "(\<integral>z. (case_prod H z)^2 \<partial>u.energy.bracket_energy) \<le> (LINT s:{0<..u}|lborel. (2 * K^2) * ?m s)"
      unfolding fubini(3)
    proof (rule set_integral_mono[OF fubini(1)])
      show "set_integrable lborel {0<..u} (\<lambda>s. (2 * K^2) * ?m s)" using i by simp
      fix s assume "s \<in> {0<..u}"
      then have s0: "0 \<le> s" and sT: "s \<in> {0..T}" using sub by auto
      interpret H: predictable_process M F 0 H by (rule H)
      have hm [measurable]: "H s \<in> borel_measurable M"
        by (rule measurable_F_imp_M[OF H.adapted[OF s0]])
      have ae: "AE w in M. \<bar>H s w\<bar> \<le> ?C w" using bd by eventually_elim (erule bspec[OF _ sT])
      have hi: "integrable M (\<lambda>w. (H s w)^2)"
      proof (rule Bochner_Integration.integrable_bound[OF c2])
        show "(\<lambda>w. (H s w)^2) \<in> borel_measurable M" by measurable
        show "AE w in M. norm ((H s w)^2) \<le> norm ((?C w)^2)"
          using ae by eventually_elim
            (simp add: abs_le_square_iff[symmetric] real_norm_def abs_of_nonneg mult_nonneg_nonneg constants_nonnegative(2))
      qed
      have si: "integrable M (\<lambda>w. (ito_S2_sup s Y w)^2)"
        using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF sT Y]] by (simp add: ito_L2_space_iff)
      have "(\<integral>w. (H s w)^2 \<partial>M) \<le> (\<integral>w. (2 * K^2) * (1 + (ito_S2_sup s Y w)^2) \<partial>M)"
      proof (rule integral_mono_AE[OF hi])
        show "integrable M (\<lambda>w. (2 * K^2) * (1 + (ito_S2_sup s Y w)^2))" using si by simp
        show "AE w in M. (H s w)^2 \<le> (2 * K^2) * (1 + (ito_S2_sup s Y w)^2)"
          using eq ito_S2_spaceD(2)[OF ito_S2_space_prefix[OF sT Y]]
        proof eventually_elim
          fix w assume e: "\<forall>s\<in>{0..T}. H s w = c s (Y s w)"
            and yc: "continuous_on {0..s} (\<lambda>t. Y t w)"
          let ?g = "ito_S2_sup s Y w"
          have y: "\<bar>Y s w\<bar> \<le> ?g"
            by (rule ito_S2_value_le[where Y=Y and w=w, OF s0 yc]) (use s0 in simp)
          have "\<bar>H s w\<bar> \<le> K * (1 + ?g)"
            unfolding bspec[OF e sT] by (rule order_trans[OF growth[OF sT] mult_left_mono[OF add_left_mono[OF y] constants_nonnegative(2)]])
          then have "\<bar>H s w\<bar>^2 \<le> (K * (1 + ?g))^2" by (rule power_mono) simp
          also have "\<dots> \<le> (2 * K^2) * (1 + ?g^2)"
          proof -
            have "(1 + ?g)^2 \<le> 2 * (1 + ?g^2)"
              using zero_le_power2[of "?g - 1"] by (simp add: power2_eq_square algebra_simps; linarith)
            from mult_left_mono[OF this zero_le_power2[of K]] show ?thesis by (simp only: power_mult_distrib mult.assoc mult.left_commute)
          qed
          finally show "(H s w)^2 \<le> (2 * K^2) * (1 + ?g^2)" by simp
        qed
      qed
      then show "(\<integral>w. (H s w)^2 \<partial>M) \<le> (2 * K^2) * ?m s"
        unfolding ito_S2_moment_def
        by (simp only: Bochner_Integration.integral_mult_right_zero Bochner_Integration.integral_add[OF natural.integrable_const si] lebesgue_integral_const natural.prob_space scaleR_one)
    qed
    then show ?thesis using L2 bu by simp
  qed
  note be = estimate[OF B(1,2) state_growth(1), simplified] and pe = estimate[OF P Jd(1) state_growth(2), simplified]
  let ?D = "ito_drift_prefix u B"
  note d = u.brownian_predictable_drift_moment[OF B(1) be[THEN conjunct1] be[THEN conjunct2, THEN conjunct2]]
  have db: "ito_S2_moment M u ?D \<le> u * ?E"
    by (rule order_trans[OF d(2) mult_left_mono[OF be[THEN conjunct2, THEN conjunct1] u0]])
  have j: "J \<in> filtered_probability_space.ito_S2_space M F u"
      "ito_S2_moment M u J \<le> 4 * (\<integral>z. (case_prod P z)^2 \<partial>u.energy.bracket_energy)"
  proof -
    interpret J: progressive_process M F 0 J by (rule Jd(5))
    have ja: "adapted F J borel" using J.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
      using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
    let ?Z = "\<lambda>(_::real) (_::'a). 0::real"
    have za: "adapted F ?Z borel" by (simp add: adapted_def adapted_on_def)
    have zc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Z t w)" by simp
    have z: "?Z s \<in> energy.ito_integral_at 0 s" if "s \<in> {0..T}" for s
    proof -
      interpret s: ito_horizon M F X "\<lambda>t _. t" s by unfold_locales (use that in auto)
      show ?thesis unfolding s.ito_terminal_integral_zero by (simp add: zero_fun_def[symmetric] ito_L2_class_def)
    qed
    note bound = energy.ito_integral_process_S2_diff_prefix[OF Jd(2) spaceN_contains_zero ja za jc zc Jd(7) z u]
    show "J \<in> filtered_probability_space.ito_S2_space M F u" using bound(1) by simp
    show "ito_S2_moment M u J \<le> 4 * (\<integral>z. (case_prod P z)^2 \<partial>u.energy.bracket_energy)"
      using bound(2) by (simp add: ito_S2_moment_def)
  qed
  have jb: "ito_S2_moment M u J \<le> 4 * ?E" using j(2) pe by simp
  have us: "U \<in> filtered_probability_space.ito_S2_space M F u"
    by (rule ito_S2_space_prefix[OF u brownian_picard_rep_S2[OF Y U]])
  have bd: "AE w in M. (ito_S2_sup u U w)^2 \<le> 3 * ((\<xi> w)^2 + (ito_S2_sup u ?D w)^2 + (ito_S2_sup u J w)^2)"
    using ito_S2_spaceD(2)[OF d(1)] ito_S2_spaceD(2)[OF j(1)]
  proof eventually_elim
    fix w assume dc: "continuous_on {0..u} (\<lambda>t. ?D t w)" and jc: "continuous_on {0..u} (\<lambda>t. J t w)"
    let ?a = "\<bar>\<xi> w\<bar>"
    let ?b = "ito_S2_sup u ?D w"
    let ?c = "ito_S2_sup u J w"
    have le: "ito_S2_sup u U w \<le> ?a + ?b + ?c"
    proof (rule ito_S2_sup_le[OF u0])
      show "0 \<le> ?a + ?b + ?c" by (intro add_nonneg_nonneg) simp_all
      fix t assume t: "t \<in> {0..u}"
      have tu: "t \<le> u" and tT: "t \<le> T" using t sub by auto
      have "U t w = \<xi> w + ?D t w + J t w"
        unfolding Ueq ito_drift_prefix_def min.absorb1[OF tu] min.absorb1[OF tT] ..
      then have "\<bar>U t w\<bar> \<le> ?a + \<bar>?D t w\<bar> + \<bar>J t w\<bar>"
        by (simp only: order_trans[OF abs_triangle_ineq add_right_mono[OF abs_triangle_ineq]])
      also have "\<dots> \<le> ?a + ?b + ?c"
        by (intro add_mono order_refl ito_S2_value_le[where w=w, OF u0 _ t]) (rule dc jc)+
      finally show "\<bar>U t w\<bar> \<le> ?a + ?b + ?c" .
    qed
    have "(ito_S2_sup u U w)^2 \<le> (?a + ?b + ?c)^2" by (rule power_mono[OF le ito_S2_sup_nonneg])
    also have "\<dots> \<le> 3 * (?a^2 + ?b^2 + ?c^2)"
      using zero_le_power2[of "?a - ?b"] zero_le_power2[of "?a - ?c"] zero_le_power2[of "?b - ?c"]
      by (simp add: power2_eq_square algebra_simps; linarith)
    finally show "(ito_S2_sup u U w)^2 \<le> 3 * ((\<xi> w)^2 + ?b^2 + ?c^2)" by simp
  qed
  have ui: "integrable M (\<lambda>w. (ito_S2_sup u U w)^2)"
    and di: "integrable M (\<lambda>w. (ito_S2_sup u ?D w)^2)"
    and ji: "integrable M (\<lambda>w. (ito_S2_sup u J w)^2)"
    and xi: "integrable M (\<lambda>w. (\<xi> w)^2)"
    using ito_S2_spaceD(3)[OF us] ito_S2_spaceD(3)[OF d(1)] ito_S2_spaceD(3)[OF j(1)] initial_L2
    by (simp_all add: ito_L2_space_iff)
  let ?x = "\<integral>w. (\<xi> w)^2 \<partial>M"
  have "ito_S2_moment M u U \<le> (\<integral>w. 3 * ((\<xi> w)^2 + (ito_S2_sup u ?D w)^2 + (ito_S2_sup u J w)^2) \<partial>M)"
    unfolding ito_S2_moment_def by (rule integral_mono_AE[OF ui _ bd]) (use xi di ji in simp)
  also have "\<dots> = 3 * (?x + ito_S2_moment M u ?D + ito_S2_moment M u J)"
    unfolding ito_S2_moment_def
    by (simp only: Bochner_Integration.integral_mult_right_zero Bochner_Integration.integral_add[OF Bochner_Integration.integrable_add[OF xi di] ji]
        Bochner_Integration.integral_add[OF xi di])
  also have "\<dots> \<le> 3 * (?x + u * ?E + 4 * ?E)" using db jb by simp
  also have "\<dots> = 3 * ?x + 6 * K^2 * (u + 4) * (LINT s:{0<..u}|lborel. ?m s)" by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma brownian_picard_class_lipschitz:
  assumes A: "A \<in> picard_initial_space" and B: "B \<in> picard_initial_space"
  shows "filtered_probability_space.ito_S2_class_dist M F T (brownian_picard_class A) (brownian_picard_class B)
    \<le> sqrt (2 * L^2 * T * (T + 4)) * filtered_probability_space.ito_S2_class_dist M F T A B"
proof -
  obtain Y Z where Y: "Y \<in> picard_S2_space" and Z: "Z \<in> picard_S2_space"
    and A: "A = picard_S2_class Y" and B: "B = picard_S2_class Z"
    using A B by (auto simp: ito_S2_initial_space_def ito_S2_quotient_def)
  obtain U where U: "brownian_picard_rep Y U" by (rule brownian_picard_rep_exists[OF Y]) blast
  obtain V where V: "brownian_picard_rep Z V" by (rule brownian_picard_rep_exists[OF Z]) blast
  note U2 = brownian_picard_rep_S2[OF Y U] and V2 = brownian_picard_rep_S2[OF Z V]
  let ?d = "filtered_probability_space.ito_S2_dist M T"
  let ?k = "2 * L^2 * T * (T + 4)"
  have k: "0 \<le> ?k" using horizon_nonnegative by (intro mult_nonneg_nonneg) auto
  have t: "T \<in> {0..T}" using horizon_nonnegative by simp
  have "(?d U V)^2 \<le> ?k * (?d Y Z)^2"
    unfolding ito_S2_dist_sq[OF horizon_nonnegative U2 V2] ito_S2_dist_sq[OF horizon_nonnegative Y Z]
    by (rule brownian_picard_diff_prefix_sup[OF Y Z U V t])
  also have "\<dots> = (sqrt ?k * ?d Y Z)^2" using k by (simp add: power_mult_distrib)
  finally have "?d U V \<le> sqrt ?k * ?d Y Z"
    using k by (simp add: power2_le_iff_abs_le mult_nonneg_nonneg)
  then show ?thesis unfolding A B brownian_picard_class_eq[OF Y U] brownian_picard_class_eq[OF Z V]
    ito_S2_class_dist_eq[OF horizon_nonnegative U2 V2] ito_S2_class_dist_eq[OF horizon_nonnegative Y Z] .
qed

lemma brownian_picard_zero_horizon:
  assumes T: "T = 0" and U: "brownian_picard_rep Y U" and t: "0 \<le> t"
  shows "U t = \<xi>"
proof -
  obtain B P J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Ueq: "U = (\<lambda>t w. \<xi> w + ito_drift_prefix T B t w + J t w)"
    using U unfolding brownian_picard_rep_def by blast
  have Tt: "T \<le> t" unfolding T by (rule t)
  have "J t = 0" unfolding energy.ito_sde_integral_witnessD(4)[OF J Tt] T
    by (rule energy.ito_sde_integral_witnessD(3)[OF J])
  moreover have "ito_drift_prefix T B t = 0"
  proof -
    have "ito_drift_prefix T B t = ito_drift_prefix T B 0"
      using t unfolding T by (intro ext) (simp add: ito_drift_prefix_def min.absorb2 set_lebesgue_integral_def)
    then show ?thesis by simp
  qed
  ultimately show ?thesis unfolding Ueq by (simp add: zero_fun_def)
qed

subsection \<open>Fixed points on arbitrary finite horizons\<close>

lemma brownian_picard_iterate_initial_space:
  assumes A: "A \<in> picard_initial_space"
  shows "(brownian_picard_class ^^ n) A \<in> picard_initial_space"
  using brownian_picard_class_initial_space by (induction n) (auto simp: A intro: funcset_mem)

lemma brownian_picard_iterate_volterra:
  assumes A: "A \<in> picard_initial_space" and B: "B \<in> picard_initial_space" and u: "u \<in> {0..T}"
  defines "C \<equiv> 2 * L^2 * (T + 4)"
  shows "ito_S2_class_error T ((brownian_picard_class ^^ n) A) ((brownian_picard_class ^^ n) B) u
    \<le> (C * u)^n / fact n * ito_S2_class_error T A B T"
proof -
  let ?e = "ito_S2_class_error T"
  have sub: "picard_initial_space \<subseteq> ito_S2_quotient T" by (auto simp: ito_S2_initial_space_def)
  have T: "T \<in> {0..T}" using horizon_nonnegative by simp
  from u show ?thesis
  proof (induction n arbitrary: u)
    case 0
    then show ?case
      using ito_S2_class_error_mono[OF subsetD[OF sub A] subsetD[OF sub B] 0 T] by simp
  next
    case (Suc n)
    let ?An = "(brownian_picard_class ^^ n) A" and ?Bn = "(brownian_picard_class ^^ n) B"
    let ?a = "C^n / fact n * ?e A B T"
    note An = brownian_picard_iterate_initial_space[OF A, of n]
    note Bn = brownian_picard_iterate_initial_space[OF B, of n]
    have u0: "0 \<le> u" and uT: "u \<le> T" using Suc.prems by auto
    have C: "0 \<le> C" unfolding C_def using horizon_nonnegative constants_nonnegative(1)
      by (intro mult_nonneg_nonneg) auto
    have int: "set_integrable lborel {0..u} (?e ?An ?Bn)"
      by (rule ito_S2_class_error_measurable_integrable(2)[OF horizon_nonnegative subsetD[OF sub An] subsetD[OF sub Bn] Suc.prems])
    have "(LINT s:{0..u}|lborel. ?e ?An ?Bn s) \<le> (LINT s:{0..u}|lborel. ?a * s^n)"
    proof (rule set_integral_mono[OF int])
      show "set_integrable lborel {0..u} (\<lambda>s. ?a * s^n)"
        unfolding set_integrable_def
        by (simp only: real_scaleR_def mult.commute[of "indicator {0..u} _"];
            rule borel_integrable_atLeastAtMost; intro continuous_intros)
      fix s assume "s \<in> {0..u}"
      then have "s \<in> {0..T}" using uT by auto
      from Suc.IH[OF this] show "?e ?An ?Bn s \<le> ?a * s^n"
        by (simp add: power_mult_distrib divide_simps mult_ac)
    qed
    also have "(LINT s:{0..u}|lborel. ?a * s^n) = ?a * (u^Suc n / Suc n)"
    proof -
      have "(LINT s:{0..u}|lborel. s^n) = u^Suc n / Suc n"
        using integral_power[OF u0, of n] by (simp add: set_lebesgue_integral_def mult.commute)
      then show ?thesis by simp
    qed
    finally have int_bound: "(LINT s:{0..u}|lborel. ?e ?An ?Bn s) \<le> ?a * (u^Suc n / Suc n)" .
    have int_nn: "0 \<le> (LINT s:{0..u}|lborel. ?e ?An ?Bn s)"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: ito_S2_class_error_def indicator_def)
    have "?e (brownian_picard_class ?An) (brownian_picard_class ?Bn) u
        \<le> 2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ?e ?An ?Bn s)"
      by (rule brownian_picard_class_volterra[OF An Bn Suc.prems])
    also have "\<dots> \<le> C * (LINT s:{0..u}|lborel. ?e ?An ?Bn s)"
      unfolding C_def by (intro mult_right_mono[OF _ int_nn]; rule mult_left_mono; use uT in auto)
    also have "\<dots> \<le> C * (?a * (u^Suc n / Suc n))" by (rule mult_left_mono[OF int_bound C])
    also have "\<dots> = (C * u)^Suc n / fact (Suc n) * ?e A B T"
      by (simp add: power_mult_distrib field_simps)
    finally show ?case by simp
  qed
qed

lemma brownian_picard_iterate_lipschitz:
  assumes A: "A \<in> picard_initial_space" and B: "B \<in> picard_initial_space"
  defines "C \<equiv> 2 * L^2 * (T + 4)"
  shows "ito_S2_class_dist T ((brownian_picard_class ^^ n) A) ((brownian_picard_class ^^ n) B)
    \<le> sqrt ((C * T)^n / fact n) * ito_S2_class_dist T A B"
proof -
  let ?d = "ito_S2_class_dist T"
  let ?k = "(C * T)^n / fact n"
  have T: "T \<in> {0..T}" using horizon_nonnegative by simp
  have k: "0 \<le> ?k" unfolding C_def using horizon_nonnegative constants_nonnegative(1)
    by (intro divide_nonneg_nonneg zero_le_power mult_nonneg_nonneg) auto
  have nn: "0 \<le> ?d U V" for U V by (simp add: ito_S2_class_dist_def)
  have "(?d ((brownian_picard_class ^^ n) A) ((brownian_picard_class ^^ n) B))^2 \<le> ?k * (?d A B)^2"
    using brownian_picard_iterate_volterra[OF A B T, of n]
    unfolding ito_S2_class_error_terminal C_def .
  also have "\<dots> = (sqrt ?k * ?d A B)^2" using k by (simp add: power_mult_distrib)
  finally show ?thesis using k by (simp add: power2_le_iff_abs_le nn mult_nonneg_nonneg)
qed

lemma brownian_picard_class_fixed:
  "\<exists>!A\<in>picard_initial_space. brownian_picard_class A = A"
proof -
  let ?S = "picard_initial_space"
  let ?Q = "ito_S2_quotient T"
  let ?d = "ito_S2_class_dist T"
  let ?f = "brownian_picard_class"
  let ?C = "2 * L^2 * (T + 4)"
  let ?k = "\<lambda>n. (?C * T)^n / (fact n :: real)"
  interpret S: Submetric ?Q ?d ?S
  proof (rule Submetric.intro[OF ito_S2_metric_space[OF horizon_nonnegative]], rule Submetric_axioms.intro)
    show "?S \<subseteq> ?Q" by (auto simp: ito_S2_initial_space_def)
  qed
  have complete: "S.sub.mcomplete"
    by (rule S.closedin_mcomplete_imp_mcomplete[OF ito_S2_initial_space_closed[OF horizon_nonnegative initial_L2]
          ito_S2_quotient_complete[OF horizon_nonnegative]])
  have nonempty: "?S \<noteq> {}"
    by (rule ito_S2_initial_space_nonempty[OF horizon_nonnegative initial_measurable initial_L2])
  have "?k \<longlonglongrightarrow> 0"
    using summable_LIMSEQ_zero[OF sums_summable[OF exp_converges[of "?C * T"]]]
    by (simp add: scaleR_conv_of_real divide_inverse mult.commute)
  then have "\<forall>\<^sub>F n in sequentially. ?k n < 1" by (rule order_tendstoD(2)) simp
  then obtain n where k: "?k n < 1" unfolding eventually_sequentially by blast
  have q: "sqrt (?k n) < 1" using real_sqrt_less_iff[of "?k n" 1] k by simp
  let ?g = "?f ^^ n"
  have g: "?g \<in> ?S \<rightarrow> ?S" by (intro funcsetI brownian_picard_iterate_initial_space)
  have lip: "?d (?g A) (?g B) \<le> sqrt (?k n) * ?d A B" if "A \<in> ?S" "B \<in> ?S" for A B
    by (rule brownian_picard_iterate_lipschitz[OF that])
  obtain A where A: "A \<in> ?S" and fixed: "?g A = A"
    by (rule S.sub.Banach_fixedpoint_thm[OF complete nonempty g q lip])
  have unique: "B = A" if "B \<in> ?S" "?g B = B" for B
    by (rule S.sub.contraction_imp_unique_fixpoint[OF that(2) fixed g q lip that(1) A])
  have fA: "?f A \<in> ?S" by (rule funcset_mem[OF brownian_picard_class_initial_space A])
  have gfA: "?g (?f A) = ?f A" using arg_cong[OF fixed, of ?f] by (simp only: funpow_swap1)
  have "?f A = A" by (rule unique[OF fA gfA])
  moreover have "B = A" if "B \<in> ?S" "?f B = B" for B
  proof (rule unique[OF that(1)])
    show "?g B = B" using that(2) by (induction n) simp_all
  qed
  ultimately show ?thesis using A by blast
qed

lemma brownian_strong_solution_on_S2_exists:
  obtains Y where "Y \<in> picard_S2_space" "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
proof -
  obtain A where A: "A \<in> picard_initial_space" and fixed: "brownian_picard_class A = A"
    using brownian_picard_class_fixed by blast
  then obtain Y where Y: "Y \<in> picard_S2_space" and cls: "A = picard_S2_class Y"
    by (auto simp: ito_S2_initial_space_def ito_S2_quotient_def)
  show thesis by (rule that[OF Y brownian_picard_fixed_iff[OF Y, THEN iffD1]]) (use fixed in \<open>simp only: cls\<close>)
qed

lemma brownian_strong_solution_on_S2_unique:
  assumes Y: "Y \<in> picard_S2_space" "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "Z \<in> picard_S2_space" "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  have mem: "picard_S2_class U \<in> picard_initial_space"
    if U: "U \<in> picard_S2_space" "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> U" for U
    unfolding ito_S2_initial_class_iff[OF horizon_nonnegative U(1) initial_L2]
    by (rule energy.ito_strong_solution_on_initial[OF U(2)])
  have "picard_S2_class Y = picard_S2_class Z"
    using brownian_picard_class_fixed mem[OF Y] mem[OF Z]
      brownian_picard_fixed_iff[OF Y(1), THEN iffD2, OF Y(2)]
      brownian_picard_fixed_iff[OF Z(1), THEN iffD2, OF Z(2)] by blast
  then show ?thesis by (simp only: ito_S2_class_eq_iff[OF Y(1) Z(1)] ito_S2_indistinguishable_def)
qed

lemma brownian_strong_solution_on_apriori:
  assumes Y: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
  obtains P J where
    "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> exp (K * T) * (1 + \<bar>\<xi> w\<bar> + ito_S2_sup T J w)"
    "Y \<in> picard_S2_space"
    "ito_S2_moment M T Y \<le> 3 * exp (K * T)^2 *
      (1 + (\<integral>w. (\<xi> w)^2 \<partial>M) + 4 * (\<integral>z. (case_prod P z)^2 \<partial>energy.bracket_energy))"
proof -
  obtain P J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w =
      \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    and ya: "adapted_on {0..T} F Y borel"
    and yc: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    using Y unfolding ito_strong_solution_on_def by blast
  note Jd = energy.ito_sde_integral_witnessD[OF J]
  interpret J: progressive_process M F 0 J by (rule Jd(5))
  have ja: "adapted F J borel" using J.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
  have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
  let ?E = "\<integral>z. (case_prod P z)^2 \<partial>energy.bracket_energy"
  note maximal = energy.ito_integral_process_S2[OF Jd(2) ja Jd(4) Jd(7) jc]
  have j2: "J \<in> picard_S2_space" by (rule maximal(1)) assumption+
  have "(ito_S2_norm T J)^2 \<le> 4 * ?E" by (rule maximal(2)) assumption+
  then have jb: "ito_S2_moment M T J \<le> 4 * ?E"
    unfolding ito_S2_norm_sq[OF horizon_nonnegative j2] ito_S2_moment_def .
  let ?c = "\<lambda>w. 1 + \<bar>\<xi> w\<bar> + ito_S2_sup T J w"
  let ?g = "\<lambda>w. exp (K * T) * ?c w"
  have c0: "0 \<le> ?c w" for w by (intro add_nonneg_nonneg) (simp_all add: ito_S2_sup_nonneg)
  have path: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> ?g w"
    using yc jc eq energy.ito_strong_solution_on_drift_prefix[OF Y]
  proof eventually_elim
    fix w assume y: "continuous_on {0..T} (\<lambda>t. Y t w)" and j: "continuous_on {0..T} (\<lambda>t. J t w)"
      and e: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
      and drift: "\<forall>t\<in>{0..T}. set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w))"
    show "\<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> ?g w"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "1 + \<bar>Y t w\<bar> \<le> ?c w * exp (K * t)"
      proof (rule ito_prefix_gronwall[OF horizon_nonnegative constants_nonnegative(2) _ _ _ _ t])
        show "continuous_on {0..T} (\<lambda>s. 1 + \<bar>Y s w\<bar>)" by (intro continuous_intros y)
        show "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>b s (Y s w)\<bar> \<le> K * (1 + \<bar>Y s w\<bar>)"
          by (rule state_growth(1))
        show "\<And>s. s \<in> {0..T} \<Longrightarrow> set_integrable lborel {0<..s} (\<lambda>u. b u (Y u w))"
          by (rule bspec[OF drift])
        fix s assume s: "s \<in> {0..T}"
        let ?D = "LINT u:{0<..s}|lborel. b u (Y u w)"
        have "\<bar>Y s w\<bar> \<le> \<bar>\<xi> w\<bar> + \<bar>?D\<bar> + \<bar>J s w\<bar>"
          unfolding bspec[OF e s] by (rule order_trans[OF abs_triangle_ineq add_right_mono[OF abs_triangle_ineq]])
        then show "1 + \<bar>Y s w\<bar> \<le> ?c w + \<bar>?D\<bar>"
          using ito_S2_value_le[where Y=J and w=w, OF horizon_nonnegative j s] by linarith
      qed
      also have "\<dots> \<le> ?c w * exp (K * T)"
        by (intro mult_left_mono exp_le_cancel_iff[THEN iffD2] c0 mult_left_mono constants_nonnegative(2)) (use t in simp)
      finally show "\<bar>Y t w\<bar> \<le> ?g w" by (simp add: mult.commute)
    qed
  qed
  have one: "(\<lambda>_::'a. 1) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have xa: "(\<lambda>w. \<bar>\<xi> w\<bar>) \<in> ito_L2_space M" using initial_L2 by (auto simp: ito_L2_space_iff)
  have "exp (K * T) *\<^sub>R ((\<lambda>_::'a. 1) + (\<lambda>w. \<bar>\<xi> w\<bar>) + ito_S2_sup T J) \<in> ito_L2_space M"
    by (intro spaceN_cmult spaceN_add one xa ito_S2_spaceD(3)[OF j2])
  then have g: "?g \<in> ito_L2_space M" by (simp add: scaleR_fun_def plus_fun_def)
  have y2: "Y \<in> picard_S2_space" by (rule ito_S2_spaceI_bound[OF horizon_nonnegative ya yc g path])
  let ?C = "3 * exp (K * T)^2"
  have bd: "AE w in M. (ito_S2_sup T Y w)^2 \<le> ?C * (1 + (\<xi> w)^2 + (ito_S2_sup T J w)^2)"
    using path
  proof eventually_elim
    fix w assume p: "\<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> ?g w"
    have "ito_S2_sup T Y w \<le> ?g w"
      by (rule ito_S2_sup_le[OF horizon_nonnegative]) (auto simp: c0 mult_nonneg_nonneg intro: bspec[OF p])
    then have "(ito_S2_sup T Y w)^2 \<le> (?g w)^2" by (rule power_mono[OF _ ito_S2_sup_nonneg])
    also have "\<dots> \<le> ?C * (1 + (\<xi> w)^2 + (ito_S2_sup T J w)^2)"
    proof -
      let ?a = "\<bar>\<xi> w\<bar>"
      let ?b = "ito_S2_sup T J w"
      have "(?c w)^2 \<le> 3 * (1 + ?a^2 + ?b^2)"
        using zero_le_power2[of "1 - ?a"] zero_le_power2[of "1 - ?b"] zero_le_power2[of "?a - ?b"]
        by (simp add: power2_eq_square algebra_simps; linarith)
      from mult_left_mono[OF this zero_le_power2[of "exp (K * T)"]] show ?thesis
        by (simp add: power_mult_distrib mult.left_commute mult.assoc)
    qed
    finally show "(ito_S2_sup T Y w)^2 \<le> ?C * (1 + (\<xi> w)^2 + (ito_S2_sup T J w)^2)" .
  qed
  have yi: "integrable M (\<lambda>w. (ito_S2_sup T Y w)^2)"
    and ji: "integrable M (\<lambda>w. (ito_S2_sup T J w)^2)"
    and xi: "integrable M (\<lambda>w. (\<xi> w)^2)"
    using ito_S2_spaceD(3)[OF y2] ito_S2_spaceD(3)[OF j2] initial_L2 by (simp_all add: ito_L2_space_iff)
  let ?x = "\<integral>w. (\<xi> w)^2 \<partial>M"
  have "ito_S2_moment M T Y \<le> (\<integral>w. ?C * (1 + (\<xi> w)^2 + (ito_S2_sup T J w)^2) \<partial>M)"
    unfolding ito_S2_moment_def by (rule integral_mono_AE[OF yi _ bd]) (use xi ji in simp)
  also have "\<dots> = ?C * (1 + ?x + ito_S2_moment M T J)"
    unfolding ito_S2_moment_def
    by (simp only: Bochner_Integration.integral_mult_right_zero
        Bochner_Integration.integral_add[OF Bochner_Integration.integrable_add[OF natural.integrable_const xi] ji]
        Bochner_Integration.integral_add[OF natural.integrable_const xi] lebesgue_integral_const natural.prob_space scaleR_one)
  also have "\<dots> \<le> ?C * (1 + ?x + 4 * ?E)"
    by (intro mult_left_mono add_left_mono jb) simp
  finally show thesis by (rule that[OF J path y2])
qed

corollary brownian_strong_solution_on_imp_S2:
  assumes "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
  shows "Y \<in> picard_S2_space"
  using brownian_strong_solution_on_apriori[OF assms] by blast

corollary brownian_strong_solution_on_unique:
  assumes Y: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  by (rule brownian_strong_solution_on_S2_unique[OF brownian_strong_solution_on_imp_S2[OF Y] Y
        brownian_strong_solution_on_imp_S2[OF Z] Z])

end

subsection \<open>Brownian strong solutions on all nonnegative times\<close>

context relative_brownian_motion
begin

lemma brownian_picard_on_nonnegative:
  assumes T: "0 \<le> T"
    and init: "\<xi> \<in> borel_measurable (F 0)" "\<xi> \<in> ito_L2_space M"
    and constants: "0 \<le> L" "0 \<le> K"
    and borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel"
      "\<And>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. 0 \<le> t \<Longrightarrow> \<bar>b t x - b t y\<bar> \<le> L * \<bar>x-y\<bar>"
      "\<And>t x y. 0 \<le> t \<Longrightarrow> \<bar>\<sigma> t x - \<sigma> t y\<bar> \<le> L * \<bar>x-y\<bar>"
    and growth: "\<And>t x. 0 \<le> t \<Longrightarrow> \<bar>b t x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
      "\<And>t x. 0 \<le> t \<Longrightarrow> \<bar>\<sigma> t x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
  shows "brownian_picard W F T \<xi> b \<sigma> L K"
proof -
  interpret H: brownian_horizon W F T
    by (intro brownian_horizon.intro relative_brownian_motion_axioms brownian_horizon_axioms.intro T)
  show ?thesis
    by (intro brownian_picard.intro[OF H.brownian_horizon_axioms] brownian_picard_axioms.intro
        init constants borel lipschitz growth) auto
qed

lemma brownian_strong_solution_on_integer_consistent:
  assumes pic: "\<And>n::nat. brownian_picard W F (real n) \<xi> b \<sigma> L K"
    and sol: "\<And>n::nat. ito_strong_solution_on M F X (\<lambda>t _. t) (real n) \<xi> b \<sigma> (Y n)"
  shows "AE w in M. \<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
proof -
  have pair: "AE w in M. \<forall>t\<in>{0..real m}. Y m t w = Y n t w"
    if mn: "m \<le> n" for m n :: nat
  proof -
    interpret m: brownian_picard W F "real m" \<xi> b \<sigma> L K by (rule pic)
    interpret n: brownian_picard W F "real n" \<xi> b \<sigma> L K by (rule pic)
    have "ito_strong_solution_on M F X (\<lambda>t _. t) (real m) \<xi> b \<sigma> (Y n)"
      by (rule n.energy.ito_strong_solution_on_restrict[OF sol]) (use mn in auto)
    then show ?thesis by (rule m.brownian_strong_solution_on_unique[OF sol])
  qed
  show ?thesis unfolding AE_all_countable
    by (intro allI impI) (auto intro: pair AE_I2)
qed

lemma brownian_strong_solution_paste:
  assumes pic: "\<And>n::nat. brownian_picard W F (real n) \<xi> b \<sigma> L K"
    and sol: "\<And>n::nat. ito_strong_solution_on M F X (\<lambda>t _. t) (real n) \<xi> b \<sigma> (Y n)"
  obtains U where "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> U"
    "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. U t w = Y n t w"
proof -
  let ?k = "\<lambda>t::real. SOME n::nat. t \<le> real n"
  let ?U = "\<lambda>t. Y (?k t) t"
  have cover: "t \<le> real (?k t)" for t by (rule someI_ex) (use real_arch_simple in blast)
  have ad: "adapted F ?U borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume t: "t \<in> {0..}"
    have "adapted_on {0..real (?k t)} F (Y (?k t)) borel"
      using sol[of "?k t"] unfolding ito_strong_solution_on_def by blast
    then show "?U t \<in> borel_measurable (F t)"
      by (rule adapted_onD) (use t cover[of t] in auto)
  qed
  have eq: "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. ?U t w = Y n t w"
    using brownian_strong_solution_on_integer_consistent[OF pic sol]
  proof eventually_elim
    fix w assume pairs: "\<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
    show "\<forall>n::nat. \<forall>t\<in>{0..real n}. ?U t w = Y n t w"
    proof (intro allI ballI)
      fix n :: nat and t assume t: "t \<in> {0..real n}"
      have k: "t \<in> {0..real (?k t)}" using t cover[of t] by auto
      show "?U t w = Y n t w"
      proof (cases "?k t \<le> n")
        case True
        from pairs[rule_format, OF True k] show ?thesis .
      next
        case False
        then have "n \<le> ?k t" by simp
        from pairs[rule_format, OF this t] show ?thesis by (rule sym)
      qed
    qed
  qed
  have "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> ?U"
    unfolding ito_strong_solution_iff_integer_horizons
  proof (intro allI)
    fix n :: nat
    interpret n: brownian_picard W F "real n" \<xi> b \<sigma> L K by (rule pic)
    show "ito_strong_solution_on M F X (\<lambda>t _. t) (real n) \<xi> b \<sigma> ?U"
    proof (rule n.energy.ito_strong_solution_on_cong[OF sol])
      show "adapted_on {0..real n} F ?U borel"
        using ad unfolding adapted_def by (rule adapted_on_mono) auto
      show "AE w in M. \<forall>t\<in>{0..real n}. Y n t w = ?U t w"
        using eq by eventually_elim auto
    qed
  qed
  then show thesis by (rule that[OF _ eq])
qed

lemma brownian_strong_solution_exists:
  assumes pic: "\<And>n::nat. brownian_picard W F (real n) \<xi> b \<sigma> L K"
  obtains Y where "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
proof -
  have "\<exists>Y. ito_strong_solution_on M F X (\<lambda>t _. t) (real n) \<xi> b \<sigma> Y" for n :: nat
  proof -
    interpret n: brownian_picard W F "real n" \<xi> b \<sigma> L K by (rule pic)
    show ?thesis using n.brownian_strong_solution_on_S2_exists by blast
  qed
  then obtain Y where Y: "\<And>n::nat. ito_strong_solution_on M F X (\<lambda>t _. t) (real n) \<xi> b \<sigma> (Y n)"
    by metis
  show thesis using brownian_strong_solution_paste[OF pic Y] that by blast
qed

lemma brownian_strong_solution_unique:
  assumes pic: "\<And>n::nat. brownian_picard W F (real n) \<xi> b \<sigma> L K"
    and Y: "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    and Z: "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  have prefix: "AE w in M. \<forall>t\<in>{0..real n}. Y t w = Z t w" for n :: nat
  proof -
    interpret n: brownian_picard W F "real n" \<xi> b \<sigma> L K by (rule pic)
    show ?thesis by (rule n.brownian_strong_solution_on_unique[OF ito_strong_solutionD[OF Y]
          ito_strong_solutionD[OF Z]]) simp_all
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = Z t w"
    unfolding AE_all_countable by (rule allI prefix)+
  then show ?thesis
  proof eventually_elim
    fix w assume w: "\<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = Z t w"
    show "\<forall>t\<ge>0. Y t w = Z t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain n :: nat where "t \<le> real n" using real_arch_simple by blast
      then have "t \<in> {0..real n}" using t by simp
      from w[rule_format, OF this] show "Y t w = Z t w" .
    qed
  qed
qed

end

end
