theory Ito_S2
  imports Ito_Process "HOL-Analysis.Abstract_Metric_Spaces"
begin

section \<open>Square-integrable uniform norms on finite horizons\<close>

definition ito_S2_grid :: "real \<Rightarrow> real set" where
  "ito_S2_grid u = insert 0 (insert u (\<rat> \<inter> {0<..<u}))"

definition ito_S2_esup :: "real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'a \<Rightarrow> ennreal" where
  "ito_S2_esup u Y w = (SUP q\<in>ito_S2_grid u. ennreal \<bar>Y q w\<bar>)"

text \<open>The real representative is a path maximum on continuous paths only;
  the countable definition retains raw measurability on every slice.\<close>

definition ito_S2_sup where
  "ito_S2_sup u Y w = enn2real (ito_S2_esup u Y w)"

lemma countable_ito_S2_grid: "countable (ito_S2_grid u)"
  unfolding ito_S2_grid_def by (simp add: countable_Int1 countable_rat)

lemma ito_S2_grid_subset: "0 \<le> u \<Longrightarrow> ito_S2_grid u \<subseteq> {0..u}"
  by (auto simp: ito_S2_grid_def)

lemma closure_ito_S2_grid:
  assumes u: "0 \<le> u"
  shows "closure (ito_S2_grid u) = {0..u}"
proof (rule antisym)
  show "closure (ito_S2_grid u) \<subseteq> {0..u}"
    by (rule closure_minimal[OF ito_S2_grid_subset[OF u]]) simp
  show "{0..u} \<subseteq> closure (ito_S2_grid u)"
  proof
    fix t assume t: "t \<in> {0..u}"
    show "t \<in> closure (ito_S2_grid u)"
    proof (cases "t = 0 \<or> t = u")
      case True
      then show ?thesis by (auto simp: ito_S2_grid_def intro: closure_subset[THEN subsetD])
    next
      case False
      show ?thesis unfolding closure_approachable
      proof (intro allI impI)
        fix e :: real assume e: "0 < e"
        have "max 0 (t - e) < t" using False t e by auto
        then obtain q where "q \<in> \<rat>" "max 0 (t-e) < q" "q < t"
          by (meson Rats_dense_in_real)
        then show "\<exists>q\<in>ito_S2_grid u. dist q t < e"
          using t by (intro bexI[of _ q]) (auto simp: ito_S2_grid_def dist_real_def)
      qed
    qed
  qed
qed

lemma ito_S2_sup_nonneg [simp]: "0 \<le> ito_S2_sup u Y w"
  by (simp add: ito_S2_sup_def)

lemma ito_S2_esup_maximum:
  assumes u: "0 \<le> u" and c: "continuous_on {0..u} (\<lambda>t. Y t w)"
  obtains t where "t \<in> {0..u}" "ito_S2_esup u Y w = ennreal \<bar>Y t w\<bar>"
    "\<And>s. s \<in> {0..u} \<Longrightarrow> \<bar>Y s w\<bar> \<le> \<bar>Y t w\<bar>"
proof -
  have ne: "{0..u} \<noteq> {}" using u by simp
  have ac: "continuous_on {0..u} (\<lambda>t. \<bar>Y t w\<bar>)" by (intro continuous_intros c)
  obtain t where t: "t \<in> {0..u}" and max: "\<And>s. s \<in> {0..u} \<Longrightarrow> \<bar>Y s w\<bar> \<le> \<bar>Y t w\<bar>"
    using continuous_attains_sup[OF compact_Icc ne ac] by blast
  have upper: "ito_S2_esup u Y w \<le> ennreal \<bar>Y t w\<bar>"
    unfolding ito_S2_esup_def by (intro SUP_least ennreal_leI max ito_S2_grid_subset[OF u, THEN subsetD])
  have finite: "ito_S2_esup u Y w < top" by (rule le_less_trans[OF upper ennreal_less_top])
  have "\<bar>Y t w\<bar> \<le> ito_S2_sup u Y w"
    unfolding real_norm_def[symmetric]
  proof (rule continuous_on_closure_norm_le[where s="ito_S2_grid u" and f="\<lambda>t. Y t w" and x=t])
    show "continuous_on (closure (ito_S2_grid u)) (\<lambda>t. Y t w)" unfolding closure_ito_S2_grid[OF u] by (rule c)
    show "t \<in> closure (ito_S2_grid u)" unfolding closure_ito_S2_grid[OF u] by (rule t)
    show "\<forall>q\<in>ito_S2_grid u. norm (Y q w) \<le> ito_S2_sup u Y w"
    proof
      fix q assume "q \<in> ito_S2_grid u"
      then have "ennreal (norm (Y q w)) \<le> ito_S2_esup u Y w"
        unfolding ito_S2_esup_def real_norm_def by (rule SUP_upper)
      then have "ennreal (norm (Y q w)) \<le> ennreal (ito_S2_sup u Y w)"
        unfolding ito_S2_sup_def by (simp only: ennreal_enn2real[OF finite])
      then show "norm (Y q w) \<le> ito_S2_sup u Y w" by simp
    qed
  qed
  then have "ennreal \<bar>Y t w\<bar> \<le> ennreal (ito_S2_sup u Y w)" by (rule ennreal_leI)
  then have lower: "ennreal \<bar>Y t w\<bar> \<le> ito_S2_esup u Y w"
    by (simp only: ito_S2_sup_def ennreal_enn2real[OF finite])
  show thesis by (rule that[OF t antisym[OF upper lower] max])
qed

lemma ito_S2_sup_maximum:
  assumes "0 \<le> u" "continuous_on {0..u} (\<lambda>t. Y t w)"
  obtains t where "t \<in> {0..u}" "ito_S2_sup u Y w = \<bar>Y t w\<bar>"
    "\<And>s. s \<in> {0..u} \<Longrightarrow> \<bar>Y s w\<bar> \<le> ito_S2_sup u Y w"
  using ito_S2_esup_maximum[where Y=Y and w=w, OF assms] by (metis ito_S2_sup_def enn2real_ennreal abs_ge_zero)

lemma ito_S2_value_le:
  "0 \<le> u \<Longrightarrow> continuous_on {0..u} (\<lambda>t. Y t w) \<Longrightarrow> t \<in> {0..u} \<Longrightarrow>
    \<bar>Y t w\<bar> \<le> ito_S2_sup u Y w"
  by (blast elim: ito_S2_sup_maximum)

lemma ito_S2_sup_le:
  assumes u: "0 \<le> u" and b: "0 \<le> b" and le: "\<And>t. t \<in> {0..u} \<Longrightarrow> \<bar>Y t w\<bar> \<le> b"
  shows "ito_S2_sup u Y w \<le> b"
proof -
  have "ito_S2_esup u Y w \<le> ennreal b"
    unfolding ito_S2_esup_def by (intro SUP_least ennreal_leI le ito_S2_grid_subset[OF u, THEN subsetD])
  from enn2real_mono[OF this ennreal_less_top] show ?thesis
    unfolding ito_S2_sup_def by (simp add: b)
qed

lemma ito_S2_sup_eq_SUP:
  assumes "0 \<le> u" "continuous_on {0..u} (\<lambda>t. Y t w)"
  shows "ito_S2_sup u Y w = (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
proof -
  obtain t where t: "t \<in> {0..u}" "ito_S2_sup u Y w = \<bar>Y t w\<bar>"
    and bound: "\<And>s. s \<in> {0..u} \<Longrightarrow> \<bar>Y s w\<bar> \<le> ito_S2_sup u Y w"
    by (rule ito_S2_sup_maximum[where Y=Y and w=w, OF assms]) blast
  show ?thesis
  proof (rule antisym)
    show "ito_S2_sup u Y w \<le> (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
      unfolding t(2) by (rule cSUP_upper[OF t(1)]) (use bound in \<open>auto intro!: bdd_aboveI2[where M="ito_S2_sup u Y w"]\<close>)
    show "(SUP t\<in>{0..u}. \<bar>Y t w\<bar>) \<le> ito_S2_sup u Y w"
      by (rule cSUP_least) (use t(1) bound in auto)
  qed
qed

lemma ito_S2_grid_zero_horizon [simp]: "ito_S2_grid 0 = {0}"
  by (simp add: ito_S2_grid_def)

lemma ito_S2_sup_zero_horizon [simp]: "ito_S2_sup 0 Y w = \<bar>Y 0 w\<bar>"
  by (simp add: ito_S2_sup_def ito_S2_esup_def)

lemma ito_S2_sup_const [simp]: "ito_S2_sup u (\<lambda>_. f) w = \<bar>f w\<bar>"
proof -
  have "ito_S2_grid u \<noteq> {}" unfolding ito_S2_grid_def by simp
  then show ?thesis by (simp add: ito_S2_sup_def ito_S2_esup_def)
qed

lemma ito_S2_sup_diff_commute:
  "ito_S2_sup T (\<lambda>t w. Y t w - Z t w) = ito_S2_sup T (\<lambda>t w. Z t w - Y t w)"
  unfolding ito_S2_sup_def ito_S2_esup_def
  by (intro ext arg_cong[where f=enn2real] SUP_cong) (auto simp only: abs_minus_commute)

lemma ito_S2_sup_eq_SUP_AE:
  assumes "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  shows "AE w in M. \<forall>u\<in>{0..T}. ito_S2_sup u Y w = (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
  using assms
proof eventually_elim
  fix w assume c: "continuous_on {0..T} (\<lambda>t. Y t w)"
  show "\<forall>u\<in>{0..T}. ito_S2_sup u Y w = (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
  proof
    fix u assume u: "u \<in> {0..T}"
    have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
    have ct: "continuous_on {0..u} (\<lambda>t. Y t w)" by (rule continuous_on_subset[OF c sub])
    show "ito_S2_sup u Y w = (SUP t\<in>{0..u}. \<bar>Y t w\<bar>)"
      by (rule ito_S2_sup_eq_SUP[where Y=Y and w=w, OF u0 ct])
  qed
qed

definition ito_S2_moment where
  "ito_S2_moment M u Y = (\<integral>w. (ito_S2_sup u Y w)^2 \<partial>M)"

context filtered_probability_space
begin

lemma ito_S2_sup_measurable_F:
  assumes u: "u \<in> {0..T}" and Y: "adapted_on {0..T} F Y borel"
  shows "ito_S2_sup u Y \<in> borel_measurable (F u)"
  unfolding ito_S2_sup_def ito_S2_esup_def
proof (intro borel_measurable_enn2real borel_measurable_SUP countable_ito_S2_grid)
  fix q assume "q \<in> ito_S2_grid u"
  then have q: "q \<in> {0..u}" by (rule ito_S2_grid_subset[THEN subsetD, rotated]) (use u in simp)
  have qu: "q \<le> u" and qT: "q \<in> {0..T}" using q u by auto
  have "Y q \<in> borel_measurable (F u)"
    by (rule measurable_F_mono[OF qu adapted_onD[OF Y qT]])
  then show "(\<lambda>w. ennreal \<bar>Y q w\<bar>) \<in> borel_measurable (F u)" by measurable
qed

lemmas ito_S2_sup_measurable = measurable_F_imp_M[OF ito_S2_sup_measurable_F]

definition ito_S2_space where
  "ito_S2_space T = {Y. adapted_on {0..T} F Y borel \<and>
    (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and> ito_S2_sup T Y \<in> ito_L2_space M}"

definition ito_S2_dist where
  "ito_S2_dist T Y Z = ito_L2_dist M (ito_S2_sup T (\<lambda>t w. Y t w - Z t w)) 0"

abbreviation ito_S2_norm where "ito_S2_norm T Y \<equiv> ito_S2_dist T Y (\<lambda>_ _. 0)"

definition ito_S2_indistinguishable where
  "ito_S2_indistinguishable T Y Z \<longleftrightarrow> (AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w)"

lemma ito_S2_spaceD:
  assumes "Y \<in> ito_S2_space T"
  shows "adapted_on {0..T} F Y borel" "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "ito_S2_sup T Y \<in> ito_L2_space M"
  using assms by (simp_all add: ito_S2_space_def)

lemma ito_S2_spaceI:
  assumes "adapted_on {0..T} F Y borel" "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "ito_S2_sup T Y \<in> ito_L2_space M"
  shows "Y \<in> ito_S2_space T"
  using assms by (simp add: ito_S2_space_def)

context
begin

private lemma L2_of_nonnegative_bound:
  assumes f: "f \<in> borel_measurable M" and g: "g \<in> ito_L2_space M"
    and le: "AE w in M. \<bar>f w\<bar> \<le> \<bar>g w\<bar>"
  shows "f \<in> ito_L2_space M"
proof -
  have gi: "integrable M (\<lambda>w. (g w)^2)" using g unfolding ito_L2_space_iff by blast
  have "integrable M (\<lambda>w. (f w)^2)"
  proof (rule Bochner_Integration.integrable_bound[OF gi])
    show "(\<lambda>w. (f w)^2) \<in> borel_measurable M" using f by measurable
    show "AE w in M. norm ((f w)^2) \<le> norm ((g w)^2)"
      using le by eventually_elim (simp add: real_norm_def flip: abs_le_square_iff)
  qed
  with f show ?thesis unfolding ito_L2_space_iff by blast
qed

private lemma L2_dist_zero_mono:
  assumes f: "f \<in> ito_L2_space M" and g: "g \<in> ito_L2_space M"
    and le: "AE w in M. \<bar>f w\<bar> \<le> \<bar>g w\<bar>"
  shows "ito_L2_dist M f 0 \<le> ito_L2_dist M g 0"
proof -
  have "expectation (\<lambda>w. (f w)^2) \<le> expectation (\<lambda>w. (g w)^2)"
    by (rule integral_mono_AE) (use f g le in \<open>auto simp: ito_L2_space_iff abs_le_square_iff[symmetric] elim: eventually_mono\<close>)
  then have "(ito_L2_dist M f 0)^2 \<le> (ito_L2_dist M g 0)^2"
    by (simp only: ito_L2_dist_sq[OF f spaceN_contains_zero] ito_L2_dist_sq[OF g spaceN_contains_zero]; simp add: zero_fun_def)
  then show ?thesis by (simp add: power2_le_iff_abs_le Norm_nonneg)
qed

private lemma ito_S2_sup_recover_bound:
  assumes T: "0 \<le> T" and cZ: "continuous_on {0..T} (\<lambda>t. Z t w)"
    and cD: "continuous_on {0..T} (\<lambda>t. Y t w - Z t w)"
  shows "ito_S2_sup T Y w \<le> ito_S2_sup T Z w + ito_S2_sup T (\<lambda>t w. Y t w - Z t w) w"
proof (rule ito_S2_sup_le[OF T add_nonneg_nonneg[OF ito_S2_sup_nonneg ito_S2_sup_nonneg]])
  fix t assume t: "t \<in> {0..T}"
  have "\<bar>Y t w\<bar> \<le> \<bar>Z t w\<bar> + \<bar>Y t w - Z t w\<bar>"
    using abs_triangle_ineq[of "Z t w" "Y t w - Z t w"] by simp
  also have "\<dots> \<le> ito_S2_sup T Z w + ito_S2_sup T (\<lambda>t w. Y t w - Z t w) w"
    by (intro add_mono ito_S2_value_le[OF T _ t]) (rule cZ cD)+
  finally show "\<bar>Y t w\<bar> \<le> ito_S2_sup T Z w + ito_S2_sup T (\<lambda>t w. Y t w - Z t w) w" .
qed

lemma ito_S2_diff:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "(\<lambda>t w. Y t w - Z t w) \<in> ito_S2_space T"
proof (rule ito_S2_spaceI)
  show a: "adapted_on {0..T} F (\<lambda>t w. Y t w - Z t w) borel"
    unfolding adapted_on_def
    by (intro ballI borel_measurable_diff adapted_onD[OF ito_S2_spaceD(1)[OF Y]] adapted_onD[OF ito_S2_spaceD(1)[OF Z]])
  show "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w - Z t w)"
    using ito_S2_spaceD(2)[OF Y] ito_S2_spaceD(2)[OF Z] by eventually_elim (intro continuous_intros)
  have yz: "(ito_S2_sup T Y + ito_S2_sup T Z) \<in> ito_L2_space M"
    by (rule spaceN_add[OF ito_S2_spaceD(3)[OF Y] ito_S2_spaceD(3)[OF Z]])
  show "ito_S2_sup T (\<lambda>t w. Y t w - Z t w) \<in> ito_L2_space M"
  proof (rule L2_of_nonnegative_bound[OF ito_S2_sup_measurable[OF _ a] yz])
    show "T \<in> {0..T}" using T by simp
    show "AE w in M. \<bar>ito_S2_sup T (\<lambda>t w. Y t w - Z t w) w\<bar> \<le> \<bar>(ito_S2_sup T Y + ito_S2_sup T Z) w\<bar>"
      using ito_S2_spaceD(2)[OF Y] ito_S2_spaceD(2)[OF Z]
    proof eventually_elim
      fix w assume cY: "continuous_on {0..T} (\<lambda>t. Y t w)" and cZ: "continuous_on {0..T} (\<lambda>t. Z t w)"
      show "\<bar>ito_S2_sup T (\<lambda>t w. Y t w - Z t w) w\<bar> \<le> \<bar>(ito_S2_sup T Y + ito_S2_sup T Z) w\<bar>"
        unfolding plus_fun_def abs_of_nonneg[OF ito_S2_sup_nonneg]
        proof (rule order_trans[OF ito_S2_sup_le[OF T add_nonneg_nonneg[OF ito_S2_sup_nonneg ito_S2_sup_nonneg]] abs_ge_self])
        fix t assume t: "t \<in> {0..T}"
        have y: "\<bar>Y t w\<bar> \<le> ito_S2_sup T Y w" by (rule ito_S2_value_le[where Y=Y and w=w, OF T cY t])
        have z: "\<bar>Z t w\<bar> \<le> ito_S2_sup T Z w" by (rule ito_S2_value_le[where Y=Z and w=w, OF T cZ t])
        show "\<bar>Y t w - Z t w\<bar> \<le> ito_S2_sup T Y w + ito_S2_sup T Z w"
          by (rule order_trans[OF abs_triangle_ineq4 add_mono[OF y z]])
      qed
    qed
  qed
qed

lemma ito_S2_dist_nonneg [simp]: "0 \<le> ito_S2_dist T Y Z"
  unfolding ito_S2_dist_def by (rule Norm_nonneg)

lemma ito_S2_dist_commute: "ito_S2_dist T Y Z = ito_S2_dist T Z Y"
  using ito_S2_sup_diff_commute[of T Y Z] unfolding ito_S2_dist_def by simp

lemma ito_S2_dist_sq:
  assumes "0 \<le> T" "Y \<in> ito_S2_space T" "Z \<in> ito_S2_space T"
  shows "(ito_S2_dist T Y Z)^2 = expectation (\<lambda>w. (ito_S2_sup T (\<lambda>t w. Y t w - Z t w) w)^2)"
  unfolding ito_S2_dist_def
  by (simp only: ito_L2_dist_sq[OF ito_S2_spaceD(3)[OF ito_S2_diff[OF assms]] spaceN_contains_zero]; simp add: zero_fun_def)

lemma ito_S2_dist_triangle:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T" and U: "U \<in> ito_S2_space T"
  shows "ito_S2_dist T Y U \<le> ito_S2_dist T Y Z + ito_S2_dist T Z U"
proof -
  let ?D = "\<lambda>Y Z. ito_S2_sup T (\<lambda>t w. Y t w - Z t w)"
  note yz = ito_S2_spaceD[OF ito_S2_diff[OF T Y Z]]
    and zu = ito_S2_spaceD[OF ito_S2_diff[OF T Z U]]
    and yu = ito_S2_spaceD[OF ito_S2_diff[OF T Y U]]
  have le: "AE w in M. \<bar>?D Y U w\<bar> \<le> \<bar>(?D Y Z + ?D Z U) w\<bar>"
    using yz(2) zu(2)
  proof eventually_elim
    fix w assume a: "continuous_on {0..T} (\<lambda>t. Y t w - Z t w)"
      and b: "continuous_on {0..T} (\<lambda>t. Z t w - U t w)"
    have "?D Y U w \<le> ?D Z U w + ?D Y Z w"
      using ito_S2_sup_recover_bound[OF T, where Y="\<lambda>t w. Y t w - U t w"
        and Z="\<lambda>t w. Z t w - U t w" and w=w] a b by simp
    then show "\<bar>?D Y U w\<bar> \<le> \<bar>(?D Y Z + ?D Z U) w\<bar>"
      by (simp add: plus_fun_def add.commute add_nonneg_nonneg)
  qed
  have "ito_L2_dist M (?D Y U) 0 \<le> ito_L2_dist M (?D Y Z + ?D Z U) 0"
    by (rule L2_dist_zero_mono[OF yu(3) spaceN_add[OF yz(3) zu(3)] le])
  also have "\<dots> \<le> ito_L2_dist M (?D Y Z) 0 + ito_L2_dist M (?D Z U) 0"
    using ito_L2_dist_triangle[OF spaceN_add[OF yz(3) zu(3)] zu(3), of 0] by simp
  finally show ?thesis unfolding ito_S2_dist_def .
qed

lemma ito_S2_dist_zero_iff:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "ito_S2_dist T Y Z = 0 \<longleftrightarrow> ito_S2_indistinguishable T Y Z"
proof -
  let ?D = "\<lambda>t w. Y t w - Z t w"
  note D = ito_S2_spaceD[OF ito_S2_diff[OF T Y Z]]
  have "ito_S2_dist T Y Z = 0 \<longleftrightarrow> (AE w in M. ito_S2_sup T ?D w = 0)"
    unfolding ito_S2_dist_def by (simp only: ito_L2_dist_zero_iff[OF D(3) spaceN_contains_zero]; simp add: zero_fun_def)
  also have "\<dots> \<longleftrightarrow> ito_S2_indistinguishable T Y Z"
    unfolding ito_S2_indistinguishable_def
  proof
    assume "AE w in M. ito_S2_sup T ?D w = 0"
    with D(2) show "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
      by eventually_elim (auto dest: ito_S2_value_le[OF T, where Y="?D"])
  next
    assume "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
    then show "AE w in M. ito_S2_sup T ?D w = 0"
      by eventually_elim (intro antisym ito_S2_sup_nonneg ito_S2_sup_le[OF T]; simp)
  qed
  finally show ?thesis .
qed
subsection \<open>Completeness on representatives\<close>

private lemma ito_S2_sup_uniform_limit:
  assumes T: "0 \<le> T" and X: "\<And>k. continuous_on {0..T} (\<lambda>t. X k t w)"
    and L: "continuous_on {0..T} (\<lambda>t. L t w)" and ul: "uniform_limit {0..T} (\<lambda>k t. X k t w) (\<lambda>t. L t w) sequentially"
  shows "(\<lambda>k. ito_S2_sup T (X k) w) \<longlonglongrightarrow> ito_S2_sup T L w"
proof (rule tendstoI)
  fix e :: real assume e: "0 < e"
  have "eventually (\<lambda>k. \<forall>t\<in>{0..T}. dist (X k t w) (L t w) < e/2) sequentially"
    by (rule uniform_limitD[OF ul half_gt_zero[OF e]])
  then show "eventually (\<lambda>k. dist (ito_S2_sup T (X k) w) (ito_S2_sup T L w) < e) sequentially"
  proof (rule eventually_mono)
    fix k assume close: "\<forall>t\<in>{0..T}. dist (X k t w) (L t w) < e/2"
    have bound: "ito_S2_sup T V w \<le> ito_S2_sup T U w + e/2"
      if c: "continuous_on {0..T} (\<lambda>t. U t w)"
        and d: "\<And>t. t \<in> {0..T} \<Longrightarrow> dist (V t w) (U t w) < e/2" for V U
    proof (rule ito_S2_sup_le[OF T])
      show "0 \<le> ito_S2_sup T U w + e/2" using e by (intro add_nonneg_nonneg) simp_all
      fix t assume t: "t \<in> {0..T}"
      have "\<bar>V t w\<bar> \<le> \<bar>U t w\<bar> + dist (V t w) (U t w)"
        using abs_triangle_ineq[of "U t w" "V t w - U t w"] by (simp add: dist_real_def)
      also have "\<dots> \<le> ito_S2_sup T U w + e/2"
        by (intro add_mono less_imp_le[OF d[OF t]] ito_S2_value_le[where Y=U and w=w, OF T c t])
      finally show "\<bar>V t w\<bar> \<le> ito_S2_sup T U w + e/2" .
    qed
    have "ito_S2_sup T (X k) w \<le> ito_S2_sup T L w + e/2"
      by (rule bound) (use L close in auto)
    moreover have "ito_S2_sup T L w \<le> ito_S2_sup T (X k) w + e/2"
      by (rule bound) (use X close in \<open>auto simp: dist_commute\<close>)
    ultimately show "dist (ito_S2_sup T (X k) w) (ito_S2_sup T L w) < e"
      using e by (simp add: dist_real_def abs_less_iff)
  qed
qed

private lemma L2_Fatou_limit:
  assumes f [measurable]: "f \<in> borel_measurable M" and g: "\<And>k. g k \<in> ito_L2_space M"
    and lim: "AE w in M. (\<lambda>k. g k w) \<longlonglongrightarrow> f w"
    and b: "eventually (\<lambda>k. expectation (\<lambda>w. (g k w)^2) \<le> b) sequentially"
    and b0: "0 \<le> b"
  shows "f \<in> ito_L2_space M" and "expectation (\<lambda>w. (f w)^2) \<le> b"
proof -
  have gm [measurable]: "g k \<in> borel_measurable M" and gi: "integrable M (\<lambda>w. (g k w)^2)" for k
    using g[of k] by (simp_all add: ito_L2_space_iff)
  have ae: "AE w in M. ennreal ((f w)^2) = liminf (\<lambda>k. ennreal ((g k w)^2))"
    using lim
  proof eventually_elim
    fix w assume "(\<lambda>k. g k w) \<longlonglongrightarrow> f w"
    then have "(\<lambda>k. ennreal ((g k w)^2)) \<longlonglongrightarrow> ennreal ((f w)^2)"
      by (intro tendsto_ennrealI tendsto_power)
    then show "ennreal ((f w)^2) = liminf (\<lambda>k. ennreal ((g k w)^2))"
      by (simp add: tendsto_iff_Liminf_eq_Limsup)
  qed
  have "(\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) = (\<integral>\<^sup>+w. liminf (\<lambda>k. ennreal ((g k w)^2)) \<partial>M)"
    by (rule nn_integral_cong_AE[OF ae])
  also have "\<dots> \<le> liminf (\<lambda>k. \<integral>\<^sup>+w. ennreal ((g k w)^2) \<partial>M)"
    by (rule nn_integral_liminf) measurable
  also have "\<dots> \<le> ennreal b"
    unfolding nn_integral_eq_integral[OF gi AE_I2[OF zero_le_power2]]
    by (rule Liminf_le) (simp, rule eventually_mono[OF b], rule ennreal_leI)
  finally have le: "(\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) \<le> ennreal b" .
  have i: "integrable M (\<lambda>w. (f w)^2)"
    by (rule integrableI_nonneg) (measurable, simp, rule le_less_trans[OF le ennreal_less_top])
  then show "f \<in> ito_L2_space M" using f by (simp add: ito_L2_space_iff)
  show "expectation (\<lambda>w. (f w)^2) \<le> b"
    using le unfolding nn_integral_eq_integral[OF i AE_I2[OF zero_le_power2]] by (simp add: b0)
qed

lemma ito_S2_complete:
  assumes T: "0 \<le> T" and Y: "\<And>n::nat. Y n \<in> ito_S2_space T"
    and cauchy: "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m n. N \<le> m \<longrightarrow> N \<le> n \<longrightarrow> ito_S2_dist T (Y m) (Y n) < e"
  obtains L where "L \<in> ito_S2_space T" "(\<lambda>n. ito_S2_dist T (Y n) L) \<longlonglongrightarrow> 0"
proof -
  let ?a = "\<lambda>j::nat. (1/2::real)^j"
  let ?P = "\<lambda>j N. \<forall>m n. N \<le> m \<longrightarrow> N \<le> n \<longrightarrow> ito_S2_dist T (Y m) (Y n) \<le> ?a j"
  have choose: "\<exists>N>b. ?P j N" for j b :: nat
  proof -
    obtain N where "\<forall>m n. N \<le> m \<longrightarrow> N \<le> n \<longrightarrow> ito_S2_dist T (Y m) (Y n) < ?a j"
      using cauchy[of "?a j"] by auto
    then show ?thesis by (intro exI[of _ "max N (Suc b)"]) (auto intro: less_imp_le)
  qed
  have "\<exists>r. \<forall>j. ?P j (r j) \<and> r j < r (Suc j)"
    by (rule dependent_nat_choice[where P="?P"]) (use choose in blast)+
  then obtain r where r: "strict_mono r" and threshold: "\<And>j m n. r j \<le> m \<Longrightarrow> r j \<le> n \<Longrightarrow>
      ito_S2_dist T (Y m) (Y n) \<le> ?a j"
    unfolding strict_mono_Suc_iff by blast
  let ?X = "\<lambda>k. Y (r k)"
  let ?D = "\<lambda>k. ito_S2_sup T (\<lambda>t w. ?X (Suc k) t w - ?X k t w)"
  have D: "?D k \<in> ito_L2_space M" for k by (rule ito_S2_spaceD(3)[OF ito_S2_diff[OF T Y Y]])
  have Di: "integrable M (?D k)" for k
    using D[of k] unfolding ito_L2_space_iff by (blast intro: square_integrable_imp_integrable)
  have mean: "expectation (?D k) \<le> ?a k" for k
  proof -
    have "(expectation (?D k))^2 \<le> expectation (\<lambda>w. (?D k w)^2)"
      using expectation_abs_square_le[OF D[of k]] by simp
    also have "\<dots> = (ito_S2_dist T (?X (Suc k)) (?X k))^2"
      by (rule ito_S2_dist_sq[OF T Y Y, symmetric])
    also have "\<dots> \<le> (?a k)^2"
      by (rule power_mono[OF threshold ito_S2_dist_nonneg]) (use r in \<open>auto intro: strict_mono_mono monoD\<close>)
    finally show ?thesis by (simp add: power2_le_iff_abs_le)
  qed
  have sums: "summable (\<lambda>k. expectation (?D k))"
    by (rule summable_comparison_test'[where g="?a" and N=0]) (simp_all add: mean integral_nonneg summable_geometric)
  have inc: "AE w in M. \<forall>k. \<forall>t\<in>{0..T}. \<bar>?X (Suc k) t w - ?X k t w\<bar> \<le> ?D k w"
    unfolding AE_all_countable
  proof
    fix k
    have "AE w in M. continuous_on {0..T} (\<lambda>t. ?X (Suc k) t w - ?X k t w)"
      by (rule ito_S2_spaceD(2)[OF ito_S2_diff[OF T Y Y]])
    then show "AE w in M. \<forall>t\<in>{0..T}. \<bar>?X (Suc k) t w - ?X k t w\<bar> \<le> ?D k w"
      by eventually_elim (blast intro: ito_S2_value_le[OF T, where Y="\<lambda>t w. ?X (Suc k) t w - ?X k t w"])
  qed
  let ?L = "\<lambda>t w. lim (\<lambda>k. ?X k t w)"
  have ul: "AE w in M. uniform_limit {0..T} (\<lambda>k t. ?X k t w) (\<lambda>t. ?L t w) sequentially"
    using ae_summable_nonnegative[OF Di ito_S2_sup_nonneg sums] inc
    by eventually_elim (blast intro: uniform_limit_of_summable_increments)
  have aL: "adapted_on {0..T} F ?L borel"
    unfolding adapted_on_def
    by (intro ballI borel_measurable_lim_metric adapted_onD[OF ito_S2_spaceD(1)[OF Y]])
  have cY: "AE w in M. \<forall>n. continuous_on {0..T} (\<lambda>t. Y n t w)"
    by (simp add: AE_all_countable ito_S2_spaceD(2)[OF Y])
  have cL: "AE w in M. continuous_on {0..T} (\<lambda>t. ?L t w)"
    using ul cY
  proof eventually_elim
    fix w assume u: "uniform_limit {0..T} (\<lambda>k t. ?X k t w) (\<lambda>t. ?L t w) sequentially"
      and c: "\<forall>n. continuous_on {0..T} (\<lambda>t. Y n t w)"
    show "continuous_on {0..T} (\<lambda>t. ?L t w)"
      by (rule uniform_limit_theorem[OF _ u]) (use c in auto)
  qed
  let ?E = "\<lambda>n. ito_S2_sup T (\<lambda>t w. Y n t w - ?L t w)"
  have E: "?E n \<in> ito_L2_space M \<and> expectation (\<lambda>w. (?E n w)^2) \<le> (?a j)^2"
    if jn: "r j \<le> n" for j n
  proof -
    let ?G = "\<lambda>k. ito_S2_sup T (\<lambda>t w. Y n t w - ?X k t w)"
    have T_in: "T \<in> {0..T}" using T by simp
    have a: "adapted_on {0..T} F (\<lambda>t w. Y n t w - ?L t w) borel"
      unfolding adapted_on_def by (intro ballI borel_measurable_diff adapted_onD[OF ito_S2_spaceD(1)[OF Y]] adapted_onD[OF aL])
    have g: "?G k \<in> ito_L2_space M" for k by (rule ito_S2_spaceD(3)[OF ito_S2_diff[OF T Y Y]])
    have lim: "AE w in M. (\<lambda>k. ?G k w) \<longlonglongrightarrow> ?E n w"
      using ul cY cL
    proof eventually_elim
      fix w assume u: "uniform_limit {0..T} (\<lambda>k t. ?X k t w) (\<lambda>t. ?L t w) sequentially"
        and yc: "\<forall>n. continuous_on {0..T} (\<lambda>t. Y n t w)" and lc: "continuous_on {0..T} (\<lambda>t. ?L t w)"
      have d: "uniform_limit {0..T} (\<lambda>k t. Y n t w - ?X k t w) (\<lambda>t. Y n t w - ?L t w) sequentially"
        using u by (simp add: uniform_limit_iff dist_real_def abs_minus_commute)
      show "(\<lambda>k. ?G k w) \<longlonglongrightarrow> ?E n w"
        by (rule ito_S2_sup_uniform_limit[OF T]; (rule d | intro continuous_intros; use yc lc in blast))
    qed
    have b: "eventually (\<lambda>k. expectation (\<lambda>w. (?G k w)^2) \<le> (?a j)^2) sequentially"
      unfolding eventually_sequentially
    proof (intro exI[of _ j] allI impI)
      fix k assume jk: "j \<le> k"
      have "r j \<le> r k" by (rule strict_mono_mono[OF r, THEN monoD, OF jk])
      then have "(ito_S2_dist T (Y n) (?X k))^2 \<le> (?a j)^2"
        by (intro power_mono threshold[OF jn] ito_S2_dist_nonneg)
      then show "expectation (\<lambda>w. (?G k w)^2) \<le> (?a j)^2"
        unfolding ito_S2_dist_sq[OF T Y Y] .
    qed
    show ?thesis by (intro conjI L2_Fatou_limit[OF ito_S2_sup_measurable[OF T_in a] g lim b zero_le_power2])
  qed
  have L2: "ito_S2_sup T ?L \<in> ito_L2_space M"
  proof (rule L2_of_nonnegative_bound[OF ito_S2_sup_measurable[OF _ aL],
         where g="ito_S2_sup T (?X 0) + ?E (r 0)"])
    show "T \<in> {0..T}" using T by simp
    show "(ito_S2_sup T (?X 0) + ?E (r 0)) \<in> ito_L2_space M"
      by (rule spaceN_add[OF ito_S2_spaceD(3)[OF Y] E[OF le_refl, THEN conjunct1]])
    show "AE w in M. \<bar>ito_S2_sup T ?L w\<bar> \<le> \<bar>(ito_S2_sup T (?X 0) + ?E (r 0)) w\<bar>"
      using cL cY
    proof eventually_elim
      fix w assume lc: "continuous_on {0..T} (\<lambda>t. ?L t w)" and yc: "\<forall>n. continuous_on {0..T} (\<lambda>t. Y n t w)"
      have xc: "continuous_on {0..T} (\<lambda>t. ?X 0 t w)" using yc by blast
      have d: "continuous_on {0..T} (\<lambda>t. ?L t w - ?X 0 t w)" by (intro continuous_intros lc xc)
      have "ito_S2_sup T ?L w \<le> ito_S2_sup T (?X 0) w + ito_S2_sup T (\<lambda>t w. ?L t w - ?X 0 t w) w"
        by (rule ito_S2_sup_recover_bound[OF T]) (rule xc d)+
      also have "ito_S2_sup T (\<lambda>t w. ?L t w - ?X 0 t w) w = ?E (r 0) w"
        by (rule fun_cong[OF ito_S2_sup_diff_commute])
      finally show "\<bar>ito_S2_sup T ?L w\<bar> \<le> \<bar>(ito_S2_sup T (?X 0) + ?E (r 0)) w\<bar>"
        by (simp add: plus_fun_def add_nonneg_nonneg)
    qed
  qed
  have L: "?L \<in> ito_S2_space T" by (rule ito_S2_spaceI[OF aL cL L2])
  show thesis
  proof (rule that[OF L], rule tendstoI)
    fix e :: real assume e: "0 < e"
    have "?a \<longlonglongrightarrow> 0" by (rule LIMSEQ_power_zero) simp
    from order_tendstoD(2)[OF this e] obtain j where j: "?a j < e"
      unfolding eventually_sequentially by blast
    show "eventually (\<lambda>n. dist (ito_S2_dist T (Y n) ?L) 0 < e) sequentially"
      unfolding eventually_sequentially
    proof (intro exI[of _ "r j"] allI impI)
      fix n assume n: "r j \<le> n"
      have "(ito_S2_dist T (Y n) ?L)^2 \<le> (?a j)^2"
        unfolding ito_S2_dist_sq[OF T Y L] by (rule E[OF n, THEN conjunct2])
      then show "dist (ito_S2_dist T (Y n) ?L) 0 < e"
        using j by (simp add: dist_real_def power2_le_iff_abs_le)
    qed
  qed
qed

subsection \<open>The complete metric quotient\<close>

definition ito_S2_class where
  "ito_S2_class T Y = {Z \<in> ito_S2_space T. ito_S2_indistinguishable T Z Y}"

definition ito_S2_quotient where
  "ito_S2_quotient T = ito_S2_class T ` ito_S2_space T"

definition ito_S2_class_dist where
  "ito_S2_class_dist T A B = (if A \<in> ito_S2_quotient T \<and> B \<in> ito_S2_quotient T
    then ito_S2_dist T (SOME Y. Y \<in> A) (SOME Z. Z \<in> B) else 0)"

lemma ito_S2_class_eq_iff:
  assumes Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "ito_S2_class T Y = ito_S2_class T Z \<longleftrightarrow> ito_S2_indistinguishable T Y Z"
proof
  have "Y \<in> ito_S2_class T Y" using Y by (simp add: ito_S2_class_def ito_S2_indistinguishable_def)
  moreover assume "ito_S2_class T Y = ito_S2_class T Z"
  ultimately have "Y \<in> ito_S2_class T Z" by simp
  then show "ito_S2_indistinguishable T Y Z" by (simp add: ito_S2_class_def)
next
  assume eq: "ito_S2_indistinguishable T Y Z"
  have "ito_S2_indistinguishable T W Y \<longleftrightarrow> ito_S2_indistinguishable T W Z" for W
    unfolding ito_S2_indistinguishable_def
  proof
    assume "AE w in M. \<forall>t\<in>{0..T}. W t w = Y t w"
    with eq[unfolded ito_S2_indistinguishable_def] show "AE w in M. \<forall>t\<in>{0..T}. W t w = Z t w"
      by eventually_elim simp
  next
    assume "AE w in M. \<forall>t\<in>{0..T}. W t w = Z t w"
    with eq[unfolded ito_S2_indistinguishable_def] show "AE w in M. \<forall>t\<in>{0..T}. W t w = Y t w"
      by eventually_elim simp
  qed
  then show "ito_S2_class T Y = ito_S2_class T Z" by (simp add: ito_S2_class_def)
qed

lemma ito_S2_class_member:
  assumes "Y \<in> ito_S2_class T Z" "Z \<in> ito_S2_space T"
  shows "Y \<in> ito_S2_space T" "ito_S2_class T Y = ito_S2_class T Z"
proof -
  show Y: "Y \<in> ito_S2_space T" using assms(1) by (simp add: ito_S2_class_def)
  show "ito_S2_class T Y = ito_S2_class T Z"
    by (rule ito_S2_class_eq_iff[OF Y assms(2), THEN iffD2]) (use assms(1) in \<open>simp add: ito_S2_class_def\<close>)
qed

lemma ito_S2_class_dist_eq:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "ito_S2_class_dist T (ito_S2_class T Y) (ito_S2_class T Z) = ito_S2_dist T Y Z"
proof -
  have rep: "(SOME W. W \<in> ito_S2_class T U) \<in> ito_S2_class T U" if "U \<in> ito_S2_space T" for U
    by (rule someI[of _ U]) (use that in \<open>simp add: ito_S2_class_def ito_S2_indistinguishable_def\<close>)
  let ?Y = "SOME W. W \<in> ito_S2_class T Y"
  let ?Z = "SOME W. W \<in> ito_S2_class T Z"
  have Y': "?Y \<in> ito_S2_space T" and Z': "?Z \<in> ito_S2_space T"
    by (rule ito_S2_class_member(1)[OF rep[OF Y] Y], rule ito_S2_class_member(1)[OF rep[OF Z] Z])
  have zeroY: "ito_S2_dist T ?Y Y = 0"
    by (rule ito_S2_dist_zero_iff[OF T Y' Y, THEN iffD2]) (use rep[OF Y] in \<open>simp add: ito_S2_class_def\<close>)
  have zeroZ: "ito_S2_dist T ?Z Z = 0"
    by (rule ito_S2_dist_zero_iff[OF T Z' Z, THEN iffD2]) (use rep[OF Z] in \<open>simp add: ito_S2_class_def\<close>)
  have move: "ito_S2_dist T U W = ito_S2_dist T V W"
    if u: "U \<in> ito_S2_space T" and v: "V \<in> ito_S2_space T" and w: "W \<in> ito_S2_space T"
      and uv: "ito_S2_dist T U V = 0" for U V W
    using ito_S2_dist_triangle[OF T u v w] ito_S2_dist_triangle[OF T v u w]
      uv ito_S2_dist_commute[of T V U] by linarith
  have "ito_S2_dist T ?Y ?Z = ito_S2_dist T Y ?Z" by (rule move[OF Y' Y Z' zeroY])
  also have "\<dots> = ito_S2_dist T Y Z"
    using move[OF Z' Z Y zeroZ] ito_S2_dist_commute[of T Y ?Z] ito_S2_dist_commute[of T Y Z] by simp
  finally show ?thesis using Y Z unfolding ito_S2_class_dist_def ito_S2_quotient_def by simp
qed

lemma ito_S2_metric_space:
  assumes T: "0 \<le> T"
  shows "Metric_space (ito_S2_quotient T) (ito_S2_class_dist T)"
proof (rule Metric_space.intro)
  fix A B
  show "0 \<le> ito_S2_class_dist T A B"
    by (simp add: ito_S2_class_dist_def)
  show "ito_S2_class_dist T A B = ito_S2_class_dist T B A"
    unfolding ito_S2_class_dist_def by (auto simp: ito_S2_dist_commute)
  assume A: "A \<in> ito_S2_quotient T" and B: "B \<in> ito_S2_quotient T"
  then obtain Y Z where Y: "Y \<in> ito_S2_space T" "A = ito_S2_class T Y"
    and Z: "Z \<in> ito_S2_space T" "B = ito_S2_class T Z" unfolding ito_S2_quotient_def by blast
  show "ito_S2_class_dist T A B = 0 \<longleftrightarrow> A = B"
    unfolding Y(2) Z(2) ito_S2_class_dist_eq[OF T Y(1) Z(1)]
    by (simp only: ito_S2_dist_zero_iff[OF T Y(1) Z(1)] ito_S2_class_eq_iff[OF Y(1) Z(1)])
next
  fix A B C assume "A \<in> ito_S2_quotient T" "B \<in> ito_S2_quotient T" "C \<in> ito_S2_quotient T"
  then obtain Y Z U where Y: "Y \<in> ito_S2_space T" "A = ito_S2_class T Y"
    and Z: "Z \<in> ito_S2_space T" "B = ito_S2_class T Z"
    and U: "U \<in> ito_S2_space T" "C = ito_S2_class T U" unfolding ito_S2_quotient_def by blast
  show "ito_S2_class_dist T A C \<le> ito_S2_class_dist T A B + ito_S2_class_dist T B C"
    unfolding Y(2) Z(2) U(2) using ito_S2_dist_triangle[OF T Y(1) Z(1) U(1)]
    by (simp only: ito_S2_class_dist_eq[OF T Y(1) U(1)] ito_S2_class_dist_eq[OF T Y(1) Z(1)]
      ito_S2_class_dist_eq[OF T Z(1) U(1)])
qed

lemma ito_S2_quotient_complete:
  assumes T: "0 \<le> T"
  shows "Metric_space.mcomplete (ito_S2_quotient T) (ito_S2_class_dist T)"
proof -
  interpret Q: Metric_space "ito_S2_quotient T" "ito_S2_class_dist T" by (rule ito_S2_metric_space[OF T])
  show ?thesis unfolding Q.mcomplete_def
  proof (intro allI impI)
    fix A assume c: "Q.MCauchy A"
    then have subset: "range A \<subseteq> ito_S2_quotient T" by (simp add: Q.MCauchy_def)
    then have "\<forall>n. \<exists>Y \<in> ito_S2_space T. A n = ito_S2_class T Y"
      unfolding ito_S2_quotient_def by blast
    then obtain Y where Y: "\<And>n. Y n \<in> ito_S2_space T" "\<And>n. A n = ito_S2_class T (Y n)"
      by (metis choice)
    have "\<exists>N. \<forall>m n. N \<le> m \<longrightarrow> N \<le> n \<longrightarrow> ito_S2_dist T (Y m) (Y n) < e"
      if "0 < e" for e
      using c that unfolding Q.MCauchy_def by (simp only: Y(2) ito_S2_class_dist_eq[OF T Y(1) Y(1)]; blast)
    from ito_S2_complete[OF T Y(1) this] obtain L where L: "L \<in> ito_S2_space T"
      and lim: "(\<lambda>n. ito_S2_dist T (Y n) L) \<longlonglongrightarrow> 0" .
    have cls: "ito_S2_class T L \<in> ito_S2_quotient T" using L by (auto simp: ito_S2_quotient_def)
    have lim': "(\<lambda>n. ito_S2_class_dist T (A n) (ito_S2_class T L)) \<longlonglongrightarrow> 0"
      using lim by (simp only: Y(2) ito_S2_class_dist_eq[OF T Y(1) L])
    have "limitin Q.mtopology A (ito_S2_class T L) sequentially"
      using cls subset lim' by (auto simp: Q.limitin_metric_dist_null intro: eventuallyI)
    then show "\<exists>L. limitin Q.mtopology A L sequentially" by blast
  qed
qed

subsection \<open>Evaluation and the initial value\<close>

lemma ito_S2_const:
  assumes f: "f \<in> borel_measurable (F 0)" "f \<in> ito_L2_space M"
  shows "(\<lambda>_. f) \<in> ito_S2_space T"
proof (rule ito_S2_spaceI)
  show "adapted_on {0..T} F (\<lambda>_. f) borel"
    by (auto intro: measurable_F_mono[OF _ f(1)])
  show "AE w in M. continuous_on {0..T} (\<lambda>t. f w)" by simp
  have "ito_S2_sup T (\<lambda>_. f) = (\<lambda>w. \<bar>f w\<bar>)" by (rule ext) simp
  then show "ito_S2_sup T (\<lambda>_. f) \<in> ito_L2_space M"
    using f(2) by (auto simp: ito_L2_space_iff)
qed

lemma ito_S2_zero [simp]: "(\<lambda>_ _. 0) \<in> ito_S2_space T"
  by (rule ito_S2_const) (simp_all add: zero_fun_def[symmetric])

lemma ito_S2_quotient_nonempty: "ito_S2_quotient T \<noteq> {}"
  unfolding ito_S2_quotient_def using ito_S2_zero by blast

lemma ito_S2_norm_sq:
  assumes "0 \<le> T" "Y \<in> ito_S2_space T"
  shows "(ito_S2_norm T Y)^2 = expectation (\<lambda>w. (ito_S2_sup T Y w)^2)"
  using ito_S2_dist_sq[OF assms ito_S2_zero] by simp

lemma ito_S2_spaceI_bound:
  assumes T: "0 \<le> T" and Y: "adapted_on {0..T} F Y borel"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and g: "g \<in> ito_L2_space M"
    and bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> g w"
  shows "Y \<in> ito_S2_space T"
proof (rule ito_S2_spaceI[OF Y])
  have t: "T \<in> {0..T}" using T by simp
  show "ito_S2_sup T Y \<in> ito_L2_space M"
  proof (rule L2_of_nonnegative_bound[OF ito_S2_sup_measurable[OF t Y(1)] g])
    show "AE w in M. \<bar>ito_S2_sup T Y w\<bar> \<le> \<bar>g w\<bar>"
      using bd by eventually_elim (auto intro!: ito_S2_sup_le[OF T abs_ge_zero] intro: order_trans[OF _ abs_ge_self])
  qed
qed

lemma ito_S2_space_prefix:
  assumes u: "u \<in> {0..T}" and Y: "Y \<in> ito_S2_space T"
  shows "Y \<in> ito_S2_space u"
proof (rule ito_S2_spaceI_bound[OF _ _ _ ito_S2_spaceD(3)[OF Y]])
  have T: "0 \<le> T" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  show "0 \<le> u" using u by simp
  show "adapted_on {0..u} F Y borel" by (rule adapted_on_mono[OF ito_S2_spaceD(1)[OF Y] sub])
  show "AE w in M. continuous_on {0..u} (\<lambda>t. Y t w)"
    using ito_S2_spaceD(2)[OF Y] by eventually_elim (rule continuous_on_subset[OF _ sub])
  show "AE w in M. \<forall>t\<in>{0..u}. \<bar>Y t w\<bar> \<le> ito_S2_sup T Y w"
    using ito_S2_spaceD(2)[OF Y] by eventually_elim (auto intro: ito_S2_value_le[OF T] dest: subsetD[OF sub])
qed

subsection \<open>Prefix moment and error profiles\<close>

lemma ito_S2_moment_mono:
  assumes Y: "Y \<in> ito_S2_space T" and s: "s \<in> {0..T}" and u: "u \<in> {0..T}" and su: "s \<le> u"
  shows "ito_S2_moment M s Y \<le> ito_S2_moment M u Y"
proof (unfold ito_S2_moment_def, rule integral_mono_AE)
  have i: "integrable M (\<lambda>w. (ito_S2_sup r Y w)^2)" if r: "r \<in> {0..T}" for r
    using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF r Y]] by (simp add: ito_L2_space_iff)
  show "integrable M (\<lambda>w. (ito_S2_sup s Y w)^2)" by (rule i[OF s])
  show "integrable M (\<lambda>w. (ito_S2_sup u Y w)^2)" by (rule i[OF u])
  have s0: "0 \<le> s" and u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using s u by auto
  show "AE w in M. (ito_S2_sup s Y w)^2 \<le> (ito_S2_sup u Y w)^2"
    using ito_S2_spaceD(2)[OF Y]
  proof eventually_elim
    fix w assume c: "continuous_on {0..T} (\<lambda>t. Y t w)"
    have cu: "continuous_on {0..u} (\<lambda>t. Y t w)" by (rule continuous_on_subset[OF c sub])
    show "(ito_S2_sup s Y w)^2 \<le> (ito_S2_sup u Y w)^2"
      by (intro power_mono ito_S2_sup_le[OF s0] ito_S2_sup_nonneg ito_S2_value_le[where Y=Y and w=w, OF u0 cu]) (use su in auto)
  qed
qed

lemma ito_S2_moment_nonneg [simp]: "0 \<le> ito_S2_moment M u Y"
  unfolding ito_S2_moment_def by simp

lemma ito_S2_moment_measurable:
  assumes "Y \<in> ito_S2_space T"
  shows "(\<lambda>u. ito_S2_moment M u Y) \<in> borel_measurable (restrict_space borel {0..T})"
  by (intro borel_measurable_mono_on_fnc mono_onI ito_S2_moment_mono[OF assms])

lemma ito_S2_moment_integrable:
  assumes Y: "Y \<in> ito_S2_space T" and u: "u \<in> {0..T}"
  shows "set_integrable lborel {0..u} (\<lambda>s. ito_S2_moment M s Y)"
    and "set_integrable lborel {0<..u} (\<lambda>s. ito_S2_moment M s Y)"
proof -
  have u0: "0 \<le> u" using u by simp
  have i: "set_integrable lborel {0..u} (\<lambda>s. ito_S2_moment M s Y)"
  proof (subst set_integrable_eq)
    show "{0..u} \<inter> space lborel \<in> sets lborel" by simp
    interpret R: finite_measure "restrict_space lborel {0..u}"
      by (rule finite_measureI) (simp add: space_restrict_space emeasure_restrict_space u0)
    have m: "id \<in> measurable (restrict_space lborel {0..u}) (restrict_space borel {0..T})"
      by (rule measurable_restrict_space2) (use u in \<open>auto simp: space_restrict_space intro: measurable_restrict_space1\<close>)
    have "(\<lambda>s. ito_S2_moment M s Y) \<in> borel_measurable (restrict_space lborel {0..u})"
      using measurable_comp[OF m ito_S2_moment_measurable[OF Y]] by simp
    then show "integrable (restrict_space lborel {0..u}) (\<lambda>s. ito_S2_moment M s Y)"
    proof (rule R.integrable_const_bound[rotated])
      show "AE s in restrict_space lborel {0..u}. norm (ito_S2_moment M s Y) \<le> ito_S2_moment M u Y"
      proof (rule AE_I2)
        fix s assume "s \<in> space (restrict_space lborel {0..u})"
        then have "s \<in> {0..T}" "s \<le> u" using u by (auto simp: space_restrict_space)
        then show "norm (ito_S2_moment M s Y) \<le> ito_S2_moment M u Y"
          using ito_S2_moment_mono[OF Y _ u] by (simp add: real_norm_def abs_of_nonneg)
      qed
    qed
  qed
  show "set_integrable lborel {0..u} (\<lambda>s. ito_S2_moment M s Y)" by (rule i)
  show "set_integrable lborel {0<..u} (\<lambda>s. ito_S2_moment M s Y)"
    by (rule set_integrable_subset[OF i]) auto
qed

lemma ito_S2_moment_closed_prefix:
  assumes Y: "Y \<in> ito_S2_space T" and u: "u \<in> {0..T}"
  shows "(LINT s:{0<..u}|lborel. ito_S2_moment M s Y) = (LINT s:{0..u}|lborel. ito_S2_moment M s Y)"
proof (rule set_integral_cong_set)
  show "set_borel_measurable lborel {0<..u} (\<lambda>s. ito_S2_moment M s Y)"
    using ito_S2_moment_integrable(2)[OF Y u] by (simp add: set_integrable_def set_borel_measurable_def borel_measurable_integrable)
  show "set_borel_measurable lborel {0..u} (\<lambda>s. ito_S2_moment M s Y)"
    using ito_S2_moment_integrable(1)[OF Y u] by (simp add: set_integrable_def set_borel_measurable_def borel_measurable_integrable)
  have "AE s in lborel. s \<noteq> (0::real)" by (rule AE_lborel_singleton)
  then show "AE s in lborel. (s \<in> {0..u}) = (s \<in> {0<..u})" by eventually_elim auto
qed

definition ito_S2_class_error where
  "ito_S2_class_error T A B u = (if A \<in> ito_S2_quotient T \<and> B \<in> ito_S2_quotient T
    then (ito_S2_dist u (SOME Y. Y \<in> A) (SOME Z. Z \<in> B))^2 else 0)"

lemma ito_S2_class_error_terminal:
  "ito_S2_class_error T A B T = (ito_S2_class_dist T A B)^2"
  by (simp add: ito_S2_class_error_def ito_S2_class_dist_def)

lemma ito_S2_class_error_eq:
  assumes u: "u \<in> {0..T}" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "ito_S2_class_error T (ito_S2_class T Y) (ito_S2_class T Z) u =
    ito_S2_moment M u (\<lambda>t w. Y t w - Z t w)"
proof -
  have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  have rep: "(SOME V. V \<in> ito_S2_class T X) \<in> ito_S2_class u X" if X: "X \<in> ito_S2_space T" for X
  proof -
    let ?V = "SOME V. V \<in> ito_S2_class T X"
    have "?V \<in> ito_S2_class T X"
      by (rule someI[of _ X]) (use X in \<open>simp add: ito_S2_class_def ito_S2_indistinguishable_def\<close>)
    then have mem: "?V \<in> ito_S2_space T" and ae: "AE w in M. \<forall>t\<in>{0..T}. ?V t w = X t w"
      by (simp_all add: ito_S2_class_def ito_S2_indistinguishable_def)
    have "AE w in M. \<forall>t\<in>{0..u}. ?V t w = X t w"
      using ae by eventually_elim (use sub in auto)
    then show ?thesis using ito_S2_space_prefix[OF u mem]
      by (simp only: ito_S2_class_def ito_S2_indistinguishable_def mem_Collect_eq)
  qed
  note Yu = ito_S2_space_prefix[OF u Y] and Zu = ito_S2_space_prefix[OF u Z]
  note rY = ito_S2_class_member[OF rep[OF Y] Yu] and rZ = ito_S2_class_member[OF rep[OF Z] Zu]
  have qY: "ito_S2_class T Y \<in> ito_S2_quotient T" and qZ: "ito_S2_class T Z \<in> ito_S2_quotient T"
    using Y Z by (simp_all add: ito_S2_quotient_def)
  show ?thesis unfolding ito_S2_class_error_def if_P[OF conjI[OF qY qZ]] ito_S2_moment_def
    unfolding ito_S2_class_dist_eq[OF u0 rY(1) rZ(1), symmetric] rY(2) rZ(2)
    unfolding ito_S2_class_dist_eq[OF u0 Yu Zu] ito_S2_dist_sq[OF u0 Yu Zu] ..
qed

lemma ito_S2_class_error_mono:
  assumes A: "A \<in> ito_S2_quotient T" and B: "B \<in> ito_S2_quotient T"
    and s: "s \<in> {0..T}" and u: "u \<in> {0..T}" and su: "s \<le> u"
  shows "ito_S2_class_error T A B s \<le> ito_S2_class_error T A B u"
proof -
  obtain Y Z where Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
    and cls: "A = ito_S2_class T Y" "B = ito_S2_class T Z"
    using A B unfolding ito_S2_quotient_def by blast
  have T: "0 \<le> T" using u by auto
  show ?thesis unfolding cls ito_S2_class_error_eq[OF s Y Z] ito_S2_class_error_eq[OF u Y Z]
    by (rule ito_S2_moment_mono[OF ito_S2_diff[OF T Y Z] s u su])
qed

lemma ito_S2_class_error_measurable_integrable:
  assumes T: "0 \<le> T" and A: "A \<in> ito_S2_quotient T" and B: "B \<in> ito_S2_quotient T"
  shows "ito_S2_class_error T A B \<in> borel_measurable (restrict_space borel {0..T})"
    and "u \<in> {0..T} \<Longrightarrow> set_integrable lborel {0..u} (ito_S2_class_error T A B)"
proof -
  obtain Y Z where Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
    and cls: "A = ito_S2_class T Y" "B = ito_S2_class T Z"
    using A B unfolding ito_S2_quotient_def by blast
  let ?D = "\<lambda>t w. Y t w - Z t w"
  have eq: "ito_S2_class_error T A B s = ito_S2_moment M s ?D" if "s \<in> {0..T}" for s
    unfolding cls by (rule ito_S2_class_error_eq[OF that Y Z])
  show "ito_S2_class_error T A B \<in> borel_measurable (restrict_space borel {0..T})"
    by (rule measurable_cong[THEN iffD2, OF _ ito_S2_moment_measurable[OF ito_S2_diff[OF T Y Z]]])
      (simp add: space_restrict_space eq)
  show "set_integrable lborel {0..u} (ito_S2_class_error T A B)" if u: "u \<in> {0..T}"
    using u by (subst set_integrable_cong[where f'="\<lambda>s. ito_S2_moment M s ?D"])
      (auto intro: eq ito_S2_moment_integrable(1)[OF ito_S2_diff[OF _ Y Z]])
qed

lemma ito_S2_slice_L2:
  assumes t: "t \<in> {0..T}" and Y: "Y \<in> ito_S2_space T"
  shows "Y t \<in> ito_L2_space M"
proof -
  have T: "0 \<le> T" using t by auto
  show ?thesis
  proof (rule L2_of_nonnegative_bound[OF measurable_F_imp_M[OF adapted_onD[OF ito_S2_spaceD(1)[OF Y] t]] ito_S2_spaceD(3)[OF Y]])
    show "AE w in M. \<bar>Y t w\<bar> \<le> \<bar>ito_S2_sup T Y w\<bar>"
      using ito_S2_spaceD(2)[OF Y]
      by eventually_elim (simp add: ito_S2_value_le[OF T _ t])
  qed
qed

lemma ito_S2_slice_dist_le:
  assumes t: "t \<in> {0..T}" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "ito_L2_dist M (Y t) (Z t) \<le> ito_S2_dist T Y Z"
proof -
  have T: "0 \<le> T" using t by auto
  let ?D = "\<lambda>t w. Y t w - Z t w"
  note D = ito_S2_diff[OF T Y Z]
  have "ito_L2_dist M (?D t) 0 \<le> ito_L2_dist M (ito_S2_sup T ?D) 0"
  proof (rule L2_dist_zero_mono[OF ito_S2_slice_L2[OF t D] ito_S2_spaceD(3)[OF D]])
    show "AE w in M. \<bar>?D t w\<bar> \<le> \<bar>ito_S2_sup T ?D w\<bar>"
      using ito_S2_spaceD(2)[OF D]
      by eventually_elim (simp add: ito_S2_value_le[OF T _ t, where Y="?D"])
  qed
  then show ?thesis unfolding ito_S2_dist_def by (simp add: minus_fun_def)
qed

lemma ito_S2_space_zero_horizon:
  "Y \<in> ito_S2_space 0 \<longleftrightarrow> Y 0 \<in> borel_measurable (F 0) \<and> Y 0 \<in> ito_L2_space M"
proof
  assume Y: "Y \<in> ito_S2_space 0"
  have z: "(0::real) \<in> {0..0}" by simp
  show "Y 0 \<in> borel_measurable (F 0) \<and> Y 0 \<in> ito_L2_space M"
    by (intro conjI adapted_onD[OF ito_S2_spaceD(1)[OF Y] z] ito_S2_slice_L2[OF z Y])
next
  assume h: "Y 0 \<in> borel_measurable (F 0) \<and> Y 0 \<in> ito_L2_space M"
  have "ito_S2_sup 0 Y = (\<lambda>w. \<bar>Y 0 w\<bar>)" by (rule ext) simp
  with h show "Y \<in> ito_S2_space 0"
    by (auto simp: ito_S2_space_def adapted_on_def ito_L2_space_iff)
qed

lemma ito_S2_dist_zero_horizon:
  assumes Y: "Y \<in> ito_S2_space 0" and Z: "Z \<in> ito_S2_space 0"
  shows "ito_S2_dist 0 Y Z = ito_L2_dist M (Y 0) (Z 0)"
proof -
  have z: "(0::real) \<le> 0" "(0::real) \<in> {0..0}" by simp_all
  have "(ito_S2_dist 0 Y Z)^2 = (ito_L2_dist M (Y 0) (Z 0))^2"
    unfolding ito_S2_dist_sq[OF z(1) Y Z] ito_L2_dist_sq[OF ito_S2_slice_L2[OF z(2) Y] ito_S2_slice_L2[OF z(2) Z]]
    by simp
  then show ?thesis using ito_S2_dist_nonneg[of 0 Y Z] Norm_nonneg[of "Lp_space 2 M" "Y 0 - Z 0"]
    by (auto simp: power2_eq_iff; linarith)
qed

definition ito_S2_evaluation where
  "ito_S2_evaluation t A = ito_L2_class M ((SOME Y. Y \<in> A) t)"

lemma ito_S2_evaluation_class:
  assumes t: "t \<in> {0..T}" and Y: "Y \<in> ito_S2_space T"
  shows "ito_S2_evaluation t (ito_S2_class T Y) = ito_L2_class M (Y t)"
proof -
  let ?Z = "SOME Z. Z \<in> ito_S2_class T Y"
  have rep: "?Z \<in> ito_S2_class T Y"
    by (rule someI[of _ Y]) (use Y in \<open>simp add: ito_S2_class_def ito_S2_indistinguishable_def\<close>)
  then have Z: "?Z \<in> ito_S2_space T" and ae: "AE w in M. \<forall>s\<in>{0..T}. ?Z s w = Y s w"
    by (simp_all add: ito_S2_class_def ito_S2_indistinguishable_def)
  show ?thesis unfolding ito_S2_evaluation_def
    by (rule ito_L2_class_eq_iff[OF ito_S2_slice_L2[OF t Z] ito_S2_slice_L2[OF t Y], THEN iffD2])
      (rule eventually_mono[OF ae], use t in auto)
qed

lemma ito_S2_evaluation_zero_horizon:
  "bij_betw (ito_S2_evaluation 0) (ito_S2_quotient 0)
    (ito_L2_class M ` (borel_measurable (F 0) \<inter> ito_L2_space M))"
proof (unfold bij_betw_def, intro conjI)
  have z: "(0::real) \<in> {0..0}" by simp
  show "inj_on (ito_S2_evaluation 0) (ito_S2_quotient 0)"
  proof (rule inj_onI)
    fix A B assume "A \<in> ito_S2_quotient 0" "B \<in> ito_S2_quotient 0"
      and eq: "ito_S2_evaluation 0 A = ito_S2_evaluation 0 B"
    then obtain Y Z where Y: "Y \<in> ito_S2_space 0" "A = ito_S2_class 0 Y"
      and Z: "Z \<in> ito_S2_space 0" "B = ito_S2_class 0 Z" by (auto simp: ito_S2_quotient_def)
    have "AE w in M. Y 0 w = Z 0 w"
      using eq unfolding Y(2) Z(2) ito_S2_evaluation_class[OF z Y(1)] ito_S2_evaluation_class[OF z Z(1)]
      by (rule ito_L2_class_eq_iff[OF ito_S2_slice_L2[OF z Y(1)] ito_S2_slice_L2[OF z Z(1)], THEN iffD1])
    then show "A = B" unfolding Y(2) Z(2) ito_S2_class_eq_iff[OF Y(1) Z(1)] ito_S2_indistinguishable_def by simp
  qed
  show "ito_S2_evaluation 0 ` ito_S2_quotient 0 = ito_L2_class M ` (borel_measurable (F 0) \<inter> ito_L2_space M)"
  proof (rule equalityI)
    show "ito_S2_evaluation 0 ` ito_S2_quotient 0 \<subseteq> ito_L2_class M ` (borel_measurable (F 0) \<inter> ito_L2_space M)"
      unfolding ito_S2_quotient_def using ito_S2_evaluation_class[OF z] ito_S2_space_zero_horizon by fastforce
    show "ito_L2_class M ` (borel_measurable (F 0) \<inter> ito_L2_space M) \<subseteq> ito_S2_evaluation 0 ` ito_S2_quotient 0"
    proof
      fix A assume "A \<in> ito_L2_class M ` (borel_measurable (F 0) \<inter> ito_L2_space M)"
      then obtain f where f: "f \<in> borel_measurable (F 0)" "f \<in> ito_L2_space M" "A = ito_L2_class M f" by blast
      have c: "(\<lambda>_. f) \<in> ito_S2_space 0" by (rule ito_S2_const[OF f(1,2)])
      show "A \<in> ito_S2_evaluation 0 ` ito_S2_quotient 0"
        unfolding f(3) ito_S2_evaluation_class[OF z c, symmetric] by (auto simp: ito_S2_quotient_def intro: c)
    qed
  qed
qed

definition ito_S2_initial_space where
  "ito_S2_initial_space T \<xi> = {A \<in> ito_S2_quotient T. ito_S2_evaluation 0 A = ito_L2_class M \<xi>}"

lemma ito_S2_initial_class_iff:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T" and xi: "\<xi> \<in> ito_L2_space M"
  shows "ito_S2_class T Y \<in> ito_S2_initial_space T \<xi> \<longleftrightarrow> (AE w in M. Y 0 w = \<xi> w)"
proof -
  have t: "(0::real) \<in> {0..T}" using T by simp
  have c: "ito_S2_class T Y \<in> ito_S2_quotient T" using Y by (auto simp: ito_S2_quotient_def)
  show ?thesis by (simp add: ito_S2_initial_space_def c ito_S2_evaluation_class[OF t Y]
    ito_L2_class_eq_iff[OF ito_S2_slice_L2[OF t Y] xi])
qed

lemma ito_S2_initial_space_nonempty:
  assumes T: "0 \<le> T" and xi: "\<xi> \<in> borel_measurable (F 0)" "\<xi> \<in> ito_L2_space M"
  shows "ito_S2_initial_space T \<xi> \<noteq> {}"
proof -
  have "ito_S2_class T (\<lambda>t. \<xi>) \<in> ito_S2_initial_space T \<xi>"
    by (simp add: ito_S2_initial_class_iff[OF T ito_S2_const[OF xi] xi(2)])
  then show ?thesis by blast
qed

lemma ito_S2_initial_space_closed:
  assumes T: "0 \<le> T" and xi: "\<xi> \<in> ito_L2_space M"
  shows "closedin (Metric_space.mtopology (ito_S2_quotient T) (ito_S2_class_dist T)) (ito_S2_initial_space T \<xi>)"
proof -
  interpret Q: Metric_space "ito_S2_quotient T" "ito_S2_class_dist T" by (rule ito_S2_metric_space[OF T])
  have t: "(0::real) \<in> {0..T}" using T by simp
  have sub: "ito_S2_initial_space T \<xi> \<subseteq> ito_S2_quotient T" by (auto simp: ito_S2_initial_space_def)
  show ?thesis unfolding Q.metric_closedin_iff_sequentially_closed
  proof (intro conjI sub allI impI, elim conjE)
    fix A B assume ran: "range A \<subseteq> ito_S2_initial_space T \<xi>" and lim: "limitin Q.mtopology A B sequentially"
    then obtain L where L: "L \<in> ito_S2_space T" "B = ito_S2_class T L"
      using Q.limitin_mspace unfolding ito_S2_quotient_def by blast
    have L0: "L 0 \<in> ito_L2_space M" by (rule ito_S2_slice_L2[OF t L(1)])
    have z: "ito_L2_dist M (L 0) \<xi> = 0"
    proof (rule ccontr)
      assume "ito_L2_dist M (L 0) \<xi> \<noteq> 0"
      then have "0 < ito_L2_dist M (L 0) \<xi>" using Norm_nonneg[of "Lp_space 2 M" "L 0 - \<xi>"] by linarith
      with lim have "eventually (\<lambda>n. A n \<in> ito_S2_quotient T \<and>
          ito_S2_class_dist T (A n) B < ito_L2_dist M (L 0) \<xi>) sequentially"
        unfolding Q.limitin_metric by blast
      then obtain n where an: "A n \<in> ito_S2_quotient T"
        and lt: "ito_S2_class_dist T (A n) B < ito_L2_dist M (L 0) \<xi>"
        unfolding eventually_sequentially by blast
      from an obtain Y where Y: "Y \<in> ito_S2_space T" "A n = ito_S2_class T Y"
        unfolding ito_S2_quotient_def by blast
      have "A n \<in> ito_S2_initial_space T \<xi>" using ran by blast
      then have ae: "AE w in M. Y 0 w = \<xi> w" unfolding Y(2) ito_S2_initial_class_iff[OF T Y(1) xi] .
      have Y0: "Y 0 \<in> ito_L2_space M" by (rule ito_S2_slice_L2[OF t Y(1)])
      have "ito_L2_dist M (Y 0) \<xi> = 0" using ae by (simp only: ito_L2_dist_zero_iff[OF Y0 xi])
      then have "ito_L2_dist M (L 0) \<xi> \<le> ito_L2_dist M (Y 0) (L 0)"
        using ito_L2_dist_triangle[OF L0 Y0, of "\<xi>"] ito_L2_dist_commute[of M "L 0" "Y 0"] by linarith
      also have "\<dots> \<le> ito_S2_dist T Y L" by (rule ito_S2_slice_dist_le[OF t Y(1) L(1)])
      also have "\<dots> < ito_L2_dist M (L 0) \<xi>"
        using lt unfolding Y(2) L(2) ito_S2_class_dist_eq[OF T Y(1) L(1)] .
      finally show False by simp
    qed
    show "B \<in> ito_S2_initial_space T \<xi>"
      unfolding L(2) ito_S2_initial_class_iff[OF T L(1) xi] using z ito_L2_dist_zero_iff[OF L0 xi] by blast
  qed
qed

end

end


context ito_horizon
begin

lemma ito_integral_process_S2:
  assumes H: "H \<in> ito_L2_space bracket_energy"
    and Y: "adapted F Y borel" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  shows "Y \<in> ito_S2_space T"
    and "(ito_S2_norm T Y)^2 \<le> 4 * integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
proof -
  obtain D where D: "D \<in> ito_L2_space M" "AE w in M. D w = (SUP t\<in>{0..T}. \<bar>Y t w\<bar>)"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
    by (rule ito_integral_process_maximal[OF H Y]) blast
  have ad: "adapted_on {0..T} F Y borel" using Y(1) unfolding adapted_def by (rule adapted_on_mono) auto
  have T_in: "T \<in> {0..T}" using horizon_nonnegative by simp
  have ae: "AE w in M. (D w)^2 = (ito_S2_sup T Y w)^2"
    using D(2) ito_S2_sup_eq_SUP_AE[OF Y(4)] by eventually_elim (auto dest: bspec[OF _ T_in])
  have m [measurable]: "ito_S2_sup T Y \<in> borel_measurable M" by (rule ito_S2_sup_measurable[OF T_in ad])
  have i: "integrable M (\<lambda>w. (D w)^2)" using D(1) by (simp add: ito_L2_space_iff)
  have "integrable M (\<lambda>w. (ito_S2_sup T Y w)^2)"
    by (rule integrable_cong_AE_imp[OF i _ ae]) measurable
  then show S: "Y \<in> ito_S2_space T"
    by (intro ito_S2_spaceI[OF ad Y(4)]) (simp add: ito_L2_space_iff m)
  have eq: "expectation (\<lambda>w. (D w)^2) = expectation (\<lambda>w. (ito_S2_sup T Y w)^2)"
    by (rule integral_cong_AE[OF borel_measurable_integrable[OF i] _ ae]) measurable
  show "(ito_S2_norm T Y)^2 \<le> 4 * integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
    unfolding ito_S2_norm_sq[OF horizon_nonnegative S] using D(3) unfolding eq .
qed

end

end
