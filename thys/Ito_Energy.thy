theory Ito_Energy
  imports Ito_Driver "HOL-Probability.Distribution_Functions"
begin

section \<open>Finite-horizon bracket energy\<close>

text \<open>The path kernel requires no driver or integrable bracket endpoint.\<close>

locale ito_bracket = filtered_probability_space M F
  for M :: "'a measure" and F +
  fixes A :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes A_predictable: "predictable_process M F 0 A"
    and A_paths: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
begin

text \<open>The measurable good set is chosen once, not separately for each time.
  It need not belong to the initial filtration.\<close>

definition bracket_good where
  "bracket_good = (SOME G. G \<in> sets M \<and> (AE w in M. w \<in> G) \<and>
    (\<forall>w\<in>G. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)))"

lemma bracket_good_properties:
  "bracket_good \<in> sets M \<and> (AE w in M. w \<in> bracket_good) \<and>
    (\<forall>w\<in>bracket_good. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w))"
proof -
  obtain N where good: "\<And>w. w \<in> space M - N \<Longrightarrow>
    A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    and N: "N \<in> null_sets M" by (rule AE_E3[OF A_paths]) (rule that; assumption)
  have ae: "AE w in M. w \<in> space M - N"
    using AE_not_in[OF N] AE_space by eventually_elim simp
  show ?thesis unfolding bracket_good_def
    by (rule someI[where x="space M - N"]) (intro conjI ballI good ae sets.Diff sets.top null_setsD2[OF N], assumption)
qed

lemma bracket_evaluation_measurable:
  assumes "0 \<le> t"
  shows "A t \<in> borel_measurable (F t)"
proof -
  interpret A: predictable_process M F 0 A by (rule A_predictable)
  show ?thesis by (rule A.adapted[OF assms])
qed

end

sublocale ito_driver < bracket: ito_bracket M F A
  by (intro ito_bracket.intro ito_bracket_axioms.intro filtered_probability_space_axioms A_predictable A_paths)

context ito_driver
begin

abbreviation bracket_good where "bracket_good \<equiv> bracket.bracket_good"

lemmas bracket_good_def = bracket.bracket_good_def
lemmas bracket_good_properties = bracket.bracket_good_properties

end

lemma set_lebesgue_integral_density_indicator_superset:
  fixes f :: "'a \<Rightarrow> real"
  assumes A: "E \<in> sets N" "C \<in> sets N" "E \<subseteq> C"
  shows "(LINT x:E|density N (indicator C). f x) = (LINT x:E|N. f x)"
proof -
  let ?D = "density N (indicator C)"
  have res: "restrict_space ?D E = restrict_space N E"
  proof (rule measure_eqI)
    show "sets (restrict_space ?D E) = sets (restrict_space N E)"
      by (rule sets_restrict_space_cong) simp
    fix Q assume "Q \<in> sets (restrict_space ?D E)"
    then have Q: "Q \<in> sets N" "Q \<subseteq> E"
      unfolding sets_restrict_space using A(1) by auto
    have "C \<inter> Q = Q" using A(3) Q(2) by auto
    then show "emeasure (restrict_space ?D E) Q = emeasure (restrict_space N E) Q"
      by (simp add: emeasure_restrict_space Q A(1) sets.sets_into_space emeasure_restricted[OF A(2) Q(1)])
  qed
  have D: "E \<inter> space ?D \<in> sets ?D" and N: "E \<inter> space N \<in> sets N" using A(1) by auto
  show ?thesis unfolding set_lebesgue_integral_def
    by (simp only: integral_restrict_space[OF D, symmetric] integral_restrict_space[OF N, symmetric] res)
qed

locale ito_bracket_prefix = ito_bracket M F A
  for M :: "'a measure" and F A +
  fixes T :: real
  assumes horizon_nonnegative: "0 \<le> T"
begin

definition bracket_clock where
  "bracket_clock w t = (if w \<in> bracket_good then A (max 0 (min T t)) w else 0)"

definition bracket_kernel where
  "bracket_kernel w = density (interval_measure (bracket_clock w)) (indicator {0<..T})"

lemma bracket_clock_zero [simp]: "bracket_clock w 0 = 0"
  using bracket_good_properties horizon_nonnegative by (auto simp: bracket_clock_def)

lemma bracket_clock_mono: "s \<le> t \<Longrightarrow> bracket_clock w s \<le> bracket_clock w t"
  using bracket_good_properties unfolding bracket_clock_def by (auto intro: min.mono max.mono)

lemma continuous_bracket_clock: "continuous_on UNIV (bracket_clock w)"
proof (cases "w \<in> bracket_good")
  case True
  then have "continuous_on {0..} (\<lambda>t. A t w)" using bracket_good_properties by blast
  then have "continuous_on UNIV (\<lambda>t. A (max 0 (min T t)) w)"
    by (rule continuous_on_compose2) (intro continuous_intros, auto)
  with True show ?thesis by (simp add: bracket_clock_def[abs_def])
qed (simp add: bracket_clock_def[abs_def])

lemma measurable_bracket_clock [measurable]: "(\<lambda>w. bracket_clock w t) \<in> borel_measurable M"
proof -
  have [measurable]: "A (max 0 (min T t)) \<in> borel_measurable M"
    by (rule measurable_F_imp_M[OF bracket_evaluation_measurable]) simp
  have [measurable]: "bracket_good \<in> sets M" using bracket_good_properties by blast
  show ?thesis unfolding bracket_clock_def by measurable
qed

lemma sets_bracket_kernel [simp, measurable_cong]: "sets (bracket_kernel w) = sets borel"
  by (simp add: bracket_kernel_def)

lemma space_bracket_kernel [simp]: "space (bracket_kernel w) = UNIV"
  by (simp add: bracket_kernel_def)

lemma bracket_kernel_Ioc:
  "emeasure (bracket_kernel w) {s<..t} =
    (if max 0 s \<le> min T t then ennreal (bracket_clock w (min T t) - bracket_clock w (max 0 s)) else 0)"
proof -
  have right: "\<And>a. continuous (at_right a) (bracket_clock w)"
    using continuous_bracket_clock[of w]
    by (auto intro: continuous_within_subset simp: continuous_on_eq_continuous_within)
  show ?thesis by (simp add: bracket_kernel_def emeasure_restricted Int_greaterThanAtMost
    emeasure_interval_measure_Ioc_eq[OF bracket_clock_mono right])
qed

lemma bracket_kernel_total:
  "emeasure (bracket_kernel w) UNIV = ennreal (bracket_clock w T)"
proof -
  have "emeasure (bracket_kernel w) UNIV = emeasure (bracket_kernel w) {0<..T}"
    by (simp add: bracket_kernel_def emeasure_restricted)
  thus ?thesis by (simp add: bracket_kernel_Ioc horizon_nonnegative)
qed

lemma bracket_kernel_exceptional:
  assumes "w \<notin> bracket_good"
  shows "emeasure (bracket_kernel w) B = 0"
  using emeasure_space[of "bracket_kernel w" B] assms by (simp add: bracket_kernel_total bracket_clock_def)

lemma bracket_kernel_outside_horizon:
  assumes "B \<in> sets borel" "{0<..T} \<inter> B = {}"
  shows "emeasure (bracket_kernel w) B = 0"
  by (simp add: bracket_kernel_def emeasure_restricted assms)

lemma finite_bracket_kernel: "finite_measure (bracket_kernel w)"
  by (rule finite_measureI) (simp add: bracket_kernel_total)

lemma AE_bracket_kernel_horizon: "AE t in bracket_kernel w. t \<in> {0<..T}"
proof -
  have "UNIV - {0<..T} \<in> null_sets (bracket_kernel w)"
    by (simp add: null_sets_def bracket_kernel_outside_horizon)
  from AE_not_in[OF this] show ?thesis by eventually_elim simp
qed

lemma bracket_kernel_atomless: "emeasure (bracket_kernel w) {x} = 0"
proof -
  have z: "emeasure (interval_measure (bracket_clock w)) {x} = 0"
    using emeasure_interval_measure_Icc[where F="bracket_clock w" and a=x and b=x]
      bracket_clock_mono continuous_bracket_clock by simp
  have "{0<..T} \<inter> {x} = (if x \<in> {0<..T} then {x} else {})" by auto
  then show ?thesis unfolding bracket_kernel_def
    by (subst emeasure_restricted) (simp_all add: z)
qed

lemma bracket_kernel_restrict_prefix:
  assumes S: "0 \<le> S" "S \<le> T"
  shows "ito_bracket_prefix.bracket_kernel M A S w = density (bracket_kernel w) (indicator {..S})"
proof -
  interpret S: ito_bracket_prefix M F A S
    by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro ito_bracket_axioms S(1))
  let ?G = "range (\<lambda>(s,t). {s<..t::real})"
  let ?N = "density (bracket_kernel w) (indicator {..S})"
  show ?thesis
  proof (rule measure_eqI_generator_eq[where E="?G" and \<Omega>=UNIV and A="\<lambda>n. {-real n<..real n}"])
    show "Int_stable ?G" by (auto simp: Int_stable_def Int_greaterThanAtMost)
    show "?G \<subseteq> Pow UNIV" by simp
    show "sets (S.bracket_kernel w) = sigma_sets UNIV ?G" "sets ?N = sigma_sets UNIV ?G"
      by (simp_all add: borel_sigma_sets_Ioc sets_measure_of)
    show "range (\<lambda>n. {-real n<..real n}) \<subseteq> ?G" by auto
    show "(\<Union>n. {-real n<..real n}) = UNIV" by (rule UN_Ioc_eq_UNIV)
    show "emeasure (S.bracket_kernel w) {-real n<..real n} \<noteq> \<infinity>" for n
      using finite_measure.emeasure_finite[OF S.finite_bracket_kernel[of w], of "{-real n<..real n}"] by simp
    fix I assume "I \<in> ?G"
    then obtain s t where I: "I = {s<..t}" by auto
    have cut: "{..S} \<inter> I = {s<..min S t}" unfolding I by auto
    have "emeasure ?N I = emeasure (bracket_kernel w) {s<..min S t}"
      using cut by (subst emeasure_restricted) (simp_all add: I)
    also have "\<dots> = emeasure (S.bracket_kernel w) I"
    proof -
      have cutT: "min T (min S t) = min S t" using S by (simp add: min.absorb2)
      have same: "bracket_clock w u = S.bracket_clock w u" if "0 \<le> u" "u \<le> S" for u
        using that order_trans[OF that(2) S(2)]
        by (simp add: bracket_clock_def S.bracket_clock_def min.absorb2)
      have same_clips: "bracket_clock w (min S t) = S.bracket_clock w (min S t)"
        "bracket_clock w (max 0 s) = S.bracket_clock w (max 0 s)" if "max 0 s \<le> min S t"
        by (intro same; use that in auto)+
      show ?thesis unfolding I bracket_kernel_Ioc S.bracket_kernel_Ioc cutT
        by (cases "max 0 s \<le> min S t") (simp_all only: if_True if_False same_clips)
    qed
    finally show "emeasure (S.bracket_kernel w) I = emeasure ?N I" by (rule sym)
  qed
qed

subsection \<open>Raw versions of path integrals on a prefix\<close>

text \<open>The good set is used only for almost-sure comparison. The versions
  are built in the raw past sigma-algebra without testing that set.\<close>

context
begin

private lemma bracket_past_version_suminf:
  fixes g :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes "\<And>n. \<exists>f\<in>borel_measurable (F T). AE w in M. f w = g n w"
  shows "\<exists>f\<in>borel_measurable (F T). AE w in M. f w = (\<Sum>n. g n w)"
proof -
  obtain f where f: "\<And>n. f n \<in> borel_measurable (F T)" "\<And>n. AE w in M. f n w = g n w"
    using choice[of "\<lambda>n u. u \<in> borel_measurable (F T) \<and> (AE w in M. u w = g n w)"] assms by blast
  have "(\<lambda>w. \<Sum>n. f n w) \<in> borel_measurable (F T)" using f(1) by measurable
  moreover have "AE w in M. (\<Sum>n. f n w) = (\<Sum>n. g n w)"
  proof -
    have "AE w in M. \<forall>n. f n w = g n w" unfolding AE_all_countable by (intro allI f(2))
    then show ?thesis by eventually_elim simp
  qed
  ultimately show ?thesis by (intro bexI[of _ "\<lambda>w. \<Sum>n. f n w"]) assumption+
qed

private lemma bracket_kernel_past_total:
  "AE w in M. emeasure (bracket_kernel w) UNIV = ennreal (A T w)"
  using bracket_good_properties[THEN conjunct2, THEN conjunct1]
  by eventually_elim (simp add: bracket_kernel_total bracket_clock_def horizon_nonnegative)

lemma bracket_kernel_past_version:
  assumes "B \<in> sets borel"
  shows "\<exists>f\<in>borel_measurable (F T). AE w in M. f w = emeasure (bracket_kernel w) B"
proof -
  let ?G = "range (\<lambda>(s,t). {s<..t::real})"
  have gen: "sigma_sets UNIV ?G = sets borel" by (subst borel_sigma_sets_Ioc) simp
  have [measurable]: "A u \<in> borel_measurable (F T)" if "0 \<le> u" "u \<le> T" for u
    by (rule measurable_F_mono[OF that(2) bracket_evaluation_measurable[OF that(1)]])
  have "Int_stable ?G" by (auto simp: Int_stable_def Int_greaterThanAtMost)
  moreover have "?G \<subseteq> Pow UNIV" by simp
  moreover have "B \<in> sigma_sets UNIV ?G" using assms gen by simp
  ultimately show ?thesis
  proof (induction rule: sigma_sets_induct_disjoint)
    case (basic B)
    then obtain s t where B: "B = {s<..t}" by auto
    show ?case
    proof (cases "max 0 s \<le> min T t")
      case True
      let ?f = "\<lambda>w. ennreal (A (min T t) w - A (max 0 s) w)"
      have bounds: "0 \<le> min T t" "max 0 s \<le> T" using True by auto
      have meas: "?f \<in> borel_measurable (F T)" using bounds by (measurable; simp)
      have "AE w in M. ?f w = emeasure (bracket_kernel w) B"
        using bracket_good_properties[THEN conjunct2, THEN conjunct1]
        by eventually_elim (use True in \<open>auto simp: B bracket_kernel_Ioc bracket_clock_def min.absorb2 max.absorb2\<close>)
      with meas show ?thesis by (intro bexI[of _ ?f]) assumption+
    next
      case False
      show ?thesis by (intro bexI[of _ "\<lambda>_. 0"]) (simp_all only: B bracket_kernel_Ioc False if_False simp_thms, simp_all)
    qed
  next
    case (compl B)
    then obtain f where f: "f \<in> borel_measurable (F T)" "AE w in M. f w = emeasure (bracket_kernel w) B" by blast
    have eq: "emeasure (bracket_kernel w) (UNIV - B) =
      emeasure (bracket_kernel w) UNIV - emeasure (bracket_kernel w) B" for w
      using compl.hyps(1) emeasure_compl[of B "bracket_kernel w"]
        finite_measure.emeasure_finite[OF finite_bracket_kernel[of w], of B] by (simp add: gen)
    have "AE w in M. ennreal (A T w) - f w = emeasure (bracket_kernel w) (UNIV - B)"
      using f(2) bracket_kernel_past_total by eventually_elim (simp add: eq)
    moreover have "(\<lambda>w. ennreal (A T w) - f w) \<in> borel_measurable (F T)"
      using f(1) horizon_nonnegative by measurable
    ultimately show ?case by (intro bexI[of _ "\<lambda>w. ennreal (A T w) - f w"]) assumption+
  next
    case (union f)
    have eq: "emeasure (bracket_kernel w) (\<Union>i. f i) = (\<Sum>i. emeasure (bracket_kernel w) (f i))" for w
      by (rule suminf_emeasure[symmetric]) (use union.hyps in \<open>simp_all add: gen\<close>)
    show ?case unfolding eq by (rule bracket_past_version_suminf, rule union.IH)
  qed (intro bexI[of _ "\<lambda>_. 0"], simp_all)
qed

lemma bracket_section_past_version:
  assumes "Q \<in> sets (borel \<Otimes>\<^sub>M F T)"
  shows "\<exists>f\<in>borel_measurable (F T).
    AE w in M. f w = emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)"
  using Int_stable_pair_measure_generator pair_measure_closed assms unfolding sets_pair_measure
proof (induction rule: sigma_sets_induct_disjoint)
  case (basic Q)
  then obtain C B where CB: "C \<in> sets borel" "B \<in> sets (F T)" "Q = C \<times> B" by blast
  obtain f where f: "f \<in> borel_measurable (F T)" "AE w in M. f w = emeasure (bracket_kernel w) C"
    using bracket_kernel_past_version[OF CB(1)] by blast
  have sec: "(\<lambda>t. (t,w)) -` Q = (if w \<in> B then C else {})" for w using CB by auto
  show ?case
    by (intro bexI[of _ "\<lambda>w. if w \<in> B then f w else 0"] measurable_If_set f(1))
      (use f(2) in \<open>eventually_elim; simp add: sec\<close>, simp_all add: CB(2))
next
  case (compl Q)
  have Q: "Q \<in> sets (borel \<Otimes>\<^sub>M F T)" using compl.hyps(1) by (simp add: sets_pair_measure)
  obtain f where f: "f \<in> borel_measurable (F T)"
    "AE w in M. f w = emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)" using compl.IH by blast
  have eq: "emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ((space borel \<times> space (F T)) - Q)) =
    emeasure (bracket_kernel w) UNIV - emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)"
    if "w \<in> space M" for w
    using that emeasure_compl[of "(\<lambda>t. (t,w)) -` Q" "bracket_kernel w"] sets_Pair2[OF Q, of w]
      finite_measure.emeasure_finite[OF finite_bracket_kernel[of w]]
    by (simp add: space_F vimage_Diff)
  have "AE w in M. ennreal (A T w) - f w =
    emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ((space borel \<times> space (F T)) - Q))"
    using f(2) bracket_kernel_past_total AE_space by eventually_elim (simp only: eq)
  moreover have "(\<lambda>w. ennreal (A T w) - f w) \<in> borel_measurable (F T)"
    using f(1) bracket_evaluation_measurable[OF horizon_nonnegative] by measurable
  ultimately show ?case by (intro bexI[of _ "\<lambda>w. ennreal (A T w) - f w"]) assumption+
next
  case (union f)
  have fi: "f i \<in> sets (borel \<Otimes>\<^sub>M F T)" for i
    using union.hyps(2) unfolding sets_pair_measure by auto
  have eq: "emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` (\<Union>i. f i)) =
      (\<Sum>i. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` f i))" if "w \<in> space M" for w
    unfolding vimage_UN by (rule suminf_emeasure[symmetric])
      (use union.hyps that in \<open>auto simp: space_F intro: disjoint_family_on_vimageI sets_Pair2[OF fi]\<close>)
  let ?g = "\<lambda>i w. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` f i)"
  obtain k where k: "k \<in> borel_measurable (F T)" "AE w in M. k w = (\<Sum>i. ?g i w)"
    using bracket_past_version_suminf[where g="?g", OF union.IH] by (elim bexE) (rule that; assumption)
  have "AE w in M. k w = emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` (\<Union>i. f i))"
    using k(2) AE_space by eventually_elim (simp add: eq)
  with k(1) show ?case by (intro bexI[of _ k]) assumption+
qed (intro bexI[of _ "\<lambda>_. 0"], simp_all)

lemma bracket_path_integral_past_version:
  fixes J :: "real \<times> 'a \<Rightarrow> ennreal"
  assumes "J \<in> borel_measurable (borel \<Otimes>\<^sub>M F T)"
  shows "\<exists>f\<in>borel_measurable (F T). AE w in M. f w = (\<integral>\<^sup>+t. J (t,w) \<partial>bracket_kernel w)"
proof -
  have slice: "(\<lambda>t. j (t,w)) \<in> borel_measurable (bracket_kernel w)"
    if "j \<in> borel_measurable (borel \<Otimes>\<^sub>M F T)" "w \<in> space M" for j w
    using that(1) measurable_Pair2'[of w "F T" borel] that(2)
    by (auto simp: space_F cong: measurable_cong_sets intro: measurable_compose)
  from assms show ?thesis
  proof induction
    case (cong f g)
    have eq: "(\<integral>\<^sup>+t. f (t,w) \<partial>bracket_kernel w) = (\<integral>\<^sup>+t. g (t,w) \<partial>bracket_kernel w)"
      if "w \<in> space M" for w
      by (intro nn_integral_cong cong.hyps) (use that in \<open>simp add: space_pair_measure space_F\<close>)
    obtain k where k: "k \<in> borel_measurable (F T)"
      "AE w in M. k w = (\<integral>\<^sup>+t. g (t,w) \<partial>bracket_kernel w)"
      using cong.IH by (elim bexE) (rule that; assumption)
    have "AE w in M. k w = (\<integral>\<^sup>+t. f (t,w) \<partial>bracket_kernel w)"
      using k(2) AE_space by eventually_elim (simp add: eq)
    with k(1) show ?case by (intro bexI[of _ k]) assumption+
  next
    case (set Q)
    have eq: "(\<integral>\<^sup>+t. indicator Q (t,w) \<partial>bracket_kernel w) =
        emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)" if "w \<in> space M" for w
      by (subst nn_integral_cong[where v="indicator ((\<lambda>t. (t,w)) -` Q)"])
        (simp add: indicator_def, rule nn_integral_indicator, use sets_Pair2[OF set, of w] that in \<open>simp add: space_F\<close>)
    obtain k where k: "k \<in> borel_measurable (F T)"
      "AE w in M. k w = emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)"
      using bracket_section_past_version[OF set] by (elim bexE) (rule that; assumption)
    have "AE w in M. k w = (\<integral>\<^sup>+t. indicator Q (t,w) \<partial>bracket_kernel w)"
      using k(2) AE_space by eventually_elim (simp add: eq)
    with k(1) show ?case by (intro bexI[of _ k]) assumption+
  next
    case (mult u c)
    obtain k where k: "k \<in> borel_measurable (F T)"
      "AE w in M. k w = (\<integral>\<^sup>+t. u (t,w) \<partial>bracket_kernel w)" using mult.IH by (elim bexE) (rule that; assumption)
    have "AE w in M. c * k w = (\<integral>\<^sup>+t. c * u (t,w) \<partial>bracket_kernel w)"
      using k(2) AE_space
      by eventually_elim (simp add: nn_integral_cmult slice mult.hyps)
    moreover have "(\<lambda>w. c * k w) \<in> borel_measurable (F T)" using k(1) by measurable
    ultimately show ?case by (intro bexI[of _ "\<lambda>w. c * k w"]) assumption+
  next
    case (add u v)
    obtain k l where kl: "k \<in> borel_measurable (F T)" "l \<in> borel_measurable (F T)"
      "AE w in M. k w = (\<integral>\<^sup>+t. u (t,w) \<partial>bracket_kernel w)"
      "AE w in M. l w = (\<integral>\<^sup>+t. v (t,w) \<partial>bracket_kernel w)"
      using add.IH by (elim bexE) (rule that; assumption)
    have "AE w in M. l w + k w = (\<integral>\<^sup>+t. v (t,w) + u (t,w) \<partial>bracket_kernel w)"
      using kl(3,4) AE_space
      by eventually_elim (simp add: nn_integral_add slice add.hyps)
    moreover have "(\<lambda>w. l w + k w) \<in> borel_measurable (F T)" using kl(1,2) by measurable
    ultimately show ?case by (intro bexI[of _ "\<lambda>w. l w + k w"]) assumption+
  next
    case (seq U)
    let ?g = "\<lambda>n w. \<integral>\<^sup>+t. U n (t,w) \<partial>bracket_kernel w"
    obtain k where k: "\<And>n. k n \<in> borel_measurable (F T)" "\<And>n. AE w in M. k n w = ?g n w"
      using choice[of "\<lambda>n v. v \<in> borel_measurable (F T) \<and> (AE w in M. v w = ?g n w)"] seq.IH by blast
    have ae: "AE w in M. \<forall>n. k n w = ?g n w" unfolding AE_all_countable by (intro allI k(2))
    have sup_fun: "Sup (range U) = (\<lambda>x. SUP n. U n x)" by (rule ext) (simp add: image_comp)
    have "AE w in M. (SUP n. k n w) = (\<integral>\<^sup>+t. Sup (range U) (t,w) \<partial>bracket_kernel w)"
      using ae AE_space
    proof eventually_elim
      fix w assume w: "w \<in> space M" and k: "\<forall>n. k n w = ?g n w"
      have inc: "incseq (\<lambda>n t. U n (t,w))" using seq.hyps(3) unfolding incseq_def le_fun_def by blast
      have meas: "(\<lambda>t. U n (t,w)) \<in> borel_measurable (bracket_kernel w)" for n
        by (rule slice[OF seq.hyps(1) w])
      show "(SUP n. k n w) = (\<integral>\<^sup>+t. Sup (range U) (t,w) \<partial>bracket_kernel w)"
        unfolding sup_fun nn_integral_monotone_convergence_SUP[OF inc meas] using k by simp
    qed
    moreover have "(\<lambda>w. SUP n. k n w) \<in> borel_measurable (F T)" using k(1) by measurable
    ultimately show ?case by (intro bexI[of _ "\<lambda>w. SUP n. k n w"]) assumption+
  qed
qed

end
end

subsection \<open>Pathwise locally finite energy\<close>

context ito_bracket
begin

definition ito_path_energy where
  "ito_path_energy H t w = (\<integral>\<^sup>+s. ennreal ((H s w)^2) \<partial>ito_bracket_prefix.bracket_kernel M A t w)"

lemma predictable_clamped_slice:
  fixes H :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes H: "predictable_process M F 0 H" and T: "0 \<le> T" and w: "w \<in> space M"
  shows "(\<lambda>t. H (max 0 (min T t)) w) \<in> borel_measurable borel"
proof -
  interpret H: predictable_process M F 0 H by (rule H)
  have clamp: "(\<lambda>t. max 0 (min T t)) \<in> measurable borel (restrict_space borel {0..T})"
    by (intro measurable_restrict_space2 borel_measurable_continuous_onI continuous_intros) (use T in auto)
  have pair: "(\<lambda>t. (max 0 (min T t), w)) \<in> measurable borel (restrict_space borel {0..T} \<Otimes>\<^sub>M F T)"
    by (intro measurable_Pair clamp) (simp_all add: w space_F)
  from measurable_compose[OF pair H.progressive[OF T]] show ?thesis by (simp only: case_prod_conv)
qed

context
begin

private lemma predictable_clamped_square_measurable:
  fixes H :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes H: "predictable_process M F 0 H" and T: "0 \<le> T"
  shows "(\<lambda>z. ennreal ((H (max 0 (min T (fst z))) (snd z))^2)) \<in> borel_measurable (borel \<Otimes>\<^sub>M F T)"
proof -
  interpret H: predictable_process M F 0 H by (rule H)
  have clamp: "(\<lambda>t. max 0 (min T t)) \<in> measurable borel (restrict_space borel {0..T})"
    by (intro measurable_restrict_space2 borel_measurable_continuous_onI continuous_intros) (use T in auto)
  have f: "(\<lambda>z. (max 0 (min T (fst z)), snd z)) \<in>
       measurable (borel \<Otimes>\<^sub>M F T) (restrict_space borel {0..T} \<Otimes>\<^sub>M F T)"
    by (intro measurable_Pair measurable_compose[OF measurable_fst clamp]) simp_all
  from measurable_compose[OF f H.progressive[OF T]]
  show ?thesis by (simp only: case_prod_conv, intro measurable_compose[OF _ measurable_ennreal] borel_measurable_power)
qed

lemma path_energy_past_version:
  assumes H: "predictable_process M F 0 H" and T: "0 \<le> T"
  shows "\<exists>k\<in>borel_measurable (F T). AE w in M. k w = ito_path_energy H T w"
proof -
  interpret T: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro ito_bracket_axioms T)
  let ?f = "\<lambda>z. ennreal ((H (max 0 (min T (fst z))) (snd z))^2)"
  have eq: "(\<integral>\<^sup>+s. ?f (s,w) \<partial>T.bracket_kernel w) = ito_path_energy H T w" for w
    unfolding ito_path_energy_def
  proof (rule nn_integral_cong_AE)
    from T.AE_bracket_kernel_horizon show "AE s in T.bracket_kernel w. ?f (s,w) = ennreal ((H s w)^2)"
      by eventually_elim (auto simp: min.absorb2 max.absorb2)
  qed
  show ?thesis using T.bracket_path_integral_past_version[OF predictable_clamped_square_measurable[OF H T]]
    by (simp only: eq)
qed

lemma ito_path_energy_zero [simp]: "ito_path_energy H 0 w = 0"
proof -
  interpret Z: ito_bracket_prefix M F A 0
    by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro ito_bracket_axioms order_refl)
  have "UNIV \<in> null_sets (Z.bracket_kernel w)" by (simp add: null_sets_def Z.bracket_kernel_total)
  then show ?thesis using nn_integral_null_set[of UNIV "Z.bracket_kernel w" "\<lambda>s. ennreal ((H s w)^2)"]
    by (simp add: ito_path_energy_def)
qed

text \<open>On a compact time interval the energy is the cumulative mass of one
  atomless measure, whether or not its total mass is finite.\<close>

private lemma path_energy_prefix_measure:
  assumes H: "predictable_process M F 0 H" and T: "0 \<le> T" and w: "w \<in> space M"
  obtains N where "sets N = sets borel" "\<And>x. emeasure N {x} = 0"
    "\<And>s. s \<in> {0..T} \<Longrightarrow> ito_path_energy H s w = emeasure N {..s}"
    "emeasure N UNIV = ito_path_energy H T w"
    "N = density (ito_bracket_prefix.bracket_kernel M A T w)
      (\<lambda>t. ennreal ((H (max 0 (min T t)) w)^2))"
proof -
  interpret T: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro ito_bracket_axioms T)
  let ?g = "\<lambda>t. ennreal ((H (max 0 (min T t)) w)^2)"
  let ?N = "density (T.bracket_kernel w) ?g"
  have meas: "?g \<in> borel_measurable (T.bracket_kernel w)"
    by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
      (use predictable_clamped_slice[OF H T w] in \<open>simp cong: measurable_cong_sets\<close>)
  have point: "emeasure ?N {x} = 0" for x
  proof -
    have z: "{x} \<in> null_sets (T.bracket_kernel w)" by (simp add: null_sets_def T.bracket_kernel_atomless)
    show ?thesis by (subst emeasure_density[OF meas]) (simp, rule nn_integral_null_set[OF z])
  qed
  have pref: "ito_path_energy H s w = emeasure ?N {..s}" if s: "s \<in> {0..T}" for s
  proof -
    interpret S: ito_bracket_prefix M F A s
      by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro ito_bracket_axioms) (use s in simp)
    have "ito_path_energy H s w = (\<integral>\<^sup>+t. ?g t \<partial>S.bracket_kernel w)"
      unfolding ito_path_energy_def
    proof (rule nn_integral_cong_AE)
      from S.AE_bracket_kernel_horizon show "AE t in S.bracket_kernel w. ennreal ((H t w)^2) = ?g t"
        by eventually_elim (use s in \<open>auto simp: min.absorb2 max.absorb2 intro: order_trans\<close>)
    qed
    also have "\<dots> = emeasure ?N {..s}"
    proof -
      have s': "0 \<le> s" "s \<le> T" using s by simp_all
      have ind: "(indicator {..s} :: real \<Rightarrow> ennreal) \<in> borel_measurable (T.bracket_kernel w)"
        by measurable
      show ?thesis unfolding T.bracket_kernel_restrict_prefix[OF s', of w]
        by (subst nn_integral_density[OF ind meas], subst emeasure_density[OF meas]) (simp_all add: mult.commute)
    qed
    finally show ?thesis .
  qed
  have "emeasure ?N UNIV = emeasure ?N {..T}"
    by (subst (1 2) emeasure_density[OF meas], simp_all, rule nn_integral_cong_AE)
      (use T.AE_bracket_kernel_horizon in \<open>eventually_elim; simp add: indicator_def\<close>)
  then show thesis by (intro that[OF _ point pref]) (simp_all add: pref T)
qed

lemma path_energy_prefix_regular:
  assumes H: "predictable_process M F 0 H" and T: "0 \<le> T" and w: "w \<in> space M"
    and fin: "ito_path_energy H T w < top"
  shows "\<And>s. s \<in> {0..T} \<Longrightarrow> ito_path_energy H s w < top"
    "\<And>s t. s \<in> {0..T} \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> s \<le> t \<Longrightarrow>
       enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
    "continuous_on {0..T} (\<lambda>t. enn2real (ito_path_energy H t w))"
proof -
  obtain N where N: "sets N = sets borel" "\<And>x. emeasure N {x} = 0"
    "\<And>s. s \<in> {0..T} \<Longrightarrow> ito_path_energy H s w = emeasure N {..s}"
    "emeasure N UNIV = ito_path_energy H T w"
    by (rule path_energy_prefix_measure[OF H T w]) blast
  have "space N = UNIV" using sets_eq_imp_space_eq[OF N(1)] by simp
  interpret N: finite_borel_measure N
    using fin by (intro finite_borel_measure.intro finite_borel_measure_axioms.intro finite_measureI N(1))
      (simp add: \<open>space N = UNIV\<close> N(4) less_top)
  show finite: "ito_path_energy H s w < top" if "s \<in> {0..T}" for s
    unfolding N(3)[OF that] by (rule less_top[THEN iffD1], rule N.emeasure_finite)
  show "enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
    if "s \<in> {0..T}" "t \<in> {0..T}" "s \<le> t" for s t
    by (rule enn2real_mono[OF _ finite[OF that(2)]], unfold N(3)[OF that(1)] N(3)[OF that(2)], rule emeasure_mono)
      (use that N(1) in auto)
  have cont: "continuous_on UNIV (cdf N)"
    using N(2) by (simp add: continuous_on_eq_continuous_at N.isCont_cdf measure_def)
  have eq: "cdf N t = enn2real (ito_path_energy H t w)" if "t \<in> {0..T}" for t
    by (simp add: N(3)[OF that] cdf_def measure_def)
  have "continuous_on {0..T} (cdf N)" by (rule continuous_on_subset[OF cont]) simp
  then show "continuous_on {0..T} (\<lambda>t. enn2real (ito_path_energy H t w))"
    by (simp only: continuous_on_cong[where s="{0..T}" and t="{0..T}"
          and f="cdf N" and g="\<lambda>t. enn2real (ito_path_energy H t w)", OF refl eq, symmetric])
qed

text \<open>The accumulated path energy identifies the entire path measure,
  not just its mass at the terminal time. The density is clamped only to
  give a Borel representative off the support \<open>(0,T]\<close>.\<close>
lemma path_energy_bracket_kernel:
  assumes H: "predictable_process M F 0 H" and T: "0 \<le> T" and w: "w \<in> space M"
    and K: "ito_bracket M F K" and good: "w \<in> ito_bracket.bracket_good M K"
    and eq: "\<And>s. s \<in> {0..T} \<Longrightarrow> ito_path_energy H s w < top"
      "\<And>s. s \<in> {0..T} \<Longrightarrow> K s w = enn2real (ito_path_energy H s w)"
  shows "ito_bracket_prefix.bracket_kernel M K T w = density (ito_bracket_prefix.bracket_kernel M A T w)
    (\<lambda>t. ennreal ((H (max 0 (min T t)) w)^2))"
proof -
  interpret A: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  interpret K: ito_bracket_prefix M F K T
    by (intro ito_bracket_prefix.intro[OF K] ito_bracket_prefix_axioms.intro T)
  let ?g = "\<lambda>t. ennreal ((H (max 0 (min T t)) w)^2)"
  obtain N where N: "sets N = sets borel"
    "\<And>s. s \<in> {0..T} \<Longrightarrow> ito_path_energy H s w = emeasure N {..s}"
    "emeasure N UNIV = ito_path_energy H T w" "N = density (A.bracket_kernel w) ?g"
    by (rule path_energy_prefix_measure[OF H T w]) blast
  have "space N = UNIV" using sets_eq_imp_space_eq[OF N(1)] by simp
  have Nfin: "finite_borel_measure N"
    by (intro finite_borel_measure.intro finite_borel_measure_axioms.intro N(1) finite_measureI)
      (use eq(1)[of T] T in \<open>simp add: \<open>space N = UNIV\<close> N(3) less_top\<close>)
  have Kfin: "finite_borel_measure (K.bracket_kernel w)"
    by (intro finite_borel_measure.intro finite_borel_measure_axioms.intro K.finite_bracket_kernel) simp
  have g: "?g \<in> borel_measurable (A.bracket_kernel w)"
    by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
      (use predictable_clamped_slice[OF H T w] in \<open>simp cong: measurable_cong_sets\<close>)
  have cdf: "emeasure (K.bracket_kernel w) {..r} = emeasure N {..r}" for r
  proof -
    let ?s = "max 0 (min T r)"
    have s: "?s \<in> {0..T}" using T by simp
    have cut: "{0<..T} \<inter> {..r} = {0<..?s}" using T by auto
    have Kmass: "emeasure (K.bracket_kernel w) {..r} = ennreal (K ?s w)"
    proof -
      have "emeasure (K.bracket_kernel w) {..r} = emeasure (K.bracket_kernel w) {0<..?s}"
        using s by (simp add: K.bracket_kernel_def emeasure_restricted cut min.absorb2)
      also have "\<dots> = ennreal (K ?s w)"
        using s good K.bracket_clock_zero[of w]
        by (simp only: K.bracket_kernel_Ioc max.idem, simp add: K.bracket_clock_def min.absorb2 max.absorb2)
      finally show ?thesis .
    qed
    have Nmass: "emeasure N {..r} = emeasure N {..?s}"
      unfolding N(4) by (subst (1 2) emeasure_density[OF g], simp_all, rule nn_integral_cong_AE)
        (use A.AE_bracket_kernel_horizon[of w] in \<open>eventually_elim, use T in \<open>auto simp: indicator_def\<close>\<close>)
    show ?thesis unfolding Kmass Nmass N(2)[OF s, symmetric] eq(2)[OF s]
      using eq(1)[OF s] by (simp add: less_top)
  qed
  have "K.bracket_kernel w = N"
    by (rule cdf_unique'[OF Kfin Nfin]) (simp add: fun_eq_iff cdf_def measure_def cdf)
  then show ?thesis unfolding N(4) .
qed

lemma path_energy_rational_versions:
  assumes H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_path_energy H (real (Suc n)) w < top"
  obtains k G where
    "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
    "G \<in> sets M" "AE w in M. w \<in> G"
    "\<And>w. w \<in> G \<Longrightarrow> w \<in> bracket_good"
    "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = ito_path_energy H q w"
    "\<And>t w. 0 \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ito_path_energy H t w < top"
    "\<And>s t w. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow>
      enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
    "\<And>w. w \<in> G \<Longrightarrow> continuous_on {0..} (\<lambda>t. enn2real (ito_path_energy H t w))"
proof -
  let ?Q = "\<rat> \<inter> {0..} :: real set"
  have "\<forall>q\<in>?Q. \<exists>u. u \<in> borel_measurable (F q) \<and> (AE w in M. u w = ito_path_energy H q w)"
    by (intro ballI, fold Bex_def, rule path_energy_past_version[OF H]) simp
  from bchoice[OF this] obtain k where k:
    "\<forall>q\<in>?Q. k q \<in> borel_measurable (F q) \<and> (AE w in M. k q w = ito_path_energy H q w)" ..
  have qm: "k q \<in> borel_measurable (F q)" and qa: "AE w in M. k q w = ito_path_energy H q w"
    if "q \<in> \<rat>" "0 \<le> q" for q using k that by auto
  have eq: "AE w in M. \<forall>q\<in>?Q. k q w = ito_path_energy H q w"
    by (rule AE_ball_countable') (auto intro: qa countable_subset[OF _ countable_rat])
  have f: "AE w in M. \<forall>n::nat. ito_path_energy H (real (Suc n)) w < top"
    unfolding AE_all_countable by (intro allI fin)
  have all: "AE w in M. w \<in> bracket_good \<and>
      (\<forall>q\<in>?Q. k q w = ito_path_energy H q w) \<and> (\<forall>n::nat. ito_path_energy H (real (Suc n)) w < top)"
    using eq f bracket_good_properties[THEN conjunct2, THEN conjunct1] by eventually_elim simp
  from AE_E3[OF all] obtain N where N: "N \<in> null_sets M" and good:
    "\<And>w. w \<in> space M - N \<Longrightarrow> w \<in> bracket_good \<and>
      (\<forall>q\<in>?Q. k q w = ito_path_energy H q w) \<and> (\<forall>n::nat. ito_path_energy H (real (Suc n)) w < top)"
    by metis
  let ?G = "space M - N"
  have G: "?G \<in> sets M" using N by auto
  have ae: "AE w in M. w \<in> ?G" using AE_space AE_not_in[OF N] by eventually_elim simp
  have reg: "s \<in> {0..real (Suc n)} \<Longrightarrow> ito_path_energy H s w < top"
    "s \<in> {0..real (Suc n)} \<Longrightarrow> t \<in> {0..real (Suc n)} \<Longrightarrow> s \<le> t \<Longrightarrow>
      enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
    "continuous_on {0..real (Suc n)} (\<lambda>t. enn2real (ito_path_energy H t w))"
    if w: "w \<in> ?G" for s t w n
  proof -
    have "ito_path_energy H (real (Suc n)) w < top" using good[OF w] by blast
    from path_energy_prefix_regular[OF H _ _ this] w
    show "s \<in> {0..real (Suc n)} \<Longrightarrow> ito_path_energy H s w < top"
      "s \<in> {0..real (Suc n)} \<Longrightarrow> t \<in> {0..real (Suc n)} \<Longrightarrow> s \<le> t \<Longrightarrow>
        enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
      "continuous_on {0..real (Suc n)} (\<lambda>t. enn2real (ito_path_energy H t w))" by simp_all
  qed
  have cover: "\<exists>n::nat. x < real (Suc n)" for x
  proof -
    obtain n :: nat where lt: "x < real n" using reals_Archimedean2[of x] by blast
    show ?thesis by (rule exI[of _ n], rule less_trans[OF lt]) simp
  qed
  show thesis
  proof (rule that[OF qm G ae])
    show "w \<in> bracket_good" if "w \<in> ?G" for w using good[OF that] by simp
    show "k q w = ito_path_energy H q w" if "q \<in> \<rat>" "0 \<le> q" "w \<in> ?G" for q w
      using that good[OF that(3)] by blast
    show "ito_path_energy H t w < top" if "0 \<le> t" "w \<in> ?G" for t w
    proof -
      from cover[of t] obtain n where "t < real (Suc n)" by blast
      then show ?thesis by (intro reg(1)[of w t n, OF that(2)]) (simp add: that(1) less_imp_le)
    qed
    show "enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
      if "0 \<le> s" "s \<le> t" "w \<in> ?G" for s t w
    proof -
      from cover[of t] obtain n where n: "t < real (Suc n)" by blast
      show ?thesis by (rule reg(2)[of w s n t, OF that(3)]) (use that n in auto)
    qed
    show "continuous_on {0..} (\<lambda>t. enn2real (ito_path_energy H t w))" if w: "w \<in> ?G" for w
    proof (rule continuous_onI)
      let ?K = "\<lambda>t. enn2real (ito_path_energy H t w)"
      fix x e :: real assume x: "x \<in> {0..}" and e: "0 < e"
      from cover[of x] obtain n where n: "x < real (Suc n)" by blast
      let ?T = "real (Suc n)"
      have "x \<in> {0..?T}" using x n by simp
      from continuous_onE[OF reg(3)[OF w, of n] this e] obtain d where d: "0 < d"
        and bound: "\<And>y. y \<in> {0..?T} \<Longrightarrow> dist y x \<le> d \<Longrightarrow> dist (?K y) (?K x) < e" by blast
      show "\<exists>d>0. \<forall>y\<in>{0..}. dist y x < d \<longrightarrow> dist (?K y) (?K x) \<le> e"
      proof (intro exI[of _ "min d (?T - x)"] conjI ballI impI)
        show "0 < min d (?T - x)" using d n by simp
        fix y assume y: "y \<in> {0..}" and dist: "dist y x < min d (?T - x)"
        have "y \<in> {0..?T}" using y dist by (auto simp: dist_real_def)
        then show "dist (?K y) (?K x) \<le> e" by (rule less_imp_le[OF bound]) (use dist in simp)
      qed
    qed
  qed
qed

end
end

locale ito_horizon = ito_driver M F X A
  for M :: "'a measure" and F X A +
  fixes T :: real
  assumes horizon_nonnegative: "0 \<le> T"

sublocale ito_horizon < prefix: ito_bracket_prefix M F A T
  by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro bracket.ito_bracket_axioms horizon_nonnegative)

context ito_horizon
begin

abbreviation bracket_clock where "bracket_clock \<equiv> prefix.bracket_clock"
abbreviation bracket_kernel where "bracket_kernel \<equiv> prefix.bracket_kernel"

lemmas bracket_clock_def = prefix.bracket_clock_def
lemmas bracket_kernel_def = prefix.bracket_kernel_def
lemmas bracket_clock_zero = prefix.bracket_clock_zero
lemmas bracket_clock_mono = prefix.bracket_clock_mono
lemmas continuous_bracket_clock = prefix.continuous_bracket_clock
lemmas measurable_bracket_clock = prefix.measurable_bracket_clock
lemmas sets_bracket_kernel = prefix.sets_bracket_kernel
lemmas space_bracket_kernel = prefix.space_bracket_kernel
lemmas bracket_kernel_Ioc = prefix.bracket_kernel_Ioc
lemmas bracket_kernel_total = prefix.bracket_kernel_total
lemmas bracket_kernel_exceptional = prefix.bracket_kernel_exceptional
lemmas bracket_kernel_outside_horizon = prefix.bracket_kernel_outside_horizon
lemmas finite_bracket_kernel = prefix.finite_bracket_kernel

lemma measurable_bracket_kernel:
  assumes "B \<in> sets borel"
  shows "(\<lambda>w. emeasure (bracket_kernel w) B) \<in> borel_measurable M"
proof -
  let ?G = "range (\<lambda>(s,t). {s<..t::real})"
  have gen: "sigma_sets UNIV ?G = sets borel"
    by (subst borel_sigma_sets_Ioc) simp
  have "Int_stable ?G" by (auto simp: Int_stable_def Int_greaterThanAtMost)
  moreover have "?G \<subseteq> Pow UNIV" by simp
  moreover have "B \<in> sigma_sets UNIV ?G" using assms gen by simp
  ultimately show ?thesis
  proof (induction rule: sigma_sets_induct_disjoint)
    case (basic B)
    then obtain s t where "B = {s<..t}" by auto
    then show ?case by (simp add: bracket_kernel_Ioc) measurable
  next
    case (compl B)
    have eq: "emeasure (bracket_kernel w) (UNIV - B) =
      ennreal (bracket_clock w T) - emeasure (bracket_kernel w) B" for w
      using emeasure_compl[of B "bracket_kernel w"] compl.hyps(1)
        finite_measure.emeasure_finite[OF finite_bracket_kernel[of w], of B] by (simp add: gen bracket_kernel_total)
    show ?case unfolding eq using compl.IH by measurable
  next
    case (union f)
    have eq: "emeasure (bracket_kernel w) (\<Union>i. f i) = (\<Sum>i. emeasure (bracket_kernel w) (f i))" for w
      by (rule suminf_emeasure[symmetric]) (use union.hyps in \<open>simp_all add: gen\<close>)
    show ?case unfolding eq using union.IH by measurable
  qed simp
qed

subsection \<open>Predictable events and their time sections\<close>

abbreviation energy_carrier where "energy_carrier \<equiv> {0<..T} \<times> space M"
abbreviation predictable_trace where "predictable_trace \<equiv> restrict_space afp.\<Sigma>\<^sub>P energy_carrier"

lemma predictable_rectangle:
  assumes "0 \<le> s" "B \<in> sets (F s)"
  shows "{s<..t} \<times> B \<in> sets afp.\<Sigma>\<^sub>P"
proof (cases "s < t")
  case True
  with assms show ?thesis unfolding afp_predictable_sigma_sets by (intro sigma_sets.Basic) blast
qed simp

lemma energy_carrier_predictable: "energy_carrier \<in> sets afp.\<Sigma>\<^sub>P"
  using predictable_rectangle[OF order_refl sets.top[of "F 0"], of T] by (simp add: space_F)

lemma predictable_in_product:
  assumes "Q \<in> sets afp.\<Sigma>\<^sub>P" shows "Q \<in> sets (borel \<Otimes>\<^sub>M M)"
  using assms unfolding afp_predictable_sigma_sets
proof induction
  case (Basic Q)
  have "\<And>s B. B \<in> sets (F s) \<Longrightarrow> B \<in> sets M" using subalgebra_F by (auto simp: subalgebra_def)
  with Basic show ?case by (auto intro!: pair_measureI)
qed (auto intro: pair_measureI)

lemma trace_in_product: "Q \<in> sets predictable_trace \<Longrightarrow> Q \<in> sets (borel \<Otimes>\<^sub>M M)"
  unfolding sets_restrict_space using predictable_in_product energy_carrier_predictable by auto

lemma measurable_bracket_section:
  assumes "Q \<in> sets (borel \<Otimes>\<^sub>M M)"
  shows "(\<lambda>w. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)) \<in> borel_measurable M"
  using Int_stable_pair_measure_generator pair_measure_closed assms unfolding sets_pair_measure
proof (induction rule: sigma_sets_induct_disjoint)
  case (basic Q)
  then obtain C B where cb: "C \<in> sets borel" "B \<in> sets M" "Q = C \<times> B" by blast
  have eq: "(\<lambda>t. (t,w)) -` Q = (if w \<in> B then C else {})" for w using cb by auto
  show ?case unfolding eq using cb measurable_bracket_kernel[OF cb(1)]
    by (simp add: if_distrib[of "emeasure (bracket_kernel _)"], intro measurable_If_set, simp_all)
next
  case (compl Q)
  have q: "Q \<in> sets (borel \<Otimes>\<^sub>M M)" using compl.hyps(1) by (simp add: sets_pair_measure)
  have eq: "emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ((space borel \<times> space M) - Q)) =
    ennreal (bracket_clock w T) - emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)" if "w \<in> space M" for w
    using that emeasure_compl[of "(\<lambda>t. (t,w)) -` Q" "bracket_kernel w"] sets_Pair2[OF q, of w]
      finite_measure.emeasure_finite[OF finite_bracket_kernel[of w]]
    by (simp add: vimage_Diff bracket_kernel_total)
  show ?case by (subst measurable_cong[OF eq]) (use compl.IH in measurable)
next
  case (union f)
  have fi: "f i \<in> sets (borel \<Otimes>\<^sub>M M)" for i
    using union.hyps(2) unfolding sets_pair_measure by auto
  have eq: "emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` (\<Union>i. f i)) =
      (\<Sum>i. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` f i))" for w
    unfolding vimage_UN by (rule suminf_emeasure[symmetric])
      (use union.hyps in \<open>auto intro: disjoint_family_on_vimageI sets_Pair2[OF fi]\<close>)
  show ?case unfolding eq using union.IH by measurable
qed simp

abbreviation horizon_kernel where
  "horizon_kernel w \<equiv> restrict_space (bracket_kernel w) {0<..T}"

lemma measurable_time_sample:
  assumes w: "w \<in> space M"
  shows "(\<lambda>t. (t,w)) \<in> measurable (horizon_kernel w) predictable_trace"
proof (rule measurableI)
  fix Q assume q: "Q \<in> sets predictable_trace"
  have "(\<lambda>t. (t,w)) -` Q \<in> sets borel" by (rule sets_Pair2[OF trace_in_product[OF q]])
  thus "(\<lambda>t. (t,w)) -` Q \<inter> space (horizon_kernel w) \<in> sets (horizon_kernel w)"
    by (simp add: sets_restrict_space_iff)
qed (use w in \<open>auto simp: space_restrict_space\<close>)

definition time_sample_kernel where
  "time_sample_kernel w = distr (horizon_kernel w) predictable_trace (\<lambda>t. (t,w))"

lemma sets_time_sample_kernel [simp, measurable_cong]: "sets (time_sample_kernel w) = sets predictable_trace"
  by (simp add: time_sample_kernel_def)

lemma space_time_sample_kernel [simp]: "space (time_sample_kernel w) = energy_carrier"
  by (simp add: time_sample_kernel_def energy_carrier_predictable)

lemma emeasure_time_sample_kernel:
  assumes q: "Q \<in> sets predictable_trace" and w: "w \<in> space M"
  shows "emeasure (time_sample_kernel w) Q = emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q)"
proof -
  have "Q \<subseteq> energy_carrier" using sets.sets_into_space[OF q] by (simp add: energy_carrier_predictable)
  hence sub: "(\<lambda>t. (t,w)) -` Q \<subseteq> {0<..T}" by auto
  thus ?thesis by (simp add: time_sample_kernel_def emeasure_distr[OF measurable_time_sample[OF w] q]
      Int_absorb2 sub emeasure_restrict_space)
qed

lemma measurable_time_sample_kernel [measurable]:
  "Q \<in> sets predictable_trace \<Longrightarrow> (\<lambda>w. emeasure (time_sample_kernel w) Q) \<in> borel_measurable M"
  by (subst measurable_cong[OF emeasure_time_sample_kernel]) (auto intro: measurable_bracket_section trace_in_product)

subsection \<open>Mixing over the sample\<close>

definition bracket_energy where
  "bracket_energy = measure_of (space predictable_trace) (sets predictable_trace)
    (\<lambda>Q. \<integral>\<^sup>+w. emeasure (time_sample_kernel w) Q \<partial>M)"

lemma sets_bracket_energy [simp, measurable_cong]: "sets bracket_energy = sets predictable_trace"
  by (simp add: bracket_energy_def)

lemma space_bracket_energy [simp]: "space bracket_energy = energy_carrier"
  using sets_eq_imp_space_eq[OF sets_bracket_energy] by (simp add: energy_carrier_predictable)

lemma bracket_energy_countably_additive:
  "countably_additive (sets predictable_trace) (\<lambda>Q. \<integral>\<^sup>+w. emeasure (time_sample_kernel w) Q \<partial>M)"
  unfolding countably_additive_def
proof safe
  fix C :: "nat \<Rightarrow> (real \<times> 'a) set"
  assume C: "range C \<subseteq> sets predictable_trace" "disjoint_family C"
  have me: "(\<lambda>w. emeasure (time_sample_kernel w) (C i)) \<in> borel_measurable M" for i
    by (rule measurable_time_sample_kernel) (use C in auto)
  show "(\<Sum>i. \<integral>\<^sup>+w. emeasure (time_sample_kernel w) (C i) \<partial>M) =
      (\<integral>\<^sup>+w. emeasure (time_sample_kernel w) (\<Union>(range C)) \<partial>M)"
    by (subst nn_integral_suminf[OF me, symmetric]) (intro nn_integral_cong suminf_emeasure, simp_all add: C)
qed

lemma emeasure_bracket_energy_mix:
  assumes "Q \<in> sets predictable_trace"
  shows "emeasure bracket_energy Q = (\<integral>\<^sup>+w. emeasure (time_sample_kernel w) Q \<partial>M)"
  unfolding bracket_energy_def by (rule emeasure_measure_of_sigma[OF sets.sigma_algebra_axioms _
    bracket_energy_countably_additive assms]) (simp add: positive_def)

lemma emeasure_bracket_energy:
  assumes q: "Q \<in> sets bracket_energy"
  shows "emeasure bracket_energy Q = (\<integral>\<^sup>+w. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` Q) \<partial>M)"
  using q by (simp add: emeasure_bracket_energy_mix cong: nn_integral_cong add: emeasure_time_sample_kernel)

lemma bracket_energy_rectangle:
  assumes s: "0 \<le> s" and st: "s \<le> t" and t: "t \<le> T" and B: "B \<in> sets (F s)"
  shows "emeasure bracket_energy ({s<..t} \<times> B) = (\<integral>\<^sup>+w\<in>B. ennreal (A t w - A s w) \<partial>M)"
proof -
  have sub: "B \<subseteq> space M" using sets.sets_into_space[OF B] by (simp add: space_F)
  have q: "{s<..t} \<times> B \<in> sets bracket_energy"
    using sub s t predictable_rectangle[OF s B, of t] energy_carrier_predictable
    by (simp only: sets_bracket_energy, subst sets_restrict_space_iff)
       (simp only: Int_absorb2[OF sets.sets_into_space[OF energy_carrier_predictable]] energy_carrier_predictable, auto)
  have ae: "AE w in M. w \<in> bracket_good" using bracket_good_properties by blast
  have sec: "(\<lambda>u. (u,w)) -` ({s<..t} \<times> B) = (if w \<in> B then {s<..t} else {})" for w by auto
  show ?thesis unfolding emeasure_bracket_energy[OF q] sec
    by (intro nn_integral_cong_AE) (use ae in \<open>eventually_elim, auto simp: bracket_kernel_Ioc
        bracket_clock_def s st t order_trans[OF s st] order_trans[OF st t] indicator_def\<close>)
qed

lemma bracket_energy_total: "emeasure bracket_energy (space bracket_energy) = ennreal (expectation (A T))"
proof -
  have top: "space M \<in> sets (F 0)" using sets.top[of "F 0"] by (simp add: space_F)
  have ae: "AE w in M. A 0 w = 0 \<and> 0 \<le> A T w" using A_paths
    by eventually_elim (metis horizon_nonnegative order_refl)
  show ?thesis unfolding space_bracket_energy bracket_energy_rectangle[OF order_refl horizon_nonnegative order_refl top]
    using nn_integral_eq_integral[OF A_integrable[OF horizon_nonnegative]] ae
    by (subst nn_integral_cong_AE[where v="\<lambda>w. ennreal (A T w)"])
       (use ae AE_space in \<open>eventually_elim, simp\<close>, auto elim: eventually_mono)
qed

lemma finite_bracket_energy: "finite_measure bracket_energy"
  by (rule finite_measureI) (subst bracket_energy_total, simp)

lemma bracket_energy_zero_horizon: "T = 0 \<Longrightarrow> emeasure bracket_energy Q = 0"
  using emeasure_space[of bracket_energy Q, unfolded space_bracket_energy] by auto

lemma time_sample_integral_mix:
  assumes "H \<in> borel_measurable predictable_trace"
  shows "(\<lambda>w. integral\<^sup>N (time_sample_kernel w) H) \<in> borel_measurable M \<and>
    integral\<^sup>N bracket_energy H = (\<integral>\<^sup>+w. integral\<^sup>N (time_sample_kernel w) H \<partial>M)"
  using assms
proof induction
  case (cong f g)
  have eq: "integral\<^sup>N (time_sample_kernel w) f = integral\<^sup>N (time_sample_kernel w) g" for w
    by (intro nn_integral_cong) (use cong.hyps in \<open>simp add: energy_carrier_predictable\<close>)
  have "integral\<^sup>N bracket_energy f = integral\<^sup>N bracket_energy g"
    by (intro nn_integral_cong) (use cong.hyps in \<open>simp add: energy_carrier_predictable\<close>)
  with eq cong show ?case by simp
next
  case (set Q)
  then show ?case by (simp add: measurable_time_sample_kernel emeasure_bracket_energy_mix)
next
  case (mult u c)
  then show ?case by (auto simp: nn_integral_cmult cong: measurable_cong_sets intro!: borel_measurable_times)
next
  case (add u v)
  then show ?case by (auto simp: nn_integral_add cong: measurable_cong_sets intro!: borel_measurable_add)
next
  case (seq U)
  have inc: "incseq (\<lambda>i w. integral\<^sup>N (time_sample_kernel w) (U i))"
    using seq.hyps by (auto simp: incseq_def le_fun_def intro!: nn_integral_mono)
  have sup_fun: "Sup (range U) = (\<lambda>x. SUP i. U i x)" by (rule ext) (simp add: image_comp)
  have me: "(\<lambda>w. integral\<^sup>N (time_sample_kernel w) (U i)) \<in> borel_measurable M" for i
    using seq.IH[of i] by blast
  show ?case unfolding sup_fun using seq.hyps(1,3) seq.IH[THEN conjunct2]
    by (simp add: nn_integral_monotone_convergence_SUP[OF inc me]
      nn_integral_monotone_convergence_SUP[of U] cong: measurable_cong_sets) (use me in measurable)
qed

lemma time_sample_nn_integral:
  assumes H: "H \<in> borel_measurable bracket_energy" and w: "w \<in> space M"
  shows "integral\<^sup>N (time_sample_kernel w) H = (\<integral>\<^sup>+t. H (t,w) \<partial>horizon_kernel w)"
  unfolding time_sample_kernel_def by (rule nn_integral_distr[OF measurable_time_sample[OF w]])
    (use H in \<open>simp cong: measurable_cong_sets\<close>)

lemma measurable_bracket_path_integral:
  assumes H: "H \<in> borel_measurable bracket_energy"
  shows "(\<lambda>w. \<integral>\<^sup>+t. H (t,w) \<partial>horizon_kernel w) \<in> borel_measurable M"
  by (subst measurable_cong[OF time_sample_nn_integral[OF H], symmetric], assumption, rule time_sample_integral_mix[THEN conjunct1])
     (use H in \<open>simp cong: measurable_cong_sets\<close>)

lemma bracket_energy_nn_integral:
  assumes H: "H \<in> borel_measurable bracket_energy"
  shows "integral\<^sup>N bracket_energy H = (\<integral>\<^sup>+w. \<integral>\<^sup>+t. H (t,w) \<partial>horizon_kernel w \<partial>M)"
  using H time_sample_integral_mix[of H] time_sample_nn_integral[OF H]
  by (simp cong: measurable_cong_sets nn_integral_cong)

lemma bracket_energy_AE_from_samples:
  assumes m: "Measurable.pred bracket_energy P"
    and ae: "AE w in M. \<forall>t\<in>{0<..T}. P (t,w)"
  shows "AE z in bracket_energy. P z"
proof -
  let ?E = "{z\<in>space bracket_energy. \<not> P z}"
  have E: "?E \<in> sets bracket_energy" using m by measurable
  show ?thesis unfolding AE_iff_measurable[OF E refl] emeasure_bracket_energy[OF E]
  proof (rule nn_integral_0_iff_AE[THEN iffD2])
    show "(\<lambda>w. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E)) \<in> borel_measurable M"
      by (rule measurable_bracket_section, rule trace_in_product) (use E in \<open>simp add: sets_bracket_energy\<close>)
    show "AE w in M. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E) = 0"
      using ae
    proof eventually_elim
      fix w assume "\<forall>t\<in>{0<..T}. P (t,w)"
      then have "(\<lambda>t. (t,w)) -` ?E = {}" by auto
      then show "emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E) = 0" by (simp only: emeasure_empty)
    qed
  qed
qed

lemma predictable_bracket_energy_square:
  assumes H: "predictable_process M F 0 H"
  shows "case_prod H \<in> borel_measurable bracket_energy"
    "(\<integral>\<^sup>+z. ennreal ((case_prod H z)^2) \<partial>bracket_energy) = (\<integral>\<^sup>+w. bracket.ito_path_energy H T w \<partial>M)"
proof -
  show m: "case_prod H \<in> borel_measurable bracket_energy"
    using measurable_restrict_space1[OF predictable_process.predictable[OF H], of energy_carrier]
    by (simp cong: measurable_cong_sets)
  have sq: "(\<lambda>z. ennreal ((case_prod H z)^2)) \<in> borel_measurable bracket_energy"
    using m by measurable
  have path: "(\<integral>\<^sup>+t. ennreal ((H t w)^2) \<partial>horizon_kernel w) = bracket.ito_path_energy H T w" for w
  proof -
    have carrier: "{0<..T} \<inter> space (bracket_kernel w) \<in> sets (bracket_kernel w)" by simp
    show ?thesis unfolding nn_integral_restrict_space[OF carrier] bracket.ito_path_energy_def
    proof (rule nn_integral_cong_AE)
      from prefix.AE_bracket_kernel_horizon show
        "AE t in bracket_kernel w. ennreal ((H t w)^2) * indicator {0<..T} t = ennreal ((H t w)^2)"
        by eventually_elim (simp add: indicator_def)
    qed
  qed
  show "(\<integral>\<^sup>+z. ennreal ((case_prod H z)^2) \<partial>bracket_energy) = (\<integral>\<^sup>+w. bracket.ito_path_energy H T w \<partial>M)"
    unfolding bracket_energy_nn_integral[OF sq] by (simp only: case_prod_conv path)
qed

end
end
