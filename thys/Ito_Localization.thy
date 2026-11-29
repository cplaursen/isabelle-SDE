theory Ito_Localization
  imports Ito_Process "doob/Optional_Sampling" "doob/Conditional_UI"
begin

section \<open>Stopping on the raw filtration\<close>

text \<open>We test extended stopping times only at finite nonnegative times.
  A stopped evaluation always uses a finite time, also when the stop is infinite.\<close>

definition ito_stopping_time :: "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow>
    ('a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_stopping_time M F \<tau> \<longleftrightarrow>
    (\<forall>t\<ge>0. {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t))"

definition ito_stop :: "('a \<Rightarrow> ennreal) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_stop \<tau> t w = enn2real (min (ennreal t) (\<tau> w))"

lemma ennreal_ito_stop [simp]:
  "ennreal (ito_stop \<tau> t w) = min (ennreal t) (\<tau> w)"
  by (simp add: ito_stop_def ennreal_enn2real_if min_def)

lemma ito_stop_nonneg [simp]: "0 \<le> ito_stop \<tau> t w"
  by (simp add: ito_stop_def)

lemma ito_stop_le: "0 \<le> t \<Longrightarrow> ito_stop \<tau> t w \<le> t"
  unfolding ito_stop_def by (intro enn2real_leI) simp_all

lemma ito_stop_at_zero [simp]: "ito_stop \<tau> 0 w = 0"
  by (simp add: ito_stop_def)

lemma ito_stop_infinite [simp]: "0 \<le> t \<Longrightarrow> ito_stop (\<lambda>_. top) t w = t"
  by (simp add: ito_stop_def)

lemma ito_stop_zero [simp]: "ito_stop (\<lambda>_. 0) t w = 0"
  by (simp add: ito_stop_def)

lemma ito_stop_unreached:
  assumes "0 \<le> t" "ennreal t \<le> \<tau> w"
  shows "ito_stop \<tau> t w = t"
  using assms by (simp add: ito_stop_def min.absorb1)

lemma ito_stop_sublevel:
  assumes "0 \<le> r" "0 \<le> t"
  shows "ito_stop \<tau> t w \<le> r \<longleftrightarrow> t \<le> r \<or> \<tau> w \<le> ennreal r"
  unfolding ennreal_le_iff[OF assms(1), symmetric, of "ito_stop \<tau> t w"]
  by (simp add: min_le_iff_disj assms(1))

lemma ito_stop_mono: "mono (\<lambda>t. ito_stop \<tau> t w)"
proof (rule monoI)
  fix s t :: real assume "s \<le> t"
  then have "ennreal (ito_stop \<tau> s w) \<le> ennreal (ito_stop \<tau> t w)"
    unfolding ennreal_ito_stop by (intro min.mono ennreal_leI) auto
  then show "ito_stop \<tau> s w \<le> ito_stop \<tau> t w"
    by (simp only: ennreal_le_iff[OF ito_stop_nonneg])
qed

lemma continuous_ito_stop [continuous_intros]: "continuous_on I (\<lambda>t. ito_stop \<tau> t w)"
proof (cases "\<tau> w" rule: ennreal_cases)
  case (real r)
  have eq: "ito_stop \<tau> t w = min (max 0 t) r" for t
    using real unfolding ito_stop_def
    by (cases "0 \<le> t") (auto simp: min_def ennreal_neg)
  show ?thesis unfolding eq by (intro continuous_intros)
next
  case top
  have eq: "ito_stop \<tau> t w = max 0 t" for t
    using top unfolding ito_stop_def by (cases "0 \<le> t") (auto simp: ennreal_neg)
  show ?thesis unfolding eq by (intro continuous_intros)
qed

lemma ito_stop_cap:
  assumes "0 \<le> s" "s \<le> t"
  shows "min s (ito_stop \<tau> t w) = ito_stop \<tau> s w"
proof -
  have "ennreal (min s (ito_stop \<tau> t w)) = min (ennreal s) (ennreal (ito_stop \<tau> t w))"
    by (rule linorder_le_cases[of s "ito_stop \<tau> t w"])
      (simp_all only: min.absorb1 min.absorb2 ennreal_leI)
  also have "\<dots> = ennreal (ito_stop \<tau> s w)"
    using ennreal_leI[OF assms(2)] by (simp add: min.assoc[symmetric] min.absorb1)
  finally show ?thesis using assms
    by (simp only: ennreal_inj min.bounded_iff ito_stop_nonneg)
qed

context filtered_probability_space
begin

lemma ito_stopping_timeD:
  assumes "ito_stopping_time M F \<tau>" "0 \<le> t"
  shows "{w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)"
  using assms by (auto simp: ito_stopping_time_def)

lemma ito_stopping_time_const: "ito_stopping_time M F (\<lambda>_. c)"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real
  show "{w \<in> space M. c \<le> ennreal t} \<in> sets (F t)"
    by (cases "c \<le> ennreal t") (simp_all add: space_F[symmetric, of t])
qed

lemma stopping_time_ito_stop:
  assumes stop: "ito_stopping_time M F \<tau>" and T: "0 \<le> T"
  shows "stopping_time F (ito_stop \<tau> T)"
proof (rule stopping_timeI, unfold Measurable.pred_def)
  fix r :: real
  show "{w \<in> space (F r). ito_stop \<tau> T w \<le> r} \<in> sets (F r)"
  proof (cases "0 \<le> r")
    case False
    then have "{w \<in> space (F r). ito_stop \<tau> T w \<le> r} = {}"
      by (auto dest: order_trans[OF ito_stop_nonneg])
    then show ?thesis by (simp only: sets.empty_sets)
  next
    case True
    show ?thesis
    proof (cases "T \<le> r")
      case True
      then show ?thesis by (simp add: ito_stop_le[OF T, THEN order_trans])
    next
      case False
      show ?thesis
        by (simp add: space_F ito_stop_sublevel[OF True T] False ito_stopping_timeD[OF stop True])
    qed
  qed
qed

lemma sets_pre_sigma_bounded:
  assumes R: "stopping_time F R" and RT: "\<And>w. w \<in> space M \<Longrightarrow> R w \<le> T"
  shows "sets (pre_sigma R) \<subseteq> sets (F T)"
proof
  fix A assume A: "A \<in> sets (pre_sigma R)"
  have "A \<subseteq> space M" using sets.sets_into_space[OF A] by (simp only: space_pre_sigma)
  then have "{w \<in> A. R w \<le> T} = A" using RT by auto
  with sets_pre_sigmaD[OF R A, of T] show "A \<in> sets (F T)" by simp
qed

lemma subalgebra_pre_sigma_bounded:
  assumes "stopping_time F R" "\<And>w. w \<in> space M \<Longrightarrow> R w \<le> T"
  shows "subalgebra M (pre_sigma R)"
  using sets_pre_sigma_bounded[OF assms] subalgebra_F[of T]
  by (auto simp: subalgebra_def space_pre_sigma)

lemma ito_stop_measurable [measurable]:
  assumes stop: "ito_stopping_time M F \<tau>" and t: "0 \<le> t"
  shows "ito_stop \<tau> t \<in> borel_measurable (F t)"
proof (rule borel_measurableI_le)
  fix r :: real
  show "{w \<in> space (F t). ito_stop \<tau> t w \<le> r} \<in> sets (F t)"
  proof (cases "0 \<le> r")
    case False
    then have "{w \<in> space (F t). ito_stop \<tau> t w \<le> r} = {}" by (auto dest: order_trans[OF ito_stop_nonneg])
    then show ?thesis by (simp only: sets.empty_sets)
  next
    case True
    show ?thesis
    proof (cases "t \<le> r")
      case True
      then show ?thesis by (simp add: ito_stop_le[OF t, THEN order_trans])
    next
      case False
      then have rt: "r \<le> t" by simp
      show ?thesis unfolding space_F
        by (simp add: ito_stop_sublevel[OF True t] False
            subsetD[OF sets_F_mono[OF rt] ito_stopping_timeD[OF stop True]])
    qed
  qed
qed

lemma progressive_ito_stop_adapted:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology, banach}"
  assumes stop: "ito_stopping_time M F \<tau>" and Y: "progressive_process M F 0 Y"
  shows "adapted F (\<lambda>t w. Y (ito_stop \<tau> t w) w) borel"
proof (unfold adapted_def adapted_on_def, intro ballI)
  fix t :: real assume "t \<in> {0..}"
  then have t: "0 \<le> t" by simp
  have "(\<lambda>w. ito_stop \<tau> t w) \<in> measurable (F t) (restrict_space borel {0..t})"
    by (intro measurable_restrict_space2[OF _ ito_stop_measurable[OF stop t]])
      (auto simp: ito_stop_le[OF t])
  then have "(\<lambda>w. (ito_stop \<tau> t w, w)) \<in>
    measurable (F t) (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
    by (intro measurable_Pair) simp_all
  from measurable_compose[OF this progressive_process.progressive[OF Y t]]
  show "(\<lambda>w. Y (ito_stop \<tau> t w) w) \<in> borel_measurable (F t)" by simp
qed

lemma progressive_ito_stop_pre_sigma_measurable:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology, banach}"
  assumes stop: "ito_stopping_time M F \<tau>" and T: "0 \<le> T"
    and Y: "progressive_process M F 0 Y"
  shows "(\<lambda>w. Y (ito_stop \<tau> T w) w) \<in> borel_measurable (pre_sigma (ito_stop \<tau> T))"
proof (rule measurableI, simp, rule sets_pre_sigmaI[OF stopping_time_ito_stop[OF stop T]])
  fix B :: "'b set" and r :: real assume B: "B \<in> sets borel"
  let ?S = "ito_stop \<tau> T"
  let ?A = "(\<lambda>w. Y (?S w) w) -` B \<inter> space (pre_sigma ?S)"
  have slice: "(\<lambda>w. Y (ito_stop \<tau> u w) w) \<in> borel_measurable (F u)" if "0 \<le> u" for u
    by (rule adaptedD[OF progressive_ito_stop_adapted[OF stop Y] that])
  show "{w \<in> ?A. ?S w \<le> r} \<in> sets (F r)"
  proof (cases "0 \<le> r")
    case False
    then have "{w \<in> ?A. ?S w \<le> r} = {}" by (auto dest: order_trans[OF ito_stop_nonneg])
    then show ?thesis by (simp only: sets.empty_sets)
  next
    case True
    show ?thesis
    proof (cases "T \<le> r")
      case True
      have cut: "{w \<in> ?A. ?S w \<le> r} = (\<lambda>w. Y (?S w) w) -` B \<inter> space (F T)"
        by (auto simp: space_pre_sigma space_F intro: order_trans[OF ito_stop_le[OF T] True])
      show ?thesis unfolding cut
        by (rule subsetD[OF sets_F_mono[OF True] measurable_sets[OF slice[OF T] B]])
    next
      case False
      have rT: "r \<le> T" using False by simp
      have le: "?S w \<le> r \<longleftrightarrow> \<tau> w \<le> ennreal r" for w
        by (simp add: ito_stop_sublevel[OF True T] False)
      have coincide: "ito_stop \<tau> r w = ?S w" if "\<tau> w \<le> ennreal r" for w
        using ito_stop_cap[OF True rT, of \<tau> w] that by (simp add: le min.absorb2)
      have cut: "{w \<in> ?A. ?S w \<le> r} =
        ((\<lambda>w. Y (ito_stop \<tau> r w) w) -` B \<inter> space (F r)) \<inter> {w \<in> space M. \<tau> w \<le> ennreal r}"
        by (auto simp: le space_pre_sigma space_F coincide)
      show ?thesis unfolding cut
        by (rule sets.Int[OF measurable_sets[OF slice[OF True] B] ito_stopping_timeD[OF stop True]])
    qed
  qed
qed

lemma continuous_on_ito_stop:
  assumes "continuous_on {0..} (\<lambda>t. Y t w)"
  shows "continuous_on {0..} (\<lambda>t. Y (ito_stop \<tau> t w) w)"
proof -
  have "continuous_on ((\<lambda>t. ito_stop \<tau> t w) ` {0..}) (\<lambda>t. Y t w)"
    by (rule continuous_on_subset[OF assms]) auto
  from continuous_on_compose[OF continuous_ito_stop this]
  show ?thesis by (simp add: comp_def)
qed

lemma predictable_ito_stop_adapted:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology, banach}"
  assumes "ito_stopping_time M F \<tau>" "predictable_process M F 0 Y"
  shows "adapted F (\<lambda>t w. Y (ito_stop \<tau> t w) w) borel"
proof -
  interpret P: predictable_process M F 0 Y by (rule assms(2))
  show ?thesis by (rule progressive_ito_stop_adapted[OF assms(1) P.progressive_process_axioms])
qed

lemma martingale_fixed_time_AE_cong:
  fixes Y Z :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and Z: "adapted F Z borel"
    and eq: "\<And>t. 0 \<le> t \<Longrightarrow> AE w in M. Y t w = Z t w"
  shows "martingale M F 0 Z"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  have m: "Z t \<in> borel_measurable M" if "0 \<le> t" for t
    by (rule measurable_F_imp_M[OF adaptedD[OF Z that]])
  have i: "integrable M (Z t)" if "0 \<le> t" for t
    by (rule integrable_cong_AE_imp[OF Y.integrable[OF that] m[OF that] eq[OF that]])
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF Z] i])
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
    have e: "set_lebesgue_integral M B (Y r) = set_lebesgue_integral M B (Z r)"
      if r: "0 \<le> r" for r
      using eq[OF r] BM
      by (intro set_lebesgue_integral_cong_AE[OF _ Y.random_variable[OF r] m[OF r]]) auto
    show "set_lebesgue_integral M B (Z s) = set_lebesgue_integral M B (Z t)"
      unfolding e[OF s, symmetric] e[OF t, symmetric] by (rule Y.set_integral_eq[OF B s st])
  qed
qed

lemma martingale_ito_stop_dominated:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>" and Y: "martingale M F 0 Y"
    and cont: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and dom: "\<And>u. 0 < u \<Longrightarrow>
      AE w in M. \<forall>t\<in>{0..u}. \<bar>Y t w\<bar> \<le> D u w"
    and int: "\<And>u. 0 < u \<Longrightarrow> integrable M (D u)"
    and adapted: "adapted F (\<lambda>t w. Y (ito_stop \<tau> t w) w) borel"
  shows "martingale M F 0 (\<lambda>t w. Y (ito_stop \<tau> t w) w)"
proof -
  let ?S = "\<lambda>t w. Y (ito_stop \<tau> t w) w"
  have meas: "?S t \<in> borel_measurable M" if "0 \<le> t" for t
    by (rule measurable_F_imp_M[OF adaptedD[OF adapted that]])
  have loc: "stopped_cont_martingale M F Y (ito_stop \<tau> u) u (D u)" if u: "0 < u" for u
  proof (intro stopped_cont_martingale.intro[OF Y] stopped_cont_martingale_axioms.intro u)
    show "0 \<le> ito_stop \<tau> u w" for w by simp
    show "{w \<in> space M. ito_stop \<tau> u w \<le> r} \<in> sets (F r)" if r: "0 \<le> r" for r
    proof (cases "u \<le> r")
      case True
      then show ?thesis by (simp add: ito_stop_sublevel[OF r less_imp_le[OF u]] space_F[symmetric, of r])
    next
      case False
      then show ?thesis by (simp add: ito_stop_sublevel[OF r less_imp_le[OF u]] ito_stopping_timeD[OF stop r])
    qed
    show "AE w in M. continuous_on {0..u} (\<lambda>t. Y t w)"
      using cont by eventually_elim (auto intro: continuous_on_subset)
    show "AE w in M. \<forall>t\<ge>0. t \<le> u \<longrightarrow> \<bar>Y t w\<bar> \<le> D u w"
      using dom[OF u] by eventually_elim simp
    show "integrable M (D u)" by (rule int[OF u])
    show "(\<lambda>w. Y (min u (ito_stop \<tau> u w)) w) \<in> borel_measurable M"
      unfolding ito_stop_cap[OF less_imp_le[OF u] order_refl] by (rule meas[OF less_imp_le[OF u]])
  qed
  have integrable: "integrable M (?S t)" if t: "0 \<le> t" for t
  proof (cases "0 < t")
    case True
    show ?thesis
      using stopped_cont_martingale.stopped_integrable[OF loc[OF True]]
      unfolding ito_stop_cap[OF t order_refl] .
  next
    case False
    with t have "t = 0" by simp
    then show ?thesis using martingale.integrable[OF Y, of 0] by simp
  qed
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF adapted] integrable])
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    show "set_lebesgue_integral M B (?S s) = set_lebesgue_integral M B (?S t)"
    proof (cases "0 < t")
      case True
      have ms: "(\<lambda>w. Y (min s (ito_stop \<tau> t w)) w) \<in> borel_measurable M"
        unfolding ito_stop_cap[OF s st] by (rule meas[OF s])
      show ?thesis
        using stopped_cont_martingale.set_optional_sampling[OF loc[OF True] s st B ms]
        unfolding set_lebesgue_integral_def ito_stop_cap[OF t order_refl] ito_stop_cap[OF s st]
        by (simp add: mult.commute)
    next
      case False
      with s st t have "s = t" by linarith
      then show ?thesis by simp
    qed
  qed
qed

end

subsection \<open>Announced levels from raw rational observations\<close>

definition ito_rational_crossing where
  "ito_rational_crossing d c w = Inf {ennreal q |q::real. q \<in> \<rat> \<and> 0 \<le> q \<and> ennreal c < d q w}"

text \<open>The strict-increase test is not made in the filtration. Its finite
  sublevels instead use countably many observations strictly before the cap.\<close>

definition ito_announced_stop where
  "ito_announced_stop d c w =
    (if strict_mono (\<lambda>j::nat. ito_rational_crossing d (c j) w)
     then (SUP j. ito_rational_crossing d (c j) w) else top)"

lemma ito_announced_stop_sublevel:
  "ito_announced_stop d c w \<le> ennreal t \<longleftrightarrow>
    (\<forall>j. \<exists>a\<in>\<rat> \<inter> {0<..<t}.
      ito_rational_crossing d (c j) w < ennreal a \<and> ennreal a \<le> ito_rational_crossing d (c (Suc j)) w)"
proof -
  let ?S = "\<lambda>j. ito_rational_crossing d (c j) w"
  show ?thesis
  proof
    assume L: "ito_announced_stop d c w \<le> ennreal t"
    then have inc: "strict_mono ?S" and sup: "(SUP j. ?S j) \<le> ennreal t"
      by (auto simp: ito_announced_stop_def top_unique split: if_splits)
    show "\<forall>j. \<exists>a\<in>\<rat> \<inter> {0<..<t}. ?S j < ennreal a \<and> ennreal a \<le> ?S (Suc j)"
    proof
      fix j
      have le: "?S (Suc j) \<le> ennreal t" using sup by (simp add: SUP_le_iff)
      obtain x y where xy: "0 \<le> x" "0 \<le> y" "?S j = ennreal x" "?S (Suc j) = ennreal y"
        using le strict_monoD[OF inc, of j "Suc j"] by (cases "?S j" "?S (Suc j)" rule: ennreal2_cases) (auto simp: top_unique)
      have "x < y" using strict_monoD[OF inc, of j "Suc j"] xy by (simp add: ennreal_less_iff)
      then obtain a::real where a: "a \<in> \<rat>" "x < a" "a < y" using Rats_dense_in_real by blast
      have "a < t" using le xy a ennreal_le_iff2 by fastforce
      then show "\<exists>a\<in>\<rat> \<inter> {0<..<t}. ?S j < ennreal a \<and> ennreal a \<le> ?S (Suc j)"
        using a xy by (intro bexI[of _ a]) (auto simp: ennreal_less_iff)
    qed
  next
    assume h: "\<forall>j. \<exists>a\<in>\<rat> \<inter> {0<..<t}. ?S j < ennreal a \<and> ennreal a \<le> ?S (Suc j)"
    then have inc: "strict_mono ?S" by (intro strict_monoI_Suc) (meson less_le_trans)
    have "?S j \<le> ennreal t" for j using h[rule_format, of j]
      by (meson Int_iff greaterThanLessThan_iff ennreal_leI less_imp_le order_trans)
    then show "ito_announced_stop d c w \<le> ennreal t" by (simp add: ito_announced_stop_def inc SUP_le_iff)
  qed
qed

context filtered_probability_space
begin

lemma raw_announced_level_stop:
  assumes d: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> d q \<in> borel_measurable (F q)"
  shows "ito_stopping_time M F (ito_announced_stop d c)"
proof -
  have past: "{w \<in> space M. ito_rational_crossing d b w < ennreal a} \<in> sets (F t)"
    if at: "a \<le> t" for a t b :: real
  proof -
    let ?Q = "\<rat> \<inter> {0..<a}"
    have eq: "{w \<in> space M. ito_rational_crossing d b w < ennreal a} =
      (\<Union>q\<in>?Q. {w \<in> space M. ennreal b < d q w})"
      by (auto simp: ito_rational_crossing_def Inf_less_iff ennreal_less_iff intro!: exI)
    show ?thesis unfolding eq
    proof (rule sets.countable_UN'[OF _ image_subsetI])
      show "countable ?Q" by (rule countable_subset[OF _ countable_rat]) auto
      fix q assume q: "q \<in> ?Q"
      have dm [measurable]: "d q \<in> borel_measurable (F q)" by (rule d) (use q in auto)
      have "{w \<in> space (F q). ennreal b < d q w} \<in> sets (F q)" by measurable
      moreover have "q \<le> t" using q at by simp
      ultimately show "{w \<in> space M. ennreal b < d q w} \<in> sets (F t)"
        unfolding space_F by (meson sets_F_mono subsetD)
    qed
  qed
  show ?thesis
  proof (unfold ito_stopping_time_def, intro allI impI)
    fix t :: real assume "0 \<le> t"
    let ?lhs = "{w \<in> space M. ito_announced_stop d c w \<le> ennreal t}"
    let ?rhs = "(\<Inter>j. \<Union>a\<in>\<rat> \<inter> {0<..<t}.
        {w \<in> space M. ito_rational_crossing d (c j) w < ennreal a} -
        {w \<in> space M. ito_rational_crossing d (c (Suc j)) w < ennreal a})"
    have eq: "?lhs = ?rhs"
    proof (rule set_eqI)
      fix w
      have link: "ito_announced_stop d c w \<le> ennreal t \<longleftrightarrow>
        (\<forall>j. \<exists>a\<in>\<rat> \<inter> {0<..<t}. ito_rational_crossing d (c j) w < ennreal a \<and>
          ennreal a \<le> ito_rational_crossing d (c (Suc j)) w)" by (rule ito_announced_stop_sublevel)
      show "w \<in> ?lhs \<longleftrightarrow> w \<in> ?rhs"
        by (cases "w \<in> space M"; simp only: mem_Collect_eq UN_iff INT_iff Diff_iff link ball_UNIV not_less simp_thms; blast)
    qed
    show "{w \<in> space M. ito_announced_stop d c w \<le> ennreal t} \<in> sets (F t)"
      unfolding eq by (intro sets.countable_INT[OF image_subsetI] sets.countable_UN'[OF _ image_subsetI] sets.Diff past)
        (auto intro: countable_subset[OF _ countable_rat])
  qed
qed

end

lemma ito_announced_stop_continuous_path:
  fixes D :: "real \<Rightarrow> real"
  assumes cont: "continuous_on {0..} D" and zero: "D 0 = 0"
    and mono: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> D s \<le> D t"
    and obs: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> d q w = ennreal (D q)"
    and c: "\<And>j. 0 < c j" "\<And>j. c j < c (Suc j)" "\<And>j. c j < b"
    and cofinal: "\<And>x. x < b \<Longrightarrow> \<exists>j. x < c j"
    and t: "0 \<le> t"
  shows "ito_announced_stop d c w \<le> ennreal t \<longleftrightarrow> b \<le> D t"
proof -
  have early: "ito_rational_crossing d r w < ennreal u" if r: "0 < r" "r < D u" and u: "0 \<le> u" for r u
  proof -
    have u': "0 < u" using zero r u by (cases "u = 0") auto
    have us: "u \<in> {0..}" using u by simp
    have eps: "0 < D u - r" using r by simp
    from continuous_onE[OF cont us eps] obtain e where e: "0 < e"
      and near: "\<And>v. v \<in> {0..} \<Longrightarrow> dist v u \<le> e \<Longrightarrow> dist (D v) (D u) < D u - r"
      by blast
    have "max 0 (u - e) < u" using u' e by simp
    then obtain q where q: "q \<in> \<rat>" "max 0 (u - e) < q" "q < u" by (metis Rats_dense_in_real)
    have q0: "0 \<le> q" using q by simp
    have "dist (D q) (D u) < D u - r" by (rule near) (use q q0 in \<open>auto simp: dist_real_def\<close>)
    then have "r < D q" unfolding dist_real_def by linarith
    with q q0 r(1) show ?thesis
      by (auto simp: ito_rational_crossing_def Inf_less_iff obs ennreal_less_iff intro!: exI dest: less_imp_le)
  qed
  have late: "ennreal u < ito_rational_crossing d r w" if r: "D u < r" and u: "0 \<le> u" for r u
  proof -
    have us: "u \<in> {0..}" using u by simp
    have eps: "0 < r - D u" using r by simp
    from continuous_onE[OF cont us eps] obtain e where e: "0 < e"
      and near: "\<And>v. v \<in> {0..} \<Longrightarrow> dist v u \<le> e \<Longrightarrow> dist (D v) (D u) < r - D u"
      by blast
    let ?v = "u + e"
    have v: "0 \<le> ?v" using u e by linarith
    have "dist (D ?v) (D u) < r - D u" by (rule near) (use v e in \<open>simp_all add: dist_real_def\<close>)
    then have dv: "D ?v < r" unfolding dist_real_def by linarith
    have "ennreal ?v \<le> ito_rational_crossing d r w"
    proof (unfold ito_rational_crossing_def, rule Inf_greatest, clarify)
      fix q assume q: "q \<in> \<rat>" "0 \<le> q" "ennreal r < d q w"
      have "r < D q" using q(3) unfolding obs[OF q(1,2)] by (meson ennreal_leI not_le)
      then have "?v < q" using dv mono[OF q(2), of ?v] by fastforce
      then show "ennreal ?v \<le> ennreal q" by (intro ennreal_leI less_imp_le)
    qed
    moreover have "ennreal u < ennreal ?v" using u e by (simp add: ennreal_less_iff)
    ultimately show ?thesis by (rule less_le_trans[rotated])
  qed
  let ?S = "\<lambda>j. ito_rational_crossing d (c j) w"
  show ?thesis
  proof (cases "b \<le> D t")
    case True
    have inc: "strict_mono ?S"
    proof (rule strict_monoI_Suc)
      fix j
      let ?m = "(c j + c (Suc j)) / 2"
      have mid: "c j < ?m" "?m < c (Suc j)" using c(2)[of j] by auto
      have low: "D 0 \<le> ?m" using zero c(1)[of j] mid by linarith
      have hi: "?m \<le> D t" using mid c(3)[of "Suc j"] True by linarith
      have ct: "continuous_on {0..t} D" by (rule continuous_on_subset[OF cont]) auto
      from IVT'[OF low hi t ct] obtain u where u: "0 \<le> u" "D u = ?m" by blast
      have "?S j < ennreal u" using early[OF c(1) _ u(1)] mid u by simp
      also have "ennreal u < ?S (Suc j)" using late[OF _ u(1)] mid u by simp
      finally show "?S j < ?S (Suc j)" .
    qed
    have "?S j \<le> ennreal t" for j using early[OF c(1) _ t] c(3)[of j] True by (meson less_imp_le less_le_trans)
    with True show ?thesis by (simp add: ito_announced_stop_def inc SUP_le_iff)
  next
    case False
    then obtain j where j: "D t < c j" using cofinal by fastforce
    have "ennreal t < ?S j" by (rule late[OF j t])
    also have "?S j \<le> ito_announced_stop d c w" by (auto simp: ito_announced_stop_def intro: SUP_upper)
    finally show ?thesis using False by simp
  qed
qed

definition ito_level_ladder where
  "ito_level_ladder b j = b * (1 - inverse (real (Suc (Suc j))))"

lemma ito_level_ladder:
  assumes b: "0 < b"
  shows "0 < ito_level_ladder b j" "ito_level_ladder b j < ito_level_ladder b (Suc j)"
    "ito_level_ladder b j < b" "x < b \<Longrightarrow> \<exists>j. x < ito_level_ladder b j"
proof -
  have p: "0 < inverse (real (Suc (Suc i)))" for i by simp
  have lt: "inverse (real (Suc (Suc i))) < 1" for i
  proof -
    have "inverse (real (Suc (Suc i))) < inverse (1::real)"
      by (rule less_imp_inverse_less) simp_all
    then show ?thesis by simp
  qed
  show "0 < ito_level_ladder b j" using b lt by (simp add: ito_level_ladder_def)
  show "ito_level_ladder b j < ito_level_ladder b (Suc j)" unfolding ito_level_ladder_def
    by (rule mult_strict_left_mono[OF _ b]) (simp add: inverse_less_iff_less)
  have "b * (1 - inverse (real (Suc (Suc j)))) < b * 1"
    by (rule mult_strict_left_mono[OF _ b]) (use p in simp)
  then show "ito_level_ladder b j < b" by (simp add: ito_level_ladder_def)
  have lim: "(ito_level_ladder b \<longlonglongrightarrow> b)"
    unfolding ito_level_ladder_def using LIMSEQ_Suc[OF LIMSEQ_inverse_real_of_nat_add_minus_mult[of b]]
    by simp
  show "\<exists>j. x < ito_level_ladder b j" if "x < b"
    using order_tendstoD(1)[OF lim that] by (auto simp: eventually_sequentially)
qed

lemma ito_level_stop_continuous_path:
  fixes D :: "real \<Rightarrow> real"
  assumes cont: "continuous_on {0..} D" and zero: "D 0 = 0"
    and mono: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> D s \<le> D t"
    and obs: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> d q w = ennreal (D q)"
    and b: "0 < b" and t: "0 \<le> t"
  shows "ito_announced_stop d (ito_level_ladder b) w \<le> ennreal t \<longleftrightarrow> b \<le> D t"
  by (rule ito_announced_stop_continuous_path[where D=D and b=b and d=d and w=w])
    (intro cont zero mono obs ito_level_ladder[OF b] t; assumption?)+

context filtered_probability_space
begin

lemma ito_stopping_time_min:
  assumes "ito_stopping_time M F \<tau>" "ito_stopping_time M F \<rho>"
  shows "ito_stopping_time M F (\<lambda>w. min (\<tau> w) (\<rho> w))"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  have "{w \<in> space M. min (\<tau> w) (\<rho> w) \<le> ennreal t} =
    {w \<in> space M. \<tau> w \<le> ennreal t} \<union> {w \<in> space M. \<rho> w \<le> ennreal t}"
    by (auto simp: min_le_iff_disj)
  then show "{w \<in> space M. min (\<tau> w) (\<rho> w) \<le> ennreal t} \<in> sets (F t)"
    using sets.Un[OF ito_stopping_timeD[OF assms(1) t] ito_stopping_timeD[OF assms(2) t]] by simp
qed

lemma ito_stopping_time_prefix_max:
  assumes "\<And>j. ito_stopping_time M F (L j)"
  shows "ito_stopping_time M F (\<lambda>w. Max ((\<lambda>j. L j w) ` {..n::nat}))"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  have eq: "{w \<in> space M. Max ((\<lambda>j. L j w) ` {..n}) \<le> ennreal t} =
    (\<Inter>j\<in>{..n}. {w \<in> space M. L j w \<le> ennreal t})" by auto
  show "{w \<in> space M. Max ((\<lambda>j. L j w) ` {..n}) \<le> ennreal t} \<in> sets (F t)"
    unfolding eq by (intro sets.countable_INT'[OF _ _ image_subsetI] ito_stopping_timeD[OF assms t]) simp_all
qed

text \<open>Raw monotonicity comes from the prefix maximum, not from a path test.
  Only the continuous-path calculation replaces that maximum by the last alarm.\<close>

lemma ito_raw_monitor_exhaustion:
  fixes D :: "real \<Rightarrow> 'a \<Rightarrow> real" and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes d: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> d q \<in> borel_measurable (F q)"
    and paths: "AE w in M. D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. D t w) \<and> mono_on {0..} (\<lambda>t. D t w)"
    and obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. d q w = ennreal (D q w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and inc: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w"
  obtains \<tau> where "\<And>n. ito_stopping_time M F (\<tau> n)"
    "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))" "\<And>n w. \<tau> n w \<le> \<rho> n w" "\<And>n w. \<tau> n w \<le> \<sigma> n w"
    "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
proof -
  let ?L = "\<lambda>n. ito_announced_stop d (ito_level_ladder (real (Suc n)))"
  let ?R = "\<lambda>n w. Max ((\<lambda>j. ?L j w) ` {..n})"
  let ?T = "\<lambda>n w. min (\<rho> n w) (min (\<sigma> n w) (min (ennreal (real (Suc n))) (?R n w)))"
  have T: "ito_stopping_time M F (?T n)" for n
    by (intro ito_stopping_time_min ito_stopping_time_const ito_stopping_time_prefix_max raw_announced_level_stop d stops)
  have incR: "?R n w \<le> ?R m w" if "n \<le> m" for n m w
    by (rule Max_mono) (use that in auto)
  have Tmono: "mono (\<lambda>n. ?T n w)" for w
    by (intro monoI min.mono monoD[OF inc(1)] monoD[OF inc(2)] incR ennreal_leI) simp_all
  have ae: "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < ?T n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (?T n) t w) w \<le> real (Suc n))"
    using paths obs exhaust
  proof eventually_elim
    fix w assume p: "D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. D t w) \<and> mono_on {0..} (\<lambda>t. D t w)"
      and o: "\<forall>q\<in>\<rat> \<inter> {0..}. d q w = ennreal (D q w)"
      and ex: "\<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w"
    from p have p': "D 0 w = 0" "continuous_on {0..} (\<lambda>t. D t w)" "mono_on {0..} (\<lambda>t. D t w)" by blast+
    have hit: "?L n w \<le> ennreal t \<longleftrightarrow> real (Suc n) \<le> D t w" if "0 \<le> t" for n t
      by (rule ito_level_stop_continuous_path[OF p'(2,1) _ _ _ that]) (use p'(3) o in \<open>auto simp: mono_on_def\<close>)
    have alarms: "?L j w \<le> ?L n w" if j: "j \<le> n" for j n
    proof (cases "?L n w" rule: ennreal_cases)
      case (real r)
      have "real (Suc n) \<le> D r w" using hit[OF real(1), of n] real(2) by simp
      then have "real (Suc j) \<le> D r w" using j by linarith
      then show ?thesis using hit[OF real(1), of j] real(2) by simp
    qed simp
    have R: "?R n w = ?L n w" for n
      by (rule Max_eqI) (auto simp only: finite_imageI finite_atMost image_iff atMost_iff intro: alarms)
    have beyond: "\<exists>n. ennreal t < ?T n w" if t: "0 \<le> t" for t
    proof -
      from ex t obtain i where i: "ennreal t < \<rho> i w" "ennreal t < \<sigma> i w" by blast
      obtain j where j: "max t (D t w) < real j" using reals_Archimedean2 by blast
      let ?n = "max i j"
      have u: "t < real (Suc ?n)" "D t w < real (Suc ?n)" using j by linarith+
      have "ennreal t < ?L ?n w" using hit[OF t, of ?n] u by (simp add: not_le[symmetric])
      moreover have "ennreal t < \<rho> ?n w" "ennreal t < \<sigma> ?n w"
        using i monoD[OF inc(1), of i ?n w] monoD[OF inc(2), of i ?n w] by (auto intro: less_le_trans)
      ultimately have "ennreal t < ?T ?n w" using u t by (simp only: min_less_iff_conj R ennreal_less_iff[OF t])
      then show ?thesis by blast
    qed
    have bounded: "D (ito_stop (?T n) t w) w \<le> real (Suc n)" for n t
    proof (rule ccontr)
      let ?r = "ito_stop (?T n) t w"
      assume "\<not> D ?r w \<le> real (Suc n)"
      then have e: "0 < D ?r w - real (Suc n)" by simp
      have nz: "?r \<noteq> 0" using e p'(1) by auto
      have r: "0 < ?r" using nz ito_stop_nonneg[of "?T n" t w] by linarith
      have rs: "?r \<in> {0..}" by simp
      obtain h where h: "0 < h" and near: "\<And>v. v \<in> {0..} \<Longrightarrow> dist v ?r \<le> h \<Longrightarrow>
        dist (D v w) (D ?r w) < D ?r w - real (Suc n)"
        by (rule continuous_onE[OF p'(2) rs e]) blast
      let ?v = "max 0 (?r - h)"
      have v: "0 \<le> ?v" "?v < ?r" using h r by simp_all
      have "dist (D ?v w) (D ?r w) < D ?r w - real (Suc n)"
        by (rule near) (use h r in \<open>auto simp: dist_real_def\<close>)
      then have "real (Suc n) \<le> D ?v w" unfolding dist_real_def by linarith
      then have L: "?L n w \<le> ennreal ?v" by (rule hit[OF v(1), of n, THEN iffD2])
      have "ennreal ?r \<le> ?R n w" by (simp only: ennreal_ito_stop min_le_iff_disj le_refl; blast)
      then have "ennreal ?r \<le> ?L n w" unfolding R .
      from order_trans[OF this L] show False using v by (simp only: ennreal_le_iff[OF v(1)] not_le)
    qed
    show "(\<forall>t\<ge>0. \<exists>n. ennreal t < ?T n w) \<and> (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (?T n) t w) w \<le> real (Suc n))"
      using beyond bounded by blast
  qed
  show thesis by (rule that[OF T Tmono _ _ _ ae]) (simp only: min_le_iff_disj; blast)+
qed

end

subsection \<open>Predictable cutoffs\<close>

text \<open>The input is zeroed after the stop, not sampled at the stopped time.
  The positive-time slice at the stopping time itself is retained.\<close>

definition ito_stop_event :: "'a measure \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> (real \<times> 'a) set" where
  "ito_stop_event M \<tau> = {(t,w) \<in> {0..} \<times> space M. ennreal t \<le> \<tau> w}"

definition ito_cutoff :: "'a measure \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> ((real \<times> 'a) \<Rightarrow> real) \<Rightarrow> (real \<times> 'a) \<Rightarrow> real" where
  "ito_cutoff M \<tau> H z = (if z \<in> ito_stop_event M \<tau> then H z else 0)"

context filtered_probability_space
begin

lemma predictable_ito_stop_event:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "ito_stop_event M \<tau> \<in> sets afp.\<Sigma>\<^sub>P"
proof -
  let ?S = "space afp.\<Sigma>\<^sub>P"
  let ?Q = "\<rat> \<inter> {0..} :: real set"
  let ?B = "\<lambda>q. {w \<in> space M. \<tau> w \<le> ennreal q}"
  let ?D = "\<lambda>q. {q<..} \<times> ?B q"
  have rect: "?D q \<in> sets afp.\<Sigma>\<^sub>P" if q: "q \<in> ?Q" for q
  proof -
    have q0: "0 \<le> q" using q by simp
    have bounded: "{q<..q + real (Suc n)} \<times> ?B q \<in> sets afp.\<Sigma>\<^sub>P" for n
      unfolding afp_predictable_sigma_sets
      by (intro sigma_sets.Basic UnI1 CollectI exI[of _ "?B q"] exI[of _ q] exI[of _ "q + real (Suc n)"])
        (simp add: q0 ito_stopping_timeD[OF stop q0])
    have "?D q = (\<Union>n::nat. {q<..q + real (Suc n)} \<times> ?B q)"
    proof -
      have "\<exists>n::nat. t \<le> q + real (Suc n)" for t
      proof -
        obtain n :: nat where "t - q < real n" using reals_Archimedean2 by blast
        then have "t \<le> q + real (Suc n)" by simp
        then show ?thesis by blast
      qed
      then show ?thesis by auto
    qed
    then show ?thesis by (elim ssubst) (intro sets.countable_UN, auto intro: bounded[simplified])
  qed
  have "?S - ito_stop_event M \<tau> = (\<Union>q\<in>?Q. ?D q)"
  proof (rule set_eqI, clarify)
    fix t w
    show "(t,w) \<in> ?S - ito_stop_event M \<tau> \<longleftrightarrow> (t,w) \<in> (\<Union>q\<in>?Q. ?D q)"
    proof
      assume tw: "(t,w) \<in> ?S - ito_stop_event M \<tau>"
      then have lt: "\<tau> w < ennreal t" and w: "w \<in> space M" and t: "0 \<le> t"
        by (auto simp: ito_stop_event_def)
      obtain r where r: "0 \<le> r" "\<tau> w = ennreal r"
        using lt by (cases "\<tau> w" rule: ennreal_cases) auto
      have "r < t" using lt r by (simp add: ennreal_less_iff)
      then obtain q :: real where q: "q \<in> \<rat>" "r < q" "q < t"
        using Rats_dense_in_real by blast
      then have "q \<in> ?Q" and "\<tau> w \<le> ennreal q" using r by (auto simp: ennreal_leI)
      with w q show "(t,w) \<in> (\<Union>q\<in>?Q. ?D q)" by auto
    next
      assume "(t,w) \<in> (\<Union>q\<in>?Q. ?D q)"
      then obtain q where q: "0 \<le> q" "q < t" "\<tau> w \<le> ennreal q" "w \<in> space M" by auto
      have "\<tau> w < ennreal t" using q by (intro le_less_trans[OF q(3)]) (simp add: ennreal_less_iff)
      with q show "(t,w) \<in> ?S - ito_stop_event M \<tau>" by (auto simp: ito_stop_event_def)
    qed
  qed
  moreover have "(\<Union>q\<in>?Q. ?D q) \<in> sets afp.\<Sigma>\<^sub>P"
    by (rule sets.countable_UN') (auto intro: rect countable_subset[OF _ countable_rat])
  moreover have "ito_stop_event M \<tau> \<subseteq> ?S" by (auto simp: ito_stop_event_def)
  ultimately show ?thesis using sets.compl_sets[of "?S - ito_stop_event M \<tau>" "afp.\<Sigma>\<^sub>P"]
    by (metis Diff_Diff_Int Int_absorb1)
qed

lemma predictable_ito_cutoff:
  assumes "ito_stopping_time M F \<tau>" "predictable_process M F 0 H"
  shows "predictable_process M F 0 (\<lambda>t w. ito_cutoff M \<tau> (\<lambda>(r,v). H r v) (t,w))"
proof -
  interpret H: predictable_process M F 0 H by (rule assms(2))
  have "ito_cutoff M \<tau> (\<lambda>(r,v). H r v) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    unfolding ito_cutoff_def
    by (intro measurable_If_set H.predictable sets.Int predictable_ito_stop_event[OF assms(1)] sets.top) simp
  then show ?thesis by unfold_locales (simp add: case_prod_unfold)
qed

end

subsection \<open>Stopping a square-integrable driver and its bracket\<close>

context ito_driver
begin

lemma ito_stopped_driver:
  assumes stop: "ito_stopping_time M F \<tau>"
  obtains U B where "ito_driver M F U B"
    "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
proof -
  interpret X: martingale M F 0 X by (rule X_martingale)
  interpret A: predictable_process M F 0 A by (rule A_predictable)
  obtain P where P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>t\<ge>0. P t w = X t w"
    by (rule AE_continuous_adapted_predictable_version[OF
      adapted_iff_afp_adapted_process[THEN iffD2, OF X.adapted_process_axioms] X_continuous])
  interpret P: predictable_process M F 0 P by (rule P)
  let ?U = "\<lambda>t w. P (ito_stop \<tau> t w) w" and ?V = "\<lambda>t w. A (ito_stop \<tau> t w) w"
  let ?Z = "\<lambda>t w. (P t w)^2 - A t w"
  let ?C = "\<lambda>t w. ?Z (ito_stop \<tau> t w) w"
  have PA: "adapted F P borel" and AA: "adapted F A borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF P.adapted_process_axioms],
        rule adapted_iff_afp_adapted_process[THEN iffD2, OF A.adapted_process_axioms])
  have UA: "adapted F ?U borel" and VA: "adapted F ?V borel"
    by (rule predictable_ito_stop_adapted[OF stop P], rule predictable_ito_stop_adapted[OF stop A_predictable])
  have ZA: "adapted F ?Z borel" and CA: "adapted F ?C borel"
    using adapted_real_diff[OF adapted_real_mult[OF PA PA] AA]
      adapted_real_diff[OF adapted_real_mult[OF UA UA] VA] by (simp_all add: power2_eq_square)
  have PM: "martingale M F 0 P"
    by (rule martingale_fixed_time_AE_cong[OF X_martingale PA]) (use eq in \<open>eventually_elim, auto\<close>)
  have ZM: "martingale M F 0 ?Z"
    by (rule martingale_fixed_time_AE_cong[OF compensated_martingale ZA]) (use eq in \<open>eventually_elim, auto\<close>)
  have Pc: "AE w in M. continuous_on {0..} (\<lambda>t. P t w)"
    using eq X_continuous by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. X t w"], auto)
  have Zc: "AE w in M. continuous_on {0..} (\<lambda>t. ?Z t w)"
    using Pc A_paths by eventually_elim (auto intro!: continuous_intros)
  have P2: "integrable M (\<lambda>w. (P t w)^2)" if t: "0 \<le> t" for t
    by (rule integrable_cong_AE_imp[OF X_square_integrable[OF t]
        borel_measurable_power[OF measurable_F_imp_M[OF adaptedD[OF PA t]]]])
      (use eq in \<open>eventually_elim, auto simp: t\<close>)
  have exists_D: "\<exists>D. integrable M D \<and> integrable M (\<lambda>w. (D w)^2) \<and>
      (AE w in M. \<forall>t\<in>{0..u}. \<bar>P t w\<bar> \<le> D w)" if u: "0 < u" for u
  proof -
    have P_space: "prob_space M" by unfold_locales
    interpret d: horizon_sq_int_martingale M F P u
      by (intro horizon_sq_int_martingale.intro[OF PM] horizon_sq_int_martingale_axioms.intro u P_space P2)
    have "AE w in M. continuous_on {0..u} (\<lambda>t. P t w)"
      using Pc by eventually_elim (auto intro: continuous_on_subset)
    from d.Dsup_dominates[OF this] have "AE w in M. \<forall>t\<in>{0..u}. \<bar>P t w\<bar> \<le> d.Dsup w"
      by eventually_elim auto
    then show ?thesis using d.Dsup_integrable d.Dsup_sq_integrable by blast
  qed
  obtain D where D: "\<And>u. 0 < u \<Longrightarrow> integrable M (D u) \<and> integrable M (\<lambda>w. (D u w)^2) \<and>
      (AE w in M. \<forall>t\<in>{0..u}. \<bar>P t w\<bar> \<le> D u w)"
  proof -
    have "\<forall>u. \<exists>D. 0 < u \<longrightarrow> integrable M D \<and> integrable M (\<lambda>w. (D w)^2) \<and>
      (AE w in M. \<forall>t\<in>{0..u}. \<bar>P t w\<bar> \<le> D w)"
      using exists_D by blast
    from choice[OF this] show thesis using that by blast
  qed
  have bracket_dom: "AE w in M. \<forall>s\<in>{0..u}. 0 \<le> A s w \<and> A s w \<le> A u w" for u
    using A_paths by eventually_elim fastforce
  have ZD: "AE w in M. \<forall>s\<in>{0..u}. \<bar>?Z s w\<bar> \<le> (D u w)^2 + \<bar>A u w\<bar>"
    if "0 < u" for u
    using D[OF that, THEN conjunct2, THEN conjunct2] bracket_dom[of u]
  proof eventually_elim
    fix w assume p: "\<forall>s\<in>{0..u}. \<bar>P s w\<bar> \<le> D u w"
      and a: "\<forall>s\<in>{0..u}. 0 \<le> A s w \<and> A s w \<le> A u w"
    show "\<forall>s\<in>{0..u}. \<bar>?Z s w\<bar> \<le> (D u w)^2 + \<bar>A u w\<bar>"
    proof
      fix s assume s: "s \<in> {0..u}"
      have "\<bar>?Z s w\<bar> \<le> (P s w)^2 + \<bar>A s w\<bar>" using abs_triangle_ineq4[of "(P s w)^2" "A s w"] by simp
      also have "\<dots> \<le> (D u w)^2 + \<bar>A u w\<bar>"
      proof (intro add_mono)
        show "(P s w)^2 \<le> (D u w)^2" using p s
          by (intro power2_le_iff_abs_le[THEN iffD2]) (auto intro: order_trans[OF _ abs_ge_self])
        show "\<bar>A s w\<bar> \<le> \<bar>A u w\<bar>" using a s by (auto intro: order_trans[OF _ abs_ge_self])
      qed
      finally show "\<bar>?Z s w\<bar> \<le> (D u w)^2 + \<bar>A u w\<bar>" .
    qed
  qed
  have UM: "martingale M F 0 ?U"
    by (rule martingale_ito_stop_dominated[OF stop PM Pc D[THEN conjunct2, THEN conjunct2] D[THEN conjunct1] UA])
  have CM: "martingale M F 0 ?C"
    by (rule martingale_ito_stop_dominated[OF stop ZM Zc ZD _ CA])
      (use D A_integrable in \<open>auto intro!: Bochner_Integration.integrable_add\<close>)
  have U2: "integrable M (\<lambda>w. (?U t w)^2)" if t: "0 \<le> t" for t
  proof (cases "0 < t")
    case True
    have "AE w in M. norm ((?U t w)^2) \<le> norm ((D t w)^2)"
      using D[OF True, THEN conjunct2, THEN conjunct2]
    proof eventually_elim
      fix w assume d: "\<forall>r\<in>{0..t}. \<bar>P r w\<bar> \<le> D t w"
      have "ito_stop \<tau> t w \<in> {0..t}" by (simp add: ito_stop_le[OF t])
      from d[rule_format, OF this] have "\<bar>?U t w\<bar> \<le> \<bar>D t w\<bar>" by (rule order_trans[OF _ abs_ge_self])
      then have "(?U t w)^2 \<le> (D t w)^2" by (simp add: abs_le_square_iff)
      then show "norm ((?U t w)^2) \<le> norm ((D t w)^2)" by simp
    qed
    then show ?thesis
      by (rule Bochner_Integration.integrable_bound[OF D[OF True, THEN conjunct2, THEN conjunct1]
        borel_measurable_power[OF measurable_F_imp_M[OF adaptedD[OF UA t]]]])
  next
    case False
    with t have "t = 0" by simp
    then show ?thesis using P2[of 0] by simp
  qed
  have Uc: "AE w in M. continuous_on {0..} (\<lambda>t. ?U t w)"
    using Pc by eventually_elim (rule continuous_on_ito_stop)
  have Vc: "AE w in M. continuous_on {0..} (\<lambda>t. ?V t w)"
    using A_paths by eventually_elim (auto intro: continuous_on_ito_stop)
  obtain B where BP: "predictable_process M F 0 B" and Beq: "AE w in M. \<forall>t\<ge>0. B t w = ?V t w"
    by (rule AE_continuous_adapted_predictable_version[OF VA Vc])
  interpret B: predictable_process M F 0 B by (rule BP)
  interpret C: martingale M F 0 ?C by (rule CM)
  have BA: "adapted F B borel" by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF B.adapted_process_axioms])
  have BI: "integrable M (B t)" if t: "0 \<le> t" for t
  proof -
    have "integrable M (?V t)" using Bochner_Integration.integrable_diff[OF U2[OF t] C.integrable[OF t]] by simp
    then show ?thesis
      by (rule integrable_cong_AE_imp[OF _ measurable_F_imp_M[OF adaptedD[OF BA t]]])
        (use Beq in \<open>eventually_elim, auto simp: t\<close>)
  qed
  have Bpaths: "AE w in M. B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B s w \<le> B t w)"
    using A_paths Vc Beq
  proof eventually_elim
    fix w assume v: "continuous_on {0..} (\<lambda>t. ?V t w)" and b: "\<forall>t\<ge>0. B t w = ?V t w"
      and a: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    have "continuous_on {0..} (\<lambda>t. B t w)"
      by (subst continuous_on_cong[where g="\<lambda>t. ?V t w"]) (use b v in auto)
    moreover have "B s w \<le> B t w" if st: "0 \<le> s" "s \<le> t" for s t
    proof -
      have mono_A: "A r w \<le> A q w" if "0 \<le> r" "r \<le> q" for r q using a that by blast
      have "?V s w \<le> ?V t w" by (rule mono_A[OF ito_stop_nonneg monoD[OF ito_stop_mono st(2)]])
      then show ?thesis using b st by auto
    qed
    ultimately show "B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B s w \<le> B t w)"
      using a b by auto
  qed
  have BCM: "martingale M F 0 (\<lambda>t w. (?U t w)^2 - B t w)"
  proof (rule martingale_fixed_time_AE_cong[OF CM])
    show "adapted F (\<lambda>t w. (?U t w)^2 - B t w) borel"
      unfolding power2_eq_square by (rule adapted_real_diff[OF adapted_real_mult[OF UA UA] BA])
    show "AE w in M. ?C t w = (?U t w)^2 - B t w" if t: "0 \<le> t" for t
      using Beq by eventually_elim (auto simp: t)
  qed
  have "ito_driver M F ?U B"
    by (intro ito_driver.intro ito_driver_axioms.intro UM U2 Uc BP Bpaths BI BCM) unfold_locales
  then show thesis
    by (rule that) (use eq Beq in \<open>eventually_elim, auto\<close>)
qed

end

subsection \<open>Stopping the bracket energy\<close>

context ito_bracket_prefix
begin

lemma stopped_bracket_prefix_kernel:
  assumes stopped: "ito_bracket M F B"
    and w: "w \<in> bracket_good" "w \<in> ito_bracket.bracket_good M B"
    and eq: "\<And>t. 0 \<le> t \<Longrightarrow> B t w = A (ito_stop \<tau> t w) w"
  shows "ito_bracket_prefix.bracket_kernel M B T w =
    density (bracket_kernel w) (indicator {..ito_stop \<tau> T w})"
proof -
  interpret S: ito_bracket_prefix M F B T
    by (intro ito_bracket_prefix.intro[OF stopped] ito_bracket_prefix_axioms.intro horizon_nonnegative)
  let ?c = "ito_stop \<tau> T w"
  let ?N = "density (bracket_kernel w) (indicator {..?c})"
  let ?G = "range (\<lambda>(s,t). {s<..t::real})"
  let ?E = "\<lambda>n::nat. {-real n<..real n}"
  have cT: "?c \<le> T" by (rule ito_stop_le[OF horizon_nonnegative])
  have A: "bracket_clock w r = A r w" if "0 \<le> r" "r \<le> T" for r
    by (simp add: bracket_clock_def w(1) that min.absorb2 max.absorb2)
  have B: "S.bracket_clock w r = A (min r ?c) w" if "0 \<le> r" "r \<le> T" for r
    by (simp add: S.bracket_clock_def w(2) that min.absorb2 max.absorb2 eq ito_stop_cap[OF that])
  show ?thesis
  proof (rule measure_eqI_generator_eq[where E="?G" and \<Omega>=UNIV and A="?E"])
    show "Int_stable ?G" by (auto simp: Int_stable_def Int_greaterThanAtMost)
    show "?G \<subseteq> Pow UNIV" by simp
    show "sets (S.bracket_kernel w) = sigma_sets UNIV ?G" "sets ?N = sigma_sets UNIV ?G"
      by (simp_all add: borel_sigma_sets_Ioc sets_measure_of)
    show "range ?E \<subseteq> ?G" by auto
    show "(\<Union>i. ?E i) = UNIV" by (rule UN_Ioc_eq_UNIV)
    show "emeasure (S.bracket_kernel w) (?E i) \<noteq> \<infinity>" for i
      using finite_measure.emeasure_finite[OF S.finite_bracket_kernel[of w], of "?E i"] by simp
    fix I assume "I \<in> ?G"
    then obtain s t where I: "I = {s<..t}" by auto
    have cut: "{..?c} \<inter> I = {s<..min t ?c}" unfolding I by auto
    have "emeasure ?N I = emeasure (bracket_kernel w) {s<..min t ?c}"
      by (subst emeasure_restricted) (simp_all add: I cut[simplified I])
    also have "\<dots> = emeasure (S.bracket_kernel w) I"
    proof -
      let ?l = "max 0 s" and ?r = "min T t"
      have clip: "min T (min t ?c) = min ?r ?c" by (simp add: min.assoc)
      have "(if ?l \<le> min ?r ?c then ennreal (bracket_clock w (min ?r ?c) - bracket_clock w ?l) else 0) =
        (if ?l \<le> ?r then ennreal (S.bracket_clock w ?r - S.bracket_clock w ?l) else 0)"
      proof (cases "?l \<le> min ?r ?c")
        case True
        then have "?l \<le> ?r" "?l \<le> ?c" by auto
        then show ?thesis using True cT
          by (auto simp: A B min.absorb2 intro: order_trans)
      next
        case False
        note not_clip = False
        show ?thesis
        proof (cases "?l \<le> ?r")
          case True
          then have "?c \<le> ?l" "?c \<le> ?r" "0 \<le> ?r" "?l \<le> T" using not_clip by auto
          then show ?thesis using True not_clip
            by (simp add: B min.absorb1)
        next
          case False
          show ?thesis by (simp only: not_clip False if_False)
        qed
      qed
      then show ?thesis unfolding I bracket_kernel_Ioc S.bracket_kernel_Ioc clip .
    qed
    finally show "emeasure (S.bracket_kernel w) I = emeasure ?N I" by (rule sym)
  qed
qed

lemma stopped_path_energy:
  assumes stopped: "ito_bracket M F B"
    and w: "w \<in> bracket_good" "w \<in> ito_bracket.bracket_good M B"
    and eq: "\<And>t. 0 \<le> t \<Longrightarrow> B t w = A (ito_stop \<tau> t w) w"
  shows "ito_bracket.ito_path_energy M B H T w = ito_path_energy H (ito_stop \<tau> T w) w"
proof -
  have cut: "ito_bracket_prefix.bracket_kernel M B T w =
      ito_bracket_prefix.bracket_kernel M A (ito_stop \<tau> T w) w"
    by (simp only: stopped_bracket_prefix_kernel[OF stopped w eq]
      bracket_kernel_restrict_prefix[OF ito_stop_nonneg ito_stop_le[OF horizon_nonnegative]])
  interpret B: ito_bracket M F B by (rule stopped)
  show ?thesis unfolding B.ito_path_energy_def ito_path_energy_def cut by (rule refl)
qed

text \<open>Only the inclusive stopped prefix matters for the stage energy. The
  original bracket need not have an integrable endpoint.\<close>
lemma stopped_bracket_support_energy_AE:
  fixes H G :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes D: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    and H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and agree: "AE w in M. \<forall>s\<in>{0<..ito_stop \<tau> T w}. H s w = G s w"
  shows "AE z in ito_horizon.bracket_energy M F B T. case_prod H z = case_prod G z"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  let ?Q = "{z\<in>space S.bracket_energy. case_prod H z \<noteq> case_prod G z}"
  have Q: "?Q \<in> sets S.bracket_energy"
    by (rule borel_measurable_neq[OF S.predictable_bracket_energy_square(1)[OF H]
          S.predictable_bracket_energy_square(1)[OF G]])
  have "emeasure S.bracket_energy ?Q = 0"
    unfolding S.emeasure_bracket_energy[OF Q]
  proof (subst nn_integral_cong_AE[where v="\<lambda>_. 0"], goal_cases)
    case 1
    then show ?case using eq agree bracket_good_properties[THEN conjunct2, THEN conjunct1]
        S.bracket_good_properties[THEN conjunct2, THEN conjunct1]
    proof eventually_elim
      fix w assume eq: "\<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
        and agree: "\<forall>s\<in>{0<..ito_stop \<tau> T w}. H s w = G s w"
        and good: "w \<in> bracket_good" "w \<in> S.bracket_good"
      let ?R = "(\<lambda>t. (t,w)) -` ?Q"
      have R: "?R \<in> sets (bracket_kernel w)"
        using sets_Pair2[OF S.trace_in_product[of "?Q"], of w] Q by (simp only: sets_bracket_kernel S.sets_bracket_energy)
      have k: "S.bracket_kernel w = density (bracket_kernel w) (indicator {..ito_stop \<tau> T w})"
        by (rule stopped_bracket_prefix_kernel[OF S.bracket.ito_bracket_axioms good], rule eq[rule_format])
      have empty: "{..ito_stop \<tau> T w} \<inter> ?R = {}" using agree by auto
      show "emeasure (S.bracket_kernel w) ?R = 0" unfolding k
        by (subst emeasure_restricted[OF _ R], simp, simp only: empty emeasure_empty)
    qed
  qed simp
  then show ?thesis by (simp only: AE_iff_measurable[OF Q refl])
qed

lemma stopped_bracket_support_integral_cong:
  fixes H G :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes D: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    and H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and agree: "AE w in M. \<forall>s\<in>{0<..ito_stop \<tau> T w}. H s w = G s w"
    and L2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
  shows "case_prod G \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
    and "t \<in> {0..T} \<Longrightarrow> ito_horizon.ito_integral_at M F U B (case_prod H) t =
      ito_horizon.ito_integral_at M F U B (case_prod G) t"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  note ae = stopped_bracket_support_energy_AE[OF D eq H G agree]
  have Gm: "case_prod G \<in> borel_measurable S.bracket_energy"
    by (rule S.predictable_bracket_energy_square(1)[OF G])
  have "integrable S.bracket_energy (\<lambda>z. (case_prod G z)^2)"
  proof (rule integrable_cong_AE_imp)
    show "integrable S.bracket_energy (\<lambda>z. (case_prod H z)^2)" using L2 by (simp add: ito_L2_space_iff)
    show "(\<lambda>z. (case_prod G z)^2) \<in> borel_measurable S.bracket_energy" using Gm by measurable
    show "AE z in S.bracket_energy. (case_prod H z)^2 = (case_prod G z)^2"
      using ae by eventually_elim simp
  qed
  with Gm show g: "case_prod G \<in> ito_L2_space S.bracket_energy" by (simp add: ito_L2_space_iff)
  assume "t \<in> {0..T}"
  then have t: "0 \<le> t" "t \<le> T" by auto
  interpret P: ito_bracket_prefix M F A t
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro t(1))
  interpret R: ito_horizon M F U B t
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro t(1))
  let ?E = "{0<..t} \<times> space M"
  have E: "?E \<in> sets S.bracket_energy" unfolding S.sets_bracket_energy sets_restrict_space
    by (rule image_eqI[of _ _ ?E]) (use t R.energy_carrier_predictable in auto)
  have ht: "case_prod H \<in> ito_L2_space R.bracket_energy"
    and gt: "case_prod G \<in> ito_L2_space R.bracket_energy"
    unfolding S.bracket_energy_restrict_horizon[OF t]
    by (rule S.ito_L2_restrict_spaceI[OF E L2], rule S.ito_L2_restrict_spaceI[OF E g])
  have ag: "AE w in M. \<forall>s\<in>{0<..ito_stop \<tau> t w}. H s w = G s w"
    using agree
  proof eventually_elim
    fix w assume w: "\<forall>s\<in>{0<..ito_stop \<tau> T w}. H s w = G s w"
    have "ito_stop \<tau> t w \<le> ito_stop \<tau> T w" by (rule monoD[OF ito_stop_mono t(2)])
    then show "\<forall>s\<in>{0<..ito_stop \<tau> t w}. H s w = G s w" using w by auto
  qed
  have "ito_L2_class R.bracket_energy (case_prod H) = ito_L2_class R.bracket_energy (case_prod G)"
    by (rule ito_L2_class_eq_iff[THEN iffD2, OF ht gt P.stopped_bracket_support_energy_AE[OF D eq H G ag]])
  then show "S.ito_integral_at (case_prod H) t = S.ito_integral_at (case_prod G) t" by simp
qed

end

context ito_horizon
begin

lemma stopped_bracket_kernel:
  assumes stopped: "ito_driver M F U B"
    and w: "w \<in> bracket_good" "w \<in> ito_driver.bracket_good M B"
    and eq: "\<And>t. 0 \<le> t \<Longrightarrow> B t w = A (ito_stop \<tau> t w) w"
  shows "ito_horizon.bracket_kernel M B T w =
    density (bracket_kernel w) (indicator {..ito_stop \<tau> T w})"
proof -
  interpret S: ito_driver M F U B by (rule stopped)
  show ?thesis by (rule prefix.stopped_bracket_prefix_kernel[OF S.bracket.ito_bracket_axioms w eq])
qed

lemma measurable_ito_stop_indicator:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "(indicator (ito_stop_event M \<tau>) :: _ \<Rightarrow> ennreal) \<in> borel_measurable bracket_energy"
proof -
  let ?J = "ito_stop_event M \<tau>"
  have trace: "?J \<inter> energy_carrier \<in> sets bracket_energy"
    using predictable_ito_stop_event[OF stop] by (auto simp: sets_restrict_space)
  show ?thesis
  proof (rule measurable_cong[where f="indicator (?J \<inter> energy_carrier)", THEN iffD1])
    show "indicator (?J \<inter> energy_carrier) z = (indicator ?J z :: ennreal)"
      if "z \<in> space bracket_energy" for z using that by (simp add: indicator_def)
    show "indicator (?J \<inter> energy_carrier) \<in> borel_measurable bracket_energy" using trace by measurable
  qed
qed

lemma stopped_bracket_energy:
  assumes stop: "ito_stopping_time M F \<tau>" and stopped: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
  shows "ito_horizon.bracket_energy M F B T = density bracket_energy (indicator (ito_stop_event M \<tau>))"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF stopped] ito_horizon_axioms.intro horizon_nonnegative)
  let ?J = "ito_stop_event M \<tau>"
  have trace: "?J \<inter> energy_carrier \<in> sets bracket_energy"
    using predictable_ito_stop_event[OF stop] by (auto simp: sets_restrict_space)
  have J: "(indicator ?J :: _ \<Rightarrow> ennreal) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_stop_indicator[OF stop])
  show ?thesis
  proof (rule measure_eqI)
    show "sets S.bracket_energy = sets (density bracket_energy (indicator ?J))" by simp
    fix Q assume Q: "Q \<in> sets S.bracket_energy"
    then have Q': "Q \<in> sets bracket_energy" by simp
    have qsub: "Q \<subseteq> energy_carrier" using sets.sets_into_space[OF Q'] unfolding space_bracket_energy .
    have IQ: "?J \<inter> Q \<in> sets bracket_energy"
    proof -
      have set_eq: "(?J \<inter> energy_carrier) \<inter> Q = ?J \<inter> Q" using qsub by auto
      from sets.Int[OF trace Q'] show ?thesis unfolding set_eq .
    qed
    have "emeasure S.bracket_energy Q = emeasure bracket_energy (?J \<inter> Q)"
      unfolding S.emeasure_bracket_energy[OF Q] emeasure_bracket_energy[OF IQ]
    proof (rule nn_integral_cong_AE)
      show "AE w in M. emeasure (S.bracket_kernel w) ((\<lambda>t. (t,w)) -` Q) =
        emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` (?J \<inter> Q))"
        using eq bracket_good_properties[THEN conjunct2, THEN conjunct1]
          S.bracket_good_properties[THEN conjunct2, THEN conjunct1]
      proof eventually_elim
        fix w assume eq: "\<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
          and good: "w \<in> bracket_good" "w \<in> S.bracket_good"
        let ?q = "(\<lambda>t. (t,w)) -` Q"
        let ?c = "ito_stop \<tau> T w"
        have test: "t \<le> ?c \<longleftrightarrow> ennreal t \<le> \<tau> w" if "t \<in> {0..T}" for t
        proof -
          have "ennreal t \<le> ennreal ?c \<longleftrightarrow> t \<le> ?c"
            by (rule ennreal_le_iff[OF ito_stop_nonneg])
          also have "ennreal t \<le> ennreal ?c \<longleftrightarrow> ennreal t \<le> \<tau> w"
            using that by (auto intro: ennreal_leI)
          ultimately show ?thesis by blast
        qed
        have set_eq: "{..?c} \<inter> ?q = (\<lambda>t. (t,w)) -` (?J \<inter> Q)"
          using qsub by (fastforce simp: ito_stop_event_def test)
        have k_eq: "S.bracket_kernel w = density (bracket_kernel w) (indicator {..?c})"
          by (rule stopped_bracket_kernel[OF stopped good]) (use eq in blast)
        have "?q \<in> sets (bracket_kernel w)"
          using sets_Pair2[OF trace_in_product, of Q w] Q' by simp
        then show "emeasure (S.bracket_kernel w) ?q = emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` (?J \<inter> Q))"
          unfolding k_eq
          by (simp add: emeasure_restricted set_eq)
      qed
    qed
    also have "\<dots> = emeasure (density bracket_energy (indicator ?J)) Q"
    proof -
      have "indicator ?J z * indicator Q z = (indicator (?J \<inter> Q) z :: ennreal)" for z
        by (auto simp: indicator_def)
      then show ?thesis unfolding emeasure_density[OF J Q'] nn_integral_indicator[OF IQ, symmetric] by simp
    qed
    finally show "emeasure S.bracket_energy Q = emeasure (density bracket_energy (indicator ?J)) Q" .
  qed
qed

lemma stopped_bracket_energy_L2:
  assumes stop: "ito_stopping_time M F \<tau>" and D: "ito_driver M F V B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    and H: "H \<in> ito_L2_space bracket_energy"
  shows "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
proof -
  let ?g = "indicator (ito_stop_event M \<tau>) :: _ \<Rightarrow> ennreal"
  let ?h = "\<lambda>z. ennreal ((H z)^2)"
  let ?S = "ito_horizon.bracket_energy M F B T"
  note S = stopped_bracket_energy[OF stop D eq]
  have Hm: "H \<in> borel_measurable bracket_energy" and Hi: "integrable bracket_energy (\<lambda>z. (H z)^2)"
    using H by (auto simp: ito_L2_space_iff)
  have m: "?h \<in> borel_measurable bracket_energy" using Hm by measurable
  have G: "?g \<in> borel_measurable bracket_energy" by (rule measurable_ito_stop_indicator[OF stop])
  have "(\<integral>\<^sup>+z. ?h z \<partial>?S) \<le> (\<integral>\<^sup>+z. ?h z \<partial>bracket_energy)"
    unfolding S nn_integral_density[OF G m] by (intro nn_integral_mono) (simp add: indicator_def)
  also have "\<dots> < top" using Hi by (simp add: integrable_iff_bounded)
  finally have fin: "(\<integral>\<^sup>+z. ?h z \<partial>?S) < top" .
  have hm: "H \<in> borel_measurable ?S" using Hm unfolding S by (simp cong: measurable_cong_sets)
  show ?thesis using fin hm borel_measurable_power[OF hm, of 2]
    by (simp add: ito_L2_space_iff integrable_iff_bounded real_norm_def)
qed

lemma stopped_bracket_energy_cutoff_L2:
  assumes stop: "ito_stopping_time M F \<tau>" and stopped: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
  shows "ito_cutoff M \<tau> H \<in> ito_L2_space bracket_energy"
    and "integral\<^sup>L bracket_energy (\<lambda>z. (ito_cutoff M \<tau> H z)^2) =
      integral\<^sup>L (ito_horizon.bracket_energy M F B T) (\<lambda>z. (H z)^2)"
proof -
  let ?S = "ito_horizon.bracket_energy M F B T"
  let ?J = "ito_stop_event M \<tau>"
  let ?h = "ito_cutoff M \<tau> H"
  note density = stopped_bracket_energy[OF stop stopped eq]
  have Hm: "H \<in> borel_measurable bracket_energy" and Hi: "integrable ?S (\<lambda>z. (H z)^2)"
    using H unfolding ito_L2_space_iff density by (simp_all cong: measurable_cong_sets)
  have Jm: "(indicator ?J :: _ \<Rightarrow> ennreal) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_stop_indicator[OF stop])
  have jt: "?J \<inter> space bracket_energy \<in> sets bracket_energy"
    using predictable_ito_stop_event[OF stop] by (auto simp: sets_restrict_space)
  have hm: "?h \<in> borel_measurable bracket_energy" unfolding ito_cutoff_def
    by (intro measurable_If_set jt Hm) simp
  have nn: "(\<integral>\<^sup>+z. ennreal ((?h z)^2) \<partial>bracket_energy) =
      (\<integral>\<^sup>+z. ennreal ((H z)^2) \<partial>?S)"
  proof -
    have m: "(\<lambda>z. ennreal ((H z)^2)) \<in> borel_measurable bracket_energy" using Hm by measurable
    have "ennreal ((?h z)^2) = indicator ?J z * ennreal ((H z)^2)" for z
      by (auto simp: ito_cutoff_def indicator_def)
    then show ?thesis unfolding density nn_integral_density[OF Jm m] by simp
  qed
  have hi: "integrable bracket_energy (\<lambda>z. (?h z)^2)"
    using Hi unfolding integrable_iff_bounded using hm by (simp add: nn)
  show "?h \<in> ito_L2_space bracket_energy" using hm hi by (simp add: ito_L2_space_iff)
  show "integral\<^sup>L bracket_energy (\<lambda>z. (?h z)^2) = integral\<^sup>L ?S (\<lambda>z. (H z)^2)"
    using nn unfolding nn_integral_eq_integral[OF hi AE_I2[OF zero_le_power2]]
      nn_integral_eq_integral[OF Hi AE_I2[OF zero_le_power2]] by (simp add: integral_nonneg)
qed

end

subsection \<open>Changing driver and bracket representatives\<close>

lemma ito_grid_sum_driver_cong:
  assumes "0 \<le> a" "0 \<le> t" "ito_partition a T bs"
    and "\<And>r. 0 \<le> r \<Longrightarrow> U r w = X r w"
  shows "ito_grid_sum U a bs C t w = ito_grid_sum X a bs C t w"
  using assms by (induction bs arbitrary: a) (auto intro: less_imp_le order_trans)

context ito_horizon
begin

lemma bracket_energy_AE_bracket_cong:
  assumes S: "ito_driver M F U B" and B: "AE w in M. \<forall>t\<ge>0. B t w = A t w"
  shows "ito_horizon.bracket_energy M F B T = bracket_energy"
proof -
  let ?\<tau> = "\<lambda>_::'a. (top::ennreal)"
  have stop: "ito_stopping_time M F ?\<tau>" by (rule ito_stopping_time_const)
  have "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop ?\<tau> t w) w" using B by eventually_elim simp
  from stopped_bracket_energy[OF stop S this]
  have "ito_horizon.bracket_energy M F B T = density bracket_energy (indicator (ito_stop_event M ?\<tau>))" .
  also have "\<dots> = density bracket_energy (\<lambda>_. 1)"
    by (rule density_cong[OF measurable_ito_stop_indicator[OF stop] borel_measurable_const], rule AE_I2)
      (auto simp: ito_stop_event_def indicator_def)
  finally show ?thesis by (simp only: density_1)
qed

lemma ito_terminal_integral_AE_driver_cong:
  assumes S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X t w \<and> B t w = A t w"
    and H: "H \<in> ito_L2_space bracket_energy"
  shows "ito_horizon.ito_terminal_integral M F U B T (ito_L2_class (ito_horizon.bracket_energy M F B T) H) =
    ito_terminal_integral (ito_L2_class bracket_energy H)"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro horizon_nonnegative)
  have N: "S.bracket_energy = bracket_energy"
    by (rule bracket_energy_AE_bracket_cong[OF S]) (use eq in \<open>eventually_elim, auto\<close>)
  obtain Y where Y: "ito_terminal_approx H Y" using ito_terminal_approx_exists[OF H] by blast
  obtain bs C where grid: "\<And>n. ito_energy_grid (bs n) (C n)" and L2: "Y \<in> ito_L2_space M"
    and d: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    and l: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    using Y unfolding ito_terminal_approx_def by blast
  have grid_S: "S.ito_energy_grid (bs n) (C n)" for n
  proof -
    from grid[of n] obtain p where p: "ito_partition 0 T (bs n)" "ito_past_measurable F 0 (bs n) (C n)"
      unfolding ito_energy_grid_def by blast
    have "integrable bracket_energy (\<lambda>z. (ito_step 0 (bs n) (C n) (fst z) (snd z))^2)"
      using ito_energy_grid_L2(1)[OF grid, of n] by (simp add: ito_L2_space_iff case_prod_unfold)
    with p S.ito_step_square_integrable_iff[OF order_refl p, unfolded N]
    show ?thesis unfolding S.ito_energy_grid_def by blast
  qed
  have d_eq: "ito_L2_dist M (ito_grid_sum U 0 (bs n) (C n) T) Y =
        ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y" for n
  proof (rule ito_L2_dist_cong_AE_left[OF S.ito_energy_grid_L2(2)[OF grid_S] ito_energy_grid_L2(2)[OF grid]])
    have p: "ito_partition 0 T (bs n)" using grid[of n] by (simp add: ito_energy_grid_def)
    show "AE w in M. ito_grid_sum U 0 (bs n) (C n) T w = ito_grid_sum X 0 (bs n) (C n) T w"
      using eq by eventually_elim (rule ito_grid_sum_driver_cong[OF order_refl horizon_nonnegative p], blast)
  qed
  have d_S: "(\<lambda>n. ito_L2_dist S.bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    unfolding N by (rule d)
  have l_S: "(\<lambda>n. ito_L2_dist M (ito_grid_sum U 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    unfolding d_eq by (rule l)
  have "S.ito_terminal_approx H Y"
    unfolding S.ito_terminal_approx_def using L2 grid_S d_S l_S by blast
  from S.ito_terminal_integral_class[OF _ this] ito_terminal_integral_class[OF H Y] H
  show ?thesis by (simp add: N)
qed

lemma ito_integral_process_AE_driver_cong:
  assumes S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X t w \<and> B t w = A t w"
    and H: "H \<in> ito_L2_space bracket_energy"
    and Y: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
    and Z: "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in>
      ito_horizon.ito_terminal_integral M F U B t (ito_L2_class (ito_horizon.bracket_energy M F B t) H)"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof (rule ito_integral_process_unique[OF H Y _ cont])
  fix t assume t: "t \<in> {0..T}"
  then have t': "0 \<le> t" "t \<le> T" by auto
  interpret R: ito_horizon M F X A t by unfold_locales (rule t'(1))
  let ?E = "{0<..t} \<times> space M"
  have "?E \<in> sets bracket_energy" unfolding sets_bracket_energy sets_restrict_space
    by (rule image_eqI[of _ _ ?E]) (use t' R.energy_carrier_predictable in auto)
  then have Ht: "H \<in> ito_L2_space R.bracket_energy" unfolding bracket_energy_restrict_horizon[OF t']
    by (rule ito_L2_restrict_spaceI[OF _ H])
  from Z[OF t] show "Z t \<in> ito_integral_at H t"
    by (simp only: R.ito_terminal_integral_AE_driver_cong[OF S eq Ht])
qed

end

subsection \<open>Stopping the elementary integral process\<close>

lemma ito_grid_sum_stop:
  assumes a: "0 \<le> a" and t: "0 \<le> t" and grid: "ito_partition a T bs"
    and eq: "\<And>r. 0 \<le> r \<Longrightarrow> U r w = X (ito_stop \<tau> r w) w"
  shows "ito_grid_sum U a bs C t w = ito_grid_sum X a bs C (ito_stop \<tau> t w) w"
proof -
  have clip: "ito_stop \<tau> (min t r) w = min (ito_stop \<tau> t w) r" if r: "0 \<le> r" for r
  proof -
    have "ito_stop \<tau> (min t r) w = min (min t r) (ito_stop \<tau> t w)"
      by (rule ito_stop_cap[symmetric]) (simp_all add: t r)
    also have "\<dots> = min (ito_stop \<tau> t w) r"
      using ito_stop_le[OF t, where \<tau>=\<tau> and w=w] by (simp add: min.assoc min.left_commute min.commute min.absorb1)
    finally show ?thesis .
  qed
  have clip_value: "U (min t r) w = X (min (ito_stop \<tau> t w) r) w" if "0 \<le> r" for r
    using that t by (simp add: eq clip)
  show ?thesis using a grid
  proof (induction bs arbitrary: a)
    case (Cons b bs)
    then have b: "0 \<le> b" by simp
    show ?case using Cons.IH[OF b] Cons.prems clip_value[OF b] clip_value[OF Cons.prems(1)] by simp
  qed simp
qed

context ito_horizon
begin

lemma ito_integral_process_stopped_grid:
  assumes stopped: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w"
    and p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
    and b: "\<And>r w. r \<in> set bs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C r w\<bar> \<le> K r"
    and Y: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at (ito_grid_input bs C) t"
    and Z: "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> ito_horizon.ito_terminal_integral M F U B t
      (ito_L2_class (ito_horizon.bracket_energy M F B t) (ito_grid_input bs C))"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y (ito_stop \<tau> t w) w"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF stopped] ito_horizon_axioms.intro horizon_nonnegative)
  have Yg: "AE w in M. \<forall>t\<in>{0..T}. Y t w = ito_grid_sum X 0 bs C t w"
    by (rule ito_integral_process_grid[OF ito_energy_grid_bounded[OF p b] Y cont(1)])
  have Zg: "AE w in M. \<forall>t\<in>{0..T}. Z t w = ito_grid_sum U 0 bs C t w"
    by (rule S.ito_integral_process_grid[OF S.ito_energy_grid_bounded[OF p b] Z cont(2)])
  from Yg Zg eq show ?thesis
  proof eventually_elim
    fix w assume y: "\<forall>t\<in>{0..T}. Y t w = ito_grid_sum X 0 bs C t w"
      and z: "\<forall>t\<in>{0..T}. Z t w = ito_grid_sum U 0 bs C t w"
      and x: "\<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w"
    show "\<forall>t\<in>{0..T}. Z t w = Y (ito_stop \<tau> t w) w"
    proof
      fix t assume t: "t \<in> {0..T}"
      then have t0: "0 \<le> t" by simp
      have s: "ito_stop \<tau> t w \<in> {0..T}" using ito_stop_le[OF t0, where \<tau>=\<tau> and w=w] t by simp
      have "Z t w = ito_grid_sum U 0 bs C t w" by (rule z[rule_format, OF t])
      also have "\<dots> = ito_grid_sum X 0 bs C (ito_stop \<tau> t w) w"
        by (rule ito_grid_sum_stop[OF order_refl t0 p(1)]) (use x in blast)
      also have "\<dots> = Y (ito_stop \<tau> t w) w" by (rule y[rule_format, OF s, symmetric])
      finally show "Z t w = Y (ito_stop \<tau> t w) w" .
    qed
  qed
qed

end

subsection \<open>Integrating the cutoff at a finite-valued stop\<close>

lemma ito_grid_sum_mask_knot:
  assumes grid: "ito_partition a T bs" and knot: "c = a \<or> c \<in> set bs"
  shows "ito_grid_sum X a bs (\<lambda>b v. if b \<le> c then C b v else 0) t w =
    ito_grid_sum X a bs C (min t c) w"
  using grid knot
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have tail: "ito_partition b T bs" and ab: "a < b" by simp_all
  show ?case
  proof (cases "c = a")
    case True
    with ito_partition_bounds[OF Cons.prems(1)] have p: "\<not> r \<le> c" if "r \<in> set (b # bs)" for r
      using that by auto
    have zero: "ito_grid_sum X r ps (\<lambda>_ _. 0) t w = 0" for r ps
      by (induction ps arbitrary: r) simp_all
    have "ito_grid_sum X a (b # bs) (\<lambda>b v. if b \<le> c then C b v else 0) t w =
      ito_grid_sum X a (b # bs) (\<lambda>_ _. 0) t w" by (rule ito_grid_sum_cong) (simp add: p)
    then show ?thesis by (simp only: zero True ito_grid_sum_before[OF Cons.prems(1) min.cobounded2])
  next
    case False
    from False Cons.prems(2) have k: "c = b \<or> c \<in> set bs" by auto
    then have bc: "b \<le> c" using ito_partition_bounds[OF tail] by auto
    have ac: "a \<le> c" using ab bc by simp
    show ?thesis using Cons.IH[OF tail k] bc ac
      by (simp add: min.assoc min.left_commute min.absorb2)
  qed
qed simp

context ito_horizon
begin

lemma ito_grid_cutoff_finite_stop:
  assumes stop: "ito_stopping_time M F \<tau>"
    and finite: "finite (ito_stop \<tau> T ` space M)"
    and p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
  obtains rs D where "ito_partition 0 T rs" "ito_past_measurable F 0 rs D"
    "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input rs D z = ito_cutoff M \<tau> (ito_grid_input bs C) z"
    "\<And>t w. t \<in> {0..T} \<Longrightarrow> w \<in> space M \<Longrightarrow>
      ito_grid_sum X 0 rs D t w = ito_grid_sum X 0 bs C (ito_stop \<tau> t w) w"
proof -
  let ?c = "ito_stop \<tau> T"
  let ?V = "(?c ` space M) - {0}"
  let ?rs = "sorted_list_of_set (set bs \<union> ?V)"
  let ?J = "ito_step 0 bs C"
  let ?D = "\<lambda>b w. if b \<le> ?c w then ?J b w else 0"
  have f: "finite ?V" using finite by simp
  have sub: "?V \<subseteq> {0<..T}" by (auto simp: less_le ito_stop_le[OF horizon_nonnegative])
  note ref = ito_refine_step[OF p f sub]
  have knot: "?c w = 0 \<or> ?c w \<in> set ?rs" if "w \<in> space M" for w using that f by auto
  show thesis
  proof (rule that[OF ref(1)])
    show "ito_past_measurable F 0 ?rs ?D"
    proof (rule ito_on_cellsI[OF ref(1)])
      fix a b assume a: "0 \<le> a" and ab: "a < b" and b: "b \<le> T" and cell: "set ?rs \<inter> {a<..<b} = {}"
      let ?E = "{w \<in> space M. \<tau> w \<le> ennreal a}"
      have E: "?E \<in> sets (F a)" by (rule ito_stopping_timeD[OF stop a])
      have J: "?J b \<in> borel_measurable (F a)"
        by (rule measurable_ito_step_right[OF ref(1,2) a ab b cell, unfolded ref(3)])
      have "(\<lambda>w. if w \<in> ?E then 0 else ?J b w) \<in> borel_measurable (F a)"
        by (intro measurable_If_set J sets.Int E sets.top) simp
      then show "?D b \<in> borel_measurable (F a)"
      proof (rule measurable_cong[THEN iffD1, rotated])
        fix w assume "w \<in> space (F a)"
        then have w: "w \<in> space M" by (simp add: space_F)
        have "b \<le> ?c w \<longleftrightarrow> a < ?c w" using knot[OF w] cell a ab by auto
        also have "\<dots> \<longleftrightarrow> w \<notin> ?E"
          using w ab b by (simp add: not_le[symmetric] ito_stop_sublevel[OF a horizon_nonnegative])
        finally show "(if w \<in> ?E then 0 else ?J b w) = ?D b w" by simp
      qed
    qed
    show "ito_grid_input ?rs ?D z = ito_cutoff M \<tau> (ito_grid_input bs C) z" if z: "z \<in> energy_carrier" for z
    proof (cases z)
      case (Pair t w)
      with z have t: "t \<in> {0..T}" and w: "w \<in> space M" by auto
      have test: "t \<le> ?c w \<longleftrightarrow> ennreal t \<le> \<tau> w"
        using t by (subst ennreal_le_iff[OF ito_stop_nonneg, symmetric, of t "\<tau>" T w]) (auto intro: ennreal_leI)
      have "ito_step 0 ?rs ?D t w = ito_step 0 ?rs (\<lambda>b v. if b \<le> ?c w then ?J b v else 0) t w"
        by (rule ito_step_cong) simp
      also have "\<dots> = (if t \<le> ?c w then ito_step 0 ?rs ?J t w else 0)"
        unfolding ito_grid_cut(2)[OF ref(1) knot[OF w]] by (rule ito_grid_cut(1)[OF ref(1) knot[OF w]])
      finally have mask: "ito_step 0 ?rs ?D t w = (if t \<le> ?c w then ito_step 0 ?rs ?J t w else 0)" .
      show ?thesis unfolding Pair ito_cutoff_def ito_stop_event_def case_prod_conv mask ref(3) test
        using t w by simp
    qed
    show "ito_grid_sum X 0 ?rs ?D t w = ito_grid_sum X 0 bs C (ito_stop \<tau> t w) w"
      if t: "t \<in> {0..T}" and w: "w \<in> space M" for t w
    proof -
      have cap: "min t (?c w) = ito_stop \<tau> t w" using t by (auto intro: ito_stop_cap)
      have "ito_grid_sum X 0 ?rs ?D t w = ito_grid_sum X 0 ?rs (\<lambda>b v. if b \<le> ?c w then ?J b v else 0) t w"
        by (rule ito_grid_sum_cong) simp
      also have "\<dots> = ito_grid_sum X 0 ?rs ?J (min t (?c w)) w"
        by (rule ito_grid_sum_mask_knot[OF ref(1) knot[OF w]])
      finally show ?thesis unfolding cap ref(4) .
    qed
  qed
qed

lemma stopped_bracket_energy_cutoff_dist:
  assumes stop: "ito_stopping_time M F \<tau>" and stopped: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    and L2: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
      "K \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
  shows "ito_L2_dist bracket_energy (ito_cutoff M \<tau> H) (ito_cutoff M \<tau> K) =
    ito_L2_dist (ito_horizon.bracket_energy M F B T) H K"
proof -
  note cut = stopped_bracket_energy_cutoff_L2[OF stop stopped eq]
  let ?S = "ito_horizon.bracket_energy M F B T"
  have "ito_cutoff M \<tau> (H - K) z = ito_cutoff M \<tau> H z - ito_cutoff M \<tau> K z" for z
    by (simp add: ito_cutoff_def minus_fun_def)
  with cut(2)[OF spaceN_diff[OF L2]] have
    "integral\<^sup>L bracket_energy (\<lambda>z. (ito_cutoff M \<tau> H z - ito_cutoff M \<tau> K z)^2) =
      integral\<^sup>L ?S (\<lambda>z. (H z - K z)^2)" by (simp add: minus_fun_def)
  then show ?thesis
    unfolding ito_L2_dist_sq[OF cut(1)[OF L2(1)] cut(1)[OF L2(2)], symmetric]
      ito_L2_dist_sq[OF L2, symmetric]
    by (simp add: power2_eq_iff_nonneg)
qed


end

subsection \<open>Finite ceiling approximations of a stop\<close>

definition ito_stop_ceiling where
  "ito_stop_ceiling T \<tau> n w = ennreal (min T (of_int \<lceil>ito_stop \<tau> T w * real (Suc n)\<rceil> / real (Suc n)))"

lemma ito_stop_ceiling_cap:
  assumes T: "0 \<le> T"
  shows "ito_stop (ito_stop_ceiling T \<tau> n) T w =
    min T (of_int \<lceil>ito_stop \<tau> T w * real (Suc n)\<rceil> / real (Suc n))"
proof -
  let ?q = "of_int \<lceil>ito_stop \<tau> T w * real (Suc n)\<rceil> / real (Suc n)"
  have "0 \<le> ?q" by (intro divide_nonneg_nonneg of_int_0_le_iff[THEN iffD2] ceiling_mono[of 0, unfolded ceiling_zero]) simp_all
  then show ?thesis unfolding ito_stop_ceiling_def ito_stop_def using T
    by (simp add: min.absorb2 ennreal_leI)
qed

lemma ito_stop_ceiling_bounds:
  assumes T: "0 \<le> T"
  shows "ito_stop \<tau> T w \<le> ito_stop (ito_stop_ceiling T \<tau> n) T w"
    and "ito_stop (ito_stop_ceiling T \<tau> n) T w \<le> ito_stop \<tau> T w + inverse (real (Suc n))"
proof -
  let ?x = "ito_stop \<tau> T w" and ?m = "real (Suc n)"
  have m: "0 < ?m" by simp
  have lower: "?x \<le> of_int \<lceil>?x * ?m\<rceil> / ?m"
    by (subst pos_le_divide_eq[OF m]) simp
  show "?x \<le> ito_stop (ito_stop_ceiling T \<tau> n) T w"
    unfolding ito_stop_ceiling_cap[OF T] using lower ito_stop_le[OF T] by simp
  have upper: "of_int \<lceil>?x * ?m\<rceil> / ?m \<le> (?x * ?m + 1) / ?m"
    using ceiling_correct[of "?x * ?m"] m by (intro divide_right_mono) auto
  also have "\<dots> = ?x + inverse ?m"
    by (simp only: add_divide_distrib divide_inverse distrib_right mult.assoc right_inverse[OF less_imp_neq[OF m, symmetric]] mult_1_right mult_1_left)
  finally show "ito_stop (ito_stop_ceiling T \<tau> n) T w \<le> ?x + inverse ?m"
    unfolding ito_stop_ceiling_cap[OF T] by simp
qed

lemma ito_stop_ceiling_tendsto:
  assumes T: "0 \<le> T"
  shows "(\<lambda>n. ito_stop (ito_stop_ceiling T \<tau> n) T w) \<longlonglongrightarrow> ito_stop \<tau> T w"
proof (rule tendsto_sandwich[where f="\<lambda>_. ito_stop \<tau> T w" and h="\<lambda>n. ito_stop \<tau> T w + inverse (real (Suc n))"])
  show "eventually (\<lambda>n. ito_stop \<tau> T w \<le> ito_stop (ito_stop_ceiling T \<tau> n) T w) sequentially"
    by (intro always_eventually allI ito_stop_ceiling_bounds(1)[OF T])
  show "eventually (\<lambda>n. ito_stop (ito_stop_ceiling T \<tau> n) T w \<le> ito_stop \<tau> T w + inverse (real (Suc n))) sequentially"
    by (intro always_eventually allI ito_stop_ceiling_bounds(2)[OF T])
  show "(\<lambda>_. ito_stop \<tau> T w) \<longlonglongrightarrow> ito_stop \<tau> T w" by (rule tendsto_const)
  show "(\<lambda>n. ito_stop \<tau> T w + inverse (real (Suc n))) \<longlonglongrightarrow> ito_stop \<tau> T w"
    using tendsto_add[OF tendsto_const LIMSEQ_inverse_real_of_nat, of "ito_stop \<tau> T w"] by simp
qed

lemma finite_ito_stop_ceiling:
  assumes T: "0 \<le> T"
  shows "finite (ito_stop (ito_stop_ceiling T \<tau> n) T ` E)"
proof -
  let ?m = "real (Suc n)"
  let ?K = "{0..\<lceil>T * ?m\<rceil>} :: int set"
  have "\<lceil>ito_stop \<tau> T w * ?m\<rceil> \<in> ?K" for w
    by (intro atLeastAtMost_iff[THEN iffD2] conjI ceiling_mono[of 0, unfolded ceiling_zero] ceiling_mono mult_right_mono ito_stop_le[OF T]) simp_all
  then have "ito_stop (ito_stop_ceiling T \<tau> n) T ` E \<subseteq> (\<lambda>k. min T (of_int k / ?m)) ` ?K"
    unfolding ito_stop_ceiling_cap[OF T] by blast
  then show ?thesis by (rule finite_subset) simp
qed

context filtered_probability_space
begin

lemma ito_stopping_time_ceiling:
  assumes stop: "ito_stopping_time M F \<tau>" and T: "0 \<le> T"
  shows "ito_stopping_time M F (ito_stop_ceiling T \<tau> n)"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  let ?m = "real (Suc n)"
  let ?c = "ito_stop \<tau> T"
  let ?q = "of_int \<lfloor>t * ?m\<rfloor> / ?m"
  have m: "0 < ?m" by simp
  have q0: "0 \<le> ?q" by (intro divide_nonneg_nonneg of_int_0_le_iff[THEN iffD2] floor_mono[of 0, unfolded floor_zero]) (simp_all add: t)
  have qt: "?q \<le> t" by (subst pos_divide_le_eq[OF m]) simp
  have nonneg: "0 \<le> of_int \<lceil>?c w * ?m\<rceil> / ?m" for w
    by (intro divide_nonneg_nonneg of_int_0_le_iff[THEN iffD2] ceiling_mono[of 0, unfolded ceiling_zero]) simp_all
  show "{w \<in> space M. ito_stop_ceiling T \<tau> n w \<le> ennreal t} \<in> sets (F t)"
  proof (cases "T \<le> t")
    case True
    then have "{w \<in> space M. ito_stop_ceiling T \<tau> n w \<le> ennreal t} = space (F t)"
      by (auto simp: ito_stop_ceiling_def ennreal_le_iff[OF t] space_F min_le_iff_disj)
    then show ?thesis by (simp only: sets.top)
  next
    case False
    have tq: "\<not> T \<le> ?q" using qt False by linarith
    have sub: "ito_stop_ceiling T \<tau> n w \<le> ennreal t \<longleftrightarrow> \<tau> w \<le> ennreal ?q" for w
    proof -
      have "ito_stop_ceiling T \<tau> n w \<le> ennreal t \<longleftrightarrow> of_int \<lceil>?c w * ?m\<rceil> / ?m \<le> t"
        by (simp add: ito_stop_ceiling_def ennreal_le_iff[OF t] min_le_iff_disj False)
      also have "\<dots> \<longleftrightarrow> ?c w \<le> ?q"
        unfolding pos_divide_le_eq[OF m] pos_le_divide_eq[OF m]
        by (subst le_floor_iff[symmetric]) (rule ceiling_le_iff)
      also have "\<dots> \<longleftrightarrow> \<tau> w \<le> ennreal ?q"
        using ito_stop_sublevel[OF q0 T, of \<tau> w] tq by blast
      finally show ?thesis .
    qed
    show ?thesis unfolding sub using sets_F_mono[OF qt] ito_stopping_timeD[OF stop q0] by blast
  qed
qed

end

subsection \<open>Capped optional sampling for true martingales\<close>

context filtered_probability_space
begin

text \<open>For a finite range, split the test event into fibers at deterministic
  times. This is the finite-range argument of the pinned upstream
  \<open>Stopping_Time_Sampling.set_martingale_sampling_simple\<close>, using HOL's
  stopped sigma-algebra here.\<close>

lemma finite_ito_stop_averaging:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>" and T: "0 \<le> T" and Y: "martingale M F 0 Y"
    and fin: "finite (ito_stop \<tau> T ` space M)"
  shows "integrable M (\<lambda>w. Y (ito_stop \<tau> T w) w)"
    and "A \<in> sets (pre_sigma (ito_stop \<tau> T)) \<Longrightarrow>
      set_lebesgue_integral M A (Y T) = set_lebesgue_integral M A (\<lambda>w. Y (ito_stop \<tau> T w) w)"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  let ?R = "ito_stop \<tau> T" and ?V = "\<lambda>w. Y (ito_stop \<tau> T w) w"
  let ?Q = "?R ` space M"
  let ?B = "\<lambda>A q. A \<inter> {w \<in> space M. ?R w = q}"
  have R: "stopping_time F ?R" by (rule stopping_time_ito_stop[OF stop T])
  have q0: "0 \<le> q" and qT: "q \<le> T" if "q \<in> ?Q" for q
    using that by (auto intro: ito_stop_le[OF T])
  have fiber: "?B A q \<in> sets (F q)" if A: "A \<in> sets (pre_sigma ?R)" for A q
  proof -
    have "{w \<in> A. ?R w \<le> q} \<inter> {w \<in> space (F q). ?R w = q} \<in> sets (F q)"
      by (rule sets.Int[OF sets_pre_sigmaD[OF R A]])
        (rule stopping_time_eq_const[OF R, unfolded Measurable.pred_def])
    also have "{w \<in> A. ?R w \<le> q} \<inter> {w \<in> space (F q). ?R w = q} = ?B A q"
      by (auto simp: space_F)
    finally show ?thesis .
  qed
  have BM: "?B A q \<in> sets M" if "A \<in> sets (pre_sigma ?R)" for A q
    using fiber[OF that, of q] subalgebra_F[of q] by (auto simp: subalgebra_def)
  have un: "(\<Union>q\<in>?Q. ?B A q) = A" if "A \<in> sets (pre_sigma ?R)" for A
    using sets.sets_into_space[OF that] by (auto simp: space_pre_sigma)
  have bint: "set_integrable M (?B A q) ?V"
    if A: "A \<in> sets (pre_sigma ?R)" and q: "q \<in> ?Q" for A q
  proof -
    have "set_integrable M (?B A q) (Y q)"
      unfolding set_integrable_def by (rule integrable_mult_indicator[OF BM[OF A] Y.integrable[OF q0[OF q]]])
    then show ?thesis by (subst set_integrable_cong[where f'="Y q"]) auto
  qed
  have sp: "space M \<in> sets (pre_sigma ?R)"
    using sets.top[of "pre_sigma ?R"] by (simp only: space_pre_sigma)
  have "set_integrable M (space M) ?V"
    using set_integrable_UN[where A="?B (space M)", OF fin bint[OF sp] BM[OF sp]] unfolding un[OF sp] .
  then show "integrable M ?V" unfolding set_integrable_def
    by (rule Bochner_Integration.integrable_cong[OF refl, THEN iffD1, rotated]) simp

  assume A: "A \<in> sets (pre_sigma ?R)"
  have disj: "disjoint_family_on (?B A) ?Q" by (auto simp: disjoint_family_on_def)
  have YT_int: "set_integrable M (?B A q) (Y T)" for q
    unfolding set_integrable_def by (rule integrable_mult_indicator[OF BM[OF A] Y.integrable[OF T]])
  have "set_lebesgue_integral M A (Y T) = (\<Sum>q\<in>?Q. set_lebesgue_integral M (?B A q) (Y T))"
    using set_integral_finite_Union[OF fin disj YT_int BM[OF A]] unfolding un[OF A] .
  also have "\<dots> = (\<Sum>q\<in>?Q. set_lebesgue_integral M (?B A q) ?V)"
  proof (rule sum.cong[OF refl])
    fix q assume q: "q \<in> ?Q"
    show "set_lebesgue_integral M (?B A q) (Y T) = set_lebesgue_integral M (?B A q) ?V"
      by (subst set_lebesgue_integral_cong[OF BM[OF A], where g="Y q"])
        (auto intro: Y.set_integral_eq[OF fiber[OF A] q0[OF q] qT[OF q], symmetric])
  qed
  also have "\<dots> = set_lebesgue_integral M A ?V"
    using set_integral_finite_Union[OF fin disj bint[OF A] BM[OF A]] unfolding un[OF A] by (rule sym)
  finally show "set_lebesgue_integral M A (Y T) = set_lebesgue_integral M A ?V" .
qed

text \<open>The finite ceiling samples all average the same terminal value. Their
  uniform integrability does not require the stopped sigma-algebras to be
  nested, or the paths to have an integrable running bound.\<close>

lemma ito_stop_optional_sampling:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>" and T: "0 \<le> T"
    and Y: "martingale M F 0 Y" and prog: "progressive_process M F 0 Y"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  shows "integrable M (\<lambda>w. Y (ito_stop \<tau> T w) w)"
    and "A \<in> sets (pre_sigma (ito_stop \<tau> T)) \<Longrightarrow>
      set_lebesgue_integral M A (Y T) = set_lebesgue_integral M A (\<lambda>w. Y (ito_stop \<tau> T w) w)"
    and "AE w in M. Y (ito_stop \<tau> T w) w = cond_exp M (pre_sigma (ito_stop \<tau> T)) (Y T) w"
proof -
  let ?S = "ito_stop \<tau> T" and ?V = "\<lambda>w. Y (ito_stop \<tau> T w) w"
  let ?k = "\<lambda>n::nat. (2::nat)^n - 1"
  let ?ceiling = "\<lambda>n. ito_stop_ceiling T \<tau> (?k n)"
  let ?R = "\<lambda>n. ito_stop (?ceiling n) T"
  let ?f = "\<lambda>n w. Y (?R n w) w"
  have YT: "integrable M (Y T)" by (rule martingale.integrable[OF Y T])
  have stops: "ito_stopping_time M F (?ceiling n)" for n by (rule ito_stopping_time_ceiling[OF stop T])
  have sub: "subalgebra M (pre_sigma (ito_stop \<sigma> T))"
    if "ito_stopping_time M F \<sigma>" for \<sigma>
    by (rule subalgebra_pre_sigma_bounded[OF stopping_time_ito_stop[OF that T] ito_stop_le[OF T]])
  have sf: "sigma_finite_subalgebra M (pre_sigma (ito_stop \<sigma> T))"
    if "ito_stopping_time M F \<sigma>" for \<sigma>
    by (intro finite_measure_subalgebra_is_sigma_finite finite_measure_subalgebra.intro
        finite_measure_axioms finite_measure_subalgebra_axioms.intro sub[OF that])
  have f_int: "integrable M (?f n)" and f_eq: "A \<in> sets (pre_sigma (?R n)) \<Longrightarrow>
    set_lebesgue_integral M A (Y T) = set_lebesgue_integral M A (?f n)" for n A
    by (rule finite_ito_stop_averaging[OF stops T Y finite_ito_stop_ceiling[OF T]])+
  have ui: "unif_integrable M ?f"
    by (rule unif_integrable_of_averaging[OF YT sf[OF stops] f_int
        progressive_ito_stop_pre_sigma_measurable[OF stops T prog] f_eq])
  have Vpre: "?V \<in> borel_measurable (pre_sigma ?S)"
    by (rule progressive_ito_stop_pre_sigma_measurable[OF stop T prog])
  have Vmeas: "?V \<in> borel_measurable M" by (rule measurable_from_subalg[OF sub[OF stop] Vpre])
  have k: "strict_mono ?k" by (intro strict_monoI diff_less_mono) simp_all
  have times: "(\<lambda>n. ?R n w) \<longlonglongrightarrow> ?S w" for w
    by (rule filterlim_compose[OF ito_stop_ceiling_tendsto[OF T] filterlim_subseq[OF k]])
  have conv: "AE w in M. (\<lambda>n. ?f n w) \<longlonglongrightarrow> ?V w"
    using cont
  proof eventually_elim
    fix w assume c: "continuous_on {0..T} (\<lambda>t. Y t w)"
    show "(\<lambda>n. ?f n w) \<longlonglongrightarrow> ?V w"
      by (rule continuous_on_tendsto_compose[OF c times]) (simp_all add: ito_stop_le[OF T])
  qed
  show Vint: "integrable M ?V" by (rule unif_integrable_limit_integrable[OF ui Vmeas conv])
  have L1: "(\<lambda>n. integral\<^sup>L M (\<lambda>w. \<bar>?f n w - ?V w\<bar>)) \<longlonglongrightarrow> 0"
    by (rule vitali_convergence[OF ui Vmeas conv])
  have average: "set_lebesgue_integral M A (Y T) = set_lebesgue_integral M A ?V"
    if A: "A \<in> sets (pre_sigma ?S)" for A
  proof -
    have AM: "A \<in> sets M" using A sub[OF stop] by (auto simp: subalgebra_def)
    have AR: "A \<in> sets (pre_sigma (?R n))" for n
      by (rule subsetD[OF mono_pre_sigma[OF stopping_time_ito_stop[OF stop T]
            stopping_time_ito_stop[OF stops T] ito_stop_ceiling_bounds(1)[OF T]] A])
    have "\<bar>set_lebesgue_integral M A (?f n) - set_lebesgue_integral M A ?V\<bar> \<le>
        integral\<^sup>L M (\<lambda>w. \<bar>?f n w - ?V w\<bar>)" for n
    proof -
      have "\<bar>set_lebesgue_integral M A (?f n) - set_lebesgue_integral M A ?V\<bar> =
        norm (integral\<^sup>L M (\<lambda>w. indicator A w *\<^sub>R (?f n w - ?V w)))"
        unfolding set_lebesgue_integral_def
        by (simp only: real_norm_def scaleR_right_diff_distrib
            Bochner_Integration.integral_diff[OF integrable_mult_indicator[OF AM f_int]
              integrable_mult_indicator[OF AM Vint]])
      also have "\<dots> \<le> integral\<^sup>L M (\<lambda>w. \<bar>?f n w - ?V w\<bar>)"
      proof (rule order_trans[OF integral_norm_bound])
        have diff: "integrable M (\<lambda>w. ?f n w - ?V w)"
          by (rule Bochner_Integration.integrable_diff[OF f_int Vint])
        show "integral\<^sup>L M (\<lambda>w. norm (indicator A w *\<^sub>R (?f n w - ?V w))) \<le>
            integral\<^sup>L M (\<lambda>w. \<bar>?f n w - ?V w\<bar>)"
          by (rule integral_mono[OF integrable_norm[OF integrable_mult_indicator[OF AM diff]]
                integrable_abs[OF diff]]) (simp add: indicator_def)
      qed
      finally show ?thesis .
    qed
    then have "eventually (\<lambda>n. \<bar>set_lebesgue_integral M A (Y T) - set_lebesgue_integral M A ?V\<bar> \<le>
        integral\<^sup>L M (\<lambda>w. \<bar>?f n w - ?V w\<bar>)) sequentially"
      unfolding f_eq[OF AR, symmetric] by simp
    then have "\<bar>set_lebesgue_integral M A (Y T) - set_lebesgue_integral M A ?V\<bar> \<le> 0"
      by (rule tendsto_le[OF sequentially_bot L1 tendsto_const])
    then show ?thesis by simp
  qed
  then show "A \<in> sets (pre_sigma ?S) \<Longrightarrow> set_lebesgue_integral M A (Y T) = set_lebesgue_integral M A ?V" .
  show "AE w in M. ?V w = cond_exp M (pre_sigma ?S) (Y T) w"
    by (rule sigma_finite_subalgebra.cond_exp_charact[OF sf[OF stop] average YT Vint Vpre, THEN AE_symmetric])
qed

lemma ito_stop_optional_sampling_ordered:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes \<sigma>: "ito_stopping_time M F \<sigma>" and \<tau>: "ito_stopping_time M F \<tau>"
    and s: "0 \<le> s" and st: "s \<le> t"
    and Y: "martingale M F 0 Y" and prog: "progressive_process M F 0 Y"
    and cont: "AE w in M. continuous_on {0..t} (\<lambda>r. Y r w)"
    and le: "\<And>w. w \<in> space M \<Longrightarrow> ito_stop \<sigma> s w \<le> ito_stop \<tau> t w"
    and A: "A \<in> sets (pre_sigma (ito_stop \<sigma> s))"
  shows "set_lebesgue_integral M A (\<lambda>w. Y (ito_stop \<sigma> s w) w) =
    set_lebesgue_integral M A (\<lambda>w. Y (ito_stop \<tau> t w) w)"
proof -
  let ?S = "ito_stop \<sigma> s" and ?R = "ito_stop \<tau> t"
  have t: "0 \<le> t" by (rule order_trans[OF s st])
  have S: "stopping_time F ?S" and R: "stopping_time F ?R"
    by (rule stopping_time_ito_stop[OF \<sigma> s], rule stopping_time_ito_stop[OF \<tau> t])
  have AR: "A \<in> sets (pre_sigma ?R)" by (rule subsetD[OF mono_pre_sigma[OF S R le] A])
  have As: "A \<in> sets (F s)" by (rule subsetD[OF sets_pre_sigma_bounded[OF S ito_stop_le[OF s]] A])
  have cs: "AE w in M. continuous_on {0..s} (\<lambda>r. Y r w)"
    using cont by eventually_elim (erule continuous_on_subset, use st in auto)
  have "set_lebesgue_integral M A (\<lambda>w. Y (?S w) w) = set_lebesgue_integral M A (Y s)"
    by (rule ito_stop_optional_sampling(2)[OF \<sigma> s Y prog cs A, symmetric])
  also have "\<dots> = set_lebesgue_integral M A (Y t)" by (rule martingale.set_integral_eq[OF Y As s st])
  also have "\<dots> = set_lebesgue_integral M A (\<lambda>w. Y (?R w) w)"
    by (rule ito_stop_optional_sampling(2)[OF \<tau> t Y prog cont AR])
  finally show ?thesis .
qed

lemma martingale_ito_stop:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>" and Y: "martingale M F 0 Y"
    and prog: "progressive_process M F 0 Y"
    and cont: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
  shows "martingale M F 0 (\<lambda>t w. Y (ito_stop \<tau> t w) w)"
proof -
  let ?V = "\<lambda>t w. Y (ito_stop \<tau> t w) w"
  have adapt: "adapted_process M F 0 ?V"
    by (rule adapted_iff_afp_adapted_process[THEN iffD1, OF progressive_ito_stop_adapted[OF stop prog]])
  have c: "AE w in M. continuous_on {0..u} (\<lambda>r. Y r w)" for u
    using cont by eventually_elim (auto intro: continuous_on_subset)
  have vint: "integrable M (?V u)" if "0 \<le> u" for u
    by (rule ito_stop_optional_sampling(1)[OF stop that Y prog c])
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq[OF adapt vint])
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    let ?L = "{w \<in> space M. \<tau> w \<le> ennreal s}"
    let ?C = "B \<inter> ?L" and ?D = "B - ?L"
    have LF: "?L \<in> sets (F s)" by (rule ito_stopping_timeD[OF stop s])
    have CF: "?C \<in> sets (F s)" and DF: "?D \<in> sets (F s)" using B LF by auto
    have CM: "?C \<in> sets M" and DM: "?D \<in> sets M"
      using CF DF subalgebra_F[of s] by (auto simp: subalgebra_def)
    have "set_lebesgue_integral M ?C (?V s) = set_lebesgue_integral M ?C (?V t)"
    proof (rule set_lebesgue_integral_cong[OF CM], intro allI impI)
      fix w assume "w \<in> ?C"
      then have "ito_stop \<tau> t w \<le> s" by (simp add: ito_stop_sublevel[OF s t])
      then show "?V s w = ?V t w"
        using ito_stop_cap[OF s st, of \<tau> w] by (simp add: min.absorb2)
    qed
    moreover have "?D \<in> sets (pre_sigma (ito_stop \<tau> s))"
    proof (rule sets_pre_sigmaI[OF stopping_time_ito_stop[OF stop s]])
      fix r :: real
      show "{w \<in> ?D. ito_stop \<tau> s w \<le> r} \<in> sets (F r)"
      proof (cases "s \<le> r")
        case True
        have "{w \<in> ?D. ito_stop \<tau> s w \<le> r} = ?D"
          using order_trans[OF ito_stop_le[OF s] True] by auto
        then show ?thesis using subsetD[OF sets_F_mono[OF True] DF] by simp
      next
        case False
        have "{w \<in> ?D. ito_stop \<tau> s w \<le> r} = {}"
        proof (cases "0 \<le> r")
          case True
          have "ennreal r \<le> ennreal s" by (rule ennreal_leI) (use False in simp)
          moreover have "B \<subseteq> space M" using sets.sets_into_space[OF B] by (simp only: space_F)
          ultimately show ?thesis using False by (auto simp: ito_stop_sublevel[OF True s] intro: order_trans)
        next
          case False
          then show ?thesis by (auto dest: order_trans[OF ito_stop_nonneg])
        qed
        then show ?thesis by (simp only: sets.empty_sets)
      qed
    qed
    then have "set_lebesgue_integral M ?D (?V s) = set_lebesgue_integral M ?D (?V t)"
      by (rule ito_stop_optional_sampling_ordered[OF stop stop s st Y prog c monoD[OF ito_stop_mono st]])
    moreover have "set_lebesgue_integral M B (?V u) =
        set_lebesgue_integral M ?C (?V u) + set_lebesgue_integral M ?D (?V u)"
      if u: "0 \<le> u" for u
    proof -
      have part: "?C \<union> ?D = B" "?C \<inter> ?D = {}" by auto
      have "set_integrable M ?C (?V u)" "set_integrable M ?D (?V u)"
        unfolding set_integrable_def by (rule integrable_mult_indicator[OF CM vint[OF u]],
          rule integrable_mult_indicator[OF DM vint[OF u]])
      from set_integral_Un[OF part(2) this] show ?thesis unfolding part(1) .
    qed
    ultimately show "set_lebesgue_integral M B (?V s) = set_lebesgue_integral M B (?V t)" using s t by simp
  qed
qed

text \<open>For an adapted martingale with only almost-sure path continuity,
  apply sampling to a predictable version. The agreement event quantifies
  over all nonnegative times before substituting the random time.\<close>

lemma martingale_ito_stop_predictable_version:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>" and X: "martingale M F 0 X"
    and cont: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains Y where "predictable_process M F 0 Y" "martingale M F 0 Y"
    "martingale M F 0 (\<lambda>t w. Y (ito_stop \<tau> t w) w)"
    "AE w in M. \<forall>t\<ge>0. Y t w = X t w"
    "AE w in M. \<forall>t\<ge>0. Y (ito_stop \<tau> t w) w = X (ito_stop \<tau> t w) w"
proof -
  interpret X: martingale M F 0 X by (rule X)
  obtain Y where Y: "predictable_process M F 0 Y" and eq: "AE w in M. \<forall>t\<ge>0. Y t w = X t w"
    by (rule AE_continuous_adapted_predictable_version[OF
          adapted_iff_afp_adapted_process[THEN iffD2, OF X.adapted_process_axioms] cont])
  interpret Y: predictable_process M F 0 Y by (rule Y)
  have YM: "martingale M F 0 Y"
    by (rule martingale_fixed_time_AE_cong[OF X
          adapted_iff_afp_adapted_process[THEN iffD2, OF Y.adapted_process_axioms]])
      (use eq in \<open>eventually_elim, auto\<close>)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    using cont eq by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. X t w"], auto)
  have "AE w in M. \<forall>t\<ge>0. Y (ito_stop \<tau> t w) w = X (ito_stop \<tau> t w) w"
    using eq by eventually_elim (auto intro: ito_stop_nonneg)
  then show thesis by (rule that[OF Y YM martingale_ito_stop[OF stop YM Y.progressive_process_axioms Yc] eq])
qed

end

subsection \<open>Bracket-free bounded exhaustion\<close>

lemma continuous_running_sup:
  fixes f :: "real \<Rightarrow> real"
  assumes c: "continuous_on {0..} f"
  defines "D \<equiv> \<lambda>t. SUP u\<in>{0..t}. f u"
  shows "continuous_on {0..} D" "mono_on {0..} D"
    "\<And>t. 0 \<le> t \<Longrightarrow> f t \<le> D t"
proof -
  have max: "\<exists>x\<in>{0..t}. D t = f x \<and> (\<forall>u\<in>{0..t}. f u \<le> D t)" if "0 \<le> t" for t
  proof -
    have ne: "{0..t} \<noteq> {}" using that by simp
    have ct: "continuous_on {0..t} f" by (rule continuous_on_subset[OF c]) auto
    from continuous_attains_sup[OF compact_Icc ne ct]
    obtain x where x: "x \<in> {0..t}" "\<And>u. u \<in> {0..t} \<Longrightarrow> f u \<le> f x" by blast
    have "D t = f x" unfolding D_def by (rule cSup_eq_maximum) (use x in auto)
    with x show ?thesis by (intro bexI[of _ x] conjI ballI) auto
  qed
  have mono: "D s \<le> D t" if st: "0 \<le> s" "s \<le> t" for s t
  proof -
    obtain x where "x \<in> {0..s}" "D s = f x" using max[OF st(1)] by blast
    moreover have "0 \<le> t" using st by simp
    ultimately show ?thesis using st(2) max[of t] by (auto intro: order_trans)
  qed
  show "mono_on {0..} D" by (rule mono_onI) (auto intro: mono)
  show "f t \<le> D t" if "0 \<le> t" for t using max[OF that] that by auto
  show "continuous_on {0..} D"
  proof (rule continuous_onI)
    fix t e :: real assume t: "t \<in> {0..}" and e: "0 < e"
    have "uniformly_continuous_on {0..t+1} f"
      by (intro compact_uniformly_continuous compact_Icc continuous_on_subset[OF c]) auto
    from uniformly_continuous_onE[OF this e] obtain d where d: "0 < d"
      and close: "\<And>u v. u \<in> {0..t+1} \<Longrightarrow> v \<in> {0..t+1} \<Longrightarrow>
        dist v u < d \<Longrightarrow> dist (f v) (f u) < e" by metis
    have osc: "D b - D a \<le> e" if ab: "0 \<le> a" "a \<le> b" "b \<le> t+1" "b - a < d" for a b
    proof -
      obtain x where x: "x \<in> {0..b}" "D b = f x"
        using max[of b] ab by (meson order_trans)
      let ?v = "min x a"
      have "dist ?v x \<le> b-a" using x ab by (auto simp: dist_real_def min_def)
      then have "dist (f ?v) (f x) < e"
        by (intro close) (use ab x in auto)
      moreover have "f ?v \<le> D a" using max[OF ab(1)] x ab(1) by auto
      ultimately show ?thesis unfolding x(2) by (simp add: dist_real_def abs_less_iff)
    qed
    show "\<exists>d>0. \<forall>s\<in>{0..}. dist s t < d \<longrightarrow> dist (D s) (D t) \<le> e"
    proof (intro exI[of _ "min 1 d"] conjI ballI impI)
      show "0 < min 1 d" using d by simp
      fix s assume s: "s \<in> {0..}" and near: "dist s t < min 1 d"
      show "dist (D s) (D t) \<le> e"
      proof (cases "s \<le> t")
        case True
        have "D t - D s \<le> e" by (rule osc) (use s True near in \<open>auto simp: dist_real_def abs_less_iff\<close>)
        with mono[of s t] s True show ?thesis by (simp add: dist_real_def abs_le_iff)
      next
        case False
        have "D s - D t \<le> e" by (rule osc) (use t False near in \<open>auto simp: dist_real_def abs_less_iff\<close>)
        with mono[of t s] t False show ?thesis by (simp add: dist_real_def abs_le_iff)
      qed
    qed
  qed
qed

lemma ennreal_running_sup_rational:
  fixes f :: "real \<Rightarrow> real"
  assumes c: "continuous_on {0..} f" and t: "0 \<le> t"
  shows "(SUP r\<in>\<rat> \<inter> {0..t}. ennreal (f r)) = ennreal (SUP u\<in>{0..t}. f u)"
proof -
  have ne: "{0..t} \<noteq> {}" using t by simp
  have ct: "continuous_on {0..t} f" by (rule continuous_on_subset[OF c]) auto
  from continuous_attains_sup[OF compact_Icc ne ct]
  obtain x where x: "x \<in> {0..t}" and max: "\<And>u. u \<in> {0..t} \<Longrightarrow> f u \<le> f x" by blast
  have eq: "(SUP u\<in>{0..t}. f u) = f x" by (rule cSup_eq_maximum) (use x max in auto)
  let ?S = "SUP r\<in>\<rat> \<inter> {0..t}. ennreal (f r)"
  show ?thesis unfolding eq
  proof (rule antisym)
    show "?S \<le> ennreal (f x)" by (intro SUP_least ennreal_leI max) auto
    show "ennreal (f x) \<le> ?S"
    proof (cases ?S rule: ennreal_cases)
      case (real b)
      show ?thesis
      proof (rule ccontr)
        assume "\<not> ennreal (f x) \<le> ?S"
        then have gap: "0 < f x - b" using real by (auto intro: ennreal_leI)
        from continuous_onE[OF ct x gap] obtain h where h: "0 < h" and near:
          "\<And>r. r \<in> {0..t} \<Longrightarrow> dist r x \<le> h \<Longrightarrow> dist (f r) (f x) < f x - b" by metis
        obtain r where r: "r \<in> \<rat> \<inter> {0..t}" "dist r x \<le> h"
        proof (cases "x = 0")
          case True
          show thesis by (rule that[of 0]) (use t True h in auto)
        next
          case False
          have "max 0 (x-h) < x" using x False h by auto
          then obtain r where "r \<in> \<rat>" "max 0 (x-h) < r" "r < x" using Rats_dense_in_real by blast
          then show thesis by (intro that[of r]) (use x in \<open>auto simp: dist_real_def abs_le_iff\<close>)
        qed
        have "ennreal (f r) \<le> ?S" by (rule SUP_upper[OF r(1)])
        with near[of r] r real show False by (auto simp: ennreal_le_iff dist_real_def abs_less_iff)
      qed
    next
      case top
      then show ?thesis by (simp only: top_greatest)
    qed
  qed
qed

context filtered_probability_space
begin

lemma martingale_running_abs_monitor:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and zero: "AE w in M. Y 0 w = 0"
    and cont: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
  obtains D and d :: "real \<Rightarrow> 'a \<Rightarrow> ennreal" where
    "\<And>q. 0 \<le> q \<Longrightarrow> d q \<in> borel_measurable (F q)"
    "AE w in M. D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. D t w) \<and> mono_on {0..} (\<lambda>t. D t w)"
    "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. d q w = ennreal (D q w)"
    "AE w in M. \<forall>t\<ge>0. \<bar>Y t w\<bar> \<le> D t w"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  let ?D = "\<lambda>t w. SUP u\<in>{0..t}. \<bar>Y u w\<bar>"
  let ?d = "\<lambda>q w. SUP r\<in>\<rat> \<inter> {0..q}. ennreal \<bar>Y r w\<bar>"
  have meas: "?d q \<in> borel_measurable (F q)" if "0 \<le> q" for q
  proof (rule borel_measurable_SUP)
    show "countable (\<rat> \<inter> {0..q})" by (rule countable_subset[OF _ countable_rat]) auto
    fix r assume r: "r \<in> \<rat> \<inter> {0..q}"
    have "Y r \<in> borel_measurable (F q)" by (rule measurable_F_mono[OF _ Y.adapted]) (use r in auto)
    then show "(\<lambda>w. ennreal \<bar>Y r w\<bar>) \<in> borel_measurable (F q)" by measurable
  qed
  have abs_cont: "AE w in M. continuous_on {0..} (\<lambda>t. \<bar>Y t w\<bar>)"
    using cont by eventually_elim (intro continuous_intros)
  have paths: "AE w in M. ?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
    using abs_cont zero by eventually_elim (simp add: continuous_running_sup)
  have obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. ?d q w = ennreal (?D q w)"
    using abs_cont by eventually_elim (auto intro: ennreal_running_sup_rational)
  have dom: "AE w in M. \<forall>t\<ge>0. \<bar>Y t w\<bar> \<le> ?D t w"
    using abs_cont by eventually_elim (auto intro: continuous_running_sup(3))
  show thesis by (rule that[OF meas paths obs dom])
qed

lemma martingale_centered:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "martingale M F 0 X"
  shows "martingale M F 0 (\<lambda>t w. X t w - X 0 w)"
proof -
  interpret X: martingale M F 0 X by (rule X)
  have "martingale M F 0 (\<lambda>_. X 0)" by (intro afp.martingale_const_fun X.integrable X.adapted) simp_all
  then show ?thesis by (rule martingale.diff[OF X])
qed

text \<open>The true martingales are defined using one predictable version of the
  centered process. No bracket or local martingale witnesses are required.\<close>
lemma martingale_bounded_stop_exhaustion:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "martingale M F 0 X" and c: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains \<tau> U where
    "\<And>j. ito_stopping_time M F (\<tau> j)"
    "\<And>w. mono (\<lambda>j. \<tau> j w)"
    "\<And>j w. \<tau> j w \<le> ennreal (real (Suc j))"
    "\<And>j. martingale M F 0 (U j)"
    "\<And>j t w. 0 \<le> t \<Longrightarrow> U j (min t (real (Suc j))) w = U j t w"
    "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j. continuous_on {0..} (\<lambda>t. U j t w) \<and> U j 0 w = 0 \<and>
        (\<forall>t\<ge>0. U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
          \<bar>U j t w\<bar> \<le> real (Suc j)))"
proof -
  let ?Y = "\<lambda>t w. X t w - X 0 w"
  interpret Y: martingale M F 0 ?Y by (rule martingale_centered[OF X])
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)"
    using c by eventually_elim (intro continuous_intros)
  have Y0: "AE w in M. ?Y 0 w = 0" by simp
  obtain D d where d: "\<And>q. 0 \<le> q \<Longrightarrow> d q \<in> borel_measurable (F q)"
    and paths: "AE w in M. D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. D t w) \<and> mono_on {0..} (\<lambda>t. D t w)"
    and obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. d q w = ennreal (D q w)"
    and dom: "AE w in M. \<forall>t\<ge>0. \<bar>?Y t w\<bar> \<le> D t w"
    by (rule martingale_running_abs_monitor[OF Y.martingale_axioms Y0 Yc]) blast
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>j::nat. ennreal t < top \<and> ennreal t < top" by simp
  obtain \<tau> where stop: "\<And>j. ito_stopping_time M F (\<tau> j)" and mono: "\<And>w. mono (\<lambda>j. \<tau> j w)"
    and cap: "\<And>j w. \<tau> j w \<le> ennreal (real (Suc j))"
    and exhaust: "AE w in M. (\<forall>t\<ge>0. \<exists>j. ennreal t < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> j) t w) w \<le> real (Suc j))"
    by (rule ito_raw_monitor_exhaustion[OF _ paths obs ito_stopping_time_const ito_stopping_time_const _ _ ex])
      (use d in \<open>auto simp: mono_def\<close>)
  obtain P where P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>t\<ge>0. P t w = ?Y t w"
    by (rule AE_continuous_adapted_predictable_version[OF
      adapted_iff_afp_adapted_process[THEN iffD2, OF Y.adapted_process_axioms] Yc])
  interpret P: predictable_process M F 0 P by (rule P)
  have PM: "martingale M F 0 P"
    by (rule martingale_fixed_time_AE_cong[OF Y.martingale_axioms
      adapted_iff_afp_adapted_process[THEN iffD2, OF P.adapted_process_axioms]])
      (use eq in \<open>eventually_elim, auto\<close>)
  have Pc: "AE w in M. continuous_on {0..} (\<lambda>t. P t w)"
    using Yc eq by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. ?Y t w"], auto)
  let ?U = "\<lambda>j t w. P (ito_stop (\<tau> j) t w) w"
  have M: "martingale M F 0 (?U j)" for j
    by (rule martingale_ito_stop[OF stop PM P.progressive_process_axioms Pc])
  have freeze: "?U j (min t (real (Suc j))) w = ?U j t w" if t: "0 \<le> t" for j t w
  proof -
    have cap': "ito_stop (\<tau> j) t w \<le> real (Suc j)"
      by (subst ito_stop_sublevel[OF _ t]) (use cap in auto)
    have "ito_stop (\<tau> j) (min t (real (Suc j))) w = ito_stop (\<tau> j) t w"
    proof (cases "t \<le> real (Suc j)")
      case True
      then show ?thesis by (simp only: min.absorb1)
    next
      case False
      then have le: "real (Suc j) \<le> t" by simp
      have nz: "0 \<le> real (Suc j)" by simp
      show ?thesis by (simp only: min.absorb2[OF le] ito_stop_cap[OF nz le, symmetric] min.absorb2[OF cap'])
    qed
    then show ?thesis by simp
  qed
  show thesis
  proof (rule that[OF stop mono cap M freeze])
    show "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j. continuous_on {0..} (\<lambda>t. ?U j t w) \<and> ?U j 0 w = 0 \<and>
        (\<forall>t\<ge>0. ?U j t w = ?Y (ito_stop (\<tau> j) t w) w \<and> \<bar>?U j t w\<bar> \<le> real (Suc j)))"
      using exhaust Pc eq dom
    proof eventually_elim
      fix w assume ex: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
        (\<forall>j t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> j) t w) w \<le> real (Suc j))"
        and pc: "continuous_on {0..} (\<lambda>t. P t w)"
        and eq: "\<forall>t\<ge>0. P t w = ?Y t w" and d: "\<forall>t\<ge>0. \<bar>?Y t w\<bar> \<le> D t w"
      have cont: "continuous_on {0..} (\<lambda>t. ?U j t w)" for j
        by (rule continuous_on_ito_stop[where Y=P, OF pc])
      have same: "?U j t w = ?Y (ito_stop (\<tau> j) t w) w" for j t using eq by simp
      have bound: "\<bar>?U j t w\<bar> \<le> real (Suc j)" if "0 \<le> t" for j t
      proof -
        have "\<bar>?U j t w\<bar> \<le> D (ito_stop (\<tau> j) t w) w" unfolding same by (rule d[rule_format, OF ito_stop_nonneg])
        also have "D (ito_stop (\<tau> j) t w) w \<le> real (Suc j)" using ex that by blast
        finally show ?thesis .
      qed
      show "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
        (\<forall>j. continuous_on {0..} (\<lambda>t. ?U j t w) \<and> ?U j 0 w = 0 \<and>
          (\<forall>t\<ge>0. ?U j t w = ?Y (ito_stop (\<tau> j) t w) w \<and> \<bar>?U j t w\<bar> \<le> real (Suc j)))"
        using ex eq by (intro conjI allI impI cont bound same) auto
    qed
  qed
qed

end

subsection \<open>Square integrability from local true-martingale witnesses\<close>

lemma ito_stop_min:
  "ito_stop \<rho> (ito_stop \<tau> t w) w = ito_stop (\<lambda>w. min (\<tau> w) (\<rho> w)) t w"
proof -
  have "ennreal (ito_stop \<rho> (ito_stop \<tau> t w) w) =
      ennreal (ito_stop (\<lambda>w. min (\<tau> w) (\<rho> w)) t w)" by (simp add: min.assoc)
  then show ?thesis by (simp only: ennreal_inj ito_stop_nonneg)
qed

lemma ito_stop_compose_le:
  assumes "\<tau> w \<le> \<rho> w"
  shows "ito_stop \<rho> (ito_stop \<tau> t w) w = ito_stop \<tau> t w"
  unfolding ito_stop_min using assms by (simp add: ito_stop_def min.absorb1)

context filtered_probability_space
begin

lemma ito_bounded_local_driver:
  fixes X A Y C :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes stop: "ito_stopping_time M F \<tau>"
    and below: "\<And>w. w \<in> space M \<Longrightarrow> \<tau> w \<le> \<rho> w" "\<And>w. w \<in> space M \<Longrightarrow> \<tau> w \<le> \<sigma> w"
    and Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and AP: "predictable_process M F 0 A"
    and Apaths: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    and witnesses: "martingale M F 0 Y" "martingale M F 0 C"
    and Yeq: "AE w in M. \<forall>t\<ge>0. Y t w = X (ito_stop \<rho> t w) w - X 0 w"
    and Ceq: "AE w in M. \<forall>t\<ge>0. C t w = (X (ito_stop \<sigma> t w) w - X 0 w)^2 - A (ito_stop \<sigma> t w) w"
    and bound: "AE w in M. \<forall>t\<ge>0. A (ito_stop \<tau> t w) w \<le> K"
  obtains U B where "ito_driver M F U B"
    "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w - X 0 w \<and> B t w = A (ito_stop \<tau> t w) w"
proof -
  let ?x = "\<lambda>t w. X t w - X 0 w"
  let ?c = "\<lambda>t w. (?x t w)^2 - A t w"
  have xc: "AE w in M. continuous_on {0..} (\<lambda>t. ?x t w)"
    using Xc by eventually_elim (intro continuous_intros)
  have cc: "AE w in M. continuous_on {0..} (\<lambda>t. ?c t w)"
    using xc Apaths by eventually_elim (auto intro!: continuous_intros)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    using Yeq xc by eventually_elim
      (subst continuous_on_cong[where g="\<lambda>t. ?x (ito_stop \<rho> t w) w"], auto intro: continuous_on_ito_stop)
  have Cc: "AE w in M. continuous_on {0..} (\<lambda>t. C t w)"
    using Ceq cc by eventually_elim
      (subst continuous_on_cong[where g="\<lambda>t. ?c (ito_stop \<sigma> t w) w"], auto intro: continuous_on_ito_stop)
  obtain P where PM: "martingale M F 0 (\<lambda>t w. P (ito_stop \<tau> t w) w)"
    and Peq: "AE w in M. \<forall>t\<ge>0. P (ito_stop \<tau> t w) w = Y (ito_stop \<tau> t w) w"
    using martingale_ito_stop_predictable_version[OF stop witnesses(1) Yc] by blast
  obtain Q where QM: "martingale M F 0 (\<lambda>t w. Q (ito_stop \<tau> t w) w)"
    and Qeq: "AE w in M. \<forall>t\<ge>0. Q (ito_stop \<tau> t w) w = C (ito_stop \<tau> t w) w"
    using martingale_ito_stop_predictable_version[OF stop witnesses(2) Cc] by blast
  let ?U = "\<lambda>t w. P (ito_stop \<tau> t w) w"
  let ?Q = "\<lambda>t w. Q (ito_stop \<tau> t w) w"
  let ?V = "\<lambda>t w. A (ito_stop \<tau> t w) w"
  have minY: "ito_stop \<rho> (ito_stop \<tau> t w) w = ito_stop \<tau> t w" if "w \<in> space M" for t w
    using below(1)[OF that] by (subst ito_stop_min) (simp add: ito_stop_def min.absorb1)
  have minC: "ito_stop \<sigma> (ito_stop \<tau> t w) w = ito_stop \<tau> t w" if "w \<in> space M" for t w
    using below(2)[OF that] by (subst ito_stop_min) (simp add: ito_stop_def min.absorb1)
  have Ueq: "AE w in M. \<forall>t\<ge>0. ?U t w = ?x (ito_stop \<tau> t w) w"
    using Peq Yeq AE_space by eventually_elim (auto simp: minY)
  have CQ: "AE w in M. \<forall>t\<ge>0. ?Q t w = ?c (ito_stop \<tau> t w) w"
    using Qeq Ceq AE_space by eventually_elim (auto simp: minC)
  have Uc: "AE w in M. continuous_on {0..} (\<lambda>t. ?U t w)"
    using Ueq xc by eventually_elim
      (subst continuous_on_cong[where g="\<lambda>t. ?x (ito_stop \<tau> t w) w"], auto intro: continuous_on_ito_stop)
  have Vc: "AE w in M. continuous_on {0..} (\<lambda>t. ?V t w)"
    using Apaths by eventually_elim (auto intro: continuous_on_ito_stop)
  obtain B where BP: "predictable_process M F 0 B" and Beq: "AE w in M. \<forall>t\<ge>0. B t w = ?V t w"
    by (rule AE_continuous_adapted_predictable_version[OF predictable_ito_stop_adapted[OF stop AP] Vc])
  interpret B: predictable_process M F 0 B by (rule BP)
  interpret U: martingale M F 0 ?U by (rule PM)
  have BA: "adapted F B borel" by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF B.adapted_process_axioms])
  have UA: "adapted F ?U borel" by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF U.adapted_process_axioms])
  have ae: "AE w in M. \<forall>t\<ge>0. ?Q t w = (?U t w)^2 - B t w"
    using CQ Ueq Beq by eventually_elim auto
  have CM: "martingale M F 0 (\<lambda>t w. (?U t w)^2 - B t w)"
  proof (rule martingale_fixed_time_AE_cong[OF QM])
    show "adapted F (\<lambda>t w. (?U t w)^2 - B t w) borel"
      unfolding power2_eq_square by (rule adapted_real_diff[OF adapted_real_mult[OF UA UA] BA])
    show "AE w in M. ?Q t w = (?U t w)^2 - B t w" if "0 \<le> t" for t
      using ae by eventually_elim (use that in auto)
  qed
  have Bpaths: "AE w in M. B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B s w \<le> B t w)"
    using Apaths Vc Beq
  proof eventually_elim
    fix w assume v: "continuous_on {0..} (\<lambda>t. ?V t w)" and b: "\<forall>t\<ge>0. B t w = ?V t w"
      and a: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    have "continuous_on {0..} (\<lambda>t. B t w)"
      by (subst continuous_on_cong[where g="\<lambda>t. ?V t w"]) (use b v in auto)
    moreover have "B s w \<le> B t w" if st: "0 \<le> s" "s \<le> t" for s t
    proof -
      have m: "A r w \<le> A q w" if "0 \<le> r" "r \<le> q" for r q using a that by blast
      have "?V s w \<le> ?V t w" by (rule m[OF ito_stop_nonneg monoD[OF ito_stop_mono st(2)]])
      with b st show ?thesis by auto
    qed
    ultimately show "B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B s w \<le> B t w)"
      using a b by auto
  qed
  have BI: "integrable M (B t)" if t: "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. max 0 K"])
    show "integrable M (\<lambda>_. max 0 K)" by simp
    show "B t \<in> borel_measurable M" by (rule measurable_F_imp_M[OF adaptedD[OF BA t]])
    show "AE w in M. norm (B t w) \<le> norm (max 0 K)"
      using Bpaths bound Beq
    proof eventually_elim
      fix w assume p: "B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
        (\<forall>s q. 0 \<le> s \<longrightarrow> s \<le> q \<longrightarrow> B s w \<le> B q w)"
        and b: "\<forall>t\<ge>0. A (ito_stop \<tau> t w) w \<le> K" and eq: "\<forall>t\<ge>0. B t w = ?V t w"
      from p have z: "B 0 w = 0" and m: "\<forall>s q. 0 \<le> s \<longrightarrow> s \<le> q \<longrightarrow> B s w \<le> B q w" by blast+
      have "0 \<le> B t w" using m[rule_format, OF order_refl t] z by simp
      moreover have "B t w \<le> K" using b eq t by auto
      ultimately show "norm (B t w) \<le> norm (max 0 K)" by simp
    qed
  qed
  have U2: "integrable M (\<lambda>w. (?U t w)^2)" if t: "0 \<le> t" for t
    using Bochner_Integration.integrable_add[OF martingale.integrable[OF CM t] BI[OF t]] by simp
  have "ito_driver M F ?U B"
    by (intro ito_driver.intro ito_driver_axioms.intro PM U2 Uc BP Bpaths BI CM) unfold_locales
  then show thesis by (rule that) (use Ueq Beq in \<open>eventually_elim, auto\<close>)
qed

text \<open>An exhaustion for a raw monitor majorizing the bracket yields actual
  square-integrable stages. This step uses no unstopped driver locale.
  The monitor's other contribution (for example a path energy) is not
  part of the martingale witnesses.\<close>

lemma bounded_local_driver_exhaustion:
  fixes X A D :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and AP: "predictable_process M F 0 A"
    and Apaths: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)"
    and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and d: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> d q \<in> borel_measurable (F q)"
    and Dpaths: "AE w in M. D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. D t w) \<and> mono_on {0..} (\<lambda>t. D t w)"
    and obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. d q w = ennreal (D q w)"
    and dom: "AE w in M. \<forall>t\<ge>0. A t w \<le> D t w"
  obtains \<tau> U B where "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))" "\<And>n. ito_driver M F (U n) (B n)"
    "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> n) t w) w \<le> real (Suc n) \<and>
        U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (\<tau> n) t w) w)"
proof -
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w"
    using exhaust
  proof eventually_elim
    fix w assume r: "\<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" and s: "\<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    show "\<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w"
    proof (intro allI impI)
      fix t :: real assume "0 \<le> t"
      then obtain i j where "ennreal t < \<rho> i w" "ennreal t < \<sigma> j w" using r s by blast
      then have "ennreal t < \<rho> (max i j) w \<and> ennreal t < \<sigma> (max i j) w"
        using monoD[OF mono(1), of i "max i j" w] monoD[OF mono(2), of j "max i j" w] by (auto intro: less_le_trans)
      then show "\<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w" by blast
    qed
  qed
  obtain \<tau> where \<tau>: "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))" "\<And>n w. \<tau> n w \<le> \<rho> n w" "\<And>n w. \<tau> n w \<le> \<sigma> n w"
    "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
  proof (rule ito_raw_monitor_exhaustion[OF d Dpaths obs stops mono ex])
    fix \<tau>
    assume S: "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
      "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))" "\<And>n w. \<tau> n w \<le> \<rho> n w" "\<And>n w. \<tau> n w \<le> \<sigma> n w"
      "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
        (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
    show thesis by (rule that[OF S])
  qed
  have bnd: "AE w in M. \<forall>t\<ge>0. A (ito_stop (\<tau> n) t w) w \<le> real (Suc n)" for n
    using dom \<tau>(6)
  proof eventually_elim
    fix w assume dom: "\<forall>t\<ge>0. A t w \<le> D t w" and b: "(\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
    from b have b: "\<forall>n t. 0 \<le> t \<longrightarrow> D (ito_stop (\<tau> n) t w) w \<le> real (Suc n)" by blast
    show "\<forall>t\<ge>0. A (ito_stop (\<tau> n) t w) w \<le> real (Suc n)"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "A (ito_stop (\<tau> n) t w) w \<le> real (Suc n)"
        by (rule order_trans[OF dom[rule_format, OF ito_stop_nonneg] b[rule_format, of t n, OF t]])
    qed
  qed
  let ?P = "\<lambda>n U B. ito_driver M F U B \<and>
    (AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and> B t w = A (ito_stop (\<tau> n) t w) w)"
  have stages: "\<exists>U B. ?P n U B" for n
    by (rule ito_bounded_local_driver[OF \<tau>(1) \<tau>(4) \<tau>(5) Xc AP Apaths Y C Ye Ce bnd, of n]) blast
  have "\<forall>n. \<exists>U B. ?P n U B" by (rule allI stages)+
  from choice[OF this] obtain U where "\<forall>n. \<exists>B. ?P n (U n) B" ..
  from choice[OF this] obtain B where P: "\<forall>n. ?P n (U n) (B n)" ..
  have AE: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow>
      U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (\<tau> n) t w) w"
    unfolding AE_all_countable using P by blast
  show thesis
    by (rule that[of \<tau> U B, OF \<tau>(1-3) _]) (use P in blast, use \<tau>(6) AE in \<open>eventually_elim, blast\<close>)
qed


end

subsection \<open>Localizing the driver and predictable energy together\<close>

context ito_bracket
begin

lemma local_energy_driver_exhaustion:
  fixes X H :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)"
    and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_path_energy H (real (Suc n)) w < top"
  obtains \<tau> U B where "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))" "\<And>n. ito_driver M F (U n) (B n)"
    "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and>
        B n t w = A (ito_stop (\<tau> n) t w) w \<and>
        ito_bracket.ito_path_energy M (B n) H t w = ito_path_energy H (ito_stop (\<tau> n) t w) w \<and>
        ito_path_energy H (ito_stop (\<tau> n) t w) w \<le> ennreal (real (Suc n)))"
    "\<And>n T. 0 \<le> T \<Longrightarrow> (\<integral>\<^sup>+z. ennreal ((case_prod H z)^2) \<partial>ito_horizon.bracket_energy M F (B n) T) \<le> ennreal (real (Suc n))"
    "\<And>n T. 0 \<le> T \<Longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (B n) T)"
proof -
  let ?K = "\<lambda>t w. enn2real (ito_path_energy H t w)"
  let ?D = "\<lambda>t w. A t w + ?K t w"
  obtain k G where km: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
    and aeG: "AE w in M. w \<in> G" and good: "\<And>w. w \<in> G \<Longrightarrow> w \<in> bracket_good"
    and k: "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = ito_path_energy H q w"
    and Kfin: "\<And>t w. 0 \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ito_path_energy H t w < top"
    and Kmono: "\<And>s t w. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ?K s w \<le> ?K t w"
    and Kc: "\<And>w. w \<in> G \<Longrightarrow> continuous_on {0..} (\<lambda>t. ?K t w)"
    by (rule path_energy_rational_versions[OF H fin]) blast
  have Az: "A 0 w = 0" and Ac: "continuous_on {0..} (\<lambda>t. A t w)"
    and Am: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> A s w \<le> A t w"
    if "w \<in> G" for w
    using bracket_good_properties good[OF that] by blast+
  have An: "0 \<le> A t w" if "0 \<le> t" "w \<in> G" for t w
    using Am[OF that(2) order_refl that(1)] Az[OF that(2)] by simp
  let ?d = "\<lambda>q w. ennreal (A q w) + k q w"
  have dm: "?d q \<in> borel_measurable (F q)" if "q \<in> \<rat>" "0 \<le> q" for q
    using km[OF that] bracket_evaluation_measurable[OF that(2)] by measurable
  have paths: "AE w in M. ?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
    using aeG
  proof eventually_elim
    fix w assume w: "w \<in> G"
    show "?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
      by (intro conjI continuous_intros Ac[OF w] Kc[OF w])
        (auto simp: Az[OF w] mono_on_def intro!: add_mono Am[OF w] Kmono[OF _ _ w])
  qed
  have obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. ?d q w = ennreal (?D q w)"
    using aeG
  proof eventually_elim
    fix w assume w: "w \<in> G"
    show "\<forall>q\<in>\<rat> \<inter> {0..}. ?d q w = ennreal (?D q w)"
      by (intro ballI) (auto simp: k[OF _ _ w] ennreal_plus[OF An[OF _ w] enn2real_nonneg]
         Kfin[OF _ w])
  qed
  have dom: "AE w in M. \<forall>t\<ge>0. A t w \<le> ?D t w" by simp
  obtain \<tau> U B where S: "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))" "\<And>n. ito_driver M F (U n) (B n)"
    and stages: "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (\<tau> n) t w) w \<le> real (Suc n) \<and>
        U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (\<tau> n) t w) w)"
    by (rule bounded_local_driver_exhaustion[OF Xc A_predictable A_paths stops mono exhaust Y C Ye Ce dm paths obs dom]) (assumption | rule that)+
  have B: "ito_bracket M F (B n)" for n
  proof -
    interpret S: ito_driver M F "U n" "B n" by (rule S(4))
    show ?thesis by (rule S.bracket.ito_bracket_axioms)
  qed
  have Bg: "AE w in M. \<forall>n. w \<in> ito_bracket.bracket_good M (B n)"
    unfolding AE_all_countable using ito_bracket.bracket_good_properties[OF B] by blast
  have ae: "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and>
        B n t w = A (ito_stop (\<tau> n) t w) w \<and>
        ito_bracket.ito_path_energy M (B n) H t w = ito_path_energy H (ito_stop (\<tau> n) t w) w \<and>
        ito_path_energy H (ito_stop (\<tau> n) t w) w \<le> ennreal (real (Suc n)))"
    using stages aeG Bg
  proof eventually_elim
    fix w assume stage: "(\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (\<tau> n) t w) w \<le> real (Suc n) \<and>
        U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (\<tau> n) t w) w)"
      and w: "w \<in> G" and bg: "\<forall>n. w \<in> ito_bracket.bracket_good M (B n)"
    have path: "ito_bracket.ito_path_energy M (B n) H t w = ito_path_energy H (ito_stop (\<tau> n) t w) w"
      if t: "0 \<le> t" for n t
    proof -
      interpret T: ito_bracket_prefix M F A t
        by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro ito_bracket_axioms t)
      show ?thesis by (rule T.stopped_path_energy[OF B good[OF w]]) (use bg stage in blast)+
    qed
    have bound: "ito_path_energy H (ito_stop (\<tau> n) t w) w \<le> ennreal (real (Suc n))" if "0 \<le> t" for n t
    proof -
      let ?r = "ito_stop (\<tau> n) t w"
      have d: "?D ?r w \<le> real (Suc n)" using stage that by blast
      have "0 \<le> A ?r w" by (rule An[OF ito_stop_nonneg w])
      then have "?K ?r w \<le> real (Suc n)" using d by linarith
      then show ?thesis by (metis Kfin[OF ito_stop_nonneg w] ennreal_enn2real ennreal_leI)
    qed
    from stage path bound show "(\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and>
        B n t w = A (ito_stop (\<tau> n) t w) w \<and>
        ito_bracket.ito_path_energy M (B n) H t w = ito_path_energy H (ito_stop (\<tau> n) t w) w \<and>
        ito_path_energy H (ito_stop (\<tau> n) t w) w \<le> ennreal (real (Suc n)))" by blast
  qed
  show thesis
  proof (rule that[OF S ae])
    fix n :: nat and T :: real assume T: "0 \<le> T"
    interpret T: ito_horizon M F "U n" "B n" T
      by (intro ito_horizon.intro[OF S(4)] ito_horizon_axioms.intro T)
    let ?f = "\<lambda>z. (case_prod H z)^2"
    have bd: "AE w in M. T.bracket.ito_path_energy H T w \<le> ennreal (real (Suc n))"
      using ae
    proof eventually_elim
      fix w assume a: "(\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
        (\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (\<tau> n) t w) w - X 0 w \<and>
          B n t w = A (ito_stop (\<tau> n) t w) w \<and>
          ito_bracket.ito_path_energy M (B n) H t w = ito_path_energy H (ito_stop (\<tau> n) t w) w \<and>
          ito_path_energy H (ito_stop (\<tau> n) t w) w \<le> ennreal (real (Suc n)))"
      from a[THEN conjunct2, rule_format, OF T, of n] show
        "T.bracket.ito_path_energy H T w \<le> ennreal (real (Suc n))" by simp
    qed
    have "(\<integral>\<^sup>+w. T.bracket.ito_path_energy H T w \<partial>M) \<le> (\<integral>\<^sup>+w. ennreal (real (Suc n)) \<partial>M)"
      by (rule nn_integral_mono_AE[OF bd])
    then show b: "(\<integral>\<^sup>+z. ennreal (?f z) \<partial>T.bracket_energy) \<le> ennreal (real (Suc n))"
      unfolding T.predictable_bracket_energy_square(2)[OF H] by (simp add: emeasure_space_1)
    then have lt: "(\<integral>\<^sup>+z. ennreal (?f z) \<partial>T.bracket_energy) < top"
      by (rule le_less_trans) simp
    have m: "case_prod H \<in> borel_measurable T.bracket_energy" by (rule T.predictable_bracket_energy_square(1)[OF H])
    have "integrable T.bracket_energy ?f"
      unfolding integrable_iff_bounded using m lt by (simp add: real_norm_def)
    then show "case_prod H \<in> ito_L2_space T.bracket_energy" using m by (simp add: ito_L2_space_iff)
  qed
qed

end

subsection \<open>Integrating grid cutoffs at arbitrary stops\<close>

context ito_horizon
begin

lemma ito_cutoff_L2:
  assumes stop: "ito_stopping_time M F \<tau>" and H: "H \<in> ito_L2_space bracket_energy"
  shows "ito_cutoff M \<tau> H \<in> ito_L2_space bracket_energy"
proof -
  let ?J = "ito_stop_event M \<tau>"
  have J: "?J \<inter> space bracket_energy \<in> sets bracket_energy"
    using predictable_ito_stop_event[OF stop] by (auto simp: sets_restrict_space)
  have Hm: "H \<in> borel_measurable bracket_energy" using H by (simp add: ito_L2_space_iff)
  have M: "ito_cutoff M \<tau> H \<in> borel_measurable bracket_energy"
    unfolding ito_cutoff_def by (intro measurable_If_set J Hm) simp
  show ?thesis by (rule Lp_domination(1)[OF M H], rule AE_I2) (simp add: ito_cutoff_def)
qed

lemma ito_cutoff_ceiling_L2:
  assumes stop: "ito_stopping_time M F \<tau>" and H: "H \<in> ito_L2_space bracket_energy"
  shows "(\<lambda>n. ito_L2_dist bracket_energy (ito_cutoff M (ito_stop_ceiling T \<tau> n) H)
                    (ito_cutoff M \<tau> H)) \<longlonglongrightarrow> 0"
proof -
  let ?f = "\<lambda>s. ito_cutoff M s H"
  have M: "?f s \<in> borel_measurable bracket_energy" if "ito_stopping_time M F s" for s
    using ito_cutoff_L2[OF that H] by (simp add: ito_L2_space_iff)
  have m: "(\<lambda>z. \<bar>H z\<bar>) \<in> space\<^sub>N (Lp_space (ennreal 2) bracket_energy)"
    using H by (simp add: ito_L2_space_iff borel_measurable_abs)
  have lim: "AE z in bracket_energy. (\<lambda>n. ?f (ito_stop_ceiling T \<tau> n) z) \<longlonglongrightarrow> ?f \<tau> z"
  proof (rule AE_I2)
    fix z assume z: "z \<in> space bracket_energy"
    obtain t w where zw: "z = (t,w)" by (cases z)
    have t: "t \<in> {0..T}" and w: "w \<in> space M" using z zw by auto
    let ?c = "\<lambda>s. ito_stop s T w"
    have test: "?f s z = (if t \<le> ?c s then H z else 0)" for s
    proof -
      have "t \<le> ?c s \<longleftrightarrow> ennreal t \<le> s w"
        using t by (subst ennreal_le_iff[OF ito_stop_nonneg, symmetric, of t s T w]) (auto intro: ennreal_leI)
      then show ?thesis using t w by (simp add: zw ito_cutoff_def ito_stop_event_def)
    qed
    have "eventually (\<lambda>n. ?f (ito_stop_ceiling T \<tau> n) z = ?f \<tau> z) sequentially"
    proof (cases "t \<le> ?c \<tau>")
      case True
      have "t \<le> ?c (ito_stop_ceiling T \<tau> n)" for n
        by (rule order_trans[OF True ito_stop_ceiling_bounds(1)[OF horizon_nonnegative]])
      with True show ?thesis unfolding test by (intro always_eventually) simp
    next
      case False
      have "eventually (\<lambda>n. ?c (ito_stop_ceiling T \<tau> n) < t) sequentially"
        by (rule order_tendstoD(2)[OF ito_stop_ceiling_tendsto[OF horizon_nonnegative]]) (use False in simp)
      then show ?thesis unfolding test by eventually_elim (simp add: False not_le)
    qed
    then show "(\<lambda>n. ?f (ito_stop_ceiling T \<tau> n) z) \<longlonglongrightarrow> ?f \<tau> z" by (rule tendsto_eventually)
  qed
  have bd: "AE z in bracket_energy. \<bar>?f (ito_stop_ceiling T \<tau> n) z\<bar> \<le> \<bar>H z\<bar>" for n
    by (rule AE_I2) (simp add: ito_cutoff_def)
  from Lp_domination_limit(2)[OF M[OF stop] M[OF ito_stopping_time_ceiling[OF stop horizon_nonnegative]] m lim bd]
  show ?thesis unfolding tendsto_in\<^sub>N_def ennreal_numeral .
qed

lemma ito_terminal_integral_cutoff_grid:
  assumes stop: "ito_stopping_time M F \<tau>" and S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
    and g: "ito_energy_grid bs C" "ito_horizon.ito_energy_grid M F B T bs C"
  shows "ito_horizon.ito_terminal_integral M F U B T
      (ito_L2_class (ito_horizon.bracket_energy M F B T) (ito_grid_input bs C)) =
    ito_terminal_integral (ito_L2_class bracket_energy (ito_cutoff M \<tau> (ito_grid_input bs C)))"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro horizon_nonnegative)
  let ?H = "ito_grid_input bs C"
  let ?K = "ito_cutoff M \<tau> ?H"
  let ?f = "\<lambda>n. ito_cutoff M (ito_stop_ceiling T \<tau> n) ?H"
  let ?v = "ito_grid_sum U 0 bs C T"
  have p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C" using g(1) by (auto simp: ito_energy_grid_def)
  have HL2: "?H \<in> ito_L2_space bracket_energy" by (rule ito_energy_grid_L2(1)[OF g(1)])
  have K: "?K \<in> ito_L2_space bracket_energy" by (rule ito_cutoff_L2[OF stop HL2])
  have f: "?f n \<in> ito_L2_space bracket_energy" for n
    by (rule ito_cutoff_L2[OF ito_stopping_time_ceiling[OF stop horizon_nonnegative] HL2])
  let ?P = "\<lambda>n (rs,D). ito_energy_grid rs D \<and>
    (AE z in bracket_energy. ito_grid_input rs D z = ?f n z) \<and>
    (AE w in M. ito_grid_sum X 0 rs D T w = ito_grid_sum X 0 bs C (ito_stop (ito_stop_ceiling T \<tau> n) T w) w)"
  have "\<forall>n. \<exists>pair. ?P n pair"
  proof
    fix n
    show "\<exists>pair. ?P n pair"
    proof (rule ito_grid_cutoff_finite_stop[OF ito_stopping_time_ceiling[OF stop horizon_nonnegative]
        finite_ito_stop_ceiling[OF horizon_nonnegative] p])
      fix rs D assume grid: "ito_partition 0 T rs" and past: "ito_past_measurable F 0 rs D"
        and inp: "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input rs D z = ?f n z"
        and sum: "\<And>t w. t \<in> {0..T} \<Longrightarrow> w \<in> space M \<Longrightarrow>
          ito_grid_sum X 0 rs D t w = ito_grid_sum X 0 bs C (ito_stop (ito_stop_ceiling T \<tau> n) t w) w"
      have ae: "AE z in bracket_energy. ito_grid_input rs D z = ?f n z"
        by (rule AE_I2) (unfold space_bracket_energy, rule inp)
      have m: "ito_grid_input rs D \<in> borel_measurable bracket_energy"
        by (rule measurable_ito_step_bracket_energy[OF order_refl grid past])
      have L2: "ito_grid_input rs D \<in> ito_L2_space bracket_energy"
        by (rule Lp_domination(1)[OF m f[of n]]) (use ae in \<open>eventually_elim, simp\<close>)
      have rg: "ito_energy_grid rs D"
        using L2 grid past ito_step_square_integrable_iff[OF order_refl grid past]
        by (simp add: ito_energy_grid_def ito_L2_space_iff case_prod_unfold)
      have "AE w in M. ito_grid_sum X 0 rs D T w = ito_grid_sum X 0 bs C (ito_stop (ito_stop_ceiling T \<tau> n) T w) w"
        by (rule AE_I2, rule sum) (simp_all add: horizon_nonnegative)
      then show ?thesis using rg ae by (intro exI[of _ "(rs,D)"]) simp
    qed
  qed
  from choice[OF this] obtain pairs where pairs: "\<forall>n. ?P n (pairs n)"
    by (elim exE) (rule that, assumption)
  let ?rs = "fst \<circ> pairs" and ?D = "snd \<circ> pairs"
  let ?J = "\<lambda>n. ito_grid_input (?rs n) (?D n)"
  let ?u = "\<lambda>n. ito_grid_sum X 0 (?rs n) (?D n) T"
  let ?s = "\<lambda>n w. ito_grid_sum X 0 bs C (ito_stop (ito_stop_ceiling T \<tau> n) T w) w"
  have rg: "ito_energy_grid (?rs n) (?D n)" and ae: "AE z in bracket_energy. ?J n z = ?f n z"
    and sum: "AE w in M. ?u n w = ?s n w" for n
    using spec[OF pairs, of n] by (simp_all add: case_prod_unfold)
  obtain Y where Y: "ito_terminal_approx ?K Y" using ito_terminal_approx_exists[OF K] by blast
  have LY: "Y \<in> ito_L2_space M" using Y unfolding ito_terminal_approx_def by blast
  have cls: "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy ?K)"
    using Y by (rule ito_terminal_integral_rep[OF K, THEN iffD2])
  have "ito_L2_dist M (?u n) Y = ito_L2_dist bracket_energy (?f n) ?K" for n
  proof -
    have r: "?u n \<in> ito_terminal_integral (ito_L2_class bracket_energy (?J n))"
      unfolding ito_terminal_integral_grid[OF rg[of n]]
      using ito_energy_grid_L2(2)[OF rg, of n] by (simp add: ito_L2_class_def)
    show ?thesis unfolding ito_terminal_integral_isometry[OF ito_energy_grid_L2(1)[OF rg] K r cls]
      by (rule ito_L2_dist_cong_AE_left[OF ito_energy_grid_L2(1)[OF rg] f ae])
  qed
  then have lim: "tendsto_in\<^sub>N (Lp_space 2 M) ?u Y"
    unfolding tendsto_in\<^sub>N_def using ito_cutoff_ceiling_L2[OF stop HL2] by simp
  obtain r where r: "strict_mono r" "AE w in M. (\<lambda>n. ?u (r n) w) \<longlonglongrightarrow> Y w"
    using Lp_tendsto_AE_subseq[of 2 M ?u Y] lim ito_energy_grid_L2(2)[OF rg] LY by auto
  have AE: "AE w in M. \<forall>n. ?u n w = ?s n w" unfolding AE_all_countable by (intro allI sum)
  have vl: "AE w in M. (\<lambda>n. ?s n w) \<longlonglongrightarrow> ?v w"
    using ito_grid_sum_process(5)[OF g(1)] eq
  proof eventually_elim
    fix w assume cont: "continuous_on {0..} (\<lambda>t. ito_grid_sum X 0 bs C t w)"
      and eq: "\<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
    have v: "?v w = ito_grid_sum X 0 bs C (ito_stop \<tau> T w) w"
      by (rule ito_grid_sum_stop[OF order_refl horizon_nonnegative p(1)]) (use eq in blast)
    show "(\<lambda>n. ?s n w) \<longlonglongrightarrow> ?v w" unfolding v
      by (rule continuous_on_tendsto_compose[OF cont ito_stop_ceiling_tendsto[OF horizon_nonnegative]]) simp_all
  qed
  have yeq: "AE w in M. ?v w = Y w" using vl AE r(2)
  proof eventually_elim
    fix w assume l: "(\<lambda>n. ?s n w) \<longlonglongrightarrow> ?v w" and e: "\<forall>n. ?u n w = ?s n w"
      and y: "(\<lambda>n. ?u (r n) w) \<longlonglongrightarrow> Y w"
    have seq: "(\<lambda>n. ?u (r n) w) = (\<lambda>n. ?s n w) \<circ> r"
    proof (rule ext)
      fix n
      show "?u (r n) w = ((\<lambda>n. ?s n w) \<circ> r) n"
        using spec[OF e, of "r n"] by (simp only: comp_apply)
    qed
    have "(\<lambda>n. ?u (r n) w) \<longlonglongrightarrow> ?v w"
      unfolding seq by (rule LIMSEQ_subseq_LIMSEQ[OF l r(1)])
    then show "?v w = Y w" by (rule LIMSEQ_unique[OF _ y])
  qed
  from ito_L2_class_eq_iff[OF S.ito_energy_grid_L2(2)[OF g(2)] LY, THEN iffD2, OF yeq]
  show ?thesis unfolding S.ito_terminal_integral_grid[OF g(2)] ito_terminal_integral_class[OF K Y] .
qed

end

lemma ito_step_map_values:
  assumes grid: "ito_partition a T bs" and zero: "f 0 = 0"
  shows "ito_step a bs (\<lambda>b w. f (C b w)) t w = f (ito_step a bs C t w)"
  using grid
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have p: "ito_partition b T bs" by simp
  show ?case
  proof (cases "t \<in> {a<..b}")
    case True
    then show ?thesis by (simp only: ito_step_head[OF p True])
  next
    case False
    then show ?thesis using Cons.IH[OF p] by (simp only: ito_step.simps False if_False add_0_left)
  qed
qed (simp add: zero)

context ito_horizon
begin

lemma ito_bounded_grid_approximation:
  assumes H: "H \<in> ito_L2_space bracket_energy" and eps: "0 < e"
  obtains bs C where "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
    "\<exists>K. \<forall>b w. \<bar>C b w\<bar> \<le> K"
    "ito_L2_dist bracket_energy (ito_grid_input bs C) H < e"
proof -
  obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and lim: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_elementary_dense[OF H]) blast
  have half: "0 < e/2" using eps by simp
  from order_tendstoD(2)[OF lim half] obtain n where n: "ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H < e/2"
    unfolding eventually_sequentially by blast
  let ?ps = "bs n" and ?C = "C n"
  let ?J = "ito_grid_input ?ps ?C"
  have p: "ito_partition 0 T ?ps" "ito_past_measurable F 0 ?ps ?C" using g[of n] by (simp_all add: ito_energy_grid_def)
  have JL: "?J \<in> ito_L2_space bracket_energy" by (rule ito_energy_grid_L2(1)[OF g])
  let ?clip = "\<lambda>(k::nat) (r::real). if \<bar>r\<bar> \<le> real k then r else 0"
  let ?D = "\<lambda>k b w. ?clip k (?C b w)"
  have pm: "ito_past_measurable F a ps (\<lambda>b w. ?clip k (C' b w))" if "ito_past_measurable F a ps C'"
    for a ps C' k
    using that
  proof (induction ps arbitrary: a)
    case (Cons b ps)
    then have "C' b \<in> borel_measurable (F a)" by simp
    then have "(\<lambda>w. ?clip k (C' b w)) \<in> borel_measurable (F a)" by measurable
    then show ?case using Cons.IH Cons.prems by simp
  qed simp
  note pm = pm[OF p(2)]
  have bd: "\<bar>?D k b w\<bar> \<le> real k" for k b w by simp
  have gr: "ito_energy_grid ?ps (?D k)" for k
    by (rule ito_energy_grid_bounded[OF p(1) pm, where K="\<lambda>_. real k"]) (rule bd)
  let ?u = "\<lambda>k. ito_grid_input ?ps (?D k)"
  have inp: "?u k z = ?clip k (?J z)" for k z
    by (cases z) (simp only: case_prod_conv, rule ito_step_map_values[OF p(1), where f="?clip k"], simp)
  have conv: "AE z in bracket_energy. (\<lambda>k. ?u k z) \<longlonglongrightarrow> ?J z"
  proof (rule AE_I2, rule tendsto_eventually)
    fix z
    show "eventually (\<lambda>k. ?u k z = ?J z) sequentially"
    proof -
      obtain k :: nat where k: "\<bar>?J z\<bar> < real k" using reals_Archimedean2 by blast
      show ?thesis unfolding eventually_sequentially
        by (rule exI[of _ k]) (use k in \<open>auto simp: inp intro: less_le_trans\<close>)
    qed
  qed
  have M: "?J \<in> borel_measurable bracket_energy" "?u k \<in> borel_measurable bracket_energy" for k
    using JL ito_energy_grid_L2(1)[OF gr, of k] by (simp_all add: ito_L2_space_iff)
  have m: "(\<lambda>z. \<bar>?J z\<bar>) \<in> space\<^sub>N (Lp_space (ennreal 2) bracket_energy)"
    using JL by (simp add: ito_L2_space_iff borel_measurable_abs)
  have d: "AE z in bracket_energy. \<bar>?u k z\<bar> \<le> \<bar>?J z\<bar>" for k by (intro AE_I2) (simp add: inp)
  have "(\<lambda>k. ito_L2_dist bracket_energy (?u k) ?J) \<longlonglongrightarrow> 0"
    using Lp_domination_limit(2)[OF M(1) M(2) m conv d] unfolding tendsto_in\<^sub>N_def ennreal_numeral .
  from order_tendstoD(2)[OF this half] obtain k where k: "ito_L2_dist bracket_energy (?u k) ?J < e/2"
    unfolding eventually_sequentially by blast
  have "ito_L2_dist bracket_energy (?u k) H < e"
    using ito_L2_dist_triangle[OF ito_energy_grid_L2(1)[OF gr[of k]] JL, of H] k n by linarith
  then show thesis by (rule that[OF p(1) pm, rotated]) (use bd in blast)
qed

lemma ito_terminal_integral_cutoff:
  assumes stop: "ito_stopping_time M F \<tau>" and S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
  shows "ito_horizon.ito_terminal_integral M F U B T (ito_L2_class (ito_horizon.bracket_energy M F B T) H) =
    ito_terminal_integral (ito_L2_class bracket_energy (ito_cutoff M \<tau> H))"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro horizon_nonnegative)
  let ?cut = "ito_cutoff M \<tau>"
  have beq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w" using eq by eventually_elim auto
  note cut = stopped_bracket_energy_cutoff_L2(1)[OF stop S beq]
  have KH: "?cut H \<in> ito_L2_space bracket_energy" by (rule cut[OF H])
  obtain Y Z where Y: "ito_terminal_approx (?cut H) Y" and Z: "S.ito_terminal_approx H Z"
    using ito_terminal_approx_exists[OF KH] S.ito_terminal_approx_exists[OF H] by blast
  have LY: "Y \<in> ito_L2_space M" and LZ: "Z \<in> ito_L2_space M"
    using Y Z unfolding ito_terminal_approx_def S.ito_terminal_approx_def by blast+
  have yr: "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy (?cut H))"
    by (rule ito_terminal_integral_rep[OF KH, THEN iffD2, OF Y])
  have zr: "Z \<in> S.ito_terminal_integral (ito_L2_class S.bracket_energy H)"
    by (rule S.ito_terminal_integral_rep[OF H, THEN iffD2, OF Z])
  have small: "ito_L2_dist M Y Z < 2 * e" if epos: "0 < e" for e
  proof -
    obtain bs C where p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
      and bd: "\<exists>K. \<forall>b w. \<bar>C b w\<bar> \<le> K"
      and d: "ito_L2_dist S.bracket_energy (ito_grid_input bs C) H < e"
      by (rule S.ito_bounded_grid_approximation[OF H epos]) blast
    obtain K where K: "\<And>b w. \<bar>C b w\<bar> \<le> K" using bd by blast
    have g: "ito_energy_grid bs C" "S.ito_energy_grid bs C"
      by (rule ito_energy_grid_bounded[OF p, where K="\<lambda>_. K"], rule K,
        rule S.ito_energy_grid_bounded[OF p, where K="\<lambda>_. K"], rule K)
    let ?J = "ito_grid_input bs C" and ?V = "ito_grid_sum U 0 bs C T"
    have j: "?J \<in> ito_L2_space S.bracket_energy" and lv: "?V \<in> ito_L2_space M"
      using S.ito_energy_grid_L2[OF g(2)] by blast+
    have vs: "?V \<in> S.ito_terminal_integral (ito_L2_class S.bracket_energy ?J)"
      unfolding S.ito_terminal_integral_grid[OF g(2)] using lv by (simp add: ito_L2_class_def)
    have vo: "?V \<in> ito_terminal_integral (ito_L2_class bracket_energy (?cut ?J))"
      using vs unfolding ito_terminal_integral_cutoff_grid[OF stop S eq g] .
    have dy: "ito_L2_dist M ?V Y = ito_L2_dist S.bracket_energy ?J H"
      using ito_terminal_integral_isometry[OF cut[OF j] KH vo yr]
        stopped_bracket_energy_cutoff_dist[OF stop S beq j H] by simp
    have dz: "ito_L2_dist M ?V Z = ito_L2_dist S.bracket_energy ?J H"
      by (rule S.ito_terminal_integral_isometry[OF j H vs zr])
    show ?thesis using ito_L2_dist_triangle[OF LY lv, of Z] dy dz d
      unfolding ito_L2_dist_commute[of M Y ?V] by linarith
  qed
  have "ito_L2_dist M Y Z = 0"
  proof (rule ccontr)
    assume nz: "ito_L2_dist M Y Z \<noteq> 0"
    have p: "0 < ito_L2_dist M Y Z"
      using Norm_nonneg[of "Lp_space 2 M" "Y - Z"] nz by linarith
    then have "0 < ito_L2_dist M Y Z / 2" by simp
    from small[OF this] show False by simp
  qed
  then have "ito_L2_class M Y = ito_L2_class M Z"
    using ito_L2_dist_zero_iff[OF LY LZ] ito_L2_class_eq_iff[OF LY LZ] by blast
  then show ?thesis unfolding ito_terminal_integral_class[OF KH Y] S.ito_terminal_integral_class[OF H Z] by simp
qed
lemma ito_integral_process_cutoff:
  assumes stop: "ito_stopping_time M F \<tau>"
    and S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
    and Y: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at (ito_cutoff M \<tau> H) t"
    and Z: "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in>
      ito_horizon.ito_terminal_integral M F U B t (ito_L2_class (ito_horizon.bracket_energy M F B t) H)"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y t w"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro horizon_nonnegative)
  have beq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    using eq by eventually_elim auto
  have L2: "ito_cutoff M \<tau> H \<in> ito_L2_space bracket_energy"
    by (rule stopped_bracket_energy_cutoff_L2(1)[OF stop S beq H])
  have "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  proof (rule ito_integral_process_unique[OF L2 Y _ cont])
    fix t assume t: "t \<in> {0..T}"
    then have t': "0 \<le> t" "t \<le> T" by auto
    interpret R: ito_horizon M F X A t by unfold_locales (rule t'(1))
    interpret V: ito_horizon M F U B t
      by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro t'(1))
    let ?E = "{0<..t} \<times> space M"
    have "?E \<in> sets S.bracket_energy" unfolding S.sets_bracket_energy sets_restrict_space
      by (rule image_eqI[of _ _ ?E]) (use t' V.energy_carrier_predictable in auto)
    then have Ht: "H \<in> ito_L2_space V.bracket_energy" unfolding S.bracket_energy_restrict_horizon[OF t']
      by (rule ito_L2_restrict_spaceI[OF _ H])
    from Z[OF t] show "Z t \<in> ito_integral_at (ito_cutoff M \<tau> H) t"
      by (simp only: R.ito_terminal_integral_cutoff[OF stop S eq Ht])
  qed
  then show ?thesis by eventually_elim simp
qed

lemma ito_integral_process_maximal_distance:
  assumes H: "H \<in> ito_L2_space bracket_energy" "K \<in> ito_L2_space bracket_energy"
    and a: "adapted F Y borel" "adapted F Z borel"
    and const: "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T" "\<And>t. T \<le> t \<Longrightarrow> Z t = Z T"
    and r: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> ito_integral_at K t"
    and c: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)" "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  obtains D where "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w - Z t w\<bar> \<le> D w"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy H K)^2"
proof -
  let ?W = "\<lambda>t w. Y t w - Z t w"
  have constW: "?W t = ?W T" if t: "T \<le> t" for t
    using fun_cong[OF const(1)[OF t]] fun_cong[OF const(2)[OF t]] by simp
  have contW: "AE w in M. continuous_on {0..T} (\<lambda>t. ?W t w)"
    using c by eventually_elim (intro continuous_intros)
  have rW: "?W t \<in> ito_integral_at (H - K) t" if t: "t \<in> {0..T}" for t
  proof -
    have t': "0 \<le> t" "t \<le> T" using t by auto
    interpret R: ito_horizon M F X A t by unfold_locales (rule t'(1))
    let ?E = "{0<..t} \<times> space M"
    have E: "?E \<in> sets bracket_energy" unfolding sets_bracket_energy sets_restrict_space
      by (rule image_eqI[of _ _ ?E]) (use t' R.energy_carrier_predictable in auto)
    have L2: "H \<in> ito_L2_space R.bracket_energy" "K \<in> ito_L2_space R.bracket_energy"
      unfolding bracket_energy_restrict_horizon[OF t'] by (rule ito_L2_restrict_spaceI[OF E H(1)], rule ito_L2_restrict_spaceI[OF E H(2)])
    have YZ: "Y t \<in> ito_L2_space M" "Z t \<in> ito_L2_space M"
      using r[OF t] unfolding R.ito_terminal_integral_rep[OF L2(1)] R.ito_terminal_integral_rep[OF L2(2)]
        R.ito_terminal_approx_def by blast+
    have "ito_integral_at (H - K) t = ito_L2_class M (Y t - Z t)"
      using R.ito_terminal_integral_linear[OF L2 r[OF t], of 1 "-1"] by simp
    then show ?thesis using spaceN_diff[OF YZ] by (simp add: ito_L2_class_def minus_fun_def)
  qed
  obtain D where D: "D \<in> ito_L2_space M" "\<forall>w. 0 \<le> D w"
    "AE w in M. \<forall>t\<in>{0..T}. \<bar>?W t w\<bar> \<le> D w"
    "expectation (\<lambda>w. (D w)^2) \<le> 4 * integral\<^sup>L bracket_energy (\<lambda>z. ((H - K) z)^2)"
    by (rule ito_integral_process_maximal[OF spaceN_diff[OF H] adapted_real_diff[OF a] constW rW contW]) blast
  show thesis
  proof (rule that[OF D(1-3)])
    show "expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy H K)^2"
      unfolding ito_L2_dist_sq[OF H] using D(4) by (simp only: minus_fun_def)
  qed
qed

lemma ito_stopped_energy_dist_le:
  assumes stop: "ito_stopping_time M F \<tau>" and S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
    and orig: "H \<in> ito_L2_space bracket_energy" "K \<in> ito_L2_space bracket_energy"
    and stopped: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
      "K \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
  shows "ito_L2_dist (ito_horizon.bracket_energy M F B T) H K \<le> ito_L2_dist bracket_energy H K"
proof -
  let ?cut = "ito_cutoff M \<tau>"
  have sub: "?cut H - ?cut K = ?cut (H - K)" by (rule ext) (simp add: ito_cutoff_def minus_fun_def)
  have H: "(H - K) \<in> ito_L2_space bracket_energy" by (rule spaceN_diff[OF orig])
  have cut_m: "?cut (H - K) \<in> borel_measurable bracket_energy"
    using ito_cutoff_L2[OF stop H] by (simp add: ito_L2_space_iff)
  show ?thesis
    unfolding stopped_bracket_energy_cutoff_dist[OF stop S eq stopped, symmetric] sub
    by (rule Lp_domination(2)[OF cut_m H], rule AE_I2) (simp add: ito_cutoff_def)
qed

text \<open>To sample the original integral, use a progressive representative.
  The stopped slices of that representative are actually adapted; the identity
  holds simultaneously on the horizon, not merely at every fixed time.\<close>

lemma ito_integral_process_stopped:
  assumes stop: "ito_stopping_time M F \<tau>" and S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
    and H: "H \<in> ito_L2_space bracket_energy" "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
    and Y: "progressive_process M F 0 Y" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and Z: "adapted F Z borel" "\<And>t. T \<le> t \<Longrightarrow> Z t = Z T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> ito_horizon.ito_terminal_integral M F U B t
        (ito_L2_class (ito_horizon.bracket_energy M F B t) H)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y (ito_stop \<tau> t w) w"
proof -
  interpret S: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro horizon_nonnegative)
  interpret Y: progressive_process M F 0 Y by (rule Y(1))
  let ?Y = "\<lambda>t w. Y (ito_stop \<tau> t w) w"
  let ?f = "\<lambda>t w. Z t w - ?Y t w"
  have Ya: "adapted F Y borel" by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF Y.adapted_process_axioms])
  have Ys: "adapted F ?Y borel" by (rule progressive_ito_stop_adapted[OF stop Y(1)])
  have beq: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w" using eq by eventually_elim auto
  have cap: "ito_stop \<tau> t w \<in> {0..T}" if "t \<in> {0..T}" for t w using that ito_stop_le[of t \<tau> w] by simp
  have env: "\<exists>D. D \<in> ito_L2_space M \<and> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?f t w\<bar> \<le> D w) \<and>
      expectation (\<lambda>w. (D w)^2) \<le> 16 * e^2" if e: "0 < e" for e
  proof -
    obtain bs C where p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
      and bd: "\<exists>K. \<forall>b w. \<bar>C b w\<bar> \<le> K"
      and d: "ito_L2_dist bracket_energy (ito_grid_input bs C) H < e"
      by (rule ito_bounded_grid_approximation[OF H(1) e]) blast
    obtain K where K: "\<And>b w. \<bar>C b w\<bar> \<le> K" using bd by blast
    have g: "ito_energy_grid bs C" "S.ito_energy_grid bs C"
      by (rule ito_energy_grid_bounded[OF p, where K="\<lambda>_. K"], rule K,
        rule S.ito_energy_grid_bounded[OF p, where K="\<lambda>_. K"], rule K)
    let ?J = "ito_grid_input bs C" and ?P = "ito_grid_sum X 0 bs C" and ?Q = "ito_grid_sum U 0 bs C"
    note J = ito_energy_grid_L2(1)[OF g(1)] S.ito_energy_grid_L2(1)[OF g(2)]
    note P = ito_grid_sum_process[OF g(1)] and Q = S.ito_grid_sum_process[OF g(2)]
    have rp: "?P t \<in> ito_integral_at ?J t" and rq: "?Q t \<in> S.ito_integral_at ?J t" if "t \<in> {0..T}" for t
      using that ito_grid_sum_fixed_time_class[OF _ _ g(1), of t] S.ito_grid_sum_fixed_time_class[OF _ _ g(2), of t] by auto
    interpret P: martingale M F 0 "?P" by (rule P(3))
    interpret Q: martingale M F 0 "?Q" by (rule Q(3))
    have ap: "adapted F ?P borel"
      by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF P.adapted_process_axioms])
    have aq: "adapted F ?Q borel"
      by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF Q.adapted_process_axioms])
    have cp: "AE w in M. continuous_on {0..T} (\<lambda>t. ?P t w)" and cq: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Q t w)"
      using P(5) Q(5) by (eventually_elim; auto intro: continuous_on_subset)+
    obtain D where D: "D \<in> ito_L2_space M"
      "AE w in M. \<forall>t\<in>{0..T}. \<bar>?P t w - Y t w\<bar> \<le> D w"
      "expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy ?J H)^2"
      by (rule ito_integral_process_maximal_distance[OF J(1) H(1) ap Ya P(2) Y(2) rp Y(3) cp Y(4)]) blast
    obtain E where E: "E \<in> ito_L2_space M"
      "AE w in M. \<forall>t\<in>{0..T}. \<bar>?Q t w - Z t w\<bar> \<le> E w"
      "expectation (\<lambda>w. (E w)^2) \<le> 4 * (ito_L2_dist S.bracket_energy ?J H)^2"
      by (rule S.ito_integral_process_maximal_distance[OF J(2) H(2) aq Z(1) Q(2) Z(2) rq Z(3) cq Z(4)]) blast
    have L: "(D + E) \<in> ito_L2_space M" by (rule spaceN_add[OF D(1) E(1)])
    have id: "AE w in M. \<forall>t\<in>{0..T}. ?Q t w = ?P (ito_stop \<tau> t w) w"
      using eq by eventually_elim (auto intro!: ito_grid_sum_stop[OF order_refl _ p(1)])
    have ae: "AE w in M. \<forall>t\<in>{0..T}. \<bar>?f t w\<bar> \<le> (D + E) w"
      using id D(2) E(2)
    proof eventually_elim
      fix w assume id: "\<forall>t\<in>{0..T}. ?Q t w = ?P (ito_stop \<tau> t w) w"
        and d: "\<forall>t\<in>{0..T}. \<bar>?P t w - Y t w\<bar> \<le> D w"
        and e: "\<forall>t\<in>{0..T}. \<bar>?Q t w - Z t w\<bar> \<le> E w"
      show "\<forall>t\<in>{0..T}. \<bar>?f t w\<bar> \<le> (D + E) w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "\<bar>?f t w\<bar> \<le> \<bar>?Q t w - Z t w\<bar> + \<bar>?P (ito_stop \<tau> t w) w - ?Y t w\<bar>"
          using abs_triangle_ineq[of "Z t w - ?Q t w" "?P (ito_stop \<tau> t w) w - ?Y t w"] id[rule_format, OF t]
          by (simp add: abs_minus_commute)
        also have "\<dots> \<le> (D + E) w" using d[rule_format, OF cap[OF t, of w]] e[rule_format, OF t] unfolding plus_fun_def by linarith
        finally show "\<bar>?f t w\<bar> \<le> (D + E) w" .
      qed
    qed
    have d': "ito_L2_dist S.bracket_energy ?J H \<le> ito_L2_dist bracket_energy ?J H"
      by (rule ito_stopped_energy_dist_le[OF stop S beq J(1) H(1) J(2) H(2)])
    have dsq: "(ito_L2_dist bracket_energy ?J H)^2 \<le> e^2" "(ito_L2_dist S.bracket_energy ?J H)^2 \<le> e^2"
      using d d' e by (auto intro: power_mono)
    have ints: "integrable M (\<lambda>w. (D w)^2)" "integrable M (\<lambda>w. (E w)^2)"
      using D(1) E(1) by (simp_all add: ito_L2_space_iff)
    have square: "(r+s)^2 \<le> 2 * (r^2 + s^2)" for r s :: real
      using zero_le_power2[of "r-s"] by (simp add: power2_diff power2_sum; linarith)
    have "expectation (\<lambda>w. ((D + E) w)^2) \<le> expectation (\<lambda>w. 2 * ((D w)^2 + (E w)^2))"
      by (rule integral_mono_AE) (use L ints square in \<open>auto simp: ito_L2_space_iff intro: AE_I2\<close>)
    also have "\<dots> \<le> 16 * e^2" using D(3) E(3) dsq ints by simp
    finally show ?thesis using L ae by blast
  qed
  have a: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Y t w)"
    using Y(4) by eventually_elim (rule continuous_on_compose2, assumption, rule continuous_ito_stop, use cap in blast)
  show ?thesis
  proof (rule S.ito_integral_process_unique[OF H(2) Z(3) _ Z(4) a])
    fix t assume t: "t \<in> {0..T}"
    have t0: "0 \<le> t" using t by simp
    have m: "?f t \<in> borel_measurable M"
      by (rule measurable_F_imp_M[OF adaptedD[OF adapted_real_diff[OF Z(1) Ys] t0]])
    have dom: "\<exists>D. integrable M (\<lambda>w. (D w)^2) \<and> (AE w in M. (?f t w)^2 \<le> (D w)^2) \<and>
        expectation (\<lambda>w. (D w)^2) \<le> 16 * e^2" if "0 < e" for e
    proof -
      from env[OF that] obtain D where D: "D \<in> ito_L2_space M"
        "AE w in M. \<forall>r\<in>{0..T}. \<bar>?f r w\<bar> \<le> D w"
        "expectation (\<lambda>w. (D w)^2) \<le> 16 * e^2" by blast
      have "AE w in M. (?f t w)^2 \<le> (D w)^2"
        using D(2)
      proof eventually_elim
        fix w assume b: "\<forall>r\<in>{0..T}. \<bar>?f r w\<bar> \<le> D w"
        have "\<bar>?f t w\<bar> \<le> \<bar>D w\<bar>" by (rule order_trans[OF b[rule_format, OF t] abs_ge_self])
        then show "(?f t w)^2 \<le> (D w)^2" by (simp add: abs_le_square_iff)
      qed
      with D show ?thesis by (intro exI[of _ D]) (simp add: ito_L2_space_iff)
    qed
    have int: "integrable M (\<lambda>w. (?f t w)^2)"
      using dom[of 1] by (auto intro!: Bochner_Integration.integrable_bound[OF _ borel_measurable_power[OF m]]
        elim!: eventually_mono)
    have zero: "expectation (\<lambda>w. (?f t w)^2) = 0"
    proof (rule antisym)
      show "expectation (\<lambda>w. (?f t w)^2) \<le> 0"
      proof (rule field_le_epsilon)
        fix d :: real assume d: "0 < d"
        let ?e = "sqrt (d/16)"
        have e: "0 < ?e" using d by simp
        from dom[OF e] obtain D where D: "integrable M (\<lambda>w. (D w)^2)"
          "AE w in M. (?f t w)^2 \<le> (D w)^2" "expectation (\<lambda>w. (D w)^2) \<le> 16 * ?e^2" by blast
        have "expectation (\<lambda>w. (?f t w)^2) \<le> expectation (\<lambda>w. (D w)^2)"
          by (rule integral_mono_AE[OF int D(1,2)])
        also have "\<dots> \<le> 0 + d" using D(3) d by simp
        finally show "expectation (\<lambda>w. (?f t w)^2) \<le> 0 + d" .
      qed
      show "0 \<le> expectation (\<lambda>w. (?f t w)^2)" by (rule integral_nonneg_AE, rule AE_I2) simp
    qed
    have f: "?f t \<in> ito_L2_space M" using m int by (simp add: ito_L2_space_iff)
    from zero have "ito_L2_dist M (?f t) 0 = 0" unfolding ito_L2_dist_sq[OF f, of 0, simplified, symmetric]
      by (simp add: zero_fun_def minus_fun_def)
    then have eqt: "AE w in M. Z t w = ?Y t w"
      using ito_L2_dist_zero_iff[OF f, of 0, simplified] by (simp add: zero_fun_def minus_fun_def)
    interpret R: ito_horizon M F U B t by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro t0)
    let ?E = "{0<..t} \<times> space M"
    have E: "?E \<in> sets S.bracket_energy" unfolding S.sets_bracket_energy sets_restrict_space
      by (rule image_eqI[of _ _ ?E]) (use t R.energy_carrier_predictable in auto)
    have tT: "t \<le> T" using t by simp
    have Ht: "H \<in> ito_L2_space R.bracket_energy" unfolding S.bracket_energy_restrict_horizon[OF t0 tT]
      by (rule ito_L2_restrict_spaceI[OF E H(2)])
    obtain V where V: "R.ito_terminal_approx H V" using R.ito_terminal_approx_exists[OF Ht] by blast
    have cls: "S.ito_integral_at H t = ito_L2_class M V" by (rule R.ito_terminal_integral_class[OF Ht V])
    from Z(3)[OF t] have zL: "Z t \<in> ito_L2_space M" and zv: "AE w in M. Z t w = V w"
      unfolding cls by (auto simp: ito_L2_class_def)
    have sub: "Z t - ?f t = ?Y t" by (rule ext) (simp add: minus_fun_def)
    have "?Y t \<in> ito_L2_space M" using spaceN_diff[OF zL f] unfolding sub .
    moreover have "AE w in M. ?Y t w = V w" using eqt zv by eventually_elim simp
    ultimately show "?Y t \<in> S.ito_integral_at H t" unfolding cls by (simp add: ito_L2_class_def)

  qed
qed

end

subsection \<open>Comparing stopped integrals\<close>

context ito_horizon
begin

lemma ito_integral_process_self_stop:
  assumes stop: "ito_stopping_time M F \<tau>"
    and eq: "AE w in M. \<forall>t\<ge>0. X t w = X (ito_stop \<tau> t w) w \<and> A t w = A (ito_stop \<tau> t w) w"
    and H: "H \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop \<tau> t w) w = J t w"
proof -
  interpret J: progressive_process M F 0 J by (rule J(1))
  have JA: "adapted F J borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF J.adapted_process_axioms])
  have "AE w in M. \<forall>t\<in>{0..T}. J t w = J (ito_stop \<tau> t w) w"
    by (rule ito_integral_process_stopped[OF stop ito_driver_axioms eq H H J JA J(2,3,4)])
  then show ?thesis by eventually_elim auto
qed

end

context ito_bracket
begin

lemma ito_integral_process_compare_min:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes T: "0 \<le> T" and stops: "ito_stopping_time M F a" "ito_stopping_time M F b"
    and D: "ito_driver M F U B" "ito_driver M F V C"
    and eq: "AE w in M. \<forall>t\<ge>0.
      U t w = X (ito_stop a t w) w - X 0 w \<and> B t w = A (ito_stop a t w) w \<and>
      V t w = X (ito_stop b t w) w - X 0 w \<and> C t w = A (ito_stop b t w) w"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
      "H \<in> ito_L2_space (ito_horizon.bracket_energy M F C T)"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at M F U B H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "progressive_process M F 0 K" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_horizon.ito_integral_at M F V C H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}.
    J (ito_stop (\<lambda>w. min (a w) (b w)) t w) w = K (ito_stop (\<lambda>w. min (a w) (b w)) t w) w"
proof -
  interpret U: ito_horizon M F U B T by (intro ito_horizon.intro[OF D(1)] ito_horizon_axioms.intro T)
  interpret V: ito_horizon M F V C T by (intro ito_horizon.intro[OF D(2)] ito_horizon_axioms.intro T)
  let ?d = "\<lambda>w. min (a w) (b w)"
  have d: "ito_stopping_time M F ?d" by (rule ito_stopping_time_min[OF stops])
  obtain Q E where Q: "ito_driver M F Q E" and qe: "AE w in M. \<forall>t\<ge>0.
      Q t w = U (ito_stop ?d t w) w \<and> E t w = B (ito_stop ?d t w) w"
    by (rule U.ito_stopped_driver[OF d]) blast
  interpret Q: ito_horizon M F Q E T by (intro ito_horizon.intro[OF Q] ito_horizon_axioms.intro T)
  have re: "AE w in M. \<forall>t\<ge>0. Q t w = V (ito_stop ?d t w) w \<and> E t w = C (ito_stop ?d t w) w"
    using eq qe
  proof eventually_elim
    fix w assume e: "\<forall>t\<ge>0. U t w = X (ito_stop a t w) w - X 0 w \<and> B t w = A (ito_stop a t w) w \<and>
      V t w = X (ito_stop b t w) w - X 0 w \<and> C t w = A (ito_stop b t w) w"
      and q: "\<forall>t\<ge>0. Q t w = U (ito_stop ?d t w) w \<and> E t w = B (ito_stop ?d t w) w"
    show "\<forall>t\<ge>0. Q t w = V (ito_stop ?d t w) w \<and> E t w = C (ito_stop ?d t w) w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have a: "ito_stop a (ito_stop ?d t w) w = ito_stop ?d t w"
        and b: "ito_stop b (ito_stop ?d t w) w = ito_stop ?d t w"
        by (intro ito_stop_compose_le, simp)+
      show "Q t w = V (ito_stop ?d t w) w \<and> E t w = C (ito_stop ?d t w) w"
        using e[rule_format, of "ito_stop ?d t w"] q[rule_format, OF t] by (simp add: a b)
    qed
  qed
  have L2: "H \<in> ito_L2_space Q.bracket_energy"
    by (rule U.stopped_bracket_energy_L2[OF d Q _ H(1)]) (use qe in \<open>eventually_elim, auto\<close>)
  obtain I where I: "adapted F I borel" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> Q.ito_integral_at H t"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    by (rule Q.ito_integral_process_exists[OF L2]) blast
  have Ic: "AE w in M. continuous_on {0..T} (\<lambda>t. I t w)"
    using I(4) by eventually_elim (auto intro: continuous_on_subset)
  have "AE w in M. \<forall>t\<in>{0..T}. I t w = J (ito_stop ?d t w) w"
    by (rule U.ito_integral_process_stopped[OF d Q qe H(1) L2 J I(1,2,3) Ic])
  moreover have "AE w in M. \<forall>t\<in>{0..T}. I t w = K (ito_stop ?d t w) w"
    by (rule V.ito_integral_process_stopped[OF d Q re H(2) L2 K I(1,2,3) Ic])
  ultimately show ?thesis by eventually_elim auto
qed

lemma ito_integral_process_compare_min_horizons:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes horizons: "0 \<le> T" "0 \<le> R" and stops: "ito_stopping_time M F a" "ito_stopping_time M F b"
    and D: "ito_driver M F U B" "ito_driver M F V C"
    and eq: "AE w in M. \<forall>t\<ge>0.
      U t w = X (ito_stop a t w) w - X 0 w \<and> B t w = A (ito_stop a t w) w \<and>
      V t w = X (ito_stop b t w) w - X 0 w \<and> C t w = A (ito_stop b t w) w"
    and H: "\<And>q. 0 \<le> q \<Longrightarrow> H \<in> ito_L2_space (ito_horizon.bracket_energy M F B q)"
      "\<And>q. 0 \<le> q \<Longrightarrow> H \<in> ito_L2_space (ito_horizon.bracket_energy M F C q)"
    and J: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at M F U B H t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "\<And>t. t \<in> {0..R} \<Longrightarrow> K t \<in> ito_horizon.ito_integral_at M F V C H t"
      "AE w in M. continuous_on {0..R} (\<lambda>t. K t w)"
  shows "AE w in M. \<forall>t\<in>{0..min T R}.
    J (ito_stop (\<lambda>w. min (a w) (b w)) t w) w = K (ito_stop (\<lambda>w. min (a w) (b w)) t w) w"
proof -
  let ?q = "min T R"
  let ?d = "\<lambda>w. min (a w) (b w)"
  have q: "0 \<le> ?q" "?q \<le> T" "?q \<le> R" using horizons by auto
  interpret U: ito_horizon M F U B T by (intro ito_horizon.intro[OF D(1)] ito_horizon_axioms.intro horizons(1))
  interpret V: ito_horizon M F V C R by (intro ito_horizon.intro[OF D(2)] ito_horizon_axioms.intro horizons(2))
  interpret u: ito_horizon M F U B ?q by (intro ito_horizon.intro[OF D(1)] ito_horizon_axioms.intro q(1))
  interpret v: ito_horizon M F V C ?q by (intro ito_horizon.intro[OF D(2)] ito_horizon_axioms.intro q(1))
  obtain P where P: "progressive_process M F 0 P" "\<And>t. ?q \<le> t \<Longrightarrow> P t = P ?q"
      "\<And>t. t \<in> {0..?q} \<Longrightarrow> P t \<in> u.ito_integral_at H t"
      "AE w in M. continuous_on {0..} (\<lambda>t. P t w)"
    by (rule u.ito_integral_process_progressive_exists[OF H(1)[OF q(1)]]) blast
  obtain Q where Q: "progressive_process M F 0 Q" "\<And>t. ?q \<le> t \<Longrightarrow> Q t = Q ?q"
      "\<And>t. t \<in> {0..?q} \<Longrightarrow> Q t \<in> v.ito_integral_at H t"
      "AE w in M. continuous_on {0..} (\<lambda>t. Q t w)"
    by (rule v.ito_integral_process_progressive_exists[OF H(2)[OF q(1)]]) blast
  have Pc: "AE w in M. continuous_on {0..?q} (\<lambda>t. P t w)"
    using P(4) by eventually_elim (auto intro: continuous_on_subset)
  have Qc: "AE w in M. continuous_on {0..?q} (\<lambda>t. Q t w)"
    using Q(4) by eventually_elim (auto intro: continuous_on_subset)
  have JP: "AE w in M. \<forall>t\<in>{0..?q}. J t w = P t w"
    by (rule U.ito_integral_process_restrict_horizon[OF q(1,2) H(1)[OF horizons(1)] J(1) P(3) J(2) Pc])
  have KQ: "AE w in M. \<forall>t\<in>{0..?q}. K t w = Q t w"
    by (rule V.ito_integral_process_restrict_horizon[OF q(1,3) H(2)[OF horizons(2)] K(1) Q(3) K(2) Qc])
  have PQ: "AE w in M. \<forall>t\<in>{0..?q}. P (ito_stop ?d t w) w = Q (ito_stop ?d t w) w"
    by (rule ito_integral_process_compare_min[OF q(1) stops D eq H(1)[OF q(1)] H(2)[OF q(1)] P(1,2,3) Pc Q(1,2,3) Qc])
  show ?thesis using JP KQ PQ
  proof eventually_elim
    fix w assume JP: "\<forall>t\<in>{0..?q}. J t w = P t w" and KQ: "\<forall>t\<in>{0..?q}. K t w = Q t w"
      and PQ: "\<forall>t\<in>{0..?q}. P (ito_stop ?d t w) w = Q (ito_stop ?d t w) w"
    show "\<forall>t\<in>{0..?q}. J (ito_stop ?d t w) w = K (ito_stop ?d t w) w"
    proof
      fix t assume t: "t \<in> {0..?q}"
      have cap: "ito_stop ?d t w \<in> {0..?q}"
        using t ito_stop_le[of t ?d w] by simp
      show "J (ito_stop ?d t w) w = K (ito_stop ?d t w) w"
        using JP[rule_format, OF cap] KQ[rule_format, OF cap] PQ[rule_format, OF t] by simp
    qed
  qed
qed

end

section \<open>The local integral process\<close>

text \<open>Admissible stages localize the centered driver and its bracket. The
  energy construction produces such stages, but their particular caps and
  bounds are not needed for comparison.\<close>

definition local_ito_integral_stages where
  "local_ito_integral_stages M F X A H (\<tau> :: nat \<Rightarrow> 'a \<Rightarrow> ennreal) U B \<longleftrightarrow>
    (\<forall>i. ito_stopping_time M F (\<tau> i)) \<and> (\<forall>w. mono (\<lambda>i. \<tau> i w)) \<and>
    (AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w) \<and>
    (\<forall>i. ito_driver M F (U i) (B i)) \<and>
    (AE w in M. \<forall>i t. 0 \<le> t \<longrightarrow>
      U i t w = X (ito_stop (\<tau> i) t w) w - X 0 w \<and> B i t w = A (ito_stop (\<tau> i) t w) w) \<and>
    (\<forall>i T. 0 \<le> T \<longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (B i) T))"

lemma local_ito_integral_stagesD:
  assumes "local_ito_integral_stages M F X A H \<tau> U B"
  shows "ito_stopping_time M F (\<tau> i)" "mono (\<lambda>i. \<tau> i w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w"
    "ito_driver M F (U i) (B i)"
    "AE w in M. \<forall>i t. 0 \<le> t \<longrightarrow>
      U i t w = X (ito_stop (\<tau> i) t w) w - X 0 w \<and> B i t w = A (ito_stop (\<tau> i) t w) w"
    "0 \<le> T \<Longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (B i) T)"
  using assms by (auto simp: local_ito_integral_stages_def)

text \<open>The representative must have the stopped slice classes of one
  admissible family. Theorems below give the same classes for every family
  and uniqueness up to indistinguishability.\<close>

definition local_ito_integral_rep where
  "local_ito_integral_rep M F X A H J \<longleftrightarrow>
    progressive_process M F 0 J \<and> J 0 = 0 \<and> (AE w in M. continuous_on {0..} (\<lambda>t. J t w)) \<and>
    (\<exists>\<tau> U B. local_ito_integral_stages M F X A H \<tau> U B \<and>
      (\<forall>i t. 0 \<le> t \<longrightarrow> (\<lambda>w. J (ito_stop (\<tau> i) t w) w)
        \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t))"

context ito_bracket
begin

lemma ito_integer_horizon_gt: "\<exists>k::nat. t < real (Suc k)" for t :: real
proof -
  obtain k :: nat where "t < real k" using reals_Archimedean2 by blast
  then have "t < real (Suc k)" by (rule less_trans) simp
  then show ?thesis by blast
qed

lemma ito_integer_horizon:
  assumes "0 \<le> t"
  obtains k :: nat where "t \<in> {0..real (Suc k)}"
proof -
  obtain k :: nat where "t < real (Suc k)" using ito_integer_horizon_gt by blast
  with assms have "t \<in> {0..real (Suc k)}" by simp
  then show thesis by (rule that)
qed

lemma local_ito_integral_rep_from_stages:
  assumes stages: "local_ito_integral_stages M F X A H \<tau> U B"
  obtains L where "local_ito_integral_rep M F X A H L"
    "\<And>i t. 0 \<le> t \<Longrightarrow> (\<lambda>w. L (ito_stop (\<tau> i) t w) w)
      \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
    "\<And>i. martingale M F 0 (\<lambda>t w. L (ito_stop (\<tau> i) t w) w)"
proof -
  note stage = local_ito_integral_stagesD[OF stages]
  let ?b = "\<lambda>k::nat. real (Suc k)"
  let ?h = "case_prod H"
  let ?P = "\<lambda>i k J. J 0 = 0 \<and> (\<forall>t\<ge>?b k. J t = J (?b k)) \<and>
      progressive_process M F 0 J \<and> (AE w in M. continuous_on {0..} (\<lambda>t. J t w)) \<and>
      (\<forall>t\<in>{0..?b k}. J t \<in> ito_horizon.ito_integral_at M F (U i) (B i) ?h t) \<and>
      martingale M F 0 J"
  have b0: "0 \<le> ?b k" for k by simp
  have horizon: "ito_horizon M F (U i) (B i) T" if "0 \<le> T" for i T
    by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro that)
  have exists: "\<exists>J. ?P i k J" for i k
    by (rule ito_horizon.ito_integral_process_progressive_exists[OF horizon[OF b0] stage(6)[OF b0]]) blast
  have "\<forall>i. \<exists>Q. \<forall>k. ?P i k (Q k)" by (intro allI choice exists)
  from choice[OF this] obtain J where j: "?P i k (J i k)" for i k by blast
  have J: "J i k 0 = 0" "T \<ge> ?b k \<Longrightarrow> J i k T = J i k (?b k)"
    "progressive_process M F 0 (J i k)" "AE w in M. continuous_on {0..} (\<lambda>t. J i k t w)"
    "t \<in> {0..?b k} \<Longrightarrow> J i k t \<in> ito_horizon.ito_integral_at M F (U i) (B i) ?h t"
    "martingale M F 0 (J i k)" for i k t T using j[of i k] by blast+
  have jc: "AE w in M. continuous_on {0..?b k} (\<lambda>t. J i k t w)" for i k
    using J(4)[of i k] by eventually_elim (auto intro: continuous_on_subset)
  let ?d = "\<lambda>i j w. min (\<tau> i w) (\<tau> j w)"
  have compare: "AE w in M. \<forall>t\<in>{0..min (?b k) (?b l)}.
    J i k (ito_stop (?d i j) t w) w = J j l (ito_stop (?d i j) t w) w" for i k j l
    by (rule ito_integral_process_compare_min_horizons[where X=X, OF b0 b0 stage(1) stage(1) stage(4) stage(4) _
          stage(6) stage(6) J(5) jc J(5) jc])
      ((use stage(5) in \<open>eventually_elim, blast\<close>), assumption+)
  have idem: "AE w in M. \<forall>t\<ge>0. U i t w = U i (ito_stop (\<tau> i) t w) w \<and>
      B i t w = B i (ito_stop (\<tau> i) t w) w" for i
    using stage(5)
  proof eventually_elim
    fix w assume e: "\<forall>i t. 0 \<le> t \<longrightarrow>
      U i t w = X (ito_stop (\<tau> i) t w) w - X 0 w \<and> B i t w = A (ito_stop (\<tau> i) t w) w"
    show "\<forall>t\<ge>0. U i t w = U i (ito_stop (\<tau> i) t w) w \<and> B i t w = B i (ito_stop (\<tau> i) t w) w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "U i t w = U i (ito_stop (\<tau> i) t w) w \<and> B i t w = B i (ito_stop (\<tau> i) t w) w"
        using e[rule_format, OF t, of i] e[rule_format, of "ito_stop (\<tau> i) t w" i]
        by (simp add: ito_stop_compose_le[OF order_refl])
    qed
  qed
  have self: "AE w in M. \<forall>t\<in>{0..?b k}. J i k (ito_stop (\<tau> i) t w) w = J i k t w" for i k
    by (rule ito_horizon.ito_integral_process_self_stop[OF horizon[OF b0] stage(1) idem stage(6)[OF b0]
          J(3,2,5) jc]) assumption+
  have comparisons: "AE w in M. \<forall>i k j l. \<forall>t\<in>{0..min (?b k) (?b l)}.
    J i k (ito_stop (?d i j) t w) w = J j l (ito_stop (?d i j) t w) w"
    unfolding AE_all_countable by (intro allI compare)
  have selves: "AE w in M. \<forall>i k. \<forall>t\<in>{0..?b k}. J i k (ito_stop (\<tau> i) t w) w = J i k t w"
    unfolding AE_all_countable by (intro allI self)
  have conts: "AE w in M. \<forall>i k. continuous_on {0..} (\<lambda>t. J i k t w)"
    unfolding AE_all_countable by (intro allI J(4))
  \<comment> \<open>Use the total limit for measurability, without testing path events.\<close>
  let ?L = "\<lambda>t w. lim (\<lambda>n. J n n t w)"
  have prog: "progressive_process M F 0 ?L"
  proof (unfold_locales)
    fix r :: real assume r: "0 \<le> r"
    show "case_prod ?L \<in> borel_measurable (restrict_space borel {0..r} \<Otimes>\<^sub>M F r)"
      unfolding case_prod_unfold
      by (rule borel_measurable_lim_metric) (use progressive_process.progressive[OF J(3) r] in \<open>simp add: case_prod_unfold\<close>)
  qed
  have zero: "?L 0 = 0" by (simp add: J(1) zero_fun_def)
  have joint: "AE w in M. continuous_on {0..} (\<lambda>t. ?L t w) \<and>
      (\<forall>i k. \<forall>t\<in>{0..?b k}. ?L (ito_stop (\<tau> i) t w) w = J i k t w)"
    using comparisons selves conts stage(3)
  proof eventually_elim
    fix w assume eq: "\<forall>i k j l. \<forall>t\<in>{0..min (?b k) (?b l)}.
      J i k (ito_stop (?d i j) t w) w = J j l (ito_stop (?d i j) t w) w"
      and self: "\<forall>i k. \<forall>t\<in>{0..?b k}. J i k (ito_stop (\<tau> i) t w) w = J i k t w"
      and c: "\<forall>i k. continuous_on {0..} (\<lambda>t. J i k t w)"
      and ex: "\<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w"
    have cover: "\<exists>N\<ge>m. ennreal (?b k) < \<tau> N w" for m k
    proof -
      obtain n where n: "ennreal (?b k) < \<tau> n w" using ex[rule_format, OF b0] by blast
      have "\<tau> n w \<le> \<tau> (max n m) w" by (rule monoD[OF stage(2)]) simp
      with n show ?thesis by (intro exI[of _ "max n m"]) simp
    qed
    have compact: "?L t w = J N N t w" if N: "k \<le> N" "ennreal (?b k) < \<tau> N w"
      and t: "t \<in> {0..?b k}" for k N t
    proof (rule limI, rule tendsto_eventually, unfold eventually_sequentially, intro exI[of _ N] allI impI)
      fix n assume n: "N \<le> n"
      have ht: "t \<in> {0..min (?b n) (?b N)}" using t N(1) n by simp
      have le: "ennreal t \<le> \<tau> N w"
        by (rule order_trans[OF ennreal_leI less_imp_le[OF N(2)]]) (use t in simp)
      have "ennreal t \<le> ?d n N w" using le monoD[OF stage(2) n, of w] by simp
      then have td: "ito_stop (?d n N) t w = t" by (rule ito_stop_unreached[rotated]) (use t in simp)
      show "J n n t w = J N N t w" using eq[rule_format, OF ht, of n N] by (simp only: td)
    qed
    have cont: "continuous_on {0..} (\<lambda>t. ?L t w)"
    proof (rule continuous_onI)
      fix t e :: real assume e: "0 < e" and t: "t \<in> {0..}"
      obtain k where k: "t < ?b k" using ito_integer_horizon_gt by blast
      obtain N where N: "k \<le> N" "ennreal (?b k) < \<tau> N w" using cover[of k k] by blast
      have t': "t \<in> {0..?b k}" using t k by simp
      have ct: "continuous_on {0..?b k} (\<lambda>s. J N N s w)"
        by (rule continuous_on_subset[OF c[rule_format, of N N]]) auto
      obtain h where h: "0 < h" and near: "\<And>s. s \<in> {0..?b k} \<Longrightarrow> dist s t \<le> h \<Longrightarrow>
        dist (J N N s w) (J N N t w) < e" by (rule continuous_onE[OF ct t' e]) blast
      show "\<exists>h>0. \<forall>s\<in>{0..}. dist s t < h \<longrightarrow> dist (?L s w) (?L t w) \<le> e"
      proof (intro exI[of _ "min h (?b k - t)"] conjI ballI impI)
        show "0 < min h (?b k - t)" using h k by simp
        fix s assume s: "s \<in> {0..}" and d: "dist s t < min h (?b k - t)"
        have "s - t \<le> dist s t" by (simp add: dist_real_def)
        moreover have "dist s t < ?b k - t" using d by simp
        ultimately have sb: "s \<in> {0..?b k}" using s by simp
        have "dist (J N N s w) (J N N t w) < e" by (rule near[OF sb]) (use d in simp)
        then show "dist (?L s w) (?L t w) \<le> e" unfolding compact[OF N sb] compact[OF N t'] by simp
      qed
    qed
    show "continuous_on {0..} (\<lambda>t. ?L t w) \<and>
        (\<forall>i k. \<forall>t\<in>{0..?b k}. ?L (ito_stop (\<tau> i) t w) w = J i k t w)"
    proof (intro conjI cont allI ballI)
      fix i k t assume t: "t \<in> {0..?b k}"
      obtain N where N: "max i k \<le> N" "ennreal (?b k) < \<tau> N w" using cover by blast
      have kN: "k \<le> N" and iN: "i \<le> N" using N(1) by simp_all
      have cap: "ito_stop (\<tau> i) t w \<in> {0..?b k}" using t ito_stop_le[of t "\<tau> i" w] by simp
      have d: "ito_stop (?d i N) t w = ito_stop (\<tau> i) t w"
        by (simp add: ito_stop_def min.absorb1[OF monoD[OF stage(2) iN, of w]])
      have ht: "t \<in> {0..min (?b k) (?b N)}" using t kN by simp
      show "?L (ito_stop (\<tau> i) t w) w = J i k t w"
        using eq[rule_format, OF ht, of i N] self[rule_format, OF t, of i]
        unfolding compact[OF kN N(2) cap] d by simp
    qed
  qed
  have eq: "AE w in M. J i k t w = ?L (ito_stop (\<tau> i) t w) w" if t: "t \<in> {0..?b k}" for i k t
    using joint
  proof eventually_elim
    fix w assume "continuous_on {0..} (\<lambda>t. ?L t w) \<and>
      (\<forall>i k. \<forall>t\<in>{0..?b k}. ?L (ito_stop (\<tau> i) t w) w = J i k t w)"
    then have "\<forall>t\<in>{0..?b k}. ?L (ito_stop (\<tau> i) t w) w = J i k t w" by blast
    then show "J i k t w = ?L (ito_stop (\<tau> i) t w) w" using t by simp
  qed
  let ?S = "\<lambda>i t w. ?L (ito_stop (\<tau> i) t w) w"
  have a: "adapted F (?S i) borel" for i by (rule progressive_ito_stop_adapted[OF stage(1) prog])
  have m: "?S i t \<in> borel_measurable M" if "0 \<le> t" for i t
    by (rule measurable_F_imp_M[OF adaptedD[OF a that]])
  have cls: "?S i t \<in> ito_horizon.ito_integral_at M F (U i) (B i) ?h t" if t: "0 \<le> t" for i t
  proof -
    obtain k where k: "t \<in> {0..?b k}" by (rule ito_integer_horizon[OF t]) blast
    show ?thesis by (rule ito_horizon.ito_integral_at_AE_cong[OF horizon[OF b0] stage(6)[OF b0] k J(5)[OF k] m[OF t] eq[OF k]])
  qed
  have mart: "martingale M F 0 (?S i)" for i
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF a]])
    fix t :: real assume t: "0 \<le> t"
    obtain k where k: "t \<in> {0..?b k}" by (rule ito_integer_horizon[OF t]) blast
    show "integrable M (?S i t)"
      by (rule integrable_cong_AE_imp[OF martingale.integrable[OF J(6)[of i k] t] m[OF t] eq[OF k]])
  next
    fix E s t assume s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    obtain k where k: "t \<in> {0..?b k}" by (rule ito_integer_horizon[OF t]) blast
    interpret Jk: martingale M F 0 "J i k" by (rule J(6))
    have EM: "E \<in> sets M" using E subalgebra_F[of s] by (auto simp: subalgebra_def)
    have transfer: "set_lebesgue_integral M E (J i k u) = set_lebesgue_integral M E (?S i u)"
      if "u \<in> {0..?b k}" for u
    proof -
      have u: "0 \<le> u" using that by simp
      show ?thesis
        by (rule set_lebesgue_integral_cong_AE[OF EM Jk.random_variable[OF u] m[OF u]])
          (use eq[OF that, of i] in \<open>eventually_elim, simp\<close>)
    qed
    have sk: "s \<in> {0..?b k}" using s st k by simp
    show "set_lebesgue_integral M E (?S i s) = set_lebesgue_integral M E (?S i t)"
      unfolding transfer[OF sk, symmetric] transfer[OF k, symmetric]
      by (rule Jk.set_integral_eq[OF E s st])
  qed
  have c: "AE w in M. continuous_on {0..} (\<lambda>t. ?L t w)" using joint by eventually_elim blast
  have "local_ito_integral_rep M F X A H ?L" unfolding local_ito_integral_rep_def
    using prog zero c stages cls by blast
  then show thesis by (rule that[OF _ cls mart])
qed

lemma local_ito_integral_rep_unique:
  assumes J: "local_ito_integral_rep M F X A H J" and K: "local_ito_integral_rep M F X A H K"
  shows "AE w in M. \<forall>t\<ge>0. J t w = K t w"
proof -
  obtain \<tau> U B where st: "local_ito_integral_stages M F X A H \<tau> U B"
    and jc: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    and j: "\<And>i t. 0 \<le> t \<Longrightarrow> (\<lambda>w. J (ito_stop (\<tau> i) t w) w)
      \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
    using J unfolding local_ito_integral_rep_def by blast
  obtain \<rho> V C where sv: "local_ito_integral_stages M F X A H \<rho> V C"
    and kc: "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    and k: "\<And>i t. 0 \<le> t \<Longrightarrow> (\<lambda>w. K (ito_stop (\<rho> i) t w) w)
      \<in> ito_horizon.ito_integral_at M F (V i) (C i) (case_prod H) t"
    using K unfolding local_ito_integral_rep_def by blast
  note u = local_ito_integral_stagesD[OF st] and v = local_ito_integral_stagesD[OF sv]
  let ?d = "\<lambda>i j w. min (\<tau> i w) (\<rho> j w)"
  let ?b = "\<lambda>n::nat. real (Suc n)"
  let ?h = "case_prod H"
  have compare: "AE w in M. \<forall>t\<in>{0..?b n}.
    J (ito_stop (\<tau> i) (ito_stop (?d i j) t w) w) w = K (ito_stop (\<rho> j) (ito_stop (?d i j) t w) w) w" for i j n
  proof -
    let ?J = "\<lambda>t w. J (ito_stop (\<tau> i) t w) w"
    let ?K = "\<lambda>t w. K (ito_stop (\<rho> j) t w) w"
    have b0: "0 \<le> ?b n" by simp
    have eq: "AE w in M. \<forall>t\<ge>0.
      U i t w = X (ito_stop (\<tau> i) t w) w - X 0 w \<and> B i t w = A (ito_stop (\<tau> i) t w) w \<and>
      V j t w = X (ito_stop (\<rho> j) t w) w - X 0 w \<and> C j t w = A (ito_stop (\<rho> j) t w) w"
      using u(5) v(5) by eventually_elim blast
    have Jc: "AE w in M. continuous_on {0..?b n} (\<lambda>t. ?J t w)"
      using jc by eventually_elim (auto intro: continuous_on_subset[OF continuous_on_ito_stop])
    have Kc: "AE w in M. continuous_on {0..?b n} (\<lambda>t. ?K t w)"
      using kc by eventually_elim (auto intro: continuous_on_subset[OF continuous_on_ito_stop])
    have "AE w in M. \<forall>t\<in>{0..min (?b n) (?b n)}. ?J (ito_stop (?d i j) t w) w = ?K (ito_stop (?d i j) t w) w"
      by (rule ito_integral_process_compare_min_horizons[OF b0 b0 u(1) v(1) u(4) v(4) eq u(6) v(6) j Jc k Kc]) auto
    then show ?thesis by simp
  qed
  have all: "AE w in M. \<forall>i j n. \<forall>t\<in>{0..?b n}.
    J (ito_stop (\<tau> i) (ito_stop (?d i j) t w) w) w = K (ito_stop (\<rho> j) (ito_stop (?d i j) t w) w) w"
    unfolding AE_all_countable by (intro allI compare)
  show ?thesis using all u(3) v(3)
  proof eventually_elim
    fix w assume eq: "\<forall>i j n. \<forall>t\<in>{0..?b n}.
      J (ito_stop (\<tau> i) (ito_stop (?d i j) t w) w) w = K (ito_stop (\<rho> j) (ito_stop (?d i j) t w) w) w"
      and eu: "\<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w" and ev: "\<forall>t\<ge>0. \<exists>j. ennreal t < \<rho> j w"
    show "\<forall>t\<ge>0. J t w = K t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain n where n: "t \<in> {0..?b n}" by (rule ito_integer_horizon[OF t]) blast
      obtain i j where i: "ennreal t < \<tau> i w" and j: "ennreal t < \<rho> j w" using eu ev t by blast
      have d: "ennreal t \<le> ?d i j w" using less_imp_le[OF i] less_imp_le[OF j] by simp
      have td: "ito_stop (?d i j) t w = t" by (rule ito_stop_unreached[OF t]) (rule d)
      have ti: "ito_stop (\<tau> i) t w = t" and tj: "ito_stop (\<rho> j) t w = t"
        by (rule ito_stop_unreached[OF t], rule less_imp_le[OF i],
            rule ito_stop_unreached[OF t], rule less_imp_le[OF j])
      show "J t w = K t w" using eq[rule_format, OF n, of i j] by (simp only: td ti tj)
    qed
  qed
qed

lemma local_ito_integral_rep_stopped:
  assumes J: "local_ito_integral_rep M F X A H J" and stages: "local_ito_integral_stages M F X A H \<tau> U B"
  shows "0 \<le> t \<Longrightarrow> (\<lambda>w. J (ito_stop (\<tau> i) t w) w)
      \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
    and "martingale M F 0 (\<lambda>t w. J (ito_stop (\<tau> i) t w) w)"
proof -
  note stage = local_ito_integral_stagesD[OF stages]
  let ?S = "\<lambda>Q i t w. Q (ito_stop (\<tau> i) t w) w"
  obtain L where L: "local_ito_integral_rep M F X A H L"
    and lc: "\<And>i t. 0 \<le> t \<Longrightarrow> ?S L i t \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
    and lm: "\<And>i. martingale M F 0 (?S L i)"
    by (rule local_ito_integral_rep_from_stages[OF stages]) blast
  have eq: "AE w in M. ?S L i u w = ?S J i u w" for i u
    using local_ito_integral_rep_unique[OF L J] by eventually_elim simp
  have p: "progressive_process M F 0 J" using J unfolding local_ito_integral_rep_def by blast
  have a: "adapted F (?S J i) borel" by (rule progressive_ito_stop_adapted[OF stage(1) p])
  show "martingale M F 0 (?S J i)" by (rule martingale_fixed_time_AE_cong[OF lm a eq])
  assume t: "0 \<le> t"
  interpret T: ito_horizon M F "U i" "B i" t by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro t)
  have m: "?S J i t \<in> borel_measurable M" by (rule measurable_F_imp_M[OF adaptedD[OF a t]])
  show "?S J i t \<in> T.ito_integral_at (case_prod H) t"
    by (rule T.ito_integral_at_AE_cong[OF stage(6)[OF t] _ lc[OF t] m eq]) (simp add: t)
qed

lemma local_ito_integral_rep_local_martingale:
  assumes J: "local_ito_integral_rep M F X A H J"
  obtains \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where
    "\<And>i. ito_stopping_time M F (\<tau> i)" "\<And>w. mono (\<lambda>i. \<tau> i w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w"
    "\<And>i. martingale M F 0 (\<lambda>t w. J (ito_stop (\<tau> i) t w) w)"
proof -
  obtain \<tau> U B where st: "local_ito_integral_stages M F X A H \<tau> U B"
    using J unfolding local_ito_integral_rep_def by blast
  note stage = local_ito_integral_stagesD[OF st]
  show thesis
    by (rule that[of \<tau>]) (rule stage(1,2,3) local_ito_integral_rep_stopped(2)[OF J st])+
qed

lemma local_ito_integral_rep_stopped_horizon:
  assumes J: "local_ito_integral_rep M F X A H J" and stages: "local_ito_integral_stages M F X A H \<tau> U B"
    and T: "0 \<le> T"
    and K: "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop (\<tau> i) t w) w = K t w"
proof -
  note stage = local_ito_integral_stagesD[OF stages]
  interpret T: ito_horizon M F "U i" "B i" T by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro T)
  have c: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)" using J unfolding local_ito_integral_rep_def by blast
  have cS: "AE w in M. continuous_on {0..T} (\<lambda>t. J (ito_stop (\<tau> i) t w) w)"
    using c by eventually_elim (auto intro: continuous_on_subset[OF continuous_on_ito_stop])
  show ?thesis by (rule T.ito_integral_process_unique[OF stage(6)[OF T] _ K(1) cS K(2)])
    (auto intro: local_ito_integral_rep_stopped(1)[OF J stages])
qed

lemma local_ito_integral_rep_exists:
  fixes X H :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)"
    and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_path_energy H (real (Suc n)) w < top"
  shows "\<exists>L. local_ito_integral_rep M F X A H L"
proof (rule local_energy_driver_exhaustion[OF Xc stops mono exhaust Y C Ye Ce H fin])
  fix \<tau> U B
  assume stop: "\<And>i. ito_stopping_time M F (\<tau> i)" "\<And>w. mono (\<lambda>i. \<tau> i w)"
    and D: "\<And>i. ito_driver M F (U i) (B i)"
    and ae: "AE w in M. (\<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w) \<and>
      (\<forall>i t. 0 \<le> t \<longrightarrow> U i t w = X (ito_stop (\<tau> i) t w) w - X 0 w \<and>
        B i t w = A (ito_stop (\<tau> i) t w) w \<and>
        ito_bracket.ito_path_energy M (B i) H t w = ito_path_energy H (ito_stop (\<tau> i) t w) w \<and>
        ito_path_energy H (ito_stop (\<tau> i) t w) w \<le> ennreal (real (Suc i)))"
    and L2: "\<And>i T. 0 \<le> T \<Longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (B i) T)"
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w" using ae by eventually_elim blast
  have eq: "AE w in M. \<forall>i t. 0 \<le> t \<longrightarrow> U i t w = X (ito_stop (\<tau> i) t w) w - X 0 w \<and>
      B i t w = A (ito_stop (\<tau> i) t w) w" using ae by eventually_elim blast
  have "local_ito_integral_stages M F X A H \<tau> U B"
    unfolding local_ito_integral_stages_def using stop D ex eq L2 by blast
  then show ?thesis by (rule local_ito_integral_rep_from_stages) blast
qed

end

end
