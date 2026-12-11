theory Ito_Exit_Time
  imports Ito_Localization
begin

section \<open>Hitting and exit times on the raw filtration\<close>

text \<open>The first time at or after zero at which a path enters a set.  It is
  infinite if the path never enters the set.  The codomain may be any metric
  space.\<close>

definition ito_hitting_time ::
  "(real \<Rightarrow> 'a \<Rightarrow> 'b::metric_space) \<Rightarrow> 'b set \<Rightarrow> 'a \<Rightarrow> ennreal" where
  "ito_hitting_time Y C w =
    (if {t. 0 \<le> t \<and> Y t w \<in> C} = {} then \<infinity> else ennreal (Inf {t. 0 \<le> t \<and> Y t w \<in> C}))"

lemma ito_hitting_time_INF:
  "ito_hitting_time Y C w = (INF t\<in>{t. 0 \<le> t \<and> Y t w \<in> C}. ennreal t)"
  unfolding ito_hitting_time_def
  by (clarsimp, rule continuous_at_Inf_mono)
    (auto simp: mono_def ennreal_leI bdd_below_def
      intro!: continuous_on_imp_continuous_within[where s=UNIV] continuous_on_ennreal continuous_on_id)

lemma ito_hitting_time_le:
  "0 \<le> t \<Longrightarrow> Y t w \<in> C \<Longrightarrow> ito_hitting_time Y C w \<le> ennreal t"
  unfolding ito_hitting_time_INF by (rule INF_lower) simp

lemma ito_hitting_time_before:
  "0 \<le> t \<Longrightarrow> ennreal t < ito_hitting_time Y C w \<Longrightarrow> Y t w \<notin> C"
  using ito_hitting_time_le[of t Y w C] by auto

lemma ito_hitting_time_zero: "Y 0 w \<in> C \<Longrightarrow> ito_hitting_time Y C w = 0"
  using ito_hitting_time_le[of 0 Y w C] by simp

lemma ito_hitting_time_empty [simp]: "ito_hitting_time Y {} w = \<infinity>"
  by (simp add: ito_hitting_time_def)

lemma ito_hitting_time_mono:
  "C \<subseteq> C' \<Longrightarrow> ito_hitting_time Y C' w \<le> ito_hitting_time Y C w"
  unfolding ito_hitting_time_INF by (rule INF_superset_mono) auto

subsection \<open>Continuous paths and closed sets\<close>

lemma ito_hitting_set_closed:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::topological_space"
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and C: "closed C"
  shows "closed {t. 0 \<le> t \<and> Y t w \<in> C}"
proof -
  have "closed ({0..} \<inter> (\<lambda>t. Y t w) -` C)"
    using cont C by (intro continuous_closed_preimage) auto
  moreover have "{0..} \<inter> (\<lambda>t. Y t w) -` C = {t. 0 \<le> t \<and> Y t w \<in> C}" by auto
  ultimately show ?thesis by simp
qed

lemma ito_hitting_time_attained:
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and C: "closed C"
    and fin: "ito_hitting_time Y C w < \<infinity>"
  shows "Y (enn2real (ito_hitting_time Y C w)) w \<in> C"
proof -
  let ?S = "{t. 0 \<le> t \<and> Y t w \<in> C}"
  have ne: "?S \<noteq> {}" using fin unfolding ito_hitting_time_def by (auto split: if_splits)
  have "Inf ?S \<in> ?S"
    by (rule closed_contains_Inf[OF ne _ ito_hitting_set_closed[of Y w C, OF cont C]])
      (auto simp: bdd_below_def)
  moreover have "enn2real (ito_hitting_time Y C w) = Inf ?S"
    using ne \<open>Inf ?S \<in> ?S\<close> unfolding ito_hitting_time_def by (simp only: if_False) simp
  ultimately show ?thesis by simp
qed

lemma ito_hitting_time_le_iff:
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and C: "closed C" and t: "0 \<le> t"
  shows "ito_hitting_time Y C w \<le> ennreal t \<longleftrightarrow> (\<exists>s\<in>{0..t}. Y s w \<in> C)"
proof
  assume le: "ito_hitting_time Y C w \<le> ennreal t"
  then have fin: "ito_hitting_time Y C w < \<infinity>" using le by (simp add: order_le_less_trans)
  have "enn2real (ito_hitting_time Y C w) \<le> t"
    using le t by (simp add: enn2real_leI)
  then show "\<exists>s\<in>{0..t}. Y s w \<in> C"
    using ito_hitting_time_attained[of Y w C, OF cont C fin] by (intro bexI[of _ "enn2real (ito_hitting_time Y C w)"]) auto
next
  assume "\<exists>s\<in>{0..t}. Y s w \<in> C"
  then obtain s where s: "0 \<le> s" "s \<le> t" "Y s w \<in> C" by auto
  then show "ito_hitting_time Y C w \<le> ennreal t"
    using ito_hitting_time_le[of s Y w C] by (meson ennreal_leI order_trans)
qed

lemma ito_hitting_time_pos:
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and C: "closed C" and Y0: "Y 0 w \<notin> C"
  shows "0 < ito_hitting_time Y C w"
  using ito_hitting_time_le_iff[of Y w C 0, OF cont C] Y0 by (auto simp: order.strict_iff_not)

text \<open>Just before a strictly positive finite hitting time the path is outside
  the set, so the hitting point lies in the closure of the complement.\<close>

lemma ito_hitting_time_closure_compl:
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)"
    and pos: "0 < ito_hitting_time Y C w" and fin: "ito_hitting_time Y C w < \<infinity>"
  shows "Y (enn2real (ito_hitting_time Y C w)) w \<in> closure (- C)"
proof -
  let ?r = "enn2real (ito_hitting_time Y C w)"
  have r: "ennreal ?r = ito_hitting_time Y C w" using fin by simp
  have r0: "0 < ?r" using pos fin by (simp add: enn2real_positive_iff)
  have cl: "closed {t. 0 \<le> t \<and> Y t w \<in> closure (- C)}"
    by (rule ito_hitting_set_closed[of Y w "closure (- C)", OF cont closed_closure])
  have "{0..<?r} \<subseteq> {t. 0 \<le> t \<and> Y t w \<in> closure (- C)}"
  proof
    fix t assume "t \<in> {0..<?r}"
    then have t0: "0 \<le> t" and "ennreal t < ennreal ?r" by (auto simp: ennreal_lessI)
    then have "ennreal t < ito_hitting_time Y C w" by (simp only: r)
    with t0 show "t \<in> {t. 0 \<le> t \<and> Y t w \<in> closure (- C)}"
      using ito_hitting_time_before closure_subset by fastforce
  qed
  then have "closure {0..<?r} \<subseteq> {t. 0 \<le> t \<and> Y t w \<in> closure (- C)}"
    using cl by (rule closure_minimal)
  then have "{0..?r} \<subseteq> {t. 0 \<le> t \<and> Y t w \<in> closure (- C)}" using r0 by simp
  moreover have "?r \<in> {0..?r}" by simp
  ultimately show ?thesis by blast
qed

subsection \<open>Rational observation of a hitting time\<close>

lemma ito_hitting_time_le_iff_rat:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::metric_space"
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and C: "closed C" "C \<noteq> {}" and t: "0 \<le> t"
  shows "ito_hitting_time Y C w \<le> ennreal t \<longleftrightarrow>
    (\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). infdist (Y q w) C < inverse (real (Suc n)))"
proof -
  let ?g = "\<lambda>u. infdist (Y u w) C"
  have gc: "continuous_on {0..t} ?g"
    by (rule continuous_on_infdist[OF continuous_on_subset[OF cont]]) auto
  have "(\<exists>s\<in>{0..t}. Y s w \<in> C) \<longleftrightarrow>
    (\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < inverse (real (Suc n)))"
  proof
    assume "\<exists>s\<in>{0..t}. Y s w \<in> C"
    then obtain s where s: "s \<in> {0..t}" "Y s w \<in> C" by blast
    have gs: "?g s = 0" using s(2) by simp
    show "\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < inverse (real (Suc n))"
    proof
      fix n :: nat
      let ?e = "inverse (real (Suc n))"
      have e: "0 < ?e" by simp
      obtain d where d: "0 < d" "\<And>u. u \<in> {0..t} \<Longrightarrow> dist u s < d \<Longrightarrow> dist (?g u) (?g s) < ?e"
        using gc s(1) e unfolding continuous_on_iff by metis
      show "\<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < ?e"
      proof (cases "s = t")
        case True
        then show ?thesis using gs by (intro bexI[of _ t]) auto
      next
        case False
        then have st: "s < min (s + d) t" using s(1) d(1) by auto
        obtain q where q: "q \<in> \<rat>" "s < q" "q < min (s + d) t"
          using Rats_dense_in_real[OF st] by blast
        have qI: "q \<in> {0..t}" using q s(1) by auto
        have "dist (?g q) (?g s) < ?e" using q by (intro d(2) qI) (auto simp: dist_real_def)
        then have "?g q < ?e" using gs by (simp add: dist_real_def)
        then show ?thesis using q qI by (intro bexI[of _ q]) auto
      qed
    qed
  next
    assume obs: "\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < inverse (real (Suc n))"
    show "\<exists>s\<in>{0..t}. Y s w \<in> C"
    proof (rule ccontr)
      assume none: "\<not> (\<exists>s\<in>{0..t}. Y s w \<in> C)"
      obtain s0 where s0: "s0 \<in> {0..t}" "\<And>u. u \<in> {0..t} \<Longrightarrow> ?g s0 \<le> ?g u"
        using continuous_attains_inf[OF compact_Icc _ gc] t by auto
      have "?g s0 \<noteq> 0" using none s0(1) in_closed_iff_infdist_zero[OF C] by blast
      then have "0 < ?g s0" using infdist_nonneg[of "Y s0 w" C] by linarith
      then obtain n where n: "inverse (real (Suc n)) < ?g s0"
        using reals_Archimedean by blast
      obtain q where q: "q \<in> insert t (\<rat> \<inter> {0..t})" "?g q < inverse (real (Suc n))"
        using obs by blast
      have "q \<in> {0..t}" using q(1) t by auto
      then show False using s0(2) q(2) n by fastforce
    qed
  qed
  then show ?thesis using ito_hitting_time_le_iff[of Y w C t, OF cont C(1) t] by simp
qed

context filtered_probability_space
begin

theorem ito_hitting_time_stopping_time:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::metric_space"
  assumes adapt: "adapted F Y borel"
    and cont: "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. Y t w)"
    and C: "closed C"
  shows "ito_stopping_time M F (ito_hitting_time Y C)"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  show "{w \<in> space M. ito_hitting_time Y C w \<le> ennreal t} \<in> sets (F t)"
  proof (cases "C = {}")
    case True
    then have "{w \<in> space M. ito_hitting_time Y C w \<le> ennreal t} = {}" by (simp add: top_unique)
    then show ?thesis by (simp only: sets.empty_sets)
  next
    case False
    let ?Q = "insert t (\<rat> \<inter> {0..t})"
    have eq: "{w \<in> space M. ito_hitting_time Y C w \<le> ennreal t} =
      (\<Inter>n::nat. \<Union>q\<in>?Q. {w \<in> space M. infdist (Y q w) C < inverse (real (Suc n))})"
    proof -
      have link: "w \<in> space M \<Longrightarrow> ito_hitting_time Y C w \<le> ennreal t \<longleftrightarrow>
        (\<forall>n::nat. \<exists>q\<in>?Q. infdist (Y q w) C < inverse (real (Suc n)))" for w
        by (rule ito_hitting_time_le_iff_rat[of Y w C t, OF cont C False t])
      show ?thesis
      proof (rule set_eqI)
        fix w
        show "w \<in> {w \<in> space M. ito_hitting_time Y C w \<le> ennreal t} \<longleftrightarrow>
          w \<in> (\<Inter>n::nat. \<Union>q\<in>?Q. {w \<in> space M. infdist (Y q w) C < inverse (real (Suc n))})"
          by (cases "w \<in> space M")
            (simp_all only: link mem_Collect_eq INT_iff UN_iff ball_UNIV simp_thms Bex_def)
      qed
    qed
    have piece: "{w \<in> space M. infdist (Y q w) C < e} \<in> sets (F t)" if q: "q \<in> ?Q" for q e
    proof -
      have q0: "0 \<le> q" "q \<le> t" using q t by auto
      have Yq: "Y q \<in> measurable (F q) borel" by (rule adaptedD[OF adapt q0(1)])
      have "(\<lambda>w. infdist (Y q w) C) \<in> borel_measurable (F q)"
        by (rule measurable_compose[OF Yq borel_measurable_continuous_onI])
          (intro continuous_on_infdist continuous_on_id)
      then have "{w \<in> space (F q). infdist (Y q w) C < e} \<in> sets (F q)" by measurable
      then show ?thesis unfolding space_F by (meson sets_F_mono[OF q0(2)] subsetD)
    qed
    show ?thesis unfolding eq
      by (intro sets.countable_INT[OF image_subsetI] sets.countable_UN'[OF _ image_subsetI] piece)
        (auto intro: countable_subset[OF _ countable_rat])
  qed
qed

text \<open>The supremum of countably many stopping times is a stopping time on the
  raw filtration.  (The infimum would need right continuity.)\<close>

lemma ito_stopping_time_SUP:
  assumes I: "countable I" and stop: "\<And>i. i \<in> I \<Longrightarrow> ito_stopping_time M F (\<tau> i)"
  shows "ito_stopping_time M F (\<lambda>w. \<Squnion>i\<in>I. \<tau> i w)"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  show "{w \<in> space M. (\<Squnion>i\<in>I. \<tau> i w) \<le> ennreal t} \<in> sets (F t)"
  proof (cases "I = {}")
    case True
    then show ?thesis using sets.top[of "F t"] by (simp add: space_F)
  next
    case False
    have eq: "{w \<in> space M. (\<Squnion>i\<in>I. \<tau> i w) \<le> ennreal t} =
      (\<Inter>i\<in>I. {w \<in> space M. \<tau> i w \<le> ennreal t})"
      using False by (auto simp: SUP_le_iff)
    show ?thesis unfolding eq
      by (intro sets.countable_INT'[OF I False image_subsetI] ito_stopping_timeD[OF stop t])
  qed
qed

lemma ito_stopping_time_SUP_nat:
  assumes "\<And>n::nat. ito_stopping_time M F (\<tau> n)"
  shows "ito_stopping_time M F (\<lambda>w. \<Squnion>n. \<tau> n w)"
  using ito_stopping_time_SUP[of UNIV \<tau>] assms by simp

end

section \<open>Exit times from open sets\<close>

definition ito_exit_time ::
  "(real \<Rightarrow> 'a \<Rightarrow> 'b::metric_space) \<Rightarrow> 'b set \<Rightarrow> 'a \<Rightarrow> ennreal" where
  "ito_exit_time Y G = ito_hitting_time Y (- G)"

lemma ito_exit_time_INF:
  "ito_exit_time Y G w = (INF t\<in>{t. 0 \<le> t \<and> Y t w \<notin> G}. ennreal t)"
  by (simp add: ito_exit_time_def ito_hitting_time_INF)

lemma ito_exit_time_before:
  "0 \<le> t \<Longrightarrow> ennreal t < ito_exit_time Y G w \<Longrightarrow> Y t w \<in> G"
  using ito_hitting_time_before[of t Y "- G" w] by (simp add: ito_exit_time_def)

lemma ito_exit_time_le:
  "0 \<le> t \<Longrightarrow> Y t w \<notin> G \<Longrightarrow> ito_exit_time Y G w \<le> ennreal t"
  using ito_hitting_time_le[of t Y w "- G"] by (simp add: ito_exit_time_def)

lemma ito_exit_time_mono:
  "G \<subseteq> G' \<Longrightarrow> ito_exit_time Y G w \<le> ito_exit_time Y G' w"
  unfolding ito_exit_time_def by (rule ito_hitting_time_mono) auto

lemma ito_exit_time_UNIV [simp]: "ito_exit_time Y UNIV w = \<infinity>"
  by (simp add: ito_exit_time_def)

lemma ito_exit_time_pos:
  assumes "continuous_on {0..} (\<lambda>t. Y t w)" "open G" "Y 0 w \<in> G"
  shows "0 < ito_exit_time Y G w"
  using ito_hitting_time_pos[of Y w "- G"] assms by (simp add: ito_exit_time_def closed_Compl)

lemma ito_exit_time_exits:
  assumes "continuous_on {0..} (\<lambda>t. Y t w)" "open G" "ito_exit_time Y G w < \<infinity>"
  shows "Y (enn2real (ito_exit_time Y G w)) w \<notin> G"
  using ito_hitting_time_attained[of Y w "- G"] assms by (simp add: ito_exit_time_def closed_Compl)

lemma ito_exit_time_closure:
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and Y0: "Y 0 w \<in> G"
  shows "Y (enn2real (ito_exit_time Y G w)) w \<in> closure G"
proof (cases "0 < ito_exit_time Y G w \<and> ito_exit_time Y G w < \<infinity>")
  case True
  then show ?thesis
    using ito_hitting_time_closure_compl[of Y w "- G", OF cont] by (simp add: ito_exit_time_def)
next
  case False
  then have "enn2real (ito_exit_time Y G w) = 0"
    by (auto simp: not_less top_unique)
  then show ?thesis using Y0 closure_subset by auto
qed

lemma ito_exit_time_frontier:
  assumes "continuous_on {0..} (\<lambda>t. Y t w)" "open G" "Y 0 w \<in> G" "ito_exit_time Y G w < \<infinity>"
  shows "Y (enn2real (ito_exit_time Y G w)) w \<in> frontier G"
  using ito_exit_time_closure[of Y w G, OF assms(1,3)] ito_exit_time_exits[of Y w G, OF assms(1,2,4)] assms(2)
  by (simp add: frontier_def interior_open)

lemma ito_exit_time_le_iff:
  assumes "continuous_on {0..} (\<lambda>t. Y t w)" "open G" "0 \<le> t"
  shows "ito_exit_time Y G w \<le> ennreal t \<longleftrightarrow> (\<exists>s\<in>{0..t}. Y s w \<notin> G)"
  using ito_hitting_time_le_iff[of Y w "- G" t] assms by (simp add: ito_exit_time_def closed_Compl)

text \<open>If a continuous path stays in @{term G} up to time @{term t}, it has not
  yet exited.\<close>

lemma ito_exit_time_gt:
  assumes "continuous_on {0..} (\<lambda>t. Y t w)" "open G" "0 \<le> t" "\<And>s. s \<in> {0..t} \<Longrightarrow> Y s w \<in> G"
  shows "ennreal t < ito_exit_time Y G w"
  using ito_exit_time_le_iff[of Y w G t, OF assms(1-3)] assms(4) by (auto simp: not_le[symmetric])

context filtered_probability_space
begin

theorem ito_exit_time_stopping_time:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::metric_space"
  assumes "adapted F Y borel" "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. Y t w)" "open G"
  shows "ito_stopping_time M F (ito_exit_time Y G)"
  unfolding ito_exit_time_def
  by (rule ito_hitting_time_stopping_time[OF assms(1,2) closed_Compl[OF assms(3)]])

subsection \<open>Exhaustion by open sets: the explosion time\<close>

theorem ito_exit_time_SUP_stopping_time:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::metric_space"
  assumes "adapted F Y borel" "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. Y t w)"
    and "\<And>n::nat. open (G n)"
  shows "ito_stopping_time M F (\<lambda>w. \<Squnion>n. ito_exit_time Y (G n) w)"
  by (intro ito_stopping_time_SUP_nat ito_exit_time_stopping_time assms)

end

lemma ito_exit_time_incseq:
  "incseq G \<Longrightarrow> incseq (\<lambda>n. ito_exit_time Y (G n) w)"
  by (auto simp: incseq_def intro: ito_exit_time_mono)

text \<open>A path that is continuous on all of @{term "{0..}"} cannot explode: for an
  increasing open exhaustion of the state space its exit times tend to infinity.\<close>

lemma ito_exit_time_SUP_exhaustion:
  assumes cont: "continuous_on {0..} (\<lambda>t. Y t w)" and G: "\<And>n. open (G n)" "incseq G"
    and cover: "(\<Union>n. G n) = UNIV"
  shows "(\<Squnion>n. ito_exit_time Y (G n) w) = \<infinity>"
proof -
  have gt: "ennreal t < (\<Squnion>n. ito_exit_time Y (G n) w)" if t: "0 \<le> t" for t
  proof -
    have K: "compact ((\<lambda>s. Y s w) ` {0..t})"
      by (rule compact_continuous_image[OF continuous_on_subset[OF cont] compact_Icc]) auto
    have "(\<lambda>s. Y s w) ` {0..t} \<subseteq> (\<Union>n. G n)" using cover by simp
    then obtain N where N: "finite N" "(\<lambda>s. Y s w) ` {0..t} \<subseteq> (\<Union>n\<in>N. G n)"
      using compactE_image[OF K, of UNIV G] G(1) by metis
    have sub: "G n \<subseteq> G (Max (insert 0 N))" if "n \<in> N" for n
      using N(1) G(2) that by (auto simp: incseq_def intro!: Max_ge)
    have "ennreal t < ito_exit_time Y (G (Max (insert 0 N))) w"
      using N(2) sub by (intro ito_exit_time_gt[of Y w "G (Max (insert 0 N))" t, OF cont G(1) t]) blast
    also have "ito_exit_time Y (G (Max (insert 0 N))) w \<le> (\<Squnion>n. ito_exit_time Y (G n) w)"
      by (rule SUP_upper) simp
    finally show ?thesis .
  qed
  show ?thesis
  proof (cases "(\<Squnion>n. ito_exit_time Y (G n) w)" rule: ennreal_cases)
    case (real r)
    then show ?thesis using gt[of r] by (metis less_irrefl)
  qed simp
qed


subsection \<open>Distance to the complement of a slice of an open graph\<close>

text \<open>The distance to the complement of the slice @{term "{u. G w u}"} is jointly Borel
  measurable in @{text "(w, v)"} when the graph @{term "{(w, u). G w u}"} is open. The distance
  is then lower semicontinuous where the complement is nonempty, and the parameters at which it
  is empty form a Borel set (the complement of a projection of a closed set along a
  \<open>\<sigma>\<close>-compact factor).\<close>

lemma separate_compact_closed_metric:
  fixes K C :: "'a::metric_space set"
  assumes K: "compact K" and C: "closed C" and KC: "K \<inter> C = {}"
  obtains \<delta> where "0 < \<delta>" "\<And>q q'. q \<in> K \<Longrightarrow> q' \<in> C \<Longrightarrow> \<delta> \<le> dist q q'"
proof (cases "K = {} \<or> C = {}")
  case True then show ?thesis using that[of 1] by auto
next
  case False
  obtain q0 where q0: "q0 \<in> K" "\<And>q. q \<in> K \<Longrightarrow> infdist q0 C \<le> infdist q C"
    using continuous_attains_inf[OF K _ continuous_on_infdist[OF continuous_on_id, of K C]] False by auto
  have "0 < infdist q0 C" using infdist_pos_not_in_closed[OF C] q0 KC False by auto
  then show ?thesis using that[of "infdist q0 C"] q0 by (meson infdist_le order_trans)
qed

lemma open_infdist_graph_level:
  fixes G :: "'w::metric_space \<Rightarrow> 'v::euclidean_space \<Rightarrow> bool"
  assumes O: "open {p. G (fst p) (snd p)}"
  shows "open {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y}"
  unfolding open_dist
proof (intro ballI)
  let ?O = "{p. G (fst p) (snd p)}"
  fix p0 assume "p0 \<in> {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y}"
  then obtain r where ar: "a < r" and r: "\<And>y. \<not> G (fst p0) y \<Longrightarrow> r \<le> dist (snd p0) y" by blast
  define \<rho> where "\<rho> = (a + r) / 2"
  have \<rho>: "a < \<rho>" "\<rho> < r" using ar by (simp_all add: \<rho>_def)
  let ?K = "{fst p0} \<times> cball (snd p0) \<rho>"
  have K: "compact ?K" by (intro compact_Times compact_sing compact_cball)
  have KO: "?K \<inter> - ?O = {}"
  proof (rule equals0I)
    fix q assume q: "q \<in> ?K \<inter> - ?O"
    then have "\<not> G (fst p0) (snd q)" "dist (snd p0) (snd q) \<le> \<rho>" by (auto simp: mem_Times_iff)
    then show False using r \<rho> by force
  qed
  have cO: "closed (- ?O)" using O by (simp add: closed_def)
  obtain \<delta> where \<delta>: "0 < \<delta>" "\<And>q q'. q \<in> ?K \<Longrightarrow> q' \<in> - ?O \<Longrightarrow> \<delta> \<le> dist q q'"
    using separate_compact_closed_metric[OF K cO KO] by blast
  show "\<exists>e>0. \<forall>p. dist p p0 < e \<longrightarrow> p \<in> {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y}"
  proof (intro exI[of _ "min \<delta> (\<rho> - a)"] conjI allI impI)
    show "0 < min \<delta> (\<rho> - a)" using \<delta> \<rho> by simp
    fix p assume p: "dist p p0 < min \<delta> (\<rho> - a)"
    have d1: "dist (fst p0) (fst p) < \<delta>" using p dist_fst_le[of p p0] by (simp add: dist_commute)
    have d2: "dist (snd p0) (snd p) < \<rho> - a" using p dist_snd_le[of p p0] by (simp add: dist_commute)
    have "\<rho> - dist (snd p0) (snd p) \<le> dist (snd p) y" if y: "\<not> G (fst p) y" for y
    proof -
      have "\<rho> < dist (snd p0) y"
      proof (rule ccontr)
        assume "\<not> \<rho> < dist (snd p0) y"
        then have "(fst p0, y) \<in> ?K" by simp
        moreover have "(fst p, y) \<in> - ?O" using y by simp
        ultimately have "\<delta> \<le> dist (fst p0, y) (fst p, y)" by (rule \<delta>(2))
        then show False using d1 by (simp add: dist_Pair_Pair)
      qed
      then show ?thesis using dist_triangle[of "snd p0" y "snd p"] by (simp add: dist_commute)
    qed
    moreover have "a < \<rho> - dist (snd p0) (snd p)" using d2 by simp
    ultimately show "p \<in> {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y}" by blast
  qed
qed

lemma open_tube_compact:
  fixes U :: "('a::metric_space \<times> 'b::metric_space) set"
  assumes U: "open U" and B: "compact B"
  shows "open {w. \<forall>u\<in>B. (w, u) \<in> U}"
  unfolding open_dist
proof (intro ballI)
  fix w0 assume w0: "w0 \<in> {w. \<forall>u\<in>B. (w, u) \<in> U}"
  have K: "compact ({w0} \<times> B)" by (intro compact_Times compact_sing B)
  have KU: "({w0} \<times> B) \<inter> - U = {}" using w0 by auto
  have cU: "closed (- U)" using U by (simp add: closed_def)
  obtain \<delta> where \<delta>: "0 < \<delta>" "\<And>q q'. q \<in> {w0} \<times> B \<Longrightarrow> q' \<in> - U \<Longrightarrow> \<delta> \<le> dist q q'"
    using separate_compact_closed_metric[OF K cU KU] by blast
  show "\<exists>e>0. \<forall>w. dist w w0 < e \<longrightarrow> w \<in> {w. \<forall>u\<in>B. (w, u) \<in> U}"
  proof (intro exI[of _ \<delta>] conjI allI impI CollectI ballI)
    fix w u assume w: "dist w w0 < \<delta>" and u: "u \<in> B"
    show "(w, u) \<in> U"
    proof (rule ccontr)
      assume "(w, u) \<notin> U"
      then have "\<delta> \<le> dist (w0, u) (w, u)" using u by (intro \<delta>(2)) auto
      then show False using w by (simp add: dist_Pair_Pair dist_commute)
    qed
  qed (use \<delta> in simp)
qed

lemma borel_measurable_infdist_open_graph:
  fixes G :: "'w::metric_space \<Rightarrow> 'v::euclidean_space \<Rightarrow> bool"
  assumes O: "open {p. G (fst p) (snd p)}"
  shows "(\<lambda>(w, v). infdist v (- {u. G w u})) \<in> borel_measurable borel"
proof -
  let ?O = "{p. G (fst p) (snd p)}"
  define E where "E = {w. \<exists>u. \<not> G w u}"
  have Es: "fst -` E \<in> sets (borel :: ('w \<times> 'v) measure)"
  proof -
    have cl: "closed {w. \<exists>u\<in>cball (0::'v) (real n). \<not> G w u}" for n
    proof -
      have "open {w. \<forall>u\<in>cball (0::'v) (real n). (w, u) \<in> ?O}"
        by (rule open_tube_compact[OF O compact_cball])
      then show ?thesis by (simp add: closed_def Collect_neg_eq[symmetric])
    qed
    have "fst -` E = (\<Union>n. fst -` {w. \<exists>u\<in>cball (0::'v) (real n). \<not> G w u})"
      by (auto simp: E_def) (metis real_arch_simple mem_cball_0)
    also have "\<dots> \<in> sets borel"
    proof (rule sets.countable_UN)
      show "range (\<lambda>n. fst -` {w. \<exists>u\<in>cball (0::'v) (real n). \<not> G w u}) \<subseteq> sets borel"
        using borel_closed[OF closed_vimage_fst[OF cl]] by blast
    qed
    finally show ?thesis .
  qed
  show ?thesis unfolding case_prod_unfold
  proof (rule borel_measurable_iff_greater[THEN iffD2], intro allI)
    fix a :: real
    show "{p \<in> space borel. a < infdist (snd p) (- {u. G (fst p) u})} \<in> sets borel"
    proof (cases "a < 0")
      case True
      then have "{p \<in> space borel. a < infdist (snd p) (- {u. G (fst p) u})} = space borel"
        using infdist_nonneg by (auto intro: less_le_trans)
      then show ?thesis by simp
    next
      case False
      have "{p \<in> space borel. a < infdist (snd p) (- {u. G (fst p) u})} =
          {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y} \<inter> fst -` E"
      proof (intro set_eqI iffI)
        fix p assume p: "p \<in> {p \<in> space borel. a < infdist (snd p) (- {u. G (fst p) u})}"
        then have ne: "- {u. G (fst p) u} \<noteq> {}" using False by (auto simp: infdist_def)
        show "p \<in> {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y} \<inter> fst -` E"
          using p ne by (auto simp: E_def intro!: exI[of _ "infdist (snd p) (- {u. G (fst p) u})"] infdist_le)
      next
        fix p assume "p \<in> {p. \<exists>r>a. \<forall>y. \<not> G (fst p) y \<longrightarrow> r \<le> dist (snd p) y} \<inter> fst -` E"
        then obtain r where r: "a < r" "\<And>y. \<not> G (fst p) y \<Longrightarrow> r \<le> dist (snd p) y"
          and ne: "- {u. G (fst p) u} \<noteq> {}"
          by (auto simp: E_def)
        have "r \<le> infdist (snd p) (- {u. G (fst p) u})"
          unfolding infdist_def using ne r by (auto intro!: cINF_greatest)
        then show "p \<in> {p \<in> space borel. a < infdist (snd p) (- {u. G (fst p) u})}" using r by simp
      qed
      also have "\<dots> \<in> sets borel"
        using open_infdist_graph_level[OF O, of a] by (intro sets.Int[OF borel_open Es]) auto
      finally show ?thesis .
    qed
  qed
qed

end
