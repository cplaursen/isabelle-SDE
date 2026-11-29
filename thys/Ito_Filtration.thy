theory Ito_Filtration
  imports
    "HOL-Probability.Probability_Measure"
    "HOL-Probability.Stopping_Time"
    "HOL-Probability.Conditional_Expectation"
    "Martingales.Stochastic_Process"
begin

section \<open>Filtered probability spaces\<close>

text \<open>The measures @{term "F t"} below carry only the sigma-algebras of
  the filtration.  Probabilities and expectations are always taken with the
  separate measure @{term M}.\<close>

locale filtered_probability_space = prob_space M + filtration "space M" F
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure" +
  assumes subalgebra_F: "\<And>t. subalgebra M (F t)"
begin

text \<open>The AFP Martingales filtration starts at time zero and imposes its
  assumptions only thereafter.  Our HOL filtration is defined at every real
  time, so it supplies that interface directly.  This interpretation lets the
  generic development reuse AFP martingales and its predictable sigma-algebra
  without duplicating either definition.\<close>

sublocale afp: real_finite_filtered_measure M F
proof unfold_locales
  show "subalgebra M (F i)" for i
    by (rule subalgebra_F)
  show "sets (F i) \<subseteq> sets (F j)" if "0 \<le> i" "i \<le> j" for i j
    using sets_F_mono[OF that(2)] .
qed

lemma filtration_subalgebra:
  assumes "s \<le> t"
  shows "subalgebra (F t) (F s)"
  using sets_F_mono[OF assms]
  by (simp add: subalgebra_def space_F)

lemma measurable_F_imp_M:
  assumes "f \<in> measurable (F t) N"
  shows "f \<in> measurable M N"
  using measurable_from_subalg[OF subalgebra_F assms] .

lemma measurable_F_mono:
  assumes "s \<le> t" and "f \<in> measurable (F s) N"
  shows "f \<in> measurable (F t) N"
  using measurable_from_subalg[OF filtration_subalgebra[OF assms(1)] assms(2)] .

end

subsection \<open>Adapted processes\<close>

definition adapted_on ::
  "real set \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> 'b) \<Rightarrow> 'b measure \<Rightarrow> bool"
where
  "adapted_on I F X N \<longleftrightarrow> (\<forall>t\<in>I. X t \<in> measurable (F t) N)"

definition adapted ::
  "(real \<Rightarrow> 'a measure) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'b) \<Rightarrow>
    'b measure \<Rightarrow> bool"
where
  "adapted F X N \<longleftrightarrow> adapted_on {0..} F X N"

lemma adapted_onD:
  assumes "adapted_on I F X N" "t \<in> I"
  shows "X t \<in> measurable (F t) N"
  using assms by (simp add: adapted_on_def)

lemma adaptedD:
  assumes "adapted F X N" "0 \<le> t"
  shows "X t \<in> measurable (F t) N"
  using assms by (simp add: adapted_def adapted_on_def)

context filtered_probability_space
begin

lemma adapted_iff_afp_adapted_process:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology, banach}"
  shows "adapted F X borel \<longleftrightarrow> adapted_process M F 0 X"
proof
  assume "adapted F X borel"
  then show "adapted_process M F 0 X"
    by (unfold_locales) (simp add: adapted_def adapted_on_def)
next
  assume X: "adapted_process M F 0 X"
  show "adapted F X borel"
    unfolding adapted_def adapted_on_def
    using adapted_process.adapted[OF X] by blast
qed

lemma afp_predictable_sigma_sets:
  "sets afp.\<Sigma>\<^sub>P =
    sigma_sets ({0..} \<times> space M)
      ({{s<..t} \<times> A | A s t. A \<in> F s \<and> 0 \<le> s \<and> s < t} \<union>
       {{0} \<times> A | A. A \<in> F 0})"
  by (rule afp.sets_predictable_sigma)

end

lemma adapted_on_mono:
  assumes "adapted_on J F X N" "I \<subseteq> J"
  shows "adapted_on I F X N"
  using assms by (auto simp: adapted_on_def)

lemma adapted_on_const [simp]: "adapted_on I F (\<lambda>_. f) N \<longleftrightarrow> (\<forall>t\<in>I. f \<in> measurable (F t) N)"
  by (simp add: adapted_on_def)

lemma adapted_real_add:
  fixes X Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "adapted F X borel" "adapted F Y borel"
  shows "adapted F (\<lambda>t w. X t w + Y t w) borel"
  unfolding adapted_def adapted_on_def
  by (intro ballI borel_measurable_add adaptedD[OF assms(1)] adaptedD[OF assms(2)]) simp_all

lemma adapted_real_diff:
  fixes X Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "adapted F X borel" "adapted F Y borel"
  shows "adapted F (\<lambda>t w. X t w - Y t w) borel"
  unfolding adapted_def adapted_on_def
  by (intro ballI borel_measurable_diff adaptedD[OF assms(1)] adaptedD[OF assms(2)]) simp_all

lemma adapted_real_mult:
  fixes X Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "adapted F X borel" "adapted F Y borel"
  shows "adapted F (\<lambda>t w. X t w * Y t w) borel"
  unfolding adapted_def adapted_on_def
  by (intro ballI borel_measurable_times adaptedD[OF assms(1)] adaptedD[OF assms(2)]) simp_all

subsection \<open>Predictable versions from continuous paths\<close>

text \<open>On a positive grid cell we sample its left endpoint, even when the
  evaluation time is the right endpoint. Time zero has its own generator.\<close>

context filtered_probability_space
begin
context
begin


private definition grid_past :: "real \<Rightarrow> real \<Rightarrow> real" where
  "grid_past h t = max 0 ((of_int \<lceil>t / h\<rceil> - 1) * h)"

private lemma grid_past_cell:
  fixes k :: int
  assumes "0 < h" "0 \<le> k" "t \<in> {of_int k * h<..(of_int k + 1) * h}"
  shows "grid_past h t = of_int k * h"
proof -
  have "\<lceil>t / h\<rceil> = k + 1"
    using assms by (intro ceiling_unique) (simp_all add: less_divide_eq divide_le_eq)
  with assms show ?thesis by (simp add: grid_past_def)
qed

private lemma grid_cell_cover:
  fixes h t :: real
  assumes "0 < h" "0 < t"
  obtains k :: int where "0 \<le> k" "t \<in> {of_int k * h<..(of_int k + 1) * h}"
proof -
  let ?k = "\<lceil>t / h\<rceil> - 1"
  have "0 < \<lceil>t / h\<rceil>" using assms by simp
  then have "0 \<le> ?k" by linarith
  moreover have "t \<in> {of_int ?k * h<..(of_int ?k + 1) * h}"
    using ceiling_correct[of "t / h"] by (simp add: assms flip: pos_less_divide_eq pos_divide_le_eq)
  ultimately show thesis by (rule that)
qed

private lemma grid_past_tendsto:
  assumes "0 \<le> t"
  shows "(\<lambda>n. grid_past (inverse (real (Suc n))) t) \<longlonglongrightarrow> t"
proof -
  have bounds: "t - h \<le> grid_past h t \<and> grid_past h t \<le> t" if h: "0 < h" for h
  proof (cases "t = 0")
    case False
    with assms have "0 < t" by simp
    from grid_cell_cover[OF h this] obtain k :: int where k:
      "0 \<le> k" "t \<in> {of_int k * h<..(of_int k + 1) * h}" .
    show ?thesis unfolding grid_past_cell[OF h k] using k by (simp add: algebra_simps; linarith)
  qed (simp add: grid_past_def h less_imp_le[OF h])
  show ?thesis
    by (rule tendsto_sandwich[where f="\<lambda>n. t - inverse (real (Suc n))" and h="\<lambda>_. t"])
       (auto intro!: always_eventually simp: bounds LIMSEQ_inverse_real_of_nat_add_minus[simplified])
qed

private lemma measurable_grid_past:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> 'b::topological_space"
  assumes X: "adapted F X borel" and h: "0 < h"
  shows "(\<lambda>p. X (grid_past h (fst p)) (snd p)) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
proof (rule measurableI)
  fix B :: "'b set" assume B: "B \<in> sets borel"
  let ?A = "\<lambda>s. X s -` B \<inter> space M"
  have A: "?A s \<in> sets (F s)" if "0 \<le> s" for s
    using measurable_sets[OF adaptedD[OF X that] B] by (simp add: space_F)
  let ?I = "\<lambda>k::int. {of_int k * h<..(of_int k + 1) * h}"
  have rect: "?I k \<times> ?A (of_int k * h) \<in> sets afp.\<Sigma>\<^sub>P" if "0 \<le> k" for k
  proof -
    have "0 \<le> of_int k * h" using that h by simp
    moreover have "of_int k * h < (of_int k + 1) * h" using h by (simp add: algebra_simps)
    ultimately show ?thesis unfolding afp_predictable_sigma_sets
      apply (intro sigma_sets.Basic UnI1 CollectI)
      apply (rule exI[of _ "?A (of_int k * h)"], rule exI[of _ "of_int k * h"],
             rule exI[of _ "(of_int k + 1) * h"])
      by (simp add: A)
  qed
  have zero: "{0} \<times> ?A 0 \<in> sets afp.\<Sigma>\<^sub>P"
    unfolding afp_predictable_sigma_sets using A[of 0] by (intro sigma_sets.Basic) auto
  have "(\<lambda>p. X (grid_past h (fst p)) (snd p)) -` B \<inter> space afp.\<Sigma>\<^sub>P =
      {0} \<times> ?A 0 \<union> (\<Union>k\<in>{0..}. ?I k \<times> ?A (of_int k * h))"
  proof (rule set_eqI, clarify)
    fix t w
    show "((t,w) \<in> (\<lambda>p. X (grid_past h (fst p)) (snd p)) -` B \<inter> space afp.\<Sigma>\<^sub>P) =
        ((t,w) \<in> {0} \<times> ?A 0 \<union> (\<Union>k\<in>{0..}. ?I k \<times> ?A (of_int k * h)))"
    proof (cases "0 < t")
      case True
      obtain k :: int where "0 \<le> k" "t \<in> ?I k" by (rule grid_cell_cover[OF h True])
      with True show ?thesis using grid_past_cell[OF h] by (auto; fastforce)
    next
      case False
      have nonneg: "0 \<le> of_int k * h" if "0 \<le> k" for k using that h by simp
      have "t \<notin> ?I k" if "0 \<le> k" for k using nonneg[OF that] False by auto
      with False h show ?thesis by (auto simp: grid_past_def)
    qed
  qed
  also have "... \<in> sets afp.\<Sigma>\<^sub>P" using zero rect by (intro sets.Un sets.countable_UN') auto
  finally show "(\<lambda>p. X (grid_past h (fst p)) (snd p)) -` B \<inter> space afp.\<Sigma>\<^sub>P \<in> sets afp.\<Sigma>\<^sub>P" .
qed simp

private lemma predictable_path_limit:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology,banach}"
  assumes X: "adapted F X borel"
  obtains Y where "predictable_process M F 0 Y"
    "\<And>w t. continuous_on {0..} (\<lambda>s. X s w) \<Longrightarrow> 0 \<le> t \<Longrightarrow> Y t w = X t w"
proof -
  let ?g = "\<lambda>n. grid_past (inverse (real (Suc n)))"
  let ?Y = "\<lambda>t w. lim (\<lambda>n. X (?g n t) w)"
  have "(\<lambda>p. ?Y (fst p) (snd p)) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    by (intro borel_measurable_lim_metric measurable_grid_past[OF X]) simp
  then have "predictable_process M F 0 ?Y" by unfold_locales (simp add: case_prod_beta)
  moreover have "?Y t w = X t w" if path: "continuous_on {0..} (\<lambda>s. X s w)" and t: "0 \<le> t" for w t
    by (intro limI continuous_on_tendsto_compose[OF path grid_past_tendsto[OF t]])
       (simp_all add: t grid_past_def)
  ultimately show thesis by (rule that)
qed

lemma continuous_adapted_predictable:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology,banach}"
  assumes "adapted F X borel" and paths: "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. X t w)"
  shows "predictable_process M F 0 X"
proof -
  obtain Y where pred: "predictable_process M F 0 Y" and eq:
    "\<And>w t. continuous_on {0..} (\<lambda>s. X s w) \<Longrightarrow> 0 \<le> t \<Longrightarrow> Y t w = X t w"
    by (rule predictable_path_limit[OF assms(1)]) blast
  have "case_prod X \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    using predictable_process.predictable[OF pred]
    by (subst measurable_cong[where g="case_prod Y"]) (auto simp: eq paths)
  then show ?thesis by unfold_locales
qed

lemma AE_continuous_adapted_predictable_version:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology,banach}"
  assumes "adapted F X borel" and paths: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains Y where "predictable_process M F 0 Y" "AE w in M. \<forall>t\<ge>0. Y t w = X t w"
proof -
  obtain Y where pred: "predictable_process M F 0 Y" and eq:
    "\<And>w t. continuous_on {0..} (\<lambda>s. X s w) \<Longrightarrow> 0 \<le> t \<Longrightarrow> Y t w = X t w"
    by (rule predictable_path_limit[OF assms(1)]) blast
  have "AE w in M. \<forall>t\<ge>0. Y t w = X t w" using paths by eventually_elim (blast intro: eq)
  then show thesis by (rule that[OF pred])
qed

end

end

end
