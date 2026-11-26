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

end
