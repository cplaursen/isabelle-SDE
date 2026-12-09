theory Ito_Strong_Markov
  imports Ito_Localization Ito_Brownian
begin

section \<open>Strong Markov property of a relative Brownian motion\<close>

subsection \<open>Laws of almost sure limits\<close>

text \<open>If every member of an almost surely convergent sequence of real random
  variables has the same law, then so has the limit. We compare characteristic
  functions by dominated convergence.\<close>

lemma distr_AE_limit_const:
  fixes Y :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes Q: "prob_space Q" and Y: "\<And>n. Y n \<in> borel_measurable Q" and Z: "Z \<in> borel_measurable Q"
    and lim: "AE x in Q. (\<lambda>n. Y n x) \<longlonglongrightarrow> Z x"
    and law: "\<And>n. distr Q borel (Y n) = \<mu>" and \<mu>: "real_distribution \<mu>"
  shows "distr Q borel Z = \<mu>"
proof (rule Levy_uniqueness)
  interpret Q: prob_space Q by (rule Q)
  show "real_distribution (distr Q borel Z)"
    by (auto simp: real_distribution_def real_distribution_axioms_def intro!: Q.prob_space_distr Z)
  show "char (distr Q borel Z) = char \<mu>"
  proof
    fix t :: real
    have "(\<lambda>n. CLINT x|Q. iexp (t * Y n x)) \<longlonglongrightarrow> (CLINT x|Q. iexp (t * Z x))"
    proof (rule integral_dominated_convergence[where w="\<lambda>_. 1"])
      show "AE x in Q. (\<lambda>n. iexp (t * Y n x)) \<longlonglongrightarrow> iexp (t * Z x)"
        using lim by eventually_elim (intro tendsto_intros)
      show "AE x in Q. norm (iexp (t * Y n x)) \<le> 1" for n by simp
    qed (use Y Z in \<open>simp_all\<close>)
    moreover have "(CLINT x|Q. iexp (t * Y n x)) = char \<mu> t" for n
      unfolding char_def law[of n, symmetric] by (subst integral_distr) (simp_all add: Y)
    ultimately have "(\<lambda>n. char \<mu> t) \<longlonglongrightarrow> (CLINT x|Q. iexp (t * Z x))" by simp
    then have "char \<mu> t = (CLINT x|Q. iexp (t * Z x))" by (rule LIMSEQ_unique[OF tendsto_const])
    then show "char (distr Q borel Z) t = char \<mu> t"
      unfolding char_def by (subst integral_distr) (simp_all add: Z)
  qed
qed (rule \<mu>)

subsection \<open>Optional times and the sigma-algebras of the past\<close>

text \<open>An optional time only needs the strict sublevel sets to be observable.
  Every stopping time is optional. The strict past \<open>F_(\<tau>+)\<close> is the natural
  sigma-algebra for optional times; it contains the past \<open>F_\<tau>\<close> of a stopping time.\<close>

definition ito_optional_time :: "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_optional_time M F \<tau> \<longleftrightarrow> (\<forall>t. {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t))"

definition ito_pre_sigma :: "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> 'a measure" where
  "ito_pre_sigma M F \<tau> = sigma (space M)
    {A \<in> sets M. \<forall>t\<ge>0. A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)}"

definition ito_pre_sigma_plus :: "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> 'a measure" where
  "ito_pre_sigma_plus M F \<tau> = sigma (space M)
    {A \<in> sets M. \<forall>t. A \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)}"

lemma space_ito_pre_sigma [simp]: "space (ito_pre_sigma M F \<tau>) = space M"
  by (simp add: ito_pre_sigma_def space_measure_of_conv)

lemma space_ito_pre_sigma_plus [simp]: "space (ito_pre_sigma_plus M F \<tau>) = space M"
  by (simp add: ito_pre_sigma_plus_def space_measure_of_conv)

lemma ennreal_less_finite_cases:
  assumes "x < ennreal t"
  obtains r where "x = ennreal r" "0 \<le> r" "r < t"
proof (cases x rule: ennreal_cases)
  case (real r)
  with assms show ?thesis
    by (cases "0 \<le> t") (auto intro: that simp: ennreal_less_iff ennreal_neg)
qed (use assms in simp)

context filtered_probability_space
begin

lemma ito_optional_timeD:
  "ito_optional_time M F \<tau> \<Longrightarrow> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)"
  by (simp add: ito_optional_time_def)

lemma ito_stopping_time_optional:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "ito_optional_time M F \<tau>"
proof (unfold ito_optional_time_def, intro allI)
  fix t :: real
  let ?d = "\<lambda>n::nat. t - inverse (real (Suc n))"
  let ?N = "{n. 0 \<le> ?d n}"
  have eq: "{w \<in> space M. \<tau> w < ennreal t} = (\<Union>n\<in>?N. {w \<in> space M. \<tau> w \<le> ennreal (?d n)})"
  proof safe
    fix w assume w: "w \<in> space M" "\<tau> w < ennreal t"
    obtain r where r: "\<tau> w = ennreal r" "0 \<le> r" "r < t" using w(2) by (rule ennreal_less_finite_cases)
    obtain n where n: "inverse (real (Suc n)) < t - r"
      using reals_Archimedean r(3) by (metis diff_gt_0_iff_gt)
    then have "r \<le> ?d n" by simp
    with r n w show "w \<in> (\<Union>n\<in>?N. {w \<in> space M. \<tau> w \<le> ennreal (?d n)})"
      by (intro UN_I[where a=n]) (auto intro!: ennreal_leI)
  next
    fix w n assume w: "0 \<le> ?d n" "w \<in> space M" "\<tau> w \<le> ennreal (?d n)"
    have "ennreal (?d n) < ennreal t" using w(1) by (subst ennreal_less_iff) simp_all
    with w(3) show "\<tau> w < ennreal t" by (rule le_less_trans)
  qed
  show "{w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)"
    unfolding eq
  proof (intro sets.countable_UN'')
    fix n assume "n \<in> ?N"
    then show "{w \<in> space M. \<tau> w \<le> ennreal (?d n)} \<in> sets (F t)"
      by (intro subsetD[OF sets_F_mono ito_stopping_timeD[OF stop]]) simp_all
  qed simp
qed

lemma ito_optional_time_sets_M:
  assumes "ito_optional_time M F \<tau>"
  shows "{w \<in> space M. \<tau> w < ennreal t} \<in> sets M"
  using subalgebra_F[of t] ito_optional_timeD[OF assms] by (auto simp: subalgebra_def)

lemma ito_optional_time_measurable:
  assumes opt: "ito_optional_time M F \<tau>"
  shows "\<tau> \<in> borel_measurable M"
proof (rule borel_measurableI_less)
  fix y :: ennreal
  show "{w \<in> space M. \<tau> w < y} \<in> sets M"
  proof (cases y rule: ennreal_cases)
    case (real r) then show ?thesis using ito_optional_time_sets_M[OF opt, of r] by simp
  next
    case top
    have "{w \<in> space M. \<tau> w < y} = (\<Union>n::nat. {w \<in> space M. \<tau> w < ennreal (real n)})"
    proof safe
      fix w assume w: "w \<in> space M" "\<tau> w < y"
      then obtain r where r: "\<tau> w = ennreal r" "0 \<le> r" using top by (cases "\<tau> w" rule: ennreal_cases) auto
      obtain n where "r < real n" using reals_Archimedean2 by blast
      with r w show "w \<in> (\<Union>n::nat. {w \<in> space M. \<tau> w < ennreal (real n)})"
        by (intro UN_I[where a=n]) (auto simp: ennreal_less_iff)
    next
      fix w n assume "\<tau> w < ennreal (real n)"
      then show "\<tau> w < y" using top by (metis ennreal_less_top order.strict_trans)
    qed
    then show ?thesis using ito_optional_time_sets_M[OF opt] by auto
  qed
qed

lemma sigma_algebra_ito_pre_sigma:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "sigma_algebra (space M) {A \<in> sets M. \<forall>t\<ge>0. A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)}"
    (is "sigma_algebra _ ?C")
proof (subst sigma_algebra_iff2, intro conjI allI ballI impI)
  show "?C \<subseteq> Pow (space M)" using sets.sets_into_space by auto
  show "{} \<in> ?C" by simp
next
  fix A assume A: "A \<in> ?C"
  show "space M - A \<in> ?C"
  proof (intro CollectI conjI allI impI)
    fix t :: real assume t: "0 \<le> t"
    have "(space M - A) \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} =
      {w \<in> space M. \<tau> w \<le> ennreal t} - A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t}" by auto
    then show "(space M - A) \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)"
      using A t ito_stopping_timeD[OF stop t] by auto
  qed (use A in auto)
next
  fix A :: "nat \<Rightarrow> 'a set" assume A: "range A \<subseteq> ?C"
  show "(\<Union>i. A i) \<in> ?C"
  proof (intro CollectI conjI allI impI)
    fix t :: real assume t: "0 \<le> t"
    have eq: "(\<Union>i. A i) \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} = (\<Union>i. A i \<inter> {w \<in> space M. \<tau> w \<le> ennreal t})" by auto
    show "(\<Union>i. A i) \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)"
      unfolding eq using A t by (intro sets.countable_UN) auto
  qed (use A in auto)
qed

lemma sets_ito_pre_sigma:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "sets (ito_pre_sigma M F \<tau>) =
    {A \<in> sets M. \<forall>t\<ge>0. A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)}"
  unfolding ito_pre_sigma_def by (rule sigma_algebra.sets_measure_of_eq[OF sigma_algebra_ito_pre_sigma[OF stop]])

lemma sigma_algebra_ito_pre_sigma_plus:
  assumes opt: "ito_optional_time M F \<tau>"
  shows "sigma_algebra (space M) {A \<in> sets M. \<forall>t. A \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)}"
    (is "sigma_algebra _ ?C")
proof (subst sigma_algebra_iff2, intro conjI allI ballI impI)
  show "?C \<subseteq> Pow (space M)" using sets.sets_into_space by auto
  show "{} \<in> ?C" by simp
next
  fix A assume A: "A \<in> ?C"
  show "space M - A \<in> ?C"
  proof (intro CollectI conjI allI impI)
    fix t :: real
    have "(space M - A) \<inter> {w \<in> space M. \<tau> w < ennreal t} =
      {w \<in> space M. \<tau> w < ennreal t} - A \<inter> {w \<in> space M. \<tau> w < ennreal t}" by auto
    then show "(space M - A) \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)"
      using A ito_optional_timeD[OF opt, of t] by auto
  qed (use A in auto)
next
  fix A :: "nat \<Rightarrow> 'a set" assume A: "range A \<subseteq> ?C"
  show "(\<Union>i. A i) \<in> ?C"
  proof (intro CollectI conjI allI impI)
    fix t :: real
    have eq: "(\<Union>i. A i) \<inter> {w \<in> space M. \<tau> w < ennreal t} = (\<Union>i. A i \<inter> {w \<in> space M. \<tau> w < ennreal t})" by auto
    show "(\<Union>i. A i) \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)"
      unfolding eq using A by (intro sets.countable_UN) auto
  qed (use A in auto)
qed

lemma sets_ito_pre_sigma_plus:
  assumes opt: "ito_optional_time M F \<tau>"
  shows "sets (ito_pre_sigma_plus M F \<tau>) =
    {A \<in> sets M. \<forall>t. A \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)}"
  unfolding ito_pre_sigma_plus_def by (rule sigma_algebra.sets_measure_of_eq[OF sigma_algebra_ito_pre_sigma_plus[OF opt]])


lemma ito_pre_sigmaD:
  assumes stop: "ito_stopping_time M F \<tau>" and A: "A \<in> sets (ito_pre_sigma M F \<tau>)" and t: "0 \<le> t"
  shows "A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)"
  using A t unfolding sets_ito_pre_sigma[OF stop] by blast

lemma ito_pre_sigma_plusD:
  assumes opt: "ito_optional_time M F \<tau>" and A: "A \<in> sets (ito_pre_sigma_plus M F \<tau>)"
  shows "A \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)"
  using A unfolding sets_ito_pre_sigma_plus[OF opt] by blast

lemma subalgebra_ito_pre_sigma:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "subalgebra M (ito_pre_sigma M F \<tau>)"
  by (auto simp: subalgebra_def sets_ito_pre_sigma[OF stop])

lemma subalgebra_ito_pre_sigma_plus:
  assumes opt: "ito_optional_time M F \<tau>"
  shows "subalgebra M (ito_pre_sigma_plus M F \<tau>)"
  by (auto simp: subalgebra_def sets_ito_pre_sigma_plus[OF opt])

lemma sets_ito_pre_sigma_subset_plus:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "sets (ito_pre_sigma M F \<tau>) \<subseteq> sets (ito_pre_sigma_plus M F \<tau>)"
proof
  fix A assume A: "A \<in> sets (ito_pre_sigma M F \<tau>)"
  have opt: "ito_optional_time M F \<tau>" by (rule ito_stopping_time_optional[OF stop])
  have "A \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)" for t
  proof (cases "0 \<le> t")
    case t: True
    have "A \<inter> {w \<in> space M. \<tau> w < ennreal t} =
      (A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t}) \<inter> {w \<in> space M. \<tau> w < ennreal t}"
      by (auto intro: less_imp_le)
    then show ?thesis
      using ito_pre_sigmaD[OF stop A t] ito_optional_timeD[OF opt, of t] by auto
  next
    case False
    then have "A \<inter> {w \<in> space M. \<tau> w < ennreal t} = {}" by (simp add: ennreal_neg)
    then show ?thesis by simp
  qed
  then show "A \<in> sets (ito_pre_sigma_plus M F \<tau>)"
    using A by (auto simp: sets_ito_pre_sigma[OF stop] sets_ito_pre_sigma_plus[OF opt])
qed

lemma measurable_ito_pre_sigma:
  assumes stop: "ito_stopping_time M F \<tau>"
  shows "\<tau> \<in> borel_measurable (ito_pre_sigma M F \<tau>)"
proof (rule borel_measurableI_le)
  fix y :: ennreal
  have mt: "\<tau> \<in> borel_measurable M"
    by (rule ito_optional_time_measurable[OF ito_stopping_time_optional[OF stop]])
  have "{w \<in> space M. \<tau> w \<le> y} \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)" if t: "0 \<le> t" for t
  proof (cases "y \<le> ennreal t")
    case True
    then obtain r where r: "y = ennreal r" "0 \<le> r" "r \<le> t"
      using t by (cases y rule: ennreal_cases) (auto simp: ennreal_le_iff top_unique)
    have "{w \<in> space M. \<tau> w \<le> y} \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} = {w \<in> space M. \<tau> w \<le> ennreal r}"
      using True r by (auto intro: order_trans ennreal_leI)
    then show ?thesis using sets_F_mono[OF r(3)] ito_stopping_timeD[OF stop r(2)] by auto
  next
    case False
    then have "{w \<in> space M. \<tau> w \<le> y} \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} = {w \<in> space M. \<tau> w \<le> ennreal t}"
      by auto
    then show ?thesis using ito_stopping_timeD[OF stop t] by simp
  qed
  then show "{w \<in> space (ito_pre_sigma M F \<tau>). \<tau> w \<le> y} \<in> sets (ito_pre_sigma M F \<tau>)"
    using mt by (auto simp: sets_ito_pre_sigma[OF stop])
qed

lemma measurable_ito_pre_sigma_plus:
  assumes opt: "ito_optional_time M F \<tau>"
  shows "\<tau> \<in> borel_measurable (ito_pre_sigma_plus M F \<tau>)"
proof (rule borel_measurableI_less)
  fix y :: ennreal
  have mt: "\<tau> \<in> borel_measurable M" by (rule ito_optional_time_measurable[OF opt])
  have "{w \<in> space M. \<tau> w < y} \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)" for t
  proof (cases "y \<le> ennreal t")
    case True
    show ?thesis
    proof (cases "0 \<le> t")
      case t: True
      obtain r where r: "y = ennreal r" "0 \<le> r" "r \<le> t"
        using t True by (cases y rule: ennreal_cases) (auto simp: ennreal_le_iff top_unique)
      have "{w \<in> space M. \<tau> w < y} \<inter> {w \<in> space M. \<tau> w < ennreal t} = {w \<in> space M. \<tau> w < ennreal r}"
        using True r by (auto intro: less_le_trans ennreal_leI)
      then show ?thesis using sets_F_mono[OF r(3)] ito_optional_timeD[OF opt, of r] by auto
    next
      case False
      then have "{w \<in> space M. \<tau> w < ennreal t} = {}" by (simp add: ennreal_neg)
      then show ?thesis by (metis Int_empty_right sets.empty_sets)
    qed
  next
    case False
    then have "{w \<in> space M. \<tau> w < y} \<inter> {w \<in> space M. \<tau> w < ennreal t} = {w \<in> space M. \<tau> w < ennreal t}"
      by auto
    then show ?thesis using ito_optional_timeD[OF opt, of t] by simp
  qed
  then show "{w \<in> space (ito_pre_sigma_plus M F \<tau>). \<tau> w < y} \<in> sets (ito_pre_sigma_plus M F \<tau>)"
    using mt by (auto simp: sets_ito_pre_sigma_plus[OF opt])
qed

lemma mono_ito_pre_sigma:
  assumes "ito_stopping_time M F \<sigma>" "ito_stopping_time M F \<tau>"
    and le: "\<And>w. w \<in> space M \<Longrightarrow> \<sigma> w \<le> \<tau> w"
  shows "sets (ito_pre_sigma M F \<sigma>) \<subseteq> sets (ito_pre_sigma M F \<tau>)"
proof
  fix A assume A: "A \<in> sets (ito_pre_sigma M F \<sigma>)"
  have "A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} \<in> sets (F t)" if t: "0 \<le> t" for t
  proof -
    have "A \<inter> {w \<in> space M. \<tau> w \<le> ennreal t} =
      (A \<inter> {w \<in> space M. \<sigma> w \<le> ennreal t}) \<inter> {w \<in> space M. \<tau> w \<le> ennreal t}"
      using le by (auto intro: order_trans)
    then show ?thesis using ito_pre_sigmaD[OF assms(1) A t] ito_stopping_timeD[OF assms(2) t] by auto
  qed
  then show "A \<in> sets (ito_pre_sigma M F \<tau>)"
    using A by (auto simp: sets_ito_pre_sigma assms(1,2))
qed

lemma mono_ito_pre_sigma_plus:
  assumes "ito_optional_time M F \<sigma>" "ito_optional_time M F \<tau>"
    and le: "\<And>w. w \<in> space M \<Longrightarrow> \<sigma> w \<le> \<tau> w"
  shows "sets (ito_pre_sigma_plus M F \<sigma>) \<subseteq> sets (ito_pre_sigma_plus M F \<tau>)"
proof
  fix A assume A: "A \<in> sets (ito_pre_sigma_plus M F \<sigma>)"
  have "A \<inter> {w \<in> space M. \<tau> w < ennreal t} \<in> sets (F t)" for t
  proof -
    have "A \<inter> {w \<in> space M. \<tau> w < ennreal t} =
      (A \<inter> {w \<in> space M. \<sigma> w < ennreal t}) \<inter> {w \<in> space M. \<tau> w < ennreal t}"
      using le by (auto intro: le_less_trans)
    then show ?thesis using ito_pre_sigma_plusD[OF assms(1) A] ito_optional_timeD[OF assms(2), of t] by auto
  qed
  then show "A \<in> sets (ito_pre_sigma_plus M F \<tau>)"
    using A by (auto simp: sets_ito_pre_sigma_plus assms(1,2))
qed

text \<open>Shifting an optional time by a deterministic amount keeps it optional.\<close>

lemma ennreal_add_less_shift:
  assumes "0 \<le> s"
  shows "x + ennreal s < ennreal t \<longleftrightarrow> s \<le> t \<and> x < ennreal (t - s)"
proof (cases x rule: ennreal_cases)
  case (real r)
  then show ?thesis using assms
    by (cases "0 \<le> t") (auto simp: ennreal_plus[symmetric] ennreal_less_iff ennreal_neg simp del: ennreal_plus)
qed simp

lemma ito_optional_time_shift:
  assumes opt: "ito_optional_time M F \<tau>" and s: "0 \<le> s"
  shows "ito_optional_time M F (\<lambda>w. \<tau> w + ennreal s)"
proof (unfold ito_optional_time_def, intro allI)
  fix t :: real
  show "{w \<in> space M. \<tau> w + ennreal s < ennreal t} \<in> sets (F t)"
  proof (cases "s \<le> t")
    case True
    then show ?thesis
      using sets_F_mono[of "t - s" t] ito_optional_timeD[OF opt, of "t - s"] s
      by (auto simp: ennreal_add_less_shift[OF s])
  next
    case False
    then show ?thesis by (simp add: ennreal_add_less_shift[OF s])
  qed
qed

end

subsection \<open>Grid times strictly above a time\<close>

text \<open>Approximations from strictly above on the grid \<open>(1/(n+1)) \<int>\<close>. They need not
  be monotone in \<open>n\<close>; only convergence and strictness are used.\<close>

definition ito_grid_above :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "ito_grid_above n r = (of_int \<lfloor>r * real (Suc n)\<rfloor> + 1) / real (Suc n)"

lemma ito_grid_above_gt: "r < ito_grid_above n r"
proof -
  have m: "0 < real (Suc n)" by simp
  show ?thesis
    unfolding ito_grid_above_def pos_less_divide_eq[OF m]
    using floor_correct[of "r * real (Suc n)"] by linarith
qed

lemma ito_grid_above_le: "ito_grid_above n r \<le> r + inverse (real (Suc n))"
proof -
  let ?m = "real (Suc n)"
  have m: "0 < ?m" by simp
  have "ito_grid_above n r \<le> (r * ?m + 1) / ?m"
    unfolding ito_grid_above_def
    using floor_correct[of "r * ?m"] m by (intro divide_right_mono) auto
  also have "\<dots> = r + inverse ?m"
    by (simp only: add_divide_distrib divide_inverse distrib_right mult.assoc right_inverse[OF less_imp_neq[OF m, symmetric]] mult_1_right mult_1_left)
  finally show ?thesis .
qed

lemma ito_grid_above_tendsto: "(\<lambda>n. ito_grid_above n r) \<longlonglongrightarrow> r"
proof (rule tendsto_sandwich[where f="\<lambda>_. r" and h="\<lambda>n. r + inverse (real (Suc n))"])
  show "eventually (\<lambda>n. r \<le> ito_grid_above n r) sequentially"
    using ito_grid_above_gt[of r] by (intro always_eventually allI less_imp_le)
  show "eventually (\<lambda>n. ito_grid_above n r \<le> r + inverse (real (Suc n))) sequentially"
    by (intro always_eventually allI ito_grid_above_le)
  show "(\<lambda>n. r + inverse (real (Suc n))) \<longlonglongrightarrow> r"
    using tendsto_add[OF tendsto_const LIMSEQ_inverse_real_of_nat, of r] by simp
qed simp

lemma ito_grid_above_nonneg: "0 \<le> r \<Longrightarrow> 0 < ito_grid_above n r"
  using ito_grid_above_gt[of r n] by linarith

lemma floor_grid_iff:
  "\<lfloor>r * real (Suc n)\<rfloor> = k \<longleftrightarrow>
    of_int k / real (Suc n) \<le> r \<and> r < (of_int k + 1) / real (Suc n)"
proof -
  have m: "0 < real (Suc n)" by simp
  show ?thesis
    by (simp only: floor_eq_iff pos_divide_le_eq[OF m] pos_less_divide_eq[OF m])
qed

lemma ito_grid_above_floor:
  "\<lfloor>r * real (Suc n)\<rfloor> = k \<Longrightarrow> ito_grid_above n r = (of_int k + 1) / real (Suc n)"
  by (simp add: ito_grid_above_def)

subsection \<open>The process restarted at a random time\<close>

text \<open>Pointwise, the restarted process is \<open>X (\<tau> + t) - X \<tau>\<close> on every continuous path
  (lemma @{text ito_restart_continuous_eq}). Paths of a Brownian motion are only almost
  surely continuous and the source need not be complete, so the literal expression need
  not be measurable. We therefore define it as a limit along grid times strictly above
  \<open>\<tau>\<close>, which is measurable everywhere and adapted to the strict past \<open>F_(\<tau>+t)+\<close>.
  On \<open>{\<tau> = \<infinity>}\<close> the value is irrelevant (it uses \<open>enn2real \<infinity> = 0\<close>).\<close>

definition ito_restart :: "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_restart X \<tau> t w = Topological_Spaces.lim (\<lambda>n. X (ito_grid_above n (enn2real (\<tau> w)) + t) w
    - X (ito_grid_above n (enn2real (\<tau> w))) w)"

lemma ito_grid_compose_tendsto:
  assumes c: "continuous_on {0..} (\<lambda>t. X t w)" and s: "0 \<le> s" and a: "0 \<le> a"
  shows "(\<lambda>n. X (ito_grid_above n a + s) w) \<longlonglongrightarrow> X (a + s) w"
proof (rule continuous_on_tendsto_compose[OF c])
  show "(\<lambda>n. ito_grid_above n a + s) \<longlonglongrightarrow> a + s"
    by (intro tendsto_add ito_grid_above_tendsto tendsto_const)
  show "a + s \<in> {0..}" using a s by simp
  show "\<forall>\<^sub>F n in sequentially. ito_grid_above n a + s \<in> {0..}"
    using ito_grid_above_nonneg[OF a] s by (intro always_eventually allI) (simp add: less_imp_le)
qed

lemma ito_restart_continuous_eq:
  assumes "continuous_on {0..} (\<lambda>t. X t w)" "0 \<le> t"
  shows "ito_restart X \<tau> t w = X (enn2real (\<tau> w) + t) w - X (enn2real (\<tau> w)) w"
proof -
  have a: "0 \<le> enn2real (\<tau> w)" by simp
  show ?thesis
    unfolding ito_restart_def
    using tendsto_diff[OF ito_grid_compose_tendsto[where X=X and w=w, OF assms(1,2) a]
        ito_grid_compose_tendsto[where X=X and w=w and s=0, OF assms(1) order_refl a]]
    by (intro limI) simp
qed

lemma ito_restart_grid_tendsto:
  assumes "continuous_on {0..} (\<lambda>t. X t w)" "0 \<le> s" "0 \<le> h"
  shows "(\<lambda>n. X (ito_grid_above n (enn2real (\<tau> w)) + s + h) w - X (ito_grid_above n (enn2real (\<tau> w)) + s) w)
    \<longlonglongrightarrow> ito_restart X \<tau> (s + h) w - ito_restart X \<tau> s w"
proof -
  have sh: "0 \<le> s + h" using assms by simp
  have a: "0 \<le> enn2real (\<tau> w)" by simp
  show ?thesis
    using tendsto_diff[OF ito_grid_compose_tendsto[where X=X and w=w, OF assms(1) sh a]
        ito_grid_compose_tendsto[where X=X and w=w, OF assms(1,2) a]]
    by (simp add: ito_restart_continuous_eq[where X=X and w=w and \<tau>=\<tau>, OF assms(1) sh]
        ito_restart_continuous_eq[where X=X and w=w and \<tau>=\<tau>, OF assms(1,2)] add.assoc)
qed

lemma lim_eventually_cong:
  assumes "eventually (\<lambda>n. f n = g n) sequentially"
  shows "Topological_Spaces.lim f = Topological_Spaces.lim g"
proof -
  have "(\<lambda>L. f \<longlonglongrightarrow> L) = (\<lambda>L. g \<longlonglongrightarrow> L)"
    by (intro ext tendsto_cong assms)
  then show ?thesis unfolding Topological_Spaces.lim_def by simp
qed

lemma ito_restart_zero [simp]: "ito_restart X \<tau> 0 w = 0"
  by (simp add: ito_restart_def)

subsection \<open>Increments independent of a filtration are jointly independent\<close>

context filtered_probability_space
begin

lemma indep_sets_increments_filtration:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes adapted: "adapted F Y borel"
    and indep: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      indep_set (sets (F s)) (sets (vimage_algebra (space M) (\<lambda>w. Y t w - Y s w) borel))"
    and l: "set l \<subseteq> {0..}" "sorted l" "l \<noteq> []"
  shows "indep_sets (\<lambda>k. if k = 0 then sets (F (l ! 0))
      else sets (vimage_algebra (space M) (\<lambda>w. Y (l ! k) w - Y (l ! (k - 1)) w) borel)) {0..<length l}"
proof -
  define L where "L = length l"
  define D where "D = (\<lambda>k w. Y (l ! k) w - Y (l ! (k - 1)) w)"
  have l0: "0 \<le> l ! k" if "k < L" for k
    using subsetD[OF l(1) nth_mem[of k l]] that by (simp add: L_def)
  have lmono: "l ! i \<le> l ! j" if "i \<le> j" "j < L" for i j
    using l(2) that by (simp add: sorted_nth_mono L_def)
  have YF: "Y u \<in> borel_measurable (F v)" if "0 \<le> u" "u \<le> v" for u v
  proof -
    have "subalgebra (F v) (F u)" using sets_F_mono[OF that(2)] by (simp add: subalgebra_def space_F)
    then show ?thesis by (rule measurable_from_subalg[OF _ adaptedD[OF adapted that(1)]])
  qed
  have DF: "D k -` V \<inter> space M \<in> sets (F (l ! j))"
    if k: "1 \<le> k" "k \<le> j" "j < L" and V: "V \<in> sets borel" for k j V
  proof -
    have "Y (l ! k) \<in> borel_measurable (F (l ! j))" "Y (l ! (k - 1)) \<in> borel_measurable (F (l ! j))"
      using k by (auto intro!: YF l0 lmono)
    then have "D k \<in> borel_measurable (F (l ! j))" unfolding D_def by (simp add: borel_measurable_diff)
    from measurable_sets[OF this V] show ?thesis by (simp add: space_F)
  qed
  have FM: "sets (F t) \<subseteq> events" for t using subalgebra_F by (auto simp: subalgebra_def)
  have DM: "D k -` V \<inter> space M \<in> events" if "1 \<le> k" "k < L" "V \<in> sets borel" for k V
    using DF[OF that(1) order_refl that(2,3)] FM by auto
  have fin_int: "E \<inter> (\<Inter>k\<in>I. S k) \<in> sets N"
    if "finite I" "E \<in> sets N" "\<And>k. k \<in> I \<Longrightarrow> S k \<in> sets N" for E I S and N :: "'a measure"
    using that by (cases "I = {}") (auto intro!: sets.Int sets.finite_INT)
  have main: "prob (E \<inter> (\<Inter>k\<in>{1..<n}. D k -` U k \<inter> space M)) =
      prob E * (\<Prod>k\<in>{1..<n}. prob (D k -` U k \<inter> space M))"
    if nL: "n \<le> L" and E: "E \<in> sets (F (l ! 0))" and U: "\<And>k. U k \<in> sets borel" for n E U
    using nL
  proof (induction n)
    case 0 then show ?case by simp
  next
    case (Suc n)
    show ?case
    proof (cases "n = 0")
      case True then show ?thesis by simp
    next
      case False
      let ?B = "E \<inter> (\<Inter>k\<in>{1..<n}. D k -` U k \<inter> space M)"
      have n: "n < L" "1 \<le> n" using Suc.prems False by auto
      have B: "?B \<in> sets (F (l ! (n - 1)))"
      proof (rule fin_int)
        show "E \<in> sets (F (l ! (n - 1)))" using sets_F_mono[OF lmono[of 0 "n - 1"]] E n by (meson diff_le_self le_less_trans subsetD zero_le)
        show "D k -` U k \<inter> space M \<in> sets (F (l ! (n - 1)))" if "k \<in> {1..<n}" for k
          using that n by (intro DF U) auto
      qed simp
      have b: "D n -` U n \<inter> space M \<in> sets (vimage_algebra (space M) (\<lambda>w. Y (l ! n) w - Y (l ! (n - 1)) w) borel)"
        unfolding D_def by (rule in_vimage_algebra[OF U])
      have ind: "indep_set (sets (F (l ! (n - 1)))) (sets (vimage_algebra (space M) (\<lambda>w. Y (l ! n) w - Y (l ! (n - 1)) w) borel))"
        using n by (intro indep l0 lmono) auto
      have "prob (?B \<inter> (D n -` U n \<inter> space M)) = prob ?B * prob (D n -` U n \<inter> space M)"
        by (rule indep_setD[OF ind B b])
      moreover have "E \<inter> (\<Inter>k\<in>{1..<Suc n}. D k -` U k \<inter> space M) = ?B \<inter> (D n -` U n \<inter> space M)"
        using n by (auto simp: atLeastLessThanSuc)
      moreover have "(\<Prod>k\<in>{1..<Suc n}. prob (D k -` U k \<inter> space M)) =
          prob (D n -` U n \<inter> space M) * (\<Prod>k\<in>{1..<n}. prob (D k -` U k \<inter> space M))"
        using n by (simp add: atLeastLessThanSuc)
      ultimately show ?thesis using Suc.IH n by simp
    qed
  qed
  show ?thesis
  proof (rule indep_setsI)
    fix i assume "i \<in> {0..<length l}"
    then show "(if i = 0 then sets (F (l ! 0))
        else sets (vimage_algebra (space M) (\<lambda>w. Y (l ! i) w - Y (l ! (i - 1)) w) borel)) \<subseteq> events"
      using FM DM[of i] by (auto simp: sets_vimage_algebra2 L_def D_def)
  next
    fix A J assume J: "J \<noteq> {}" "J \<subseteq> {0..<length l}" "finite J"
      and A: "\<forall>j\<in>J. A j \<in> (if j = 0 then sets (F (l ! 0))
        else sets (vimage_algebra (space M) (\<lambda>w. Y (l ! j) w - Y (l ! (j - 1)) w) borel))"
    have "\<forall>j\<in>J - {0}. \<exists>V. V \<in> sets borel \<and> A j = D j -` V \<inter> space M"
    proof
      fix j assume j: "j \<in> J - {0}"
      then have "A j \<in> sets (vimage_algebra (space M) (D j) borel)" using A by (auto simp: D_def)
      then show "\<exists>V. V \<in> sets borel \<and> A j = D j -` V \<inter> space M"
        by (subst (asm) sets_vimage_algebra2) auto
    qed
    then obtain U' where U': "\<And>j. j \<in> J - {0} \<Longrightarrow> U' j \<in> sets borel \<and> A j = D j -` U' j \<inter> space M"
      by metis
    define U where "U k = (if k \<in> J - {0} then U' k else UNIV)" for k
    define E where "E = (if 0 \<in> J then A 0 else space M)"
    have U: "U k \<in> sets borel" for k using U' by (simp add: U_def)
    have A0: "A 0 \<in> sets (F (l ! 0))" if "0 \<in> J" using A that by auto
    have E: "E \<in> sets (F (l ! 0))" using A0 sets.top[of "F (l ! 0)"] by (auto simp: E_def space_F)
    have Esp: "E \<subseteq> space M" using E sets.sets_into_space[of _ "F (l ! 0)"] by (auto simp: space_F)
    have Asp: "A j \<subseteq> space M" if "j \<in> J" for j
      using that U'[of j] A0 sets.sets_into_space[of _ "F (l ! 0)"] by (cases "j = 0") (auto simp: space_F)
    have inter: "(\<Inter>j\<in>J. A j) = E \<inter> (\<Inter>k\<in>{1..<L}. D k -` U k \<inter> space M)"
    proof (intro set_eqI iffI)
      fix w assume w: "w \<in> (\<Inter>j\<in>J. A j)"
      from J(1) obtain j0 where "j0 \<in> J" by blast
      with w Asp have ws: "w \<in> space M" by auto
      show "w \<in> E \<inter> (\<Inter>k\<in>{1..<L}. D k -` U k \<inter> space M)"
        using w ws U' by (auto simp: E_def U_def)
    next
      fix w assume w: "w \<in> E \<inter> (\<Inter>k\<in>{1..<L}. D k -` U k \<inter> space M)"
      then have ws: "w \<in> space M" using Esp by auto
      show "w \<in> (\<Inter>j\<in>J. A j)"
      proof
        fix j assume j: "j \<in> J"
        show "w \<in> A j"
        proof (cases "j = 0")
          case True then show ?thesis using w j by (simp add: E_def)
        next
          case False
          then have "j \<in> {1..<L}" using j J(2) by (auto simp: L_def)
          with w have "w \<in> D j -` U j \<inter> space M" by blast
          then show ?thesis using U'[of j] j False by (simp add: U_def)
        qed
      qed
    qed
    have "prob (\<Inter>j\<in>J. A j) = prob E * (\<Prod>k\<in>{1..<L}. prob (D k -` U k \<inter> space M))"
      unfolding inter by (rule main[OF order_refl E U])
    also have "(\<Prod>k\<in>{1..<L}. prob (D k -` U k \<inter> space M)) = (\<Prod>j\<in>J - {0}. prob (A j))"
    proof -
      have "(\<Prod>k\<in>{1..<L}. prob (D k -` U k \<inter> space M)) =
          (\<Prod>k\<in>{1..<L}. if k \<in> J - {0} then prob (A k) else 1)"
        using U' by (intro prod.cong refl) (auto simp: U_def prob_space)
      also have "\<dots> = (\<Prod>k\<in>{1..<L} \<inter> (J - {0}). prob (A k))"
        by (rule prod.inter_restrict[symmetric]) simp
      also have "{1..<L} \<inter> (J - {0}) = J - {0}" using J(2) by (auto simp: L_def)
      finally show ?thesis .
    qed
    also have "prob E * (\<Prod>j\<in>J - {0}. prob (A j)) = (\<Prod>j\<in>J. prob (A j))"
    proof (cases "0 \<in> J")
      case True then show ?thesis using J(3) by (simp add: E_def prod.remove)
    next
      case False then show ?thesis by (simp add: E_def prob_space)
    qed
    finally show "prob (\<Inter>j\<in>J. A j) = (\<Prod>j\<in>J. prob (A j))" .
  qed
qed

text \<open>The same with the increments replaced by any maps into a measurable space that are
  measurable for later filtration stages.\<close>

lemma indep_sets_increments_filtration_gen:
  fixes D :: "nat \<Rightarrow> 'a \<Rightarrow> 'b" and N :: "'b measure"
  assumes l: "set l \<subseteq> {0..}" "sorted l"
    and DF: "\<And>k j. 1 \<le> k \<Longrightarrow> k \<le> j \<Longrightarrow> j < length l \<Longrightarrow> D k \<in> F (l ! j) \<rightarrow>\<^sub>M N"
    and indep: "\<And>k. 1 \<le> k \<Longrightarrow> k < length l \<Longrightarrow>
      indep_set (sets (F (l ! (k - 1)))) (sets (vimage_algebra (space M) (D k) N))"
  shows "indep_sets (\<lambda>k. if k = 0 then sets (F (l ! 0))
      else sets (vimage_algebra (space M) (D k) N)) {0..<length l}"
proof -
  define L where "L = length l"
  have l0: "0 \<le> l ! k" if "k < L" for k
    using subsetD[OF l(1) nth_mem[of k l]] that by (simp add: L_def)
  have lmono: "l ! i \<le> l ! j" if "i \<le> j" "j < L" for i j
    using l(2) that by (simp add: sorted_nth_mono L_def)
  have DFs: "D k -` V \<inter> space M \<in> sets (F (l ! j))"
    if k: "1 \<le> k" "k \<le> j" "j < L" and V: "V \<in> sets N" for k j V
    using measurable_sets[OF DF[OF k(1,2) k(3)[unfolded L_def]] V] by (simp add: space_F)
  have FM: "sets (F t) \<subseteq> events" for t using subalgebra_F by (auto simp: subalgebra_def)
  have DM: "D k -` V \<inter> space M \<in> events" if "1 \<le> k" "k < L" "V \<in> sets N" for k V
    using DFs[OF that(1) order_refl that(2,3)] FM by auto
  have Dsp: "D k -` space N \<inter> space M = space M" if "1 \<le> k" "k < L" for k
    using measurable_space[OF DF[OF that(1) order_refl that(2)[unfolded L_def]]] by (auto simp: space_F)
  have Dfun: "D k \<in> space M \<rightarrow> space N" if "1 \<le> k" "k < L" for k
    using measurable_space[OF DF[OF that(1) order_refl that(2)[unfolded L_def]]] by (auto simp: space_F)
  have fin_int: "E \<inter> (\<Inter>k\<in>I. S k) \<in> sets Q"
    if "finite I" "E \<in> sets Q" "\<And>k. k \<in> I \<Longrightarrow> S k \<in> sets Q" for E I S and Q :: "'a measure"
    using that by (cases "I = {}") (auto intro!: sets.Int sets.finite_INT)
  have main: "prob (E \<inter> (\<Inter>k\<in>{1..<n}. D k -` U k \<inter> space M)) =
      prob E * (\<Prod>k\<in>{1..<n}. prob (D k -` U k \<inter> space M))"
    if nL: "n \<le> L" and E: "E \<in> sets (F (l ! 0))" and U: "\<And>k. U k \<in> sets N" for n E U
    using nL
  proof (induction n)
    case 0 then show ?case by simp
  next
    case (Suc n)
    show ?case
    proof (cases "n = 0")
      case True then show ?thesis by simp
    next
      case False
      let ?B = "E \<inter> (\<Inter>k\<in>{1..<n}. D k -` U k \<inter> space M)"
      have n: "n < L" "1 \<le> n" using Suc.prems False by auto
      have B: "?B \<in> sets (F (l ! (n - 1)))"
      proof (rule fin_int)
        show "E \<in> sets (F (l ! (n - 1)))"
          using sets_F_mono[OF lmono[of 0 "n - 1"]] E n by (meson diff_le_self le_less_trans subsetD zero_le)
        show "D k -` U k \<inter> space M \<in> sets (F (l ! (n - 1)))" if "k \<in> {1..<n}" for k
          using that n by (intro DFs U) auto
      qed simp
      have b: "D n -` U n \<inter> space M \<in> sets (vimage_algebra (space M) (D n) N)"
        by (rule in_vimage_algebra[OF U])
      have ind: "indep_set (sets (F (l ! (n - 1)))) (sets (vimage_algebra (space M) (D n) N))"
        using n by (intro indep) (auto simp: L_def)
      have "prob (?B \<inter> (D n -` U n \<inter> space M)) = prob ?B * prob (D n -` U n \<inter> space M)"
        by (rule indep_setD[OF ind B b])
      moreover have "E \<inter> (\<Inter>k\<in>{1..<Suc n}. D k -` U k \<inter> space M) = ?B \<inter> (D n -` U n \<inter> space M)"
        using n by (auto simp: atLeastLessThanSuc)
      moreover have "(\<Prod>k\<in>{1..<Suc n}. prob (D k -` U k \<inter> space M)) =
          prob (D n -` U n \<inter> space M) * (\<Prod>k\<in>{1..<n}. prob (D k -` U k \<inter> space M))"
        using n by (simp add: atLeastLessThanSuc)
      ultimately show ?thesis using Suc.IH n by simp
    qed
  qed
  show ?thesis
  proof (rule indep_setsI)
    fix i assume i: "i \<in> {0..<length l}"
    show "(if i = 0 then sets (F (l ! 0)) else sets (vimage_algebra (space M) (D i) N)) \<subseteq> events"
    proof (cases "i = 0")
      case False
      then have i1: "1 \<le> i" "i < L" using i by (auto simp: L_def)
      show ?thesis using False DM[OF i1] by (auto simp: sets_vimage_algebra2[OF Dfun[OF i1]])
    qed (use FM in simp)
  next
    fix A J assume J: "J \<noteq> {}" "J \<subseteq> {0..<length l}" "finite J"
      and A: "\<forall>j\<in>J. A j \<in> (if j = 0 then sets (F (l ! 0)) else sets (vimage_algebra (space M) (D j) N))"
    have "\<forall>j\<in>J - {0}. \<exists>V. V \<in> sets N \<and> A j = D j -` V \<inter> space M"
    proof
      fix j assume j: "j \<in> J - {0}"
      then have "A j \<in> sets (vimage_algebra (space M) (D j) N)" using A by auto
      moreover have j1: "1 \<le> j" "j < L" using j J(2) by (auto simp: L_def)
      ultimately show "\<exists>V. V \<in> sets N \<and> A j = D j -` V \<inter> space M"
        by (subst (asm) sets_vimage_algebra2[OF Dfun[OF j1]]) auto
    qed
    then obtain U' where U': "\<And>j. j \<in> J - {0} \<Longrightarrow> U' j \<in> sets N \<and> A j = D j -` U' j \<inter> space M"
      by metis
    define U where "U k = (if k \<in> J - {0} then U' k else space N)" for k
    define E where "E = (if 0 \<in> J then A 0 else space M)"
    have U: "U k \<in> sets N" for k using U' by (simp add: U_def)
    have A0: "A 0 \<in> sets (F (l ! 0))" if "0 \<in> J" using A that by auto
    have E: "E \<in> sets (F (l ! 0))" using A0 sets.top[of "F (l ! 0)"] by (auto simp: E_def space_F)
    have Esp: "E \<subseteq> space M" using E sets.sets_into_space[of _ "F (l ! 0)"] by (auto simp: space_F)
    have Asp: "A j \<subseteq> space M" if "j \<in> J" for j
      using that U'[of j] A0 sets.sets_into_space[of _ "F (l ! 0)"] by (cases "j = 0") (auto simp: space_F)
    have inter: "(\<Inter>j\<in>J. A j) = E \<inter> (\<Inter>k\<in>{1..<L}. D k -` U k \<inter> space M)"
    proof (intro set_eqI iffI)
      fix w assume w: "w \<in> (\<Inter>j\<in>J. A j)"
      from J(1) obtain j0 where "j0 \<in> J" by blast
      with w Asp have ws: "w \<in> space M" by auto
      have "w \<in> D k -` U k \<inter> space M" if k: "k \<in> {1..<L}" for k
      proof (cases "k \<in> J - {0}")
        case True then show ?thesis using w ws U'[OF True] by (auto simp: U_def)
      next
        case False
        then show ?thesis using Dsp[of k] k ws by (auto simp: U_def)
      qed
      then show "w \<in> E \<inter> (\<Inter>k\<in>{1..<L}. D k -` U k \<inter> space M)"
        using w ws by (auto simp: E_def)
    next
      fix w assume w: "w \<in> E \<inter> (\<Inter>k\<in>{1..<L}. D k -` U k \<inter> space M)"
      then have ws: "w \<in> space M" using Esp by auto
      show "w \<in> (\<Inter>j\<in>J. A j)"
      proof
        fix j assume j: "j \<in> J"
        show "w \<in> A j"
        proof (cases "j = 0")
          case True then show ?thesis using w j by (simp add: E_def)
        next
          case False
          then have "j \<in> {1..<L}" using j J(2) by (auto simp: L_def)
          with w have "w \<in> D j -` U j \<inter> space M" by blast
          then show ?thesis using U'[of j] j False by (simp add: U_def)
        qed
      qed
    qed
    have "prob (\<Inter>j\<in>J. A j) = prob E * (\<Prod>k\<in>{1..<L}. prob (D k -` U k \<inter> space M))"
      unfolding inter by (rule main[OF order_refl E U])
    also have "(\<Prod>k\<in>{1..<L}. prob (D k -` U k \<inter> space M)) = (\<Prod>j\<in>J - {0}. prob (A j))"
    proof -
      have "(\<Prod>k\<in>{1..<L}. prob (D k -` U k \<inter> space M)) =
          (\<Prod>k\<in>{1..<L}. if k \<in> J - {0} then prob (A k) else 1)"
        using U' Dsp by (intro prod.cong refl) (auto simp: U_def prob_space)
      also have "\<dots> = (\<Prod>k\<in>{1..<L} \<inter> (J - {0}). prob (A k))"
        by (rule prod.inter_restrict[symmetric]) simp
      also have "{1..<L} \<inter> (J - {0}) = J - {0}" using J(2) by (auto simp: L_def)
      finally show ?thesis .
    qed
    also have "prob E * (\<Prod>j\<in>J - {0}. prob (A j)) = (\<Prod>j\<in>J. prob (A j))"
    proof (cases "0 \<in> J")
      case True then show ?thesis using J(3) by (simp add: E_def prod.remove)
    next
      case False then show ?thesis by (simp add: E_def prob_space)
    qed
    finally show "prob (\<Inter>j\<in>J. A j) = (\<Prod>j\<in>J. prob (A j))" .
  qed
qed

lemma indep_vars_increments_filtration:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes adapted: "adapted F Y borel"
    and indep: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      indep_set (sets (F s)) (sets (vimage_algebra (space M) (\<lambda>w. Y t w - Y s w) borel))"
    and l: "set l \<subseteq> {0..}" "sorted l" "l \<noteq> []"
  shows "indep_vars (\<lambda>_. borel) (\<lambda>k w. Y (l ! k) w - Y (l ! (k - 1)) w) {1..<length l}"
proof -
  have Ym: "Y t \<in> borel_measurable M" if "0 \<le> t" for t
    by (rule measurable_from_subalg[OF subalgebra_F adaptedD[OF adapted that]])
  have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by auto
  have ind: "indep_sets (\<lambda>k. if k = 0 then sets (F (l ! 0))
      else sets (vimage_algebra (space M) (\<lambda>w. Y (l ! k) w - Y (l ! (k - 1)) w) borel)) {1..<length l}"
    by (rule indep_sets_mono_index[OF _ indep_sets_increments_filtration[OF adapted indep l]]) auto
  show ?thesis
    unfolding indep_vars_def2
  proof (intro conjI ballI)
    fix k assume k: "k \<in> {1..<length l}"
    then show "random_variable borel (\<lambda>w. Y (l ! k) w - Y (l ! (k - 1)) w)"
      using Ym[OF l0, of k] Ym[OF l0, of "k - 1"] by (intro borel_measurable_diff) auto
  next
    show "indep_sets (\<lambda>k. {(\<lambda>w. Y (l ! k) w - Y (l ! (k - 1)) w) -` A \<inter> space M | A. A \<in> sets borel}) {1..<length l}"
      by (rule indep_sets_cong[THEN iffD1, OF refl _ ind]) (auto simp: sets_vimage_algebra2)
  qed
qed

end

subsection \<open>Strong Markov property\<close>

text \<open>The setting: a Brownian motion relative to \<open>F\<close> and an optional time \<open>\<tau>\<close>
  (in particular any @{const ito_stopping_time}, by @{thm filtered_probability_space.ito_stopping_time_optional}).
  We condition on \<open>{\<tau> < \<infinity>}\<close> with @{const uniform_measure}; the shifted filtration is
  the strict past \<open>G s = F_(\<tau>+s)+\<close>.\<close>

locale ito_strong_markov = relative_brownian_motion W F
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure" +
  fixes \<tau> :: "'a \<Rightarrow> ennreal"
  assumes optional: "ito_optional_time (proc_source W) F \<tau>"
begin

abbreviation "fin \<equiv> {w \<in> space M. \<tau> w < top}"
abbreviation "R \<equiv> ito_restart X \<tau>"
abbreviation "G s \<equiv> ito_pre_sigma_plus M F (\<lambda>w. \<tau> w + ennreal s)"
abbreviation "Mfin \<equiv> uniform_measure M fin"

lemma tau_measurable [measurable]: "\<tau> \<in> borel_measurable M"
  by (rule ito_optional_time_measurable[OF optional])

lemma fin_sets [measurable]: "fin \<in> sets M"
  by measurable

lemma optional_shift: "0 \<le> s \<Longrightarrow> ito_optional_time M F (\<lambda>w. \<tau> w + ennreal s)"
  by (rule ito_optional_time_shift[OF optional])

lemma G_zero: "G 0 = ito_pre_sigma_plus M F \<tau>"
  by simp

lemma fin_in_G: "0 \<le> s \<Longrightarrow> fin \<in> sets (G s)"
proof -
  assume s: "0 \<le> s"
  have "fin \<inter> {w \<in> space M. \<tau> w + ennreal s < ennreal t} = {w \<in> space M. \<tau> w + ennreal s < ennreal t}" for t
    by (auto simp: ennreal_add_less_shift[OF s] intro: less_trans[OF _ ennreal_less_top])
  then show ?thesis
    using ito_optional_timeD[OF optional_shift[OF s]]
    by (auto simp: sets_ito_pre_sigma_plus[OF optional_shift[OF s]])
qed

lemma G_mono: "0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> sets (G s) \<subseteq> sets (G t)"
  by (rule mono_ito_pre_sigma_plus[OF optional_shift optional_shift])
    (auto intro: add_left_mono ennreal_leI)

lemma grid_coordinate_measurable [measurable]:
  "(\<lambda>w. X (ito_grid_above n (enn2real (\<tau> w)) + t) w) \<in> borel_measurable M"
proof -
  let ?m = "real (Suc n)"
  let ?k = "\<lambda>w. \<lfloor>enn2real (\<tau> w) * ?m\<rfloor>"
  have k: "?k \<in> measurable M (count_space UNIV)"
    unfolding measurable_count_space_eq_countable[OF countableI_type]
  proof (intro conjI ballI)
    fix a :: int
    have "?k -` {a} \<inter> space M =
        {w \<in> space M. of_int a \<le> enn2real (\<tau> w) * ?m \<and> enn2real (\<tau> w) * ?m < of_int a + 1}"
      by (auto simp: floor_eq_iff)
    also have "\<dots> \<in> sets M" by measurable
    finally show "?k -` {a} \<inter> space M \<in> sets M" .
  qed simp
  have eq: "(\<lambda>w. X (ito_grid_above n (enn2real (\<tau> w)) + t) w) =
      (\<lambda>w. (\<lambda>k. X ((of_int k + 1) / ?m + t)) (?k w) w)"
    by (simp add: ito_grid_above_def)
  show ?thesis
    unfolding eq by (rule measurable_compose_countable[where f="\<lambda>k. X ((of_int k + 1) / ?m + t)", OF _ k]) simp
qed

lemma restart_measurable [measurable]: "R t \<in> borel_measurable M"
proof -
  have "(\<lambda>w. X (ito_grid_above n (enn2real (\<tau> w))) w) \<in> borel_measurable M" for n
    using grid_coordinate_measurable[of n 0] by simp
  then show ?thesis
    unfolding ito_restart_def
    by (intro borel_measurable_lim_metric borel_measurable_diff grid_coordinate_measurable)
qed

lemma restart_AE_eq:
  "AE w in M. \<forall>t\<ge>0. R t w = X (enn2real (\<tau> w) + t) w - X (enn2real (\<tau> w)) w"
  using AE_continuous by eventually_elim (auto simp: ito_restart_continuous_eq)

text \<open>Simple Markov property at a deterministic time.\<close>

lemma markov_fixed:
  assumes u: "0 \<le> u" and h: "0 \<le> h" and A: "A \<in> sets (F u)" and U: "U \<in> sets borel"
  shows "measure M (A \<inter> {w \<in> space M. X (u + h) w - X u w \<in> U}) =
    measure M A * measure (centered_normal h) U"
proof -
  have uh: "u \<le> u + h" using h by simp
  have b: "{w \<in> space M. X (u + h) w - X u w \<in> U} = (\<lambda>w. X (u + h) w - X u w) -` U \<inter> space M" by auto
  have "measure M (A \<inter> {w \<in> space M. X (u + h) w - X u w \<in> U}) =
      measure M A * measure M ((\<lambda>w. X (u + h) w - X u w) -` U \<inter> space M)"
    unfolding b by (rule natural.indep_setD[OF independent_future[OF u uh]]) (use A U in \<open>auto intro: in_vimage_algebra\<close>)
  also have "measure M ((\<lambda>w. X (u + h) w - X u w) -` U \<inter> space M) =
      measure (distr M borel (\<lambda>w. X (u + h) w - X u w)) U"
    using U by (subst measure_distr) simp_all
  also have "\<dots> = measure (centered_normal h) U"
    using normal_increments[OF u uh] by simp
  finally show ?thesis .
qed

lemma grid_event_in_F:
  assumes s: "0 \<le> s" and A: "A \<in> sets (G s)" and Afin: "A \<subseteq> fin"
  shows "{w \<in> A. \<lfloor>enn2real (\<tau> w) * real (Suc n)\<rfloor> = int k} \<in> sets (F ((real k + 1) / real (Suc n) + s))"
proof -
  let ?m = "real (Suc n)"
  let ?c = "(real k + 1) / ?m" and ?d = "real k / ?m"
  have pt: "\<tau> w + ennreal s < ennreal (c + s) \<longleftrightarrow> enn2real (\<tau> w) < c" if w: "w \<in> A" and c: "0 \<le> c" for w c
  proof -
    from w Afin have "\<tau> w < top" by auto
    then obtain r where r: "\<tau> w = ennreal r" "0 \<le> r" by (cases "\<tau> w" rule: ennreal_cases) auto
    show ?thesis using r c s by (simp add: ennreal_add_less_shift[OF s] ennreal_less_iff)
  qed
  have c0: "0 \<le> ?c" "0 \<le> ?d" by simp_all
  have eq: "{w \<in> A. \<lfloor>enn2real (\<tau> w) * ?m\<rfloor> = int k} =
      A \<inter> {w \<in> space M. \<tau> w + ennreal s < ennreal (?c + s)} - A \<inter> {w \<in> space M. \<tau> w + ennreal s < ennreal (?d + s)}"
  proof -
    have fl: "\<lfloor>enn2real (\<tau> w) * ?m\<rfloor> = int k \<longleftrightarrow> ?d \<le> enn2real (\<tau> w) \<and> enn2real (\<tau> w) < ?c" for w
      using floor_grid_iff[of "enn2real (\<tau> w)" n "int k"] by simp
    show ?thesis using Afin pt[OF _ c0(1)] pt[OF _ c0(2)] fl by (auto simp: not_less)
  qed
  have A1: "A \<inter> {w \<in> space M. \<tau> w + ennreal s < ennreal (?c + s)} \<in> sets (F (?c + s))"
    by (rule ito_pre_sigma_plusD[OF optional_shift[OF s] A])
  have "A \<inter> {w \<in> space M. \<tau> w + ennreal s < ennreal (?d + s)} \<in> sets (F (?d + s))"
    by (rule ito_pre_sigma_plusD[OF optional_shift[OF s] A])
  moreover have "sets (F (?d + s)) \<subseteq> sets (F (?c + s))"
    by (rule sets_F_mono) (simp add: divide_right_mono)
  ultimately show ?thesis unfolding eq using A1 by auto
qed

text \<open>The countably-valued case: strong Markov at the grid time above \<open>\<tau>\<close>.\<close>

lemma markov_grid:
  assumes s: "0 \<le> s" and h: "0 \<le> h" and A: "A \<in> sets (G s)" and Afin: "A \<subseteq> fin"
    and U: "U \<in> sets borel"
  shows "measure M (A \<inter> {w \<in> space M. X (ito_grid_above n (enn2real (\<tau> w)) + s + h) w
      - X (ito_grid_above n (enn2real (\<tau> w)) + s) w \<in> U}) =
    measure M A * measure (centered_normal h) U"
proof -
  let ?m = "real (Suc n)"
  let ?S = "{w \<in> space M. X (ito_grid_above n (enn2real (\<tau> w)) + s + h) w
      - X (ito_grid_above n (enn2real (\<tau> w)) + s) w \<in> U}"
  let ?N = "measure (centered_normal h) U"
  define B where "B k = {w \<in> A. \<lfloor>enn2real (\<tau> w) * ?m\<rfloor> = int k}" for k :: nat
  have BF: "B k \<in> sets (F ((real k + 1) / ?m + s))" for k
    unfolding B_def by (rule grid_event_in_F[OF s A Afin])
  have BM: "B k \<in> sets M" for k
    using BF[of k] subalgebra_F by (auto simp: subalgebra_def)
  have g1[measurable]: "(\<lambda>w. X (ito_grid_above n (enn2real (\<tau> w)) + s + h) w) \<in> borel_measurable M"
    using grid_coordinate_measurable[of n "s + h"] by (simp add: add.assoc)
  have Sm: "?S \<in> sets M" using U by measurable
  have Aun: "A = (\<Union>k. B k)"
  proof safe
    fix w assume w: "w \<in> A"
    then have "0 \<le> \<lfloor>enn2real (\<tau> w) * ?m\<rfloor>" by simp
    with w show "w \<in> (\<Union>k. B k)"
      unfolding B_def by (intro UN_I[of "nat \<lfloor>enn2real (\<tau> w) * ?m\<rfloor>"]) auto
  qed (auto simp: B_def)
  have disj: "disjoint_family B" by (auto simp: disjoint_family_on_def B_def)
  have eqk: "B k \<inter> ?S = B k \<inter> {w \<in> space M. X ((real k + 1) / ?m + s + h) w - X ((real k + 1) / ?m + s) w \<in> U}" for k
    by (auto simp: B_def ito_grid_above_def)
  have pk: "measure M (B k \<inter> ?S) = measure M (B k) * ?N" for k
    unfolding eqk by (rule markov_fixed[OF _ h BF U]) (simp add: s)
  have "(\<lambda>k. measure M (B k \<inter> ?S)) sums measure M (\<Union>k. B k \<inter> ?S)"
    by (rule natural.finite_measure_UNION) (use BM Sm disj in \<open>auto simp: disjoint_family_on_def\<close>)
  moreover have "(\<Union>k. B k \<inter> ?S) = A \<inter> ?S" by (subst Aun) auto
  ultimately have s1: "(\<lambda>k. measure M (B k) * ?N) sums measure M (A \<inter> ?S)" by (simp add: pk)
  have "(\<lambda>k. measure M (B k)) sums measure M (\<Union>k. B k)"
    by (rule natural.finite_measure_UNION) (use BM disj in auto)
  then have "(\<lambda>k. measure M (B k) * ?N) sums (measure M A * ?N)"
    unfolding Aun[symmetric] by (rule sums_mult2)
  with s1 show ?thesis by (rule sums_unique2)
qed

text \<open>The general case, by an almost sure limit (path continuity) and @{thm distr_AE_limit_const}.\<close>

lemma strong_markov_increment:
  assumes s: "0 \<le> s" and h: "0 \<le> h" and A: "A \<in> sets (G s)" and Afin: "A \<subseteq> fin"
    and U: "U \<in> sets borel"
  shows "measure M (A \<inter> {w \<in> space M. R (s + h) w - R s w \<in> U}) =
    measure M A * measure (centered_normal h) U"
proof -
  have AM: "A \<in> sets M"
    using A subalgebra_ito_pre_sigma_plus[OF optional_shift[OF s]] by (auto simp: subalgebra_def)
  let ?Z = "\<lambda>w. R (s + h) w - R s w"
  let ?S = "{w \<in> space M. ?Z w \<in> U}"
  let ?N = "\<lambda>V. measure (centered_normal h) V"
  show ?thesis
  proof (cases "measure M A = 0")
    case True
    have "measure M (A \<inter> ?S) \<le> measure M A"
      using AM U by (intro natural.finite_measure_mono) auto
    then show ?thesis using True measure_nonneg[of M "A \<inter> ?S"] by simp
  next
    case False
    have eA: "emeasure M A \<noteq> 0"
      using False measure_nonneg[of M A] by (simp add: natural.emeasure_eq_measure)
    have fA: "emeasure M A \<noteq> \<infinity>" by (simp add: natural.emeasure_eq_measure)
    define Q where "Q = uniform_measure M A"
    have Q: "prob_space Q" unfolding Q_def by (rule prob_space_uniform_measure[OF eA fA])
    have mQ: "f \<in> borel_measurable Q" if "f \<in> borel_measurable M" for f :: "'a \<Rightarrow> real"
      using that by (simp add: Q_def measurable_cong_sets[OF sets_uniform_measure refl])
    have pQ: "measure (distr Q borel f) V = measure M (A \<inter> {w \<in> space M. f w \<in> V}) / measure M A"
      if f: "f \<in> borel_measurable M" and V: "V \<in> sets borel" for f :: "'a \<Rightarrow> real" and V
    proof -
      have B: "f -` V \<inter> space M \<in> sets M" by (rule measurable_sets[OF f V])
      have "measure (distr Q borel f) V = measure Q (f -` V \<inter> space Q)"
        by (rule measure_distr[OF mQ[OF f] V])
      also have "space Q = space M" by (simp add: Q_def)
      also have "measure Q (f -` V \<inter> space M) = measure M (A \<inter> (f -` V \<inter> space M)) / measure M A"
        unfolding Q_def by (rule measure_uniform_measure[OF eA fA B])
      also have "A \<inter> (f -` V \<inter> space M) = A \<inter> {w \<in> space M. f w \<in> V}" by auto
      finally show ?thesis .
    qed
    have rd: "real_distribution (centered_normal h)"
      by (auto simp: real_distribution_def real_distribution_axioms_def prob_space_centered_normal sets_centered_normal)
    have dist: "distr Q borel f = centered_normal h"
      if f: "f \<in> borel_measurable M"
        and pf: "\<And>V. V \<in> sets borel \<Longrightarrow> measure M (A \<inter> {w \<in> space M. f w \<in> V}) = measure M A * ?N V" for f :: "'a \<Rightarrow> real"
    proof (rule measure_eqI)
      show "sets (distr Q borel f) = sets (centered_normal h)" by (simp add: sets_centered_normal)
      fix V assume "V \<in> sets (distr Q borel f)"
      then have V: "V \<in> sets borel" by simp
      have "measure (distr Q borel f) V = ?N V"
        using pQ[OF f V] pf[OF V] False by simp
      moreover have "prob_space (distr Q borel f)" by (rule prob_space.prob_space_distr[OF Q mQ[OF f]])
      ultimately show "emeasure (distr Q borel f) V = emeasure (centered_normal h) V"
        by (simp add: finite_measure.emeasure_eq_measure[OF prob_space.finite_measure]
            prob_space_centered_normal)
    qed
    let ?Y = "\<lambda>n w. X (ito_grid_above n (enn2real (\<tau> w)) + s + h) w - X (ito_grid_above n (enn2real (\<tau> w)) + s) w"
    have Ym: "?Y n \<in> borel_measurable M" for n
      using grid_coordinate_measurable[of n "s + h"] grid_coordinate_measurable[of n s]
      by (intro borel_measurable_diff) (simp_all add: add.assoc)
    have Zm: "?Z \<in> borel_measurable M" by measurable
    have lawY: "distr Q borel (?Y n) = centered_normal h" for n
      by (rule dist[OF Ym]) (rule markov_grid[OF s h A Afin])
    have lim: "AE w in Q. (\<lambda>n. ?Y n w) \<longlonglongrightarrow> ?Z w"
      unfolding Q_def
    proof (rule AE_uniform_measureI[OF AM])
      show "AE w in M. w \<in> A \<longrightarrow> (\<lambda>n. ?Y n w) \<longlonglongrightarrow> ?Z w"
        using AE_continuous by eventually_elim (auto intro: ito_restart_grid_tendsto[OF _ s h])
    qed
    have lawZ: "distr Q borel ?Z = centered_normal h"
      by (rule distr_AE_limit_const[OF Q mQ[OF Ym] mQ[OF Zm] lim lawY rd])
    have "?N U = measure M (A \<inter> ?S) / measure M A"
      using pQ[OF Zm U] lawZ by simp
    then show ?thesis using False by simp
  qed
qed

lemma X_F_measurable:
  assumes "0 \<le> u" "u \<le> r"
  shows "X u \<in> borel_measurable (F r)"
proof -
  have "subalgebra (F r) (F u)" using sets_F_mono[OF assms(2)] by (simp add: subalgebra_def space_F)
  then show ?thesis by (rule measurable_from_subalg[OF _ adaptedD[OF adapted_W assms(1)]])
qed

lemma tau_lt_F: "u \<le> r \<Longrightarrow> {w \<in> space M. \<tau> w < ennreal u} \<in> sets (F r)"
  using sets_F_mono[of u r] ito_optional_timeD[OF optional, of u] by auto

text \<open>Cut off at a deterministic time \<open>r\<close>, the restarted process is observable at \<open>r\<close>.\<close>

lemma restart_cut_measurable:
  assumes t: "0 \<le> t"
  shows "(\<lambda>w. if \<tau> w + ennreal t < ennreal r then R t w else 0) \<in> borel_measurable (F r)"
proof -
  define K where "K n w = (if \<tau> w < ennreal r then \<lfloor>enn2real (\<tau> w) * real (Suc n)\<rfloor> else -1)" for n w
  define \<Phi> where "\<Phi> n k w = (if 0 \<le> k \<and> (of_int k + 1) / real (Suc n) + t < r
      then X ((of_int k + 1) / real (Suc n) + t) w - X ((of_int k + 1) / real (Suc n)) w else 0)" for n k w
  have Km: "K n \<in> measurable (F r) (count_space UNIV)" for n
    unfolding measurable_count_space_eq_countable[OF countableI_type]
  proof (intro conjI ballI)
    fix j :: int
    show "K n -` {j} \<inter> space (F r) \<in> sets (F r)"
    proof (cases "0 \<le> j")
      case j: True
      have pt: "K n w = j \<longleftrightarrow> (\<tau> w < ennreal (min r ((of_int j + 1) / real (Suc n))) \<and>
          \<not> \<tau> w < ennreal (min r (of_int j / real (Suc n))))" for w
      proof (cases "\<tau> w < ennreal r")
        case True
        then obtain a where a: "\<tau> w = ennreal a" "0 \<le> a" "a < r" by (rule ennreal_less_finite_cases)
        have "K n w = \<lfloor>a * real (Suc n)\<rfloor>" using True a by (simp add: K_def)
        then show ?thesis using a floor_grid_iff[of a n j] by (simp add: ennreal_less_iff not_less conj_commute)
      next
        case False
        have "\<not> \<tau> w < ennreal (min r c)" for c
          using False less_le_trans[OF _ ennreal_leI[OF min.cobounded1[of r c]]] by blast
        moreover have "K n w = -1" using False by (simp add: K_def)
        ultimately show ?thesis using j by auto
      qed
      have "K n -` {j} \<inter> space (F r) = {w \<in> space M. \<tau> w < ennreal (min r ((of_int j + 1) / real (Suc n)))}
          - {w \<in> space M. \<tau> w < ennreal (min r (of_int j / real (Suc n)))}"
        using pt by (auto simp: space_F)
      then show ?thesis by (auto intro!: tau_lt_F)
    next
      case False
      have "0 \<le> \<lfloor>enn2real (\<tau> w) * real (Suc n)\<rfloor>" for w by simp
      then have fl0: "\<lfloor>enn2real (\<tau> w) * real (Suc n)\<rfloor> \<noteq> j" for w using False by (metis order_trans linorder_not_le)
      have "K n -` {j} \<inter> space (F r) = (if j = -1 then space (F r) - {w \<in> space M. \<tau> w < ennreal r} else {})"
        using False fl0 by (auto simp: K_def space_F split: if_splits)
      moreover have "{w \<in> space M. \<tau> w < ennreal r} \<in> sets (F r)" by (rule tau_lt_F) simp
      ultimately show ?thesis by auto
    qed
  qed simp
  have \<Phi>m: "\<Phi> n k \<in> borel_measurable (F r)" for n k
  proof (cases "0 \<le> k \<and> (of_int k + 1) / real (Suc n) + t < r")
    case True
    then have "0 \<le> (of_int k + 1) / real (Suc n)" by simp
    with True t have "X ((of_int k + 1) / real (Suc n) + t) \<in> borel_measurable (F r)"
        "X ((of_int k + 1) / real (Suc n)) \<in> borel_measurable (F r)"
      by (auto intro!: X_F_measurable)
    then show ?thesis using True unfolding \<Phi>_def by (simp add: borel_measurable_diff)
  next
    case False
    then have "\<Phi> n k = (\<lambda>_. 0)" using False by (auto simp: \<Phi>_def fun_eq_iff)
    then show ?thesis by simp
  qed
  have Zm: "(\<lambda>w. \<Phi> n (K n w) w) \<in> borel_measurable (F r)" for n
    by (rule measurable_compose_countable[where f="\<Phi> n", OF \<Phi>m Km])
  have lim: "(if \<tau> w + ennreal t < ennreal r then R t w else 0) = Topological_Spaces.lim (\<lambda>n. \<Phi> n (K n w) w)" for w
  proof (cases "\<tau> w + ennreal t < ennreal r")
    case True
    then have tr: "t \<le> r" "\<tau> w < ennreal (r - t)" by (simp_all add: ennreal_add_less_shift[OF t])
    from tr(2) obtain a where a: "\<tau> w = ennreal a" "0 \<le> a" "a < r - t" by (rule ennreal_less_finite_cases)
    have tw: "\<tau> w < ennreal r" using a t by (simp add: ennreal_less_iff)
    have ev: "eventually (\<lambda>n. ito_grid_above n a + t < r) sequentially"
      using a by (intro order_tendstoD(2)[OF tendsto_add[OF ito_grid_above_tendsto tendsto_const]]) simp
    have "eventually (\<lambda>n. \<Phi> n (K n w) w = X (ito_grid_above n a + t) w - X (ito_grid_above n a) w) sequentially"
      using ev by eventually_elim (use tw a in \<open>simp add: K_def \<Phi>_def ito_grid_above_def\<close>)
    then have "Topological_Spaces.lim (\<lambda>n. \<Phi> n (K n w) w) = R t w"
      using lim_eventually_cong by (fastforce simp: ito_restart_def a)
    with True show ?thesis by simp
  next
    case False
    have "\<Phi> n (K n w) w = 0" for n
    proof (cases "\<tau> w < ennreal r")
      case True
      then obtain a where a: "\<tau> w = ennreal a" "0 \<le> a" "a < r" by (rule ennreal_less_finite_cases)
      have "r \<le> a + t" using False a t by (auto simp: ennreal_add_less_shift[OF t] ennreal_less_iff)
      then have "\<not> ito_grid_above n a + t < r" using ito_grid_above_gt[of a n] by simp
      then show ?thesis using True a by (simp add: K_def \<Phi>_def ito_grid_above_def)
    next
      case False then show ?thesis by (simp add: K_def \<Phi>_def)
    qed
    then show ?thesis using False by (simp add: limI[OF tendsto_const])
  qed
  have "(\<lambda>w. if \<tau> w + ennreal t < ennreal r then R t w else 0) = (\<lambda>w. Topological_Spaces.lim (\<lambda>n. \<Phi> n (K n w) w))"
    by (rule ext) (rule lim)
  then show ?thesis by (simp only:) (rule borel_measurable_lim_metric[OF Zm])
qed

lemma restart_adapted: "0 \<le> t \<Longrightarrow> R t \<in> borel_measurable (G t)"
proof -
  assume t: "0 \<le> t"
  note opt = optional_shift[OF t]
  show ?thesis
  proof (rule measurableI)
    fix U :: "real set" assume U: "U \<in> sets borel"
    have "R t -` U \<inter> space M \<in> sets M" using restart_measurable U by (rule measurable_sets)
    moreover have "(R t -` U \<inter> space M) \<inter> {w \<in> space M. \<tau> w + ennreal t < ennreal r} \<in> sets (F r)" for r
    proof -
      let ?H = "\<lambda>w. if \<tau> w + ennreal t < ennreal r then R t w else 0"
      have "(R t -` U \<inter> space M) \<inter> {w \<in> space M. \<tau> w + ennreal t < ennreal r} =
          (?H -` U \<inter> space (F r)) \<inter> {w \<in> space M. \<tau> w + ennreal t < ennreal r}"
        by (auto simp: space_F)
      also have "\<dots> \<in> sets (F r)"
        using measurable_sets[OF restart_cut_measurable[OF t] U] ito_optional_timeD[OF opt, of r] by auto
      finally show ?thesis .
    qed
    ultimately show "R t -` U \<inter> space (G t) \<in> sets (G t)"
      by (simp add: sets_ito_pre_sigma_plus[OF opt])
  qed simp
qed

subsection \<open>Conditioning on a finite restart time\<close>

context
  assumes fin_pos: "emeasure M fin \<noteq> 0"
begin

lemma prob_space_Mfin: "prob_space Mfin"
  by (rule prob_space_uniform_measure) (simp_all add: fin_pos)

lemma G_max: "G s = G (max 0 s)"
  by (cases "0 \<le> s") (simp_all add: max_def ennreal_neg)

lemma subalgebra_G: "subalgebra M (G s)"
  by (subst G_max) (rule subalgebra_ito_pre_sigma_plus[OF optional_shift], simp)

lemma filtered_Mfin: "filtered_probability_space Mfin G"
proof (intro filtered_probability_space.intro filtration.intro filtered_probability_space_axioms.intro prob_space_Mfin)
  show "space (G i) = space Mfin" for i by simp
  show "sets (G i) \<subseteq> sets (G j)" if "i \<le> j" for i j
    using G_mono[of "max 0 i" "max 0 j"] that by (subst (1 2) G_max) (simp add: max_def)
  show "subalgebra Mfin (G t)" for t
    using subalgebra_G[of t] by (simp add: subalgebra_def)
qed

lemma fin_finite: "emeasure M fin \<noteq> \<infinity>"
  by (simp add: natural.emeasure_eq_measure)

lemma measure_fin_pos: "measure M fin \<noteq> 0"
  using fin_pos by (simp add: natural.emeasure_eq_measure)

lemma measure_Mfin: "B \<in> sets M \<Longrightarrow> measure Mfin B = measure M (fin \<inter> B) / measure M fin"
  by (rule measure_uniform_measure[OF fin_pos fin_finite])

lemma restart_increment_fin:
  assumes "0 \<le> s" "s \<le> t" "V \<in> sets borel"
  shows "measure M (fin \<inter> {w \<in> space M. R t w - R s w \<in> V}) = measure M fin * measure (centered_normal (t - s)) V"
  using strong_markov_increment[OF assms(1) _ fin_in_G[OF assms(1)] order_refl assms(3), of "t - s"] assms
  by simp

lemma strong_markov_indep:
  assumes "0 \<le> s" "s \<le> t"
  shows "prob_space.indep_set Mfin (sets (G s)) (sets (vimage_algebra (space Mfin) (\<lambda>w. R t w - R s w) borel))"
proof (rule prob_space.indep_setI[OF prob_space_Mfin])
  let ?Z = "\<lambda>w. R t w - R s w"
  have Zm: "?Z \<in> borel_measurable M" by measurable
  have vim: "sets (vimage_algebra (space Mfin) ?Z borel) = {?Z -` V \<inter> space M | V. V \<in> sets borel}"
    by (simp add: sets_vimage_algebra2)
  show "sets (G s) \<subseteq> sets Mfin" using subalgebra_G[of s] by (simp add: subalgebra_def)
  show "sets (vimage_algebra (space Mfin) ?Z borel) \<subseteq> sets Mfin"
    unfolding vim using measurable_sets[OF Zm] by auto
  fix a b assume a: "a \<in> sets (G s)" and b: "b \<in> sets (vimage_algebra (space Mfin) ?Z borel)"
  then obtain V where V: "V \<in> sets borel" and bV: "b = ?Z -` V \<inter> space M" unfolding vim by auto
  have aM: "a \<in> sets M" using a subalgebra_G[of s] by (auto simp: subalgebra_def)
  have bM: "b \<in> sets M" using measurable_sets[OF Zm V] bV by simp
  have afin: "a \<inter> fin \<in> sets (G s)" using a fin_in_G[OF assms(1)] by auto
  have bset: "b = {w \<in> space M. ?Z w \<in> V}" using bV by auto
  have key: "measure M ((a \<inter> fin) \<inter> {w \<in> space M. ?Z w \<in> V}) = measure M (a \<inter> fin) * measure (centered_normal (t - s)) V"
    using strong_markov_increment[OF assms(1) _ afin _ V, of "t - s"] assms by simp
  have "measure Mfin (a \<inter> b) = measure M (fin \<inter> (a \<inter> b)) / measure M fin"
    using aM bM by (intro measure_Mfin) auto
  also have "fin \<inter> (a \<inter> b) = (a \<inter> fin) \<inter> {w \<in> space M. ?Z w \<in> V}" using bset by auto
  also have "measure M \<dots> = measure M (fin \<inter> a) * measure (centered_normal (t - s)) V"
    using key by (simp add: Int_commute)
  also have "measure (centered_normal (t - s)) V = measure Mfin b"
    using restart_increment_fin[OF assms V] bM measure_fin_pos by (simp add: measure_Mfin bset)
  also have "measure M (fin \<inter> a) * measure Mfin b / measure M fin = measure Mfin a * measure Mfin b"
    using aM by (simp add: measure_Mfin)
  finally show "measure Mfin (a \<inter> b) = measure Mfin a * measure Mfin b" .
qed

lemma restart_normal_increments:
  assumes "0 \<le> s" "s \<le> t"
  shows "distr Mfin borel (\<lambda>w. R t w - R s w) = centered_normal (t - s)"
proof (rule measure_eqI)
  let ?Z = "\<lambda>w. R t w - R s w"
  have Zm: "?Z \<in> borel_measurable M" by measurable
  then have ZQ: "?Z \<in> borel_measurable Mfin" by (simp add: measurable_cong_sets[OF sets_uniform_measure refl])
  show "sets (distr Mfin borel ?Z) = sets (centered_normal (t - s))" by (simp add: sets_centered_normal)
  fix V assume "V \<in> sets (distr Mfin borel ?Z)"
  then have V: "V \<in> sets borel" by simp
  have "measure (distr Mfin borel ?Z) V = measure Mfin (?Z -` V \<inter> space M)"
    using measure_distr[OF ZQ V] by simp
  also have "\<dots> = measure M (fin \<inter> (?Z -` V \<inter> space M)) / measure M fin"
    by (rule measure_Mfin[OF measurable_sets[OF Zm V]])
  also have "fin \<inter> (?Z -` V \<inter> space M) = fin \<inter> {w \<in> space M. ?Z w \<in> V}" by auto
  also have "measure M (fin \<inter> {w \<in> space M. ?Z w \<in> V}) / measure M fin = measure (centered_normal (t - s)) V"
    using restart_increment_fin[OF assms V] measure_fin_pos by simp
  finally have eq: "measure (distr Mfin borel ?Z) V = measure (centered_normal (t - s)) V" .
  have "prob_space (distr Mfin borel ?Z)" by (rule prob_space.prob_space_distr[OF prob_space_Mfin ZQ])
  with eq show "emeasure (distr Mfin borel ?Z) V = emeasure (centered_normal (t - s)) V"
    by (simp add: finite_measure.emeasure_eq_measure[OF prob_space.finite_measure] prob_space_centered_normal)
qed

definition restarted :: "(real, 'a, real) stochastic_process" where
  "restarted = prob_space.process_of Mfin borel {0..} R 0"

lemma restarted_source: "proc_source restarted = Mfin"
  unfolding restarted_def
  by (rule prob_space.source_process_of[OF prob_space_Mfin]) (simp_all add: measurable_cong_sets[OF sets_uniform_measure refl])

lemma restarted_process: "process restarted = (\<lambda>t. if t \<in> {0..} then R t else (\<lambda>_. 0))"
  unfolding restarted_def
  by (rule prob_space.process_process_of[OF prob_space_Mfin]) (simp_all add: measurable_cong_sets[OF sets_uniform_measure refl])

lemma restarted_target: "proc_target restarted = borel"
  unfolding restarted_def
  by (rule prob_space.target_process_of[OF prob_space_Mfin]) (simp_all add: measurable_cong_sets[OF sets_uniform_measure refl])

lemma restarted_index: "proc_index restarted = {0..}"
  unfolding restarted_def by (rule prob_space.index_process_of[OF prob_space_Mfin])

lemma restarted_apply: "0 \<le> t \<Longrightarrow> process restarted t = R t"
  by (simp add: restarted_process)

lemma adapted_R: "adapted G R borel"
  by (auto simp: adapted_def adapted_on_def intro: restart_adapted)

theorem restarted_borel_brownian_motion: "borel_brownian_motion restarted"
proof (intro borel_brownian_motion.intro brownian_motion.intro borel_brownian_motion_axioms.intro)
  show "proc_index restarted = {0..}" by (rule restarted_index)
  show "AE w in proc_source restarted. process restarted 0 w = 0"
    by (simp add: restarted_source restarted_apply)
  show "sets (proc_target restarted) = sets borel" by (simp add: restarted_target)
  show "indep_increments restarted"
  proof (rule indep_incrementsI)
    fix l :: "real list" assume l: "set l \<subseteq> proc_index restarted" "sorted l" "2 \<le> length l"
    then have l': "set l \<subseteq> {0..}" "l \<noteq> []" by (auto simp: restarted_index)
    have ind: "prob_space.indep_vars Mfin (\<lambda>_. borel) (\<lambda>k w. R (l ! k) w - R (l ! (k - 1)) w) {1..<length l}"
      by (rule filtered_probability_space.indep_vars_increments_filtration[OF filtered_Mfin adapted_R
            strong_markov_indep l'(1) l(2) l'(2)])
    have nth0: "0 \<le> l ! k" if "k < length l" for k using subsetD[OF l'(1) nth_mem[OF that]] by simp
    have eq: "prob_space.indep_vars Mfin (\<lambda>_. borel) (\<lambda>k v. process restarted (l ! k) v - process restarted (l ! (k - 1)) v) {1..<length l}
        \<longleftrightarrow> prob_space.indep_vars Mfin (\<lambda>_. borel) (\<lambda>k w. R (l ! k) w - R (l ! (k - 1)) w) {1..<length l}"
      by (rule prob_space.indep_vars_cong[OF prob_space_Mfin]) (auto simp: restarted_apply nth0)
    show "prob_space.indep_vars (proc_source restarted) (\<lambda>_. proc_target restarted)
        (\<lambda>k v. process restarted (l ! k) v - process restarted (l ! (k - 1)) v) {1..<length l}"
      unfolding restarted_source restarted_target eq by (rule ind)
  qed
  show "distr (proc_source restarted) borel (\<lambda>w. process restarted t w - process restarted s w) = centered_normal (t - s)"
    if "0 \<le> s" "s \<le> t" for s t
  proof -
    have "0 \<le> t" using that by simp
    then show ?thesis using restart_normal_increments[OF that] that by (simp add: restarted_source restarted_apply)
  qed
  show "AE w in proc_source restarted. continuous_on {0..} (\<lambda>t. process restarted t w)"
  proof -
    have "AE w in M. w \<in> fin \<longrightarrow> continuous_on {0..} (\<lambda>t. R t w)"
      using AE_continuous
    proof eventually_elim
      case (elim w)
      let ?a = "enn2real (\<tau> w)"
      have "continuous_on {0..} (\<lambda>t. X (?a + t) w)"
        by (rule continuous_on_compose2[OF elim, of "{0..}" "\<lambda>t. ?a + t"]) (auto intro!: continuous_intros)
      then have "continuous_on {0..} (\<lambda>t. X (?a + t) w - X ?a w)"
        by (intro continuous_on_diff continuous_on_const)
      moreover have "continuous_on {0..} (\<lambda>t. R t w) = continuous_on {0..} (\<lambda>t. X (?a + t) w - X ?a w)"
        by (rule continuous_on_cong[OF refl]) (simp add: ito_restart_continuous_eq[where X=X and w=w and \<tau>=\<tau>, OF elim])
      ultimately show ?case by simp
    qed
    then have "AE w in Mfin. continuous_on {0..} (\<lambda>t. R t w)" by (rule AE_uniform_measureI[OF fin_sets])
    then show ?thesis unfolding restarted_source
    proof eventually_elim
      case (elim w)
      moreover have "continuous_on {0..} (\<lambda>t. process restarted t w) = continuous_on {0..} (\<lambda>t. R t w)"
        by (rule continuous_on_cong[OF refl]) (simp add: restarted_apply)
      ultimately show ?case by simp
    qed
  qed
qed

text \<open>Main theorem: the restarted process is a Brownian motion relative to the shifted
  strict-past filtration, under the law conditioned on \<open>{\<tau> < \<infinity>}\<close>.\<close>

theorem restarted_relative_brownian_motion: "relative_brownian_motion restarted G"
proof (intro relative_brownian_motion.intro relative_brownian_motion_axioms.intro restarted_borel_brownian_motion)
  show "filtered_probability_space (proc_source restarted) G" by (simp add: restarted_source filtered_Mfin)
  show "adapted G (process restarted) borel"
    by (auto simp: adapted_def adapted_on_def restarted_apply intro: restart_adapted)
  show "prob_space.indep_set (proc_source restarted) (sets (G s))
      (sets (vimage_algebra (space (proc_source restarted)) (\<lambda>w. process restarted t w - process restarted s w) borel))"
    if "0 \<le> s" "s \<le> t" for s t
  proof -
    have "0 \<le> t" using that by simp
    then show ?thesis using strong_markov_indep[OF that] that by (simp add: restarted_source restarted_apply)
  qed
qed

text \<open>Independence of the past: the increments after \<open>\<tau>\<close> are jointly independent of
  \<open>F_(\<tau>+)\<close> (hence of \<open>F_\<tau>\<close> for a stopping time), under the conditioned law.\<close>

theorem restart_indep_past:
  assumes "set l \<subseteq> {0..}" "sorted l" "l \<noteq> []" "l ! 0 = 0"
  shows "prob_space.indep_sets Mfin (\<lambda>k. if k = 0 then sets (ito_pre_sigma_plus M F \<tau>)
      else sets (vimage_algebra (space Mfin) (\<lambda>w. R (l ! k) w - R (l ! (k - 1)) w) borel)) {0..<length l}"
proof -
  have ind: "prob_space.indep_sets Mfin (\<lambda>k. if k = 0 then sets (G (l ! 0))
      else sets (vimage_algebra (space Mfin) (\<lambda>w. R (l ! k) w - R (l ! (k - 1)) w) borel)) {0..<length l}"
    by (rule filtered_probability_space.indep_sets_increments_filtration[OF filtered_Mfin adapted_R
          strong_markov_indep assms(1-3)])
  have G0: "G (l ! 0) = ito_pre_sigma_plus M F \<tau>" using assms(4) by simp
  from ind[unfolded G0] show ?thesis .
qed

corollary restart_indep_stopping_past:
  assumes "ito_stopping_time M F \<tau>"
    and "set l \<subseteq> {0..}" "sorted l" "l \<noteq> []" "l ! 0 = 0"
  shows "prob_space.indep_sets Mfin (\<lambda>k. if k = 0 then sets (ito_pre_sigma M F \<tau>)
      else sets (vimage_algebra (space Mfin) (\<lambda>w. R (l ! k) w - R (l ! (k - 1)) w) borel)) {0..<length l}"
  by (rule prob_space.indep_sets_mono_sets[OF prob_space_Mfin restart_indep_past[OF assms(2-5)]])
    (use sets_ito_pre_sigma_subset_plus[OF assms(1)] in auto)

end

text \<open>When \<open>\<tau>\<close> is almost surely finite the conditioning is trivial.\<close>

lemma Mfin_eq_M:
  assumes "AE w in M. \<tau> w < top"
  shows "Mfin = M"
proof -
  have "AE x in M. (x \<in> fin) = (x \<in> space M)"
    using assms AE_space by eventually_elim auto
  then have "emeasure M fin = emeasure M (space M)" by (rule emeasure_eq_AE) auto
  then have e: "emeasure M fin = 1" by (simp add: natural.emeasure_space_1)
  have "Mfin = density M (\<lambda>x. indicator fin x / emeasure M fin)" by (simp add: uniform_measure_def)
  also have "\<dots> = density M (\<lambda>_. 1)"
    by (rule density_cong) (use assms in \<open>auto elim!: AE_mp intro!: AE_I2 simp: indicator_def e divide_ennreal_def\<close>)
  also have "\<dots> = M" by (rule density_1)
  finally show ?thesis .
qed

end

end
