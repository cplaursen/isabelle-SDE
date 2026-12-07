theory Ville_Inequality
  imports "Martingales.Martingale"
begin

section \<open>Ville's inequality in discrete time\<close>

lemma measure_le_set_integral:
  fixes f :: "'a \<Rightarrow> real"
  assumes "integrable M f" "A \<in> sets M" "0 < c" "\<And>x. x \<in> A \<Longrightarrow> c \<le> f x"
  shows "c * measure M A \<le> (\<integral>x\<in>A. f x \<partial>M)"
proof -
  have si: "set_integrable M A f"
    unfolding set_integrable_def using assms(2,1) by (rule integrable_mult_indicator)
  have "AE x\<in>A in M. 0 \<le> f x"
  proof (rule AE_I2)
    fix x
    show "x \<in> A \<longrightarrow> 0 \<le> f x"
      using assms(3,4) by (blast intro: order.trans[OF less_imp_le])
  qed
  from integral_Markov_inequality'_measure[OF si assms(2) this assms(3)]
  have "measure M {x\<in>A. c \<le> f x} \<le> (\<integral>x\<in>A. f x \<partial>M) / c" .
  moreover have "{x\<in>A. c \<le> f x} = A" using assms(4) by blast
  ultimately show ?thesis using assms(3) by (simp add: field_simps)
qed

lemma ville_nat_general:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes "supermartingale M F 0 X" and c: "0 < c"
  shows "c * measure M {\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>}
           + (\<integral>\<omega>\<in>{\<omega>\<in>space M. \<forall>k\<le>n. X k \<omega> < c}. X n \<omega> \<partial>M)
         \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  interpret supermartingale_linorder M F 0 X
    by (intro supermartingale_linorder.intro assms)
  have meas [measurable]: "X k \<in> borel_measurable M" for k
    by (simp add: random_variable)
  have int: "integrable M (X k)" for k by (simp add: integrable)
  have sint: "set_integrable M S (X k)" if "S \<in> sets M" for S k
    unfolding set_integrable_def using that int by (rule integrable_mult_indicator)
  define A where "A n = {\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>}" for n
  define B where "B n = {\<omega>\<in>space M. \<forall>k\<le>n. X k \<omega> < c}" for n
  have BF: "B n \<in> sets (F n)" for n
  proof -
    have [measurable]: "X k \<in> borel_measurable (F n)" if "k \<le> n" for k
      using adaptedD[of k n] that by simp
    have "{\<omega>\<in>space (F n). \<forall>k\<in>{..n}. X k \<omega> < c} \<in> sets (F n)"
      by measurable
    then show ?thesis unfolding B_def by (simp only: space_F[OF le0] atMost_iff Ball_def)
  qed
  have BM [measurable]: "B n \<in> sets M" for n
    using BF sets_F_subset[OF le0] by blast
  have AM [measurable]: "A n \<in> sets M" for n
  proof -
    have "A n = space M - B n" unfolding A_def B_def by (auto simp: not_less)
    then show ?thesis by auto
  qed
  have "c * measure M (A n) + (\<integral>\<omega>\<in>B n. X n \<omega> \<partial>M) \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
  proof (induction n)
    case 0
    have "A 0 \<union> B 0 = space M" "A 0 \<inter> B 0 = {}"
      unfolding A_def B_def by auto
    then have "(\<integral>\<omega>. X 0 \<omega> \<partial>M) = (\<integral>\<omega>\<in>A 0. X 0 \<omega> \<partial>M) + (\<integral>\<omega>\<in>B 0. X 0 \<omega> \<partial>M)"
      using set_integral_Un[OF _ sint[OF AM] sint[OF BM], of 0 0] set_integral_space[OF int]
      by metis
    moreover have "c * measure M (A 0) \<le> (\<integral>\<omega>\<in>A 0. X 0 \<omega> \<partial>M)"
      by (rule measure_le_set_integral[OF int AM c]) (simp add: A_def)
    ultimately show ?case by linarith
  next
    case (Suc n)
    define C where "C = B n \<inter> {\<omega>\<in>space M. c \<le> X (Suc n) \<omega>}"
    have CM: "C \<in> sets M" unfolding C_def by measurable
    have AS: "A (Suc n) = A n \<union> C"
      unfolding A_def C_def B_def by (auto simp: le_Suc_eq not_less)
    have BS: "B (Suc n) = B n - C" and BS': "B n = C \<union> B (Suc n)" "C \<inter> B (Suc n) = {}"
      unfolding C_def B_def by (auto simp: le_Suc_eq not_less)
    have h1: "measure M (A (Suc n)) \<le> measure M (A n) + measure M C"
      unfolding AS by (rule measure_Un_le[OF AM CM])
    have h2: "c * measure M C \<le> (\<integral>\<omega>\<in>C. X (Suc n) \<omega> \<partial>M)"
      by (rule measure_le_set_integral[OF int CM c]) (simp add: C_def)
    have h3: "(\<integral>\<omega>\<in>B n. X (Suc n) \<omega> \<partial>M)
        = (\<integral>\<omega>\<in>C. X (Suc n) \<omega> \<partial>M) + (\<integral>\<omega>\<in>B (Suc n). X (Suc n) \<omega> \<partial>M)"
      unfolding BS'(1) by (rule set_integral_Un[OF BS'(2) sint[OF CM] sint[OF BM]])
    have h4: "(\<integral>\<omega>\<in>B n. X (Suc n) \<omega> \<partial>M) \<le> (\<integral>\<omega>\<in>B n. X n \<omega> \<partial>M)"
      by (rule set_integral_ge[OF BF le0 le_SucI[OF order.refl]])
    have h5: "c * measure M (A (Suc n)) \<le> c * (measure M (A n) + measure M C)"
      using h1 c by (intro mult_left_mono) auto
    show ?case using Suc.IH h2 h3 h4 h5 by (simp add: distrib_left)
  qed
  then show ?thesis unfolding A_def B_def .
qed


section \<open>Non-negative supermartingales, discrete time\<close>

lemma emeasure_exists_ge_finite:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes int: "\<And>k. integrable M (X k)" and c: "0 < c"
  shows "emeasure M {\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>} < \<infinity>"
proof -
  have m [measurable]: "X k \<in> borel_measurable M" for k
    by (rule borel_measurable_integrable[OF int])
  define g where "g \<omega> = (\<Sum>k\<le>n. \<bar>X k \<omega>\<bar>)" for \<omega>
  have gi: "integrable M g" unfolding g_def using int by simp
  have gm [measurable]: "g \<in> borel_measurable M" unfolding g_def by measurable
  have "emeasure M {\<omega>\<in>space M. c \<le> g \<omega>} \<le> ennreal (1 / c * (\<integral>\<omega>. g \<omega> \<partial>M))"
    by (rule integral_Markov_inequality[OF gi _ c])
       (simp add: g_def sum_nonneg)
  then have lt: "emeasure M {\<omega>\<in>space M. c \<le> g \<omega>} < \<infinity>"
    by (rule le_less_trans) simp
  have "emeasure M {\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>} \<le> emeasure M {\<omega>\<in>space M. c \<le> g \<omega>}"
  proof (rule emeasure_mono)
    show "{\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>} \<subseteq> {\<omega>\<in>space M. c \<le> g \<omega>}"
    proof safe
      fix \<omega> k assume "k \<le> n" "c \<le> X k \<omega>"
      then have "c \<le> \<bar>X k \<omega>\<bar>" by linarith
      also have "\<bar>X k \<omega>\<bar> \<le> g \<omega>" unfolding g_def
        by (rule member_le_sum) (use \<open>k \<le> n\<close> in auto)
      finally show "c \<le> g \<omega>" .
    qed
  qed measurable
  then show ?thesis using lt by (rule le_less_trans)
qed

lemma ville_nat_nonneg:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "supermartingale M F 0 X" and c: "0 < c" and nn: "AE \<omega> in M. 0 \<le> X n \<omega>"
  shows "c * measure M {\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  have "0 \<le> (\<integral>\<omega>\<in>{\<omega>\<in>space M. \<forall>k\<le>n. X k \<omega> < c}. X n \<omega> \<partial>M)"
    unfolding set_lebesgue_integral_def
    by (rule integral_nonneg_AE) (use nn in \<open>auto simp: indicator_def\<close>)
  with ville_nat_general[OF X c, of n] show ?thesis by linarith
qed

lemma emeasure_eq_ennreal_measure_fin:
  assumes "emeasure M A < \<infinity>"
  shows "emeasure M A = ennreal (measure M A)"
  using assms emeasure_eq_ennreal_measure[of M A] by (simp add: less_top[symmetric])

lemma measure_incseq_bound:
  assumes S: "\<And>n. S n \<in> sets M" "incseq S" and b: "0 \<le> b"
    and le: "\<And>n. emeasure M (S n) \<le> ennreal b"
  shows "emeasure M (\<Union>n. S n) \<le> ennreal b" "measure M (\<Union>n. S n) \<le> b"
proof -
  have "emeasure M (\<Union>n. S n) = (SUP n. emeasure M (S n))"
    by (rule SUP_emeasure_incseq[symmetric]) (use S in auto)
  also have "\<dots> \<le> ennreal b" by (rule SUP_least) (rule le)
  finally show *: "emeasure M (\<Union>n. S n) \<le> ennreal b" .
  have "emeasure M (\<Union>n. S n) < \<infinity>" by (rule le_less_trans[OF *]) simp
  from emeasure_eq_ennreal_measure_fin[OF this] * b
  show "measure M (\<Union>n. S n) \<le> b" by (simp add: ennreal_le_iff)
qed

lemma measure_mono_fin:
  assumes "A \<subseteq> B" "B \<in> sets M" "emeasure M B \<noteq> \<infinity>"
  shows "measure M A \<le> measure M B"
proof -
  have "emeasure M A \<le> emeasure M B" by (rule emeasure_mono) (use assms in auto)
  then show ?thesis unfolding measure_def
    by (rule enn2real_mono) (use assms(3) in \<open>simp add: less_top[symmetric]\<close>)
qed

lemma ville_nat_infinite:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "supermartingale M F 0 X" and c: "0 < c"
    and nn: "\<And>n \<omega>. \<omega> \<in> space M \<Longrightarrow> 0 \<le> X n \<omega>"
  shows "{\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<in> sets M"
    and "emeasure M {\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)"
    and "c * measure M {\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  interpret supermartingale_linorder M F 0 X
    by (intro supermartingale_linorder.intro X)
  have meas [measurable]: "X k \<in> borel_measurable M" for k
    by (simp add: random_variable)
  have int: "\<And>k. integrable M (X k)" by (simp add: integrable)
  define A where "A n = {\<omega>\<in>space M. \<exists>k\<le>n. c \<le> X k \<omega>}" for n
  have AM: "A n \<in> sets M" for n
  proof -
    have "{\<omega>\<in>space M. \<forall>k\<in>{..n}. X k \<omega> < c} \<in> sets M" by measurable
    moreover have "A n = space M - {\<omega>\<in>space M. \<forall>k\<in>{..n}. X k \<omega> < c}"
      unfolding A_def by (auto simp: not_less atMost_iff) force
    ultimately show ?thesis by auto
  qed
  have inc: "incseq A" unfolding A_def by (intro incseq_SucI) (auto simp: le_Suc_eq)
  have U: "(\<Union>n. A n) = {\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>}"
    unfolding A_def by auto
  have meas_le: "measure M (A n) \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M) / c" for n
    using ville_nat_nonneg[OF X c AE_I2[OF nn], of n] c
    by (simp add: A_def field_simps)
  have em_le: "emeasure M (A n) \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)" for n
  proof -
    have fin: "emeasure M (A n) < \<infinity>"
      using emeasure_exists_ge_finite[OF int c, of n] unfolding A_def .
    from emeasure_eq_ennreal_measure_fin[OF fin] meas_le[of n]
    show ?thesis by (simp add: ennreal_leI)
  qed
  have nn0: "0 \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M) / c"
  proof -
    have "0 \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" by (rule integral_nonneg_AE) (use nn in auto)
    with c show ?thesis by simp
  qed
  show "{\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<in> sets M"
    unfolding U[symmetric] by (rule sets.countable_nat_UN) (use AM in auto)
  show em: "emeasure M {\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)"
    using measure_incseq_bound(1)[OF AM inc nn0 em_le] U by simp
  have "measure M {\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M) / c"
    using measure_incseq_bound(2)[OF AM inc nn0 em_le] U by simp
  then show "c * measure M {\<omega>\<in>space M. \<exists>k. c \<le> X k \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    using c by (simp add: field_simps)
qed


section \<open>Sampling a continuous-time supermartingale\<close>

lemma supermartingale_sampled:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and g :: "nat \<Rightarrow> real"
  assumes X: "supermartingale M F (0::real) X"
    and g0: "\<And>k. 0 \<le> g k" and gmono: "mono g"
  shows "supermartingale M (\<lambda>k. F (g k)) (0::nat) (\<lambda>k. X (g k))"
    and "(\<integral>\<omega>. X (g 0) \<omega> \<partial>M) \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  interpret X: supermartingale M F "0::real" X by (rule X)
  have sf: "sigma_finite_subalgebra M (F (g 0))"
    using g0 by (rule X.sigma_finite_subalgebra_F)
  show "supermartingale M (\<lambda>k. F (g k)) (0::nat) (\<lambda>k. X (g k))"
  proof (unfold_locales)
    show "subalgebra M (F (g i))" for i :: nat
      using g0 by (rule X.subalgebras)
    show "sets (F (g i)) \<subseteq> sets (F (g j))"
      if "(0::nat) \<le> i" "i \<le> j" for i j :: nat
      using g0 monoD[OF gmono that(2)] by (rule X.sets_F_mono)
    show "subalgebra M (F (g 0))"
      by (rule sigma_finite_subalgebra.subalg[OF sf])
    show "\<exists>A. countable A \<and> A \<subseteq> sets (restr_to_subalg M (F (g 0)))
              \<and> \<Union> A = space (restr_to_subalg M (F (g 0)))
              \<and> (\<forall>a\<in>A. emeasure (restr_to_subalg M (F (g 0))) a \<noteq> \<infinity>)"
      by (rule sigma_finite_measure.sigma_finite_countable
                 [OF sigma_finite_subalgebra.sigma_fin_subalg[OF sf]])
    show "X (g i) \<in> borel_measurable (F (g i))" for i :: nat
      using g0 by (rule X.adapted)
    show "integrable M (X (g i))" for i :: nat
      using g0 by (rule X.integrable)
    show "AE \<xi> in M. cond_exp M (F (g i)) (X (g j)) \<xi> \<le> X (g i) \<xi>"
      if "(0::nat) \<le> i" "i \<le> j" for i j :: nat
      using g0 monoD[OF gmono that(2)] by (rule X.supermartingale_property)
  qed
  have i0: "integrable M (X (g 0))" using g0 by (rule X.integrable)
  have sfa: "sigma_finite_subalgebra M (F 0)" by (rule X.sigma_finite_subalgebra_F) simp
  have top: "space M \<in> sets (F 0)"
  proof -
    have "space (F 0) = space M" by (rule X.space_F) simp
    then show ?thesis using sets.top[of "F 0"] by simp
  qed
  have "(\<integral>\<omega>. X (g 0) \<omega> \<partial>M) = (\<integral>\<omega>\<in>space M. X (g 0) \<omega> \<partial>M)"
    by (rule set_integral_space[symmetric, OF i0])
  also have "\<dots> = (\<integral>\<omega>\<in>space M. cond_exp M (F 0) (X (g 0)) \<omega> \<partial>M)"
    by (rule sigma_finite_subalgebra.cond_exp_set_integral[OF sfa i0 top])
  also have "\<dots> \<le> (\<integral>\<omega>\<in>space M. X 0 \<omega> \<partial>M)"
  proof (rule set_integral_mono_AE)
    show "set_integrable M (space M) (cond_exp M (F 0) (X (g 0)))"
      unfolding set_integrable_def
      by (rule integrable_mult_indicator[OF sets.top integrable_cond_exp])
    show "set_integrable M (space M) (X 0)"
      unfolding set_integrable_def
      by (rule integrable_mult_indicator[OF sets.top X.integrable[of 0]]) simp
    show "AE \<omega> in M. \<omega> \<in> space M \<longrightarrow> cond_exp M (F 0) (X (g 0)) \<omega> \<le> X 0 \<omega>"
      using X.supermartingale_property[of 0 "g 0"] g0 by auto
  qed
  also have "\<dots> = (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule set_integral_space) (simp add: X.integrable)
  finally show "(\<integral>\<omega>. X (g 0) \<omega> \<partial>M) \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" .
qed


section \<open>Grid families of times\<close>

text \<open>
  Let \<open>g n\<close> be a sequence of monotone grids of non-negative times, each contained in the next.
  For a non-negative supermartingale, the event that some grid point reaches level \<open>c\<close> has
  probability at most \<open>E[X 0] / c\<close>.  The event is increasing in \<open>n\<close>, so the bound passes to
  the union.
\<close>

lemma ville_grid:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and g :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes X: "supermartingale M F (0::real) X" and c: "0 < c"
    and g0: "\<And>n k. 0 \<le> g n k" and gmono: "\<And>n. mono (g n)"
    and gnest: "\<And>n. range (g n) \<subseteq> range (g (Suc n))"
    and nn: "\<And>n k \<omega>. \<omega> \<in> space M \<Longrightarrow> 0 \<le> X (g n k) \<omega>"
  shows "{\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<in> sets M"
    and "emeasure M {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)"
    and "c * measure M {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  define S where "S n = {\<omega>\<in>space M. \<exists>k. c \<le> X (g n k) \<omega>}" for n
  have sm: "supermartingale M (\<lambda>k. F (g n k)) (0::nat) (\<lambda>k. X (g n k))" for n
    by (rule supermartingale_sampled(1)[OF X g0 gmono])
  have Sm: "S n \<in> sets M" for n
    unfolding S_def by (rule ville_nat_infinite(1)[OF sm c nn])
  have Ile: "(\<integral>\<omega>. X (g n 0) \<omega> \<partial>M) \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" for n
    by (rule supermartingale_sampled(2)[OF X g0 gmono])
  have I0: "0 \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
  proof -
    have "0 \<le> (\<integral>\<omega>. X (g 0 0) \<omega> \<partial>M)"
      by (rule integral_nonneg_AE) (use nn in auto)
    with Ile[of 0] show ?thesis by linarith
  qed
  have Sle: "emeasure M (S n) \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)" for n
  proof -
    have "emeasure M (S n) \<le> ennreal ((\<integral>\<omega>. X (g n 0) \<omega> \<partial>M) / c)"
      unfolding S_def by (rule ville_nat_infinite(2)[OF sm c nn])
    also have "\<dots> \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)"
      by (intro ennreal_leI divide_right_mono Ile) (use c in auto)
    finally show ?thesis .
  qed
  have inc: "incseq S"
  proof (rule incseq_SucI)
    fix n show "S n \<subseteq> S (Suc n)"
    proof
      fix \<omega> assume "\<omega> \<in> S n"
      then obtain k where k: "\<omega> \<in> space M" "c \<le> X (g n k) \<omega>" unfolding S_def by auto
      from gnest[of n] obtain k' where "g n k = g (Suc n) k'" by blast
      with k show "\<omega> \<in> S (Suc n)" unfolding S_def by auto
    qed
  qed
  have U: "(\<Union>n. S n) = {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>}"
    unfolding S_def by auto
  have nn0: "0 \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M) / c" using I0 c by simp
  show "{\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<in> sets M"
    unfolding U[symmetric] by (rule sets.countable_nat_UN) (use Sm in auto)
  show "emeasure M {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / c)"
    using measure_incseq_bound(1)[OF Sm inc nn0 Sle] U by simp
  have "measure M {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M) / c"
    using measure_incseq_bound(2)[OF Sm inc nn0 Sle] U by simp
  then show "c * measure M {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    using c by (simp add: field_simps)
qed

lemma mult_le_of_forall_less:
  fixes c \<mu> I :: real
  assumes c: "0 < c" and mu: "0 \<le> \<mu>" and w: "\<And>w. 0 < w \<Longrightarrow> w < c \<Longrightarrow> w * \<mu> \<le> I"
  shows "c * \<mu> \<le> I"
proof (cases "\<mu> = 0")
  case True
  have "(c/2) * \<mu> \<le> I" by (rule w) (use c in auto)
  with True show ?thesis by simp
next
  case False
  with mu have mu': "0 < \<mu>" by simp
  have "c \<le> I / \<mu>"
    by (rule dense_le_bounded[OF c]) (use w mu' in \<open>auto simp: le_divide_eq\<close>)
  then show ?thesis using mu' by (simp add: le_divide_eq)
qed

section \<open>Continuous time\<close>

text \<open>
  \<open>ville_cont_gen\<close> is the common core.  The time set \<open>S\<close> is approximated by the grids \<open>g n\<close>:
  the hypothesis \<open>dense\<close> says that whenever \<open>X t \<omega> > c'\<close> at some \<open>t \<in> S\<close>, already some grid
  point exceeds \<open>c'\<close>; this is where right-continuity of the paths enters.

  The literal event \<open>{\<exists>t\<in>S. c \<le> X t}\<close> need not be measurable without the usual conditions on the
  filtration (the debut theorem is not available), so measurability of it is NOT claimed; the bound
  is stated with \<open>measure\<close>, which is \<open>0\<close> on non-measurable sets.  The bound is proved via the
  measurable superset \<open>{\<forall>c'<c. \<exists>t\<in>S. c' < X t}\<close>.
\<close>

lemma ville_cont_gen:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and g :: "nat \<Rightarrow> nat \<Rightarrow> real" and S :: "real set"
  assumes X: "supermartingale M F (0::real) X" and c: "0 < c"
    and gS: "\<And>n k. g n k \<in> S"
    and g0: "\<And>n k. 0 \<le> g n k" and gmono: "\<And>n. mono (g n)"
    and gnest: "\<And>n. range (g n) \<subseteq> range (g (Suc n))"
    and nn: "\<And>t \<omega>. t \<in> S \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow> 0 \<le> X t \<omega>"
    and dense: "\<And>\<omega> t c'. \<omega> \<in> space M \<Longrightarrow> t \<in> S \<Longrightarrow> c' < X t \<omega> \<Longrightarrow> \<exists>n k. c' < X (g n k) \<omega>"
  shows "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>S. c' < X t \<omega>} \<in> sets M"
    and "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>S. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    and "{\<omega>\<in>space M. \<exists>t\<in>S. c < X t \<omega>} \<in> sets M"
    and "c * measure M {\<omega>\<in>space M. \<exists>t\<in>S. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    and "c * measure M {\<omega>\<in>space M. \<exists>t\<in>S. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  interpret X: supermartingale M F "0::real" X by (rule X)
  have meas [measurable]: "X (g n k) \<in> borel_measurable M" for n k
    by (rule borel_measurable_integrable[OF X.integrable[OF g0]])
  have nng: "\<And>n k \<omega>. \<omega> \<in> space M \<Longrightarrow> 0 \<le> X (g n k) \<omega>" using nn gS by blast
  define E where "E = {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>S. c' < X t \<omega>}"
  define G where "G w = {\<omega>\<in>space M. \<exists>n k. w \<le> X (g n k) \<omega>}" for w
  have Eeq: "E = {\<omega>\<in>space M. \<forall>m. \<exists>n k. c - 1 / (real m + 1) < X (g n k) \<omega>}"
  proof (rule set_eqI, safe)
    fix \<omega> m assume "\<omega> \<in> E"
    then obtain t where "t \<in> S" "c - 1 / (real m + 1) < X t \<omega>" and "\<omega> \<in> space M"
      unfolding E_def by (auto elim!: allE[of _ "c - 1 / (real m + 1)"])
    then show "\<exists>n k. c - 1 / (real m + 1) < X (g n k) \<omega>" using dense by blast
  next
    fix \<omega> assume "\<omega> \<in> E" thus "\<omega> \<in> space M" unfolding E_def by simp
  next
    fix \<omega> assume om: "\<omega> \<in> space M" and H: "\<forall>m. \<exists>n k. c - 1 / (real m + 1) < X (g n k) \<omega>"
    show "\<omega> \<in> E" unfolding E_def
    proof (clarsimp simp: om)
      fix c' assume "c' < c"
      then obtain m where "inverse (real (Suc m)) < c - c'"
        using reals_Archimedean[of "c - c'"] by auto
      moreover have "inverse (real (Suc m)) = 1 / (real m + 1)" by (simp add: inverse_eq_divide)
      ultimately have "c' < c - 1 / (real m + 1)" by linarith
      moreover from H obtain n k where "c - 1 / (real m + 1) < X (g n k) \<omega>" by blast
      ultimately show "\<exists>t\<in>S. c' < X t \<omega>" using gS by (metis order.strict_trans)
    qed
  qed
  have Em: "E \<in> sets M" unfolding Eeq by measurable
  have vg: "G w \<in> sets M \<and> emeasure M (G w) \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / w)
      \<and> w * measure M (G w) \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" if w: "0 < w" for w
    unfolding G_def
    using ville_grid[where M=M and F=F and X=X and g=g and c=w, OF X w g0 gmono gnest nng] by blast
  have Gm: "G w \<in> sets M" if "0 < w" for w
    using vg[OF that] by blast
  have Gem: "emeasure M (G w) < \<infinity>" if "0 < w" for w
  proof -
    have "emeasure M (G w) \<le> ennreal ((\<integral>\<omega>. X 0 \<omega> \<partial>M) / w)" using vg[OF that] by blast
    then show ?thesis by (rule le_less_trans) simp
  qed
  have EG: "E \<subseteq> G w" if w0: "0 < w" and wc: "w < c" for w
  proof
    fix \<omega> assume "\<omega> \<in> E"
    then obtain t where "t \<in> S" "w < X t \<omega>" "\<omega> \<in> space M" using wc unfolding E_def by auto
    from dense[OF \<open>\<omega> \<in> space M\<close> this(1,2)] show "\<omega> \<in> G w"
      unfolding G_def using \<open>\<omega> \<in> space M\<close> by (auto intro: less_imp_le)
  qed
  have Gc: "G c = {\<omega>\<in>space M. \<exists>n k. c \<le> X (g n k) \<omega>}" unfolding G_def ..
  have fin: "emeasure M E \<noteq> \<infinity>"
  proof -
    have "emeasure M E \<le> emeasure M (G (c/2))"
      by (rule emeasure_mono[OF EG Gm]) (use c in auto)
    then have "emeasure M E < \<infinity>" using Gem[of "c/2"] c by (auto intro: le_less_trans)
    then show ?thesis by simp
  qed
  have Ebound: "c * measure M E \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
  proof (rule mult_le_of_forall_less[OF c measure_nonneg])
    fix w assume w: "0 < w" "w < c"
    have "w * measure M E \<le> w * measure M (G w)"
      using measure_mono_fin[OF EG[OF w] Gm[OF w(1)]] Gem[OF w(1)] w(1)
      by (intro mult_left_mono) (auto simp: less_le)
    also have "\<dots> \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
      using vg[OF w(1)] by blast
    finally show "w * measure M E \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" .
  qed
  show "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>S. c' < X t \<omega>} \<in> sets M" using Em unfolding E_def .
  show "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>S. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    using Ebound unfolding E_def .
  define Q where "Q = {\<omega>\<in>space M. \<exists>t\<in>S. c < X t \<omega>}"
  have Qeq: "Q = {\<omega>\<in>space M. \<exists>n k. c < X (g n k) \<omega>}"
    unfolding Q_def using dense gS by blast
  have Qm: "Q \<in> sets M" unfolding Qeq by measurable
  have QG: "Q \<subseteq> G c" unfolding Qeq G_def by (auto intro: less_imp_le)
  show "{\<omega>\<in>space M. \<exists>t\<in>S. c < X t \<omega>} \<in> sets M" using Qm unfolding Q_def .
  have "c * measure M Q \<le> c * measure M (G c)"
    using measure_mono_fin[OF QG Gm[OF c] less_imp_neq[OF Gem[OF c]]] c by (intro mult_left_mono) auto
  also have "\<dots> \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    using vg[OF c] by blast
  finally show "c * measure M {\<omega>\<in>space M. \<exists>t\<in>S. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    unfolding Q_def .
  have LE: "{\<omega>\<in>space M. \<exists>t\<in>S. c \<le> X t \<omega>} \<subseteq> E"
    unfolding E_def by (auto intro: order.strict_trans2)
  have "c * measure M {\<omega>\<in>space M. \<exists>t\<in>S. c \<le> X t \<omega>} \<le> c * measure M E"
    using measure_mono_fin[OF LE Em fin] c by (intro mult_left_mono) auto
  with Ebound show "c * measure M {\<omega>\<in>space M. \<exists>t\<in>S. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by linarith
qed


section \<open>Instances: right-continuous paths\<close>

lemma dyadic_between:
  fixes t b :: real
  assumes "0 \<le> t" "t < b"
  shows "\<exists>n k. t < real k / 2 ^ n \<and> real k / 2 ^ n < b"
proof -
  have lim: "(\<lambda>n. (1/2::real) ^ n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_power_zero) simp
  have gap: "0 < b - t" using assms by simp
  from order_tendstoD(2)[OF lim gap] obtain n where n: "(1/2) ^ n < b - t"
    unfolding eventually_sequentially by blast
  define k where "k = nat \<lfloor>t * 2 ^ n\<rfloor> + 1"
  have fl: "0 \<le> \<lfloor>t * 2 ^ n\<rfloor>" using assms(1) by simp
  have rk: "real k = real_of_int \<lfloor>t * 2 ^ n\<rfloor> + 1"
    unfolding k_def using fl by simp
  have a: "t * 2 ^ n < real k" unfolding rk using floor_correct[of "t * 2 ^ n"] by linarith
  have b': "real k \<le> t * 2 ^ n + 1" unfolding rk using floor_correct[of "t * 2 ^ n"] by linarith
  have p: "(0::real) < 2 ^ n" by simp
  have "t < real k / 2 ^ n" using a p by (simp add: less_divide_eq)
  moreover have "real k / 2 ^ n < b"
  proof -
    have "real k / 2 ^ n \<le> (t * 2 ^ n + 1) / 2 ^ n" using b' p by (simp add: divide_right_mono)
    also have "\<dots> = t + (1/2) ^ n" using p by (simp add: field_simps power_one_over)
    also have "\<dots> < b" using n by simp
    finally show ?thesis .
  qed
  ultimately show ?thesis by blast
qed

lemma right_continuous_dyadic:
  fixes f :: "real \<Rightarrow> real"
  assumes "0 \<le> t" "continuous (at_right t) f" "c' < f t"
  shows "\<exists>n k. c' < f (real k / 2 ^ n)"
proof -
  from assms(2) have "(f \<longlongrightarrow> f t) (at_right t)" by (simp add: continuous_within)
  from order_tendstoD(1)[OF this assms(3)]
  have "eventually (\<lambda>y. c' < f y) (at_right t)" .
  then obtain b where b: "t < b" "\<And>y. t < y \<Longrightarrow> y < b \<Longrightarrow> c' < f y"
    unfolding eventually_at_right_field by auto
  from dyadic_between[OF assms(1) b(1)] obtain n k where "t < real k / 2 ^ n" "real k / 2 ^ n < b"
    by blast
  then show ?thesis using b(2) by blast
qed

theorem ville_continuous:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "supermartingale M F (0::real) X" and c: "0 < c"
    and nn: "\<And>t \<omega>. 0 \<le> t \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow> 0 \<le> X t \<omega>"
    and rc: "\<And>\<omega> t. \<omega> \<in> space M \<Longrightarrow> 0 \<le> t \<Longrightarrow> continuous (at_right t) (\<lambda>s. X s \<omega>)"
  shows "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. c' < X t \<omega>} \<in> sets M"
    and "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    and "{\<omega>\<in>space M. \<exists>t\<ge>0. c < X t \<omega>} \<in> sets M"
    and "c * measure M {\<omega>\<in>space M. \<exists>t\<ge>0. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    and "c * measure M {\<omega>\<in>space M. \<exists>t\<ge>0. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  have gS: "\<And>n k. real k / 2 ^ n \<in> {0::real..}" by simp
  have g0: "\<And>n k. 0 \<le> real k / (2::real) ^ n" by simp
  have gmono: "\<And>n. mono (\<lambda>k. real k / (2::real) ^ n)"
    by (intro monoI divide_right_mono) auto
  have gnest: "\<And>n. range (\<lambda>k. real k / (2::real) ^ n) \<subseteq> range (\<lambda>k. real k / 2 ^ Suc n)"
  proof
    fix n and x :: real assume "x \<in> range (\<lambda>k. real k / 2 ^ n)"
    then obtain k where "x = real k / 2 ^ n" by auto
    then have "x = real (2 * k) / 2 ^ Suc n" by simp
    then show "x \<in> range (\<lambda>k. real k / 2 ^ Suc n)" by blast
  qed
  have nn': "\<And>t \<omega>. t \<in> {0::real..} \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow> 0 \<le> X t \<omega>" using nn by simp
  have dense': "\<And>\<omega> t c'. \<omega> \<in> space M \<Longrightarrow> t \<in> {0::real..} \<Longrightarrow> c' < X t \<omega>
      \<Longrightarrow> \<exists>n k. c' < X (real k / 2 ^ n) \<omega>"
    using right_continuous_dyadic[OF _ rc] by simp
  note rl = ville_cont_gen[where M=M and F=F and X=X and c=c and S="{0..}" and g="\<lambda>n k. real k / 2 ^ n",
      OF X c gS g0 gmono gnest]
  have G1: "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>{0..}. c' < X t \<omega>} \<in> sets M"
    by (rule rl(1)) (fact nn', fact dense')
  have G2: "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>{0..}. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule rl(2)) (fact nn', fact dense')
  have G3: "{\<omega>\<in>space M. \<exists>t\<in>{0..}. c < X t \<omega>} \<in> sets M"
    by (rule rl(3)) (fact nn', fact dense')
  have G4: "c * measure M {\<omega>\<in>space M. \<exists>t\<in>{0..}. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule rl(4)) (fact nn', fact dense')
  have G5: "c * measure M {\<omega>\<in>space M. \<exists>t\<in>{0..}. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule rl(5)) (fact nn', fact dense')
  show "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. c' < X t \<omega>} \<in> sets M" using G1 unfolding Bex_def atLeast_iff by simp
  show "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" using G2 unfolding Bex_def atLeast_iff by simp
  show "{\<omega>\<in>space M. \<exists>t\<ge>0. c < X t \<omega>} \<in> sets M" using G3 unfolding Bex_def atLeast_iff by simp
  show "c * measure M {\<omega>\<in>space M. \<exists>t\<ge>0. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" using G4 unfolding Bex_def atLeast_iff by simp
  show "c * measure M {\<omega>\<in>space M. \<exists>t\<ge>0. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)" using G5 unfolding Bex_def atLeast_iff by simp
qed


section \<open>Finite horizon\<close>

lemma right_continuous_dyadic_horizon:
  fixes f :: "real \<Rightarrow> real"
  assumes "0 \<le> t" "t \<le> T" "t < T \<Longrightarrow> continuous (at_right t) f" "c' < f t"
  shows "\<exists>n k. c' < f (min (real k / 2 ^ n) T)"
proof (cases "t = T")
  case True
  obtain k :: nat where k: "T \<le> real k" using real_nat_ceiling_ge[of T] by blast
  have "min (real k / 2 ^ 0) T = T" using k by simp
  then show ?thesis using assms(4) True by (metis (no_types, lifting))
next
  case False
  with assms(2) have lt: "t < T" by simp
  from assms(3)[OF lt] have "(f \<longlongrightarrow> f t) (at_right t)" by (simp add: continuous_within)
  from order_tendstoD(1)[OF this assms(4)]
  have "eventually (\<lambda>y. c' < f y) (at_right t)" .
  then obtain b where b: "t < b" "\<And>y. t < y \<Longrightarrow> y < b \<Longrightarrow> c' < f y"
    unfolding eventually_at_right_field by auto
  from dyadic_between[OF assms(1), of "min b T"] b(1) lt
  obtain n k where q: "t < real k / 2 ^ n" "real k / 2 ^ n < min b T" by auto
  then have "min (real k / 2 ^ n) T = real k / 2 ^ n" by simp
  then show ?thesis using b(2) q by (metis min.strict_boundedE)
qed

theorem ville_continuous_horizon:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "supermartingale M F (0::real) X" and c: "0 < c" and T: "0 \<le> T"
    and nn: "\<And>t \<omega>. 0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow> 0 \<le> X t \<omega>"
    and rc: "\<And>\<omega> t. \<omega> \<in> space M \<Longrightarrow> 0 \<le> t \<Longrightarrow> t < T \<Longrightarrow> continuous (at_right t) (\<lambda>s. X s \<omega>)"
  shows "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>{0..T}. c' < X t \<omega>} \<in> sets M"
    and "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>{0..T}. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    and "{\<omega>\<in>space M. \<exists>t\<in>{0..T}. c < X t \<omega>} \<in> sets M"
    and "c * measure M {\<omega>\<in>space M. \<exists>t\<in>{0..T}. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    and "c * measure M {\<omega>\<in>space M. \<exists>t\<in>{0..T}. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
proof -
  have gS: "\<And>n k. min (real k / 2 ^ n) T \<in> {0::real..T}" using T by simp
  have g0: "\<And>n k. 0 \<le> min (real k / (2::real) ^ n) T" using T by simp
  have gmono: "\<And>n. mono (\<lambda>k. min (real k / (2::real) ^ n) T)"
    by (intro monoI min.mono divide_right_mono) auto
  have gnest: "\<And>n. range (\<lambda>k. min (real k / (2::real) ^ n) T) \<subseteq> range (\<lambda>k. min (real k / 2 ^ Suc n) T)"
  proof
    fix n and x :: real assume "x \<in> range (\<lambda>k. min (real k / 2 ^ n) T)"
    then obtain k where "x = min (real k / 2 ^ n) T" by auto
    then have "x = min (real (2 * k) / 2 ^ Suc n) T" by simp
    then show "x \<in> range (\<lambda>k. min (real k / 2 ^ Suc n) T)" by blast
  qed
  have nn': "\<And>t \<omega>. t \<in> {0::real..T} \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow> 0 \<le> X t \<omega>" using nn by simp
  have dense': "\<And>\<omega> t c'. \<omega> \<in> space M \<Longrightarrow> t \<in> {0::real..T} \<Longrightarrow> c' < X t \<omega>
      \<Longrightarrow> \<exists>n k. c' < X (min (real k / 2 ^ n) T) \<omega>"
  proof -
    fix \<omega> t c' assume om: "\<omega> \<in> space M" and t: "t \<in> {0::real..T}" and lt: "c' < X t \<omega>"
    show "\<exists>n k. c' < X (min (real k / 2 ^ n) T) \<omega>"
      by (rule right_continuous_dyadic_horizon[where f="\<lambda>s. X s \<omega>", OF _ _ _ lt])
         (use t rc[OF om] in auto)
  qed
  note rl = ville_cont_gen[where M=M and F=F and X=X and c=c and S="{0..T}"
      and g="\<lambda>n k. min (real k / 2 ^ n) T", OF X c gS g0 gmono gnest]
  show "{\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>{0..T}. c' < X t \<omega>} \<in> sets M"
    by (rule rl(1)) (fact nn', fact dense')
  show "c * measure M {\<omega>\<in>space M. \<forall>c'<c. \<exists>t\<in>{0..T}. c' < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule rl(2)) (fact nn', fact dense')
  show "{\<omega>\<in>space M. \<exists>t\<in>{0..T}. c < X t \<omega>} \<in> sets M"
    by (rule rl(3)) (fact nn', fact dense')
  show "c * measure M {\<omega>\<in>space M. \<exists>t\<in>{0..T}. c < X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule rl(4)) (fact nn', fact dense')
  show "c * measure M {\<omega>\<in>space M. \<exists>t\<in>{0..T}. c \<le> X t \<omega>} \<le> (\<integral>\<omega>. X 0 \<omega> \<partial>M)"
    by (rule rl(5)) (fact nn', fact dense')
qed

end
