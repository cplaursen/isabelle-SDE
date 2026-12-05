theory Param_Limit
  imports Ito_Integral.Ito_Flow
begin

section \<open>Versions of limits jointly measurable in a parameter\<close>

text \<open>A family of processes depending measurably on a parameter, converging for each
  parameter value, has a limit that is chosen jointly measurably: a subsequence along which
  the convergence is fast is selected measurably in the parameter, and the limit along it is
  taken pointwise.\<close>

subsection \<open>Measurable choice of a Cauchy index\<close>

lemma measurable_cauchy_index:
  fixes q :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'p \<Rightarrow> ennreal" and c :: "nat \<Rightarrow> ennreal"
  assumes qm: "\<And>k n m. q k n m \<in> borel_measurable P"
    and ex: "\<And>p k. p \<in> space P \<Longrightarrow> \<exists>N. \<forall>n\<ge>N. \<forall>m\<ge>N. q k n m p \<le> c k"
  obtains \<nu> where "\<And>k. \<nu> k \<in> P \<rightarrow>\<^sub>M count_space UNIV"
    "\<And>p k. k \<le> \<nu> k p" "\<And>p k. \<nu> k p \<le> \<nu> (Suc k) p"
    "\<And>p k n m. p \<in> space P \<Longrightarrow> \<nu> k p \<le> n \<Longrightarrow> \<nu> k p \<le> m \<Longrightarrow> q k n m p \<le> c k"
proof -
  define G where "G k N p \<longleftrightarrow> (\<forall>j\<le>k. \<forall>n\<ge>N. \<forall>m\<ge>N. q j n m p \<le> c j)" for k N p
  define N where "N k p = (LEAST N. G k N p)" for k p
  have exG: "\<exists>N. G k N p" if p: "p \<in> space P" for k p
  proof -
    have "\<forall>j. \<exists>N. \<forall>n\<ge>N. \<forall>m\<ge>N. q j n m p \<le> c j" using ex[OF p] by blast
    then obtain Nj where Nj: "\<And>j n m. Nj j \<le> n \<Longrightarrow> Nj j \<le> m \<Longrightarrow> q j n m p \<le> c j" by metis
    show ?thesis
    proof (rule exI[of _ "Max (Nj ` {..k})"], unfold G_def, intro allI impI)
      fix j n m assume j: "j \<le> k" and n: "Max (Nj ` {..k}) \<le> n" and m: "Max (Nj ` {..k}) \<le> m"
      have "Nj j \<le> Max (Nj ` {..k})" using j by (intro Max_ge) auto
      then show "q j n m p \<le> c j" using n m by (intro Nj) linarith+
    qed
  qed
  have GN: "G k (N k p) p" if "p \<in> space P" for k p
    unfolding N_def by (rule LeastI_ex[OF exG[OF that]])
  have mono: "N k p \<le> N (Suc k) p" if "p \<in> space P" for k p
  proof -
    have "G k (N (Suc k) p) p" using GN[OF that, of "Suc k"] by (simp add: G_def)
    then show ?thesis unfolding N_def[of k] by (rule Least_le)
  qed
  have Nm: "N k \<in> P \<rightarrow>\<^sub>M count_space UNIV" for k
    unfolding N_def G_def by measurable (auto intro: qm)
  show thesis
  proof (rule that[of "\<lambda>k p. if p \<in> space P then N k p + k else k"])
    show "(\<lambda>p. if p \<in> space P then N k p + k else k) \<in> P \<rightarrow>\<^sub>M count_space UNIV" for k
      using Nm[of k] by (subst measurable_cong[where g="\<lambda>p. N k p + k"]) auto
    show "k \<le> (if p \<in> space P then N k p + k else k)" for p k by simp
    show "(if p \<in> space P then N k p + k else k) \<le> (if p \<in> space P then N (Suc k) p + Suc k else Suc k)" for p k
      using mono[of p k] by auto
    show "q k n m p \<le> c k" if "p \<in> space P" "(if p \<in> space P then N k p + k else k) \<le> n"
      "(if p \<in> space P then N k p + k else k) \<le> m" for p k n m
      using GN[OF that(1), of k] that by (auto simp: G_def)
  qed
qed

subsection \<open>Two facts about continuous paths\<close>

lemma continuous_on_rat_bound:
  fixes f :: "real \<Rightarrow> real"
  assumes c: "continuous_on {0..T} f" and t: "t \<in> {0..T}"
    and b: "\<And>s. s \<in> {0..T} \<inter> \<rat> \<Longrightarrow> \<bar>f s\<bar> \<le> B"
  shows "\<bar>f t\<bar> \<le> B"
proof -
  have mem: "dyadic_floor n t \<in> {0..T} \<inter> \<rat>" for n
  proof -
    have "0 \<le> 2 ^ n * t" using t by simp
    then have "0 \<le> dyadic_floor n t" unfolding dyadic_floor_def by simp
    moreover have "dyadic_floor n t \<le> T" using dyadic_floor_le[of n t] t by simp
    moreover have "dyadic_floor n t \<in> \<rat>" unfolding dyadic_floor_def by simp
    ultimately show ?thesis by simp
  qed
  have "(\<lambda>n. f (dyadic_floor n t)) \<longlonglongrightarrow> f t"
    by (rule continuous_on_tendsto_compose[OF c dyadic_floor_lim t]) (use mem in auto)
  then have "(\<lambda>n. \<bar>f (dyadic_floor n t)\<bar>) \<longlonglongrightarrow> \<bar>f t\<bar>" by (rule tendsto_rabs)
  then show ?thesis by (rule LIMSEQ_le_const2) (use b mem in auto)
qed

lemma continuous_on_halfline_from_bounded:
  fixes f :: "real \<Rightarrow> 'b::metric_space"
  assumes "\<And>T. 0 \<le> T \<Longrightarrow> continuous_on {0..T} f"
  shows "continuous_on {0..} f"
  unfolding continuous_on_def
proof (intro ballI)
  fix x :: real assume x: "x \<in> {0..}"
  have "(f \<longlongrightarrow> f x) (at x within {0..x+1})"
    using assms[of "x+1"] x unfolding continuous_on_def by auto
  then show "(f \<longlongrightarrow> f x) (at x within {0..})"
  proof (rule Lim_transform_within_set)
    show "\<forall>\<^sub>F y in at x. (y \<in> {0..x+1}) = (y \<in> {0..})"
      unfolding eventually_at by (intro exI[of _ 1]) (auto simp: dist_real_def)
  qed
qed

subsection \<open>The jointly measurable limit\<close>

context prob_space
begin

text \<open>Processes @{term "Z k p"}, jointly measurable in the parameter, time and outcome for
  each time horizon (with respect to sub-algebras @{term "G t"}), and converging for each
  parameter uniformly on compacts in mean to a process @{term "I p T"} on @{text "[0, T]"}, have a jointly
  measurable limit with continuous paths that is a version of @{term I}.\<close>

lemma param_limit_version:
  fixes Z :: "nat \<Rightarrow> 'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and I :: "'p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and G :: "real \<Rightarrow> 'a measure"
  assumes sub: "\<And>t. 0 \<le> t \<Longrightarrow> subalgebra M (G t)"
    and Zm: "\<And>k t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). Z k p s w) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M G t)"
    and Zc: "\<And>k p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Z k p t w)"
    and conv: "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> \<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal.
      (\<forall>k. D k \<in> borel_measurable M) \<and>
      (\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>Z k p t w - I p T t w\<bar> \<le> D k w) \<and>
      (\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0"
  obtains J where
    "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). J p s w) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M G t)"
    "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
    "\<And>p T t. p \<in> space P \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> AE w in M. J p t w = I p T t w"
    "\<And>p s w c. (\<And>k. Z k p s w = c) \<Longrightarrow> J p s w = c"
proof -
  define Q where "Q k = {0..real k} \<inter> \<rat>" for k :: nat
  have cQ: "countable (Q k)" for k unfolding Q_def by (rule countable_Int2[OF countable_rat])
  define ds where "ds n m p k w = (SUP t\<in>Q k. ennreal \<bar>Z n p t w - Z m p t w\<bar>)" for n m p k w
  define q where "q k n m p = (\<integral>\<^sup>+w. ds n m p k w \<partial>M)" for k n m p
  have Zpt: "(\<lambda>(p, w). Z n p t w) \<in> borel_measurable (P \<Otimes>\<^sub>M M)" if t: "0 \<le> t" for n t
  proof -
    have idG: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M G t" using sub[OF t] by (auto simp: subalgebra_def measurable_def)
    have "(\<lambda>(p, w). (p, t, w)) \<in> P \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M G t"
      using t idG by (auto intro!: measurable_Pair measurable_restrict_space2 measurable_compose[OF measurable_snd idG])
    from measurable_compose[OF this Zm[OF t]] show ?thesis by (simp add: case_prod_beta)
  qed
  have dsm: "(\<lambda>(p, w). ds n m p k w) \<in> borel_measurable (P \<Otimes>\<^sub>M M)" for n m k
  proof -
    have "(\<lambda>x. SUP t\<in>Q k. ennreal \<bar>Z n (fst x) t (snd x) - Z m (fst x) t (snd x)\<bar>) \<in> borel_measurable (P \<Otimes>\<^sub>M M)"
    proof (rule borel_measurable_SUP[OF cQ])
      fix t assume "t \<in> Q k"
      then have t: "0 \<le> t" by (simp add: Q_def)
      show "(\<lambda>x. ennreal \<bar>Z n (fst x) t (snd x) - Z m (fst x) t (snd x)\<bar>) \<in> borel_measurable (P \<Otimes>\<^sub>M M)"
        using Zpt[OF t, of n] Zpt[OF t, of m] by (simp add: case_prod_beta) measurable
    qed
    then show ?thesis by (simp add: ds_def case_prod_beta)
  qed
  have qm: "q k n m \<in> borel_measurable P" for k n m
    unfolding q_def by (rule borel_measurable_nn_integral[OF dsm])
  have ex: "\<exists>N. \<forall>n\<ge>N. \<forall>m\<ge>N. q k n m p \<le> ennreal ((1/2)^k)" if p: "p \<in> space P" for p k
  proof -
    obtain D :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where Dm: "\<And>j. D j \<in> borel_measurable M"
      and Db: "\<And>j. AE w in M. \<forall>t\<in>{0..real k}. ennreal \<bar>Z j p t w - I p (real k) t w\<bar> \<le> D j w"
      and Dl: "(\<lambda>j. \<integral>\<^sup>+w. D j w \<partial>M) \<longlonglongrightarrow> 0"
      using conv[OF p, of "real k"] by auto
    have "0 < ennreal ((1/2)^k / 2)" by simp
    from order_tendstoD(2)[OF Dl this] obtain N where N: "\<And>j. N \<le> j \<Longrightarrow> (\<integral>\<^sup>+w. D j w \<partial>M) < ennreal ((1/2)^k / 2)"
      unfolding eventually_sequentially by blast
    show ?thesis
    proof (intro exI[of _ N] allI impI)
      fix n m assume n: "N \<le> n" and m: "N \<le> m"
      have "q k n m p \<le> (\<integral>\<^sup>+w. D n w + D m w \<partial>M)"
        unfolding q_def using Db[of n] Db[of m]
      proof (intro nn_integral_mono_AE, eventually_elim)
        fix w assume bn: "\<forall>t\<in>{0..real k}. ennreal \<bar>Z n p t w - I p (real k) t w\<bar> \<le> D n w"
          and bm: "\<forall>t\<in>{0..real k}. ennreal \<bar>Z m p t w - I p (real k) t w\<bar> \<le> D m w"
        show "ds n m p k w \<le> D n w + D m w"
          unfolding ds_def
        proof (rule SUP_least)
          fix t assume t: "t \<in> Q k"
          have "ennreal \<bar>Z n p t w - Z m p t w\<bar> \<le> ennreal (\<bar>Z n p t w - I p (real k) t w\<bar> + \<bar>Z m p t w - I p (real k) t w\<bar>)"
            by (intro ennreal_leI) linarith
          also have "\<dots> = ennreal \<bar>Z n p t w - I p (real k) t w\<bar> + ennreal \<bar>Z m p t w - I p (real k) t w\<bar>" by (simp add: ennreal_plus)
          also have "\<dots> \<le> D n w + D m w" using bn bm t by (intro add_mono) (auto simp: Q_def)
          finally show "ennreal \<bar>Z n p t w - Z m p t w\<bar> \<le> D n w + D m w" .
        qed
      qed
      also have "\<dots> = (\<integral>\<^sup>+w. D n w \<partial>M) + (\<integral>\<^sup>+w. D m w \<partial>M)" by (rule nn_integral_add) (use Dm in auto)
      also have "\<dots> \<le> ennreal ((1/2)^k / 2) + ennreal ((1/2)^k / 2)"
        by (intro add_mono less_imp_le N n m)
      also have "\<dots> = ennreal ((1/2)^k)" by (simp flip: ennreal_plus)
      finally show "q k n m p \<le> ennreal ((1/2)^k)" .
    qed
  qed
  obtain \<nu> where \<nu>m: "\<And>k. \<nu> k \<in> P \<rightarrow>\<^sub>M count_space UNIV" and \<nu>k: "\<And>p k. k \<le> \<nu> k p"
    and \<nu>mono: "\<And>p k. \<nu> k p \<le> \<nu> (Suc k) p"
    and \<nu>q: "\<And>p k n m. p \<in> space P \<Longrightarrow> \<nu> k p \<le> n \<Longrightarrow> \<nu> k p \<le> m \<Longrightarrow> q k n m p \<le> ennreal ((1/2)^k)"
    by (rule measurable_cauchy_index[where c="\<lambda>k. ennreal ((1/2)^k)", OF qm ex]) blast+
  define J where "J p s w = Topological_Spaces.lim (\<lambda>k. Z (\<nu> k p) p s w)" for p s w
  have Jm: "(\<lambda>(p, s, w). J p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M G t)" if t: "0 \<le> t" for t
  proof -
    have eq: "(\<lambda>(p, s, w). J p s w) = (\<lambda>x. Topological_Spaces.lim (\<lambda>k. (\<lambda>x. (\<lambda>n. (\<lambda>(p, s, w). Z n p s w)) (\<nu> k (fst x)) x) x))"
      by (auto simp: J_def fun_eq_iff)
    show ?thesis unfolding eq
      by (intro borel_measurable_lim_metric measurable_compose_countable[OF Zm[OF t] measurable_compose[OF measurable_fst \<nu>m]])
  qed
  have good: "AE w in M. (\<forall>t\<ge>0. (\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> J p t w) \<and> continuous_on {0..} (\<lambda>t. J p t w)"
    if p: "p \<in> space P" for p
  proof -
    let ?d = "\<lambda>k w. ds (\<nu> k p) (\<nu> (Suc k) p) p k w"
    have dsw: "ds n m p k \<in> borel_measurable M" for n m k
      using measurable_Pair2[OF dsm p, of n m k] by simp
    have "(\<integral>\<^sup>+w. (\<Sum>k. ?d k w) \<partial>M) = (\<Sum>k. q k (\<nu> k p) (\<nu> (Suc k) p) p)"
      unfolding q_def by (rule nn_integral_suminf) (rule dsw)
    also have "\<dots> \<le> (\<Sum>k. ennreal ((1/2)^k))"
      by (intro suminf_le summableI \<nu>q[OF p] order_refl \<nu>mono)
    also have "\<dots> = ennreal (\<Sum>k. (1/2)^k)"
      by (rule suminf_ennreal2) (auto intro: summable_geometric)
    finally have "(\<integral>\<^sup>+w. (\<Sum>k. ?d k w) \<partial>M) \<noteq> \<infinity>" by (auto simp: top_unique)
    then have sumfin: "AE w in M. (\<Sum>k. ?d k w) \<noteq> \<infinity>"
      by (rule nn_integral_noteq_infinite[OF borel_measurable_suminf_order[of "\<lambda>k. ds (\<nu> k p) (\<nu> (Suc k) p) p k", OF dsw]])
    have cZ: "AE w in M. \<forall>k. continuous_on {0..} (\<lambda>t. Z k p t w)"
      unfolding AE_all_countable using Zc[OF p] by blast
    show ?thesis using sumfin cZ
    proof eventually_elim
      fix w assume sf: "(\<Sum>k. ?d k w) \<noteq> \<infinity>" and cw: "\<forall>k. continuous_on {0..} (\<lambda>t. Z k p t w)"
      have dfin: "?d k w \<noteq> \<top>" for k
        using ennreal_suminf_lessD[of "\<lambda>k. ?d k w" \<top> k] sf by (simp add: top_unique less_top)
      have sumd: "summable (\<lambda>k. enn2real (?d k w))"
        by (rule summable_suminf_not_top) (use sf dfin in \<open>auto simp: ennreal_enn2real_if\<close>)
      have unif: "(\<forall>t\<in>{0..T}. (\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> J p t w) \<and> continuous_on {0..T} (\<lambda>t. J p t w)"
        if T: "0 \<le> T" for T
      proof -
        obtain K :: nat where K: "T \<le> real K" using real_arch_simple by blast
        let ?f = "\<lambda>n t. Z (\<nu> (n + K) p) p t w"
        let ?dd = "\<lambda>n. enn2real (?d (n + K) w)"
        have dif: "\<bar>?f (Suc n) t - ?f n t\<bar> \<le> ?dd n" if t: "t \<in> {0..T}" for n t
        proof -
          let ?k = "n + K"
          have tk: "t \<in> {0..real ?k}" using t K by auto
          show ?thesis
          proof (rule continuous_on_rat_bound[OF _ tk])
            show "continuous_on {0..real ?k} (\<lambda>t. ?f (Suc n) t - ?f n t)"
              using cw by (auto intro!: continuous_intros intro: continuous_on_subset)
            fix s assume s: "s \<in> {0..real ?k} \<inter> \<rat>"
            have "ennreal \<bar>Z (\<nu> ?k p) p s w - Z (\<nu> (Suc ?k) p) p s w\<bar> \<le> ?d ?k w"
              unfolding ds_def by (rule SUP_upper) (use s in \<open>simp add: Q_def\<close>)
            then have "enn2real (ennreal \<bar>Z (\<nu> ?k p) p s w - Z (\<nu> (Suc ?k) p) p s w\<bar>) \<le> ?dd n"
              by (intro enn2real_mono) (use dfin[of ?k] in \<open>simp_all add: less_top\<close>)
            then show "\<bar>?f (Suc n) s - ?f n s\<bar> \<le> ?dd n" by (simp add: abs_minus_commute)
          qed
        qed
        have ul: "uniform_limit {0..T} ?f (\<lambda>t. Topological_Spaces.lim (\<lambda>n. ?f n t)) sequentially"
          by (rule uniform_limit_of_summable_increments[OF summable_ignore_initial_segment[OF sumd, of K] dif])
        have lJ: "(\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> J p t w" if t: "t \<in> {0..T}" for t
        proof -
          have "(\<lambda>n. ?f n t) \<longlonglongrightarrow> Topological_Spaces.lim (\<lambda>n. ?f n t)"
            by (rule tendsto_uniform_limitI[OF ul t])
          then have l: "(\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> Topological_Spaces.lim (\<lambda>n. ?f n t)"
            by (rule LIMSEQ_offset)
          then show ?thesis unfolding J_def using limI[OF l] by simp
        qed
        have ul': "uniform_limit {0..T} ?f (\<lambda>t. J p t w) sequentially"
        proof -
          have "Topological_Spaces.lim (\<lambda>n. ?f n t) = J p t w" if t: "t \<in> {0..T}" for t
            using LIMSEQ_unique[OF tendsto_uniform_limitI[OF ul t] LIMSEQ_ignore_initial_segment[OF lJ[OF t], of K]] .
          then show ?thesis using ul by (subst (asm) uniform_limit_cong'[where g="?f" and i="\<lambda>t. J p t w"]) auto
        qed
        have "continuous_on {0..T} (\<lambda>t. J p t w)"
          by (rule uniform_limit_theorem[OF always_eventually ul']) (use cw in \<open>auto intro: continuous_on_subset\<close>)
        then show ?thesis using lJ by blast
      qed
      show "(\<forall>t\<ge>0. (\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> J p t w) \<and> continuous_on {0..} (\<lambda>t. J p t w)"
      proof (intro conjI allI impI continuous_on_halfline_from_bounded)
        fix t :: real assume t: "0 \<le> t"
        show "(\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> J p t w"
          using unif[OF t] t by simp
      next
        fix T :: real assume "0 \<le> T"
        then show "continuous_on {0..T} (\<lambda>t. J p t w)" using unif by blast
      qed
    qed
  qed
  have ident: "AE w in M. J p t w = I p T t w" if p: "p \<in> space P" and tT: "t \<in> {0..T}" for p T t
  proof -
    have t: "0 \<le> t" and T: "0 \<le> T" using tT by auto
    obtain D :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where Dm: "\<And>j. D j \<in> borel_measurable M"
      and Db: "\<And>j. AE w in M. \<forall>s\<in>{0..T}. ennreal \<bar>Z j p s w - I p T s w\<bar> \<le> D j w"
      and Dl: "(\<lambda>j. \<integral>\<^sup>+w. D j w \<partial>M) \<longlonglongrightarrow> 0"
      using conv[OF p T] by auto
    have \<nu>top: "filterlim (\<lambda>k. \<nu> k p) at_top sequentially"
      by (rule filterlim_at_top_mono[OF filterlim_ident]) (simp add: \<nu>k)
    have "(\<lambda>k. \<integral>\<^sup>+w. D (\<nu> k p) w \<partial>M) \<longlonglongrightarrow> 0"
      by (rule filterlim_compose[OF Dl \<nu>top])
    then have "liminf (\<lambda>k. \<integral>\<^sup>+w. D (\<nu> k p) w \<partial>M) = 0"
      by (intro lim_imp_Liminf) simp_all
    with nn_integral_liminf[of "\<lambda>k. D (\<nu> k p)" M, OF Dm]
    have "(\<integral>\<^sup>+w. liminf (\<lambda>k. D (\<nu> k p) w) \<partial>M) = 0" by simp
    then have z: "AE w in M. liminf (\<lambda>k. D (\<nu> k p) w) = 0"
      by (subst (asm) nn_integral_0_iff_AE) (auto intro: borel_measurable_liminf Dm)
    have Db': "AE w in M. \<forall>j. ennreal \<bar>Z j p t w - I p T t w\<bar> \<le> D j w"
    proof (unfold AE_all_countable, intro allI)
      fix j show "AE w in M. ennreal \<bar>Z j p t w - I p T t w\<bar> \<le> D j w"
        using Db[of j] by eventually_elim (use tT in auto)
    qed
    show ?thesis using good[OF p] z Db'
    proof eventually_elim
      fix w assume g: "(\<forall>t\<ge>0. (\<lambda>k. Z (\<nu> k p) p t w) \<longlonglongrightarrow> J p t w) \<and> continuous_on {0..} (\<lambda>t. J p t w)"
        and z: "liminf (\<lambda>k. D (\<nu> k p) w) = 0"
        and b: "\<forall>j. ennreal \<bar>Z j p t w - I p T t w\<bar> \<le> D j w"
      have "(\<lambda>k. ennreal \<bar>Z (\<nu> k p) p t w - I p T t w\<bar>) \<longlonglongrightarrow> ennreal \<bar>J p t w - I p T t w\<bar>"
        using g t by (intro tendsto_ennrealI tendsto_rabs tendsto_diff tendsto_const) auto
      then have "ennreal \<bar>J p t w - I p T t w\<bar> = liminf (\<lambda>k. ennreal \<bar>Z (\<nu> k p) p t w - I p T t w\<bar>)"
        by (intro lim_imp_Liminf[symmetric]) simp_all
      also have "\<dots> \<le> liminf (\<lambda>k. D (\<nu> k p) w)"
        by (intro Liminf_mono always_eventually allI b[rule_format])
      finally show "J p t w = I p T t w" using z by simp
    qed
  qed
  show thesis
  proof (rule that[OF Jm _ ident])
    fix p assume p: "p \<in> space P"
    show "AE w in M. continuous_on {0..} (\<lambda>t. J p t w)" using good[OF p] by eventually_elim blast
  next
    fix p s w c assume "\<And>k. Z k p s w = c"
    then show "J p s w = c" by (simp add: J_def)
  qed
qed

end

end
