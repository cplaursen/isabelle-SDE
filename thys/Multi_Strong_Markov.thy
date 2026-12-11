theory Multi_Strong_Markov
  imports Ito_Integral.Ito_Strong_Markov Ito_Integral.Ito_Multi_Brownian
begin

section \<open>The joint strong Markov property for several drivers\<close>

text \<open>We restart all drivers of a @{locale relative_multi_brownian} at a common optional
  time. The scalar development (@{locale ito_strong_markov}) applies to every component; the
  only new ingredient is the joint law of the restarted increments. As in the scalar case we
  approximate the optional time from above by grid times, where the fixed-time (joint)
  independence applies, and pass to the limit. The limit step is a vector form of
  @{thm distr_AE_limit_const}: we reduce it to the scalar lemma on the real functions
  \<open>pi_window_gap L\<close>, whose positivity sets (the open windows) generate the product
  sigma-algebra.\<close>

subsection \<open>Laws of almost sure limits of finite families\<close>

definition pi_window :: "('i \<times> real) list \<Rightarrow> ('i \<Rightarrow> real) set" where
  "pi_window L = {x. \<forall>(i, a) \<in> set L. a < x i}"

definition pi_window_gap :: "('i \<times> real) list \<Rightarrow> ('i \<Rightarrow> real) \<Rightarrow> real" where
  "pi_window_gap L x = foldr (\<lambda>p r. min (x (fst p) - snd p) r) L 1"

lemma pi_window_gap_Cons: "pi_window_gap (p # L) x = min (x (fst p) - snd p) (pi_window_gap L x)"
  by (simp add: pi_window_gap_def)

lemma pi_window_gap_pos: "0 < pi_window_gap L x \<longleftrightarrow> x \<in> pi_window L"
  by (induction L) (auto simp: pi_window_gap_def pi_window_def)

lemma pi_window_append: "pi_window (L @ L') = pi_window L \<inter> pi_window L'"
  by (auto simp: pi_window_def)

lemma pi_window_Nil: "pi_window [] = UNIV"
  by (simp add: pi_window_def)

lemma pi_window_gap_measurable [measurable]:
  "pi_window_gap L \<in> borel_measurable (PiM UNIV (\<lambda>_::'i. borel :: real measure))"
proof (induction L)
  case Nil
  then show ?case by (simp add: pi_window_gap_def)
next
  case (Cons p L)
  have eq: "pi_window_gap (p # L) = (\<lambda>x. min (x (fst p) - snd p) (pi_window_gap L x))"
    by (simp add: pi_window_gap_Cons fun_eq_iff)
  note Cons.IH[measurable]
  show ?case unfolding eq by measurable
qed

lemma pi_window_gap_tendsto:
  assumes "\<And>i. (\<lambda>n. y n i) \<longlonglongrightarrow> z i"
  shows "(\<lambda>n. pi_window_gap L (y n)) \<longlonglongrightarrow> pi_window_gap L z"
proof (induction L)
  case Nil
  then show ?case by (simp add: pi_window_gap_def)
next
  case (Cons p L)
  then show ?case unfolding pi_window_gap_Cons by (intro tendsto_intros assms)
qed

lemma space_PiM_UNIV_borel: "space (PiM UNIV (\<lambda>_::'i. borel :: real measure)) = UNIV"
  by (simp add: space_PiM PiE_UNIV_domain)

lemma pi_window_sets: "pi_window L \<in> sets (PiM UNIV (\<lambda>_::'i. borel :: real measure))"
proof -
  have "pi_window L = pi_window_gap L -` {0<..} \<inter> space (PiM UNIV (\<lambda>_::'i. borel :: real measure))"
    by (auto simp: pi_window_gap_pos space_PiM_UNIV_borel)
  also have "\<dots> \<in> sets (PiM UNIV (\<lambda>_::'i. borel :: real measure))"
    by (rule measurable_sets[OF pi_window_gap_measurable]) simp
  finally show ?thesis .
qed

lemma sets_PiM_pi_window:
  "sets (PiM UNIV (\<lambda>_::'i. borel :: real measure)) = sigma_sets UNIV (range pi_window)"
proof
  show "sigma_sets UNIV (range pi_window) \<subseteq> sets (PiM UNIV (\<lambda>_::'i. borel :: real measure))"
    using sets.sigma_sets_subset[of "range pi_window" "PiM UNIV (\<lambda>_::'i. borel :: real measure)"]
    by (auto simp: space_PiM_UNIV_borel pi_window_sets image_subset_iff)
  let ?S = "sigma UNIV (range (pi_window :: ('i \<times> real) list \<Rightarrow> _))"
  have spS: "space ?S = UNIV" and setsS: "sets ?S = sigma_sets UNIV (range pi_window)"
    by (simp_all add: space_measure_of_conv sets_measure_of_conv)
  have "(\<lambda>x i. x i) \<in> ?S \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_::'i. borel :: real measure)"
  proof (rule measurable_PiM_single')
    fix i :: 'i
    show "(\<lambda>x. x i) \<in> borel_measurable ?S"
    proof (rule borel_measurableI_greater)
      fix a :: real
      have "{x \<in> space ?S. a < x i} = pi_window [(i, a)]" by (auto simp: spS pi_window_def)
      then show "{x \<in> space ?S. a < x i} \<in> sets ?S" by (simp add: setsS)
    qed
  qed (simp add: space_PiM)
  from measurable_sets[OF this]
  show "sets (PiM UNIV (\<lambda>_::'i. borel :: real measure)) \<subseteq> sigma_sets UNIV (range pi_window)"
    by (auto simp: spS setsS)
qed

text \<open>If every member of an almost surely convergent sequence of random vectors has the same
  law, then so has the limit.\<close>

lemma distr_AE_limit_const_PiM:
  fixes Y :: "nat \<Rightarrow> 'a \<Rightarrow> 'i::finite \<Rightarrow> real"
  assumes Q: "prob_space Q"
    and Y: "\<And>n. Y n \<in> Q \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)" and Z: "Z \<in> Q \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)"
    and lim: "AE x in Q. \<forall>i. (\<lambda>n. Y n x i) \<longlonglongrightarrow> Z x i"
    and law: "\<And>n. distr Q (PiM UNIV (\<lambda>_. borel)) (Y n) = \<mu>"
  shows "distr Q (PiM UNIV (\<lambda>_. borel)) Z = \<mu>"
proof -
  let ?P = "PiM UNIV (\<lambda>_::'i. borel :: real measure)"
  interpret Q: prob_space Q by (rule Q)
  have mu: "prob_space \<mu>" using Q.prob_space_distr[OF Y[of 0]] law[of 0] by simp
  have sets_mu: "sets \<mu> = sets ?P" using law[of 0] by (metis sets_distr)
  have space_mu: "space \<mu> = UNIV" using sets_eq_imp_space_eq[OF sets_mu] by (simp add: space_PiM_UNIV_borel)
  have gm: "pi_window_gap L \<in> borel_measurable \<mu>" for L :: "('i \<times> real) list"
    by (simp add: measurable_cong_sets[OF sets_mu refl])
  have gap_law: "distr Q borel (\<lambda>x. pi_window_gap L (Z x)) = distr \<mu> borel (pi_window_gap L)" for L
  proof (rule distr_AE_limit_const[OF Q])
    show "(\<lambda>x. pi_window_gap L (Y n x)) \<in> borel_measurable Q" for n
      by (rule measurable_compose[OF Y pi_window_gap_measurable])
    show "(\<lambda>x. pi_window_gap L (Z x)) \<in> borel_measurable Q"
      by (rule measurable_compose[OF Z pi_window_gap_measurable])
    show "AE x in Q. (\<lambda>n. pi_window_gap L (Y n x)) \<longlonglongrightarrow> pi_window_gap L (Z x)"
      using lim by eventually_elim (rule pi_window_gap_tendsto, blast)
    show "distr Q borel (\<lambda>x. pi_window_gap L (Y n x)) = distr \<mu> borel (pi_window_gap L)" for n
      using distr_distr[OF pi_window_gap_measurable Y[of n], of L] law[of n] by (simp add: comp_def)
    show "real_distribution (distr \<mu> borel (pi_window_gap L))"
      by (auto simp: real_distribution_def real_distribution_axioms_def
          intro!: prob_space.prob_space_distr[OF mu gm])
  qed
  show ?thesis
  proof (rule measure_eqI_generator_eq[where E="range pi_window" and \<Omega>=UNIV and A="\<lambda>_. UNIV"])
    show "Int_stable (range (pi_window :: ('i \<times> real) list \<Rightarrow> _))"
      by (auto simp: Int_stable_def pi_window_append[symmetric])
    show "range pi_window \<subseteq> Pow UNIV" by simp
    show "sets (distr Q ?P Z) = sigma_sets UNIV (range pi_window)" by (simp add: sets_PiM_pi_window)
    show "sets \<mu> = sigma_sets UNIV (range pi_window)" by (simp add: sets_mu sets_PiM_pi_window)
    show "range (\<lambda>_. UNIV) \<subseteq> range pi_window" using pi_window_Nil by auto
    show "(\<Union>i. UNIV) = UNIV" by simp
    show "emeasure (distr Q ?P Z) UNIV \<noteq> \<infinity>" for i :: nat
      using Q.prob_space_distr[OF Z]
      by (simp add: finite_measure.emeasure_finite prob_space.finite_measure)
    fix X :: "('i \<Rightarrow> real) set" assume "X \<in> range pi_window"
    then obtain L :: "('i \<times> real) list" where XL: "X = pi_window L" by blast
    have gZ: "(\<lambda>x. pi_window_gap L (Z x)) \<in> borel_measurable Q"
      by (rule measurable_compose[OF Z pi_window_gap_measurable])
    have "emeasure (distr Q ?P Z) X = emeasure Q (Z -` X \<inter> space Q)"
      by (rule emeasure_distr[OF Z]) (simp add: XL pi_window_sets)
    also have "Z -` X \<inter> space Q = (\<lambda>x. pi_window_gap L (Z x)) -` {0<..} \<inter> space Q"
      by (auto simp: XL pi_window_gap_pos)
    also have "emeasure Q \<dots> = emeasure (distr Q borel (\<lambda>x. pi_window_gap L (Z x))) {0<..}"
      by (rule emeasure_distr[OF gZ, symmetric]) simp
    also have "\<dots> = emeasure (distr \<mu> borel (pi_window_gap L)) {0<..}" by (simp only: gap_law)
    also have "\<dots> = emeasure \<mu> (pi_window_gap L -` {0<..} \<inter> space \<mu>)"
      by (rule emeasure_distr[OF gm]) simp
    also have "pi_window_gap L -` {0<..} \<inter> space \<mu> = X"
      by (auto simp: XL pi_window_gap_pos space_mu)
    finally show "emeasure (distr Q ?P Z) X = emeasure \<mu> X" .
  qed
qed

subsection \<open>The joint law of the increments\<close>

context relative_multi_brownian
begin

lemma multi_increment_measurable [measurable]:
  "(\<lambda>w i. X i t w - X i s w) \<in> M \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)"
  by (rule measurable_PiM_single') (auto simp: space_PiM)

lemma multi_increment_law:
  assumes st: "0 \<le> s" "s \<le> t"
  shows "distr M (PiM UNIV (\<lambda>_. borel)) (\<lambda>w i. X i t w - X i s w) = PiM UNIV (\<lambda>_. centered_normal (t - s))"
proof -
  have "distr M (PiM UNIV (\<lambda>_. borel)) (\<lambda>w i. X i t w - X i s w) =
      PiM UNIV (\<lambda>i. distr M borel (\<lambda>w. X i t w - X i s w))"
    using indep_vars_iff_distr_eq_PiM[OF UNIV_not_empty, where M'="\<lambda>_. borel" and X="\<lambda>i w. X i t w - X i s w"]
      indep_components[OF st]
    by (simp add: restrict_UNIV)
  also have "(\<lambda>i. distr M borel (\<lambda>w. X i t w - X i s w)) = (\<lambda>_. centered_normal (t - s))"
    using brownian_motion.normal_increments[OF borel_brownian_motion.axioms(1)[OF relative_brownian_motion.axioms(1)[OF component]] st]
    by (simp add: source)
  finally show ?thesis .
qed

lemma multi_markov_fixed:
  assumes u: "0 \<le> u" and h: "0 \<le> h" and A: "A \<in> sets (F u)" and C: "C \<in> sets (PiM UNIV (\<lambda>_. borel))"
  shows "measure M (A \<inter> {w \<in> space M. (\<lambda>i. X i (u + h) w - X i u w) \<in> C}) =
    measure M A * measure (PiM UNIV (\<lambda>_. centered_normal h)) C"
proof -
  let ?D = "\<lambda>w i. X i (u + h) w - X i u w"
  have uh: "u \<le> u + h" using h by simp
  have b: "{w \<in> space M. ?D w \<in> C} = ?D -` C \<inter> space M" by auto
  have "measure M (A \<inter> {w \<in> space M. ?D w \<in> C}) = measure M A * measure M (?D -` C \<inter> space M)"
    unfolding b by (rule indep_setD[OF joint_future[OF u uh]]) (use A C in \<open>auto intro: in_vimage_algebra\<close>)
  also have "measure M (?D -` C \<inter> space M) = measure (distr M (PiM UNIV (\<lambda>_. borel)) ?D) C"
    using C by (subst measure_distr) simp_all
  also have "\<dots> = measure (PiM UNIV (\<lambda>_. centered_normal h)) C"
    using multi_increment_law[OF u uh] by simp
  finally show ?thesis .
qed

end

subsection \<open>The setting\<close>

locale ito_multi_strong_markov = relative_multi_brownian M F W
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process" +
  fixes \<tau> :: "'a \<Rightarrow> ennreal"
  assumes optional: "ito_optional_time M F \<tau>"
begin

abbreviation "fin \<equiv> {w \<in> space M. \<tau> w < top}"
abbreviation "R i \<equiv> ito_restart (X i) \<tau>"
abbreviation "G s \<equiv> ito_pre_sigma_plus M F (\<lambda>w. \<tau> w + ennreal s)"
abbreviation "Mfin \<equiv> uniform_measure M fin"
abbreviation "restarted i \<equiv> ito_strong_markov.restarted (W i) \<tau>"

lemma component_strong_markov: "ito_strong_markov (W i) F \<tau>"
  by (intro ito_strong_markov.intro component ito_strong_markov_axioms.intro) (simp add: source optional)

lemma restart_measurable [measurable]: "R i t \<in> borel_measurable M"
  using ito_strong_markov.restart_measurable[OF component_strong_markov[of i], of t] by (simp add: source)

lemma multi_restart_measurable [measurable]:
  "(\<lambda>w i. R i t w - R i s w) \<in> M \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)"
  by (rule measurable_PiM_single') (auto simp: space_PiM)

lemma grid_coordinate_measurable:
  "(\<lambda>w. X i (ito_grid_above n (enn2real (\<tau> w)) + t) w) \<in> borel_measurable M"
  using ito_strong_markov.grid_coordinate_measurable[OF component_strong_markov[of i], of n t]
  by (simp add: source)

lemma grid_increment_measurable:
  "(\<lambda>w i. X i (ito_grid_above n (enn2real (\<tau> w)) + s + h) w
      - X i (ito_grid_above n (enn2real (\<tau> w)) + s) w) \<in> M \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)"
  by (rule measurable_PiM_single')
    (auto simp: space_PiM intro!: borel_measurable_diff grid_coordinate_measurable
      grid_coordinate_measurable[of _ n "s + h", unfolded add.assoc[symmetric]])

lemma grid_event_in_F:
  assumes "0 \<le> s" "A \<in> sets (G s)" "A \<subseteq> fin"
  shows "{w \<in> A. \<lfloor>enn2real (\<tau> w) * real (Suc n)\<rfloor> = int k} \<in> sets (F ((real k + 1) / real (Suc n) + s))"
  using ito_strong_markov.grid_event_in_F[OF component_strong_markov[of undefined], of s A n k] assms
  by (simp add: source)

lemma G_sets_M:
  assumes "0 \<le> s" "A \<in> sets (G s)"
  shows "A \<in> sets M"
  using subalgebra_ito_pre_sigma_plus[OF ito_optional_time_shift[OF optional assms(1)]] assms(2)
  by (auto simp: subalgebra_def)

subsection \<open>Grid times\<close>

lemma multi_markov_grid:
  assumes s: "0 \<le> s" and h: "0 \<le> h" and A: "A \<in> sets (G s)" and Afin: "A \<subseteq> fin"
    and C: "C \<in> sets (PiM UNIV (\<lambda>_. borel))"
  shows "measure M (A \<inter> {w \<in> space M. (\<lambda>i. X i (ito_grid_above n (enn2real (\<tau> w)) + s + h) w
      - X i (ito_grid_above n (enn2real (\<tau> w)) + s) w) \<in> C}) =
    measure M A * measure (PiM UNIV (\<lambda>_. centered_normal h)) C"
proof -
  let ?m = "real (Suc n)"
  let ?Y = "\<lambda>w i. X i (ito_grid_above n (enn2real (\<tau> w)) + s + h) w - X i (ito_grid_above n (enn2real (\<tau> w)) + s) w"
  let ?S = "{w \<in> space M. ?Y w \<in> C}"
  let ?N = "measure (PiM UNIV (\<lambda>_. centered_normal h)) C"
  define B where "B k = {w \<in> A. \<lfloor>enn2real (\<tau> w) * ?m\<rfloor> = int k}" for k :: nat
  have BF: "B k \<in> sets (F ((real k + 1) / ?m + s))" for k
    unfolding B_def by (rule grid_event_in_F[OF s A Afin])
  have BM: "B k \<in> sets M" for k
    using BF[of k] subalgebra_F by (auto simp: subalgebra_def)
  have Ym: "?Y \<in> M \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)" by (rule grid_increment_measurable)
  have Sm: "?S \<in> sets M" using measurable_sets[OF Ym C] by (simp add: vimage_def Int_def conj_commute)
  have Aun: "A = (\<Union>k. B k)"
  proof safe
    fix w assume w: "w \<in> A"
    then have "0 \<le> \<lfloor>enn2real (\<tau> w) * ?m\<rfloor>" by simp
    with w show "w \<in> (\<Union>k. B k)"
      unfolding B_def by (intro UN_I[of "nat \<lfloor>enn2real (\<tau> w) * ?m\<rfloor>"]) auto
  qed (auto simp: B_def)
  have disj: "disjoint_family B" by (auto simp: disjoint_family_on_def B_def)
  have eqk: "B k \<inter> ?S = B k \<inter> {w \<in> space M. (\<lambda>i. X i ((real k + 1) / ?m + s + h) w - X i ((real k + 1) / ?m + s) w) \<in> C}" for k
    by (auto simp: B_def ito_grid_above_def)
  have pk: "measure M (B k \<inter> ?S) = measure M (B k) * ?N" for k
    unfolding eqk by (rule multi_markov_fixed[OF _ h BF C]) (simp add: s)
  have "(\<lambda>k. measure M (B k \<inter> ?S)) sums measure M (\<Union>k. B k \<inter> ?S)"
    by (rule finite_measure_UNION) (use BM Sm disj in \<open>auto simp: disjoint_family_on_def\<close>)
  moreover have "(\<Union>k. B k \<inter> ?S) = A \<inter> ?S" by (subst Aun) auto
  ultimately have s1: "(\<lambda>k. measure M (B k) * ?N) sums measure M (A \<inter> ?S)" by (simp add: pk)
  have "(\<lambda>k. measure M (B k)) sums measure M (\<Union>k. B k)"
    by (rule finite_measure_UNION) (use BM disj in auto)
  then have "(\<lambda>k. measure M (B k) * ?N) sums (measure M A * ?N)"
    unfolding Aun[symmetric] by (rule sums_mult2)
  with s1 show ?thesis by (rule sums_unique2)
qed

subsection \<open>Passing to the limit\<close>

lemma multi_strong_markov_increment:
  assumes s: "0 \<le> s" and h: "0 \<le> h" and A: "A \<in> sets (G s)" and Afin: "A \<subseteq> fin"
    and C: "C \<in> sets (PiM UNIV (\<lambda>_. borel))"
  shows "measure M (A \<inter> {w \<in> space M. (\<lambda>i. R i (s + h) w - R i s w) \<in> C}) =
    measure M A * measure (PiM UNIV (\<lambda>_. centered_normal h)) C"
proof -
  let ?P = "PiM UNIV (\<lambda>_::'i. borel :: real measure)"
  let ?NN = "PiM UNIV (\<lambda>_::'i. centered_normal h)"
  have AM: "A \<in> sets M" by (rule G_sets_M[OF s A])
  let ?Z = "\<lambda>w i. R i (s + h) w - R i s w"
  let ?S = "{w \<in> space M. ?Z w \<in> C}"
  have NN: "prob_space ?NN" by (rule prob_space_PiM) (rule prob_space_centered_normal)
  have sets_NN: "sets ?NN = sets ?P" by (rule sets_PiM_cong) (simp_all add: sets_centered_normal)
  show ?thesis
  proof (cases "measure M A = 0")
    case True
    have "measure M (A \<inter> ?S) \<le> measure M A"
      using AM by (intro finite_measure_mono) auto
    then show ?thesis using True measure_nonneg[of M "A \<inter> ?S"] by simp
  next
    case False
    have eA: "emeasure M A \<noteq> 0"
      using False measure_nonneg[of M A] by (simp add: emeasure_eq_measure)
    have fA: "emeasure M A \<noteq> \<infinity>" by (simp add: emeasure_eq_measure)
    define Q where "Q = uniform_measure M A"
    have Q: "prob_space Q" unfolding Q_def by (rule prob_space_uniform_measure[OF eA fA])
    have mQ: "f \<in> Q \<rightarrow>\<^sub>M ?P" if "f \<in> M \<rightarrow>\<^sub>M ?P" for f :: "'a \<Rightarrow> 'i \<Rightarrow> real"
      using that by (simp add: Q_def measurable_cong_sets[OF sets_uniform_measure refl])
    have pQ: "measure (distr Q ?P f) V = measure M (A \<inter> {w \<in> space M. f w \<in> V}) / measure M A"
      if f: "f \<in> M \<rightarrow>\<^sub>M ?P" and V: "V \<in> sets ?P" for f V
    proof -
      have B: "f -` V \<inter> space M \<in> sets M" by (rule measurable_sets[OF f V])
      have "measure (distr Q ?P f) V = measure Q (f -` V \<inter> space Q)"
        by (rule measure_distr[OF mQ[OF f] V])
      also have "space Q = space M" by (simp add: Q_def)
      also have "measure Q (f -` V \<inter> space M) = measure M (A \<inter> (f -` V \<inter> space M)) / measure M A"
        unfolding Q_def by (rule measure_uniform_measure[OF eA fA B])
      also have "A \<inter> (f -` V \<inter> space M) = A \<inter> {w \<in> space M. f w \<in> V}" by auto
      finally show ?thesis .
    qed
    have dist: "distr Q ?P f = ?NN"
      if f: "f \<in> M \<rightarrow>\<^sub>M ?P"
        and pf: "\<And>V. V \<in> sets ?P \<Longrightarrow> measure M (A \<inter> {w \<in> space M. f w \<in> V}) = measure M A * measure ?NN V" for f
    proof (rule measure_eqI)
      show "sets (distr Q ?P f) = sets ?NN" by (simp add: sets_NN)
      fix V assume "V \<in> sets (distr Q ?P f)"
      then have V: "V \<in> sets ?P" by simp
      have "measure (distr Q ?P f) V = measure ?NN V"
        using pQ[OF f V] pf[OF V] False by simp
      moreover have "prob_space (distr Q ?P f)" by (rule prob_space.prob_space_distr[OF Q mQ[OF f]])
      ultimately show "emeasure (distr Q ?P f) V = emeasure ?NN V"
        by (simp add: finite_measure.emeasure_eq_measure[OF prob_space.finite_measure] NN)
    qed
    let ?Y = "\<lambda>n w i. X i (ito_grid_above n (enn2real (\<tau> w)) + s + h) w - X i (ito_grid_above n (enn2real (\<tau> w)) + s) w"
    have Ym: "?Y n \<in> M \<rightarrow>\<^sub>M ?P" for n by (rule grid_increment_measurable)
    have Zm: "?Z \<in> M \<rightarrow>\<^sub>M ?P" by (rule multi_restart_measurable)
    have lawY: "distr Q ?P (?Y n) = ?NN" for n
      by (rule dist[OF Ym]) (rule multi_markov_grid[OF s h A Afin])
    have cont: "AE w in M. \<forall>i\<in>UNIV. continuous_on {0..} (\<lambda>t. X i t w)"
      by (rule AE_finite_allI) (simp_all add: brownian_motion.AE_continuous[OF borel_brownian_motion.axioms(1)[OF
        relative_brownian_motion.axioms(1)[OF component]], simplified source])
    have lim: "AE w in Q. \<forall>i. (\<lambda>n. ?Y n w i) \<longlonglongrightarrow> ?Z w i"
      unfolding Q_def
    proof (rule AE_uniform_measureI[OF AM])
      show "AE w in M. w \<in> A \<longrightarrow> (\<forall>i. (\<lambda>n. ?Y n w i) \<longlonglongrightarrow> ?Z w i)"
        using cont by eventually_elim (auto intro: ito_restart_grid_tendsto[OF _ s h])
    qed
    have lawZ: "distr Q ?P ?Z = ?NN"
      by (rule distr_AE_limit_const_PiM[OF Q mQ[OF Ym] mQ[OF Zm] lim lawY])
    have "measure ?NN C = measure M (A \<inter> ?S) / measure M A"
      using pQ[OF Zm C] lawZ by simp
    then show ?thesis using False by simp
  qed
qed

subsection \<open>Conditioning on a finite restart time\<close>

context
  assumes fin_pos: "emeasure M fin \<noteq> 0"
begin

lemma prob_space_Mfin: "prob_space Mfin"
  by (rule prob_space_uniform_measure) (simp_all add: fin_pos)

lemma filtered_Mfin: "filtered_probability_space Mfin G"
  using ito_strong_markov.filtered_Mfin[OF component_strong_markov[of undefined]] fin_pos
  by (simp add: source)

lemma subalgebra_G: "subalgebra M (G s)"
  using ito_strong_markov.subalgebra_G[OF component_strong_markov[of undefined]] fin_pos
  by (simp add: source)

lemma fin_in_G: "0 \<le> s \<Longrightarrow> fin \<in> sets (G s)"
  using ito_strong_markov.fin_in_G[OF component_strong_markov[of undefined]]
  by (simp add: source)

lemma measure_fin_pos: "measure M fin \<noteq> 0"
  using fin_pos by (simp add: emeasure_eq_measure)

lemma measure_Mfin: "B \<in> sets M \<Longrightarrow> measure Mfin B = measure M (fin \<inter> B) / measure M fin"
  using measure_fin_pos by (rule_tac measure_uniform_measure) (simp_all add: fin_pos emeasure_eq_measure)

lemma multi_restart_increment_fin:
  assumes "0 \<le> s" "s \<le> t" "V \<in> sets (PiM UNIV (\<lambda>_. borel))"
  shows "measure M (fin \<inter> {w \<in> space M. (\<lambda>i. R i t w - R i s w) \<in> V}) =
    measure M fin * measure (PiM UNIV (\<lambda>_. centered_normal (t - s))) V"
  using multi_strong_markov_increment[OF assms(1) _ fin_in_G[OF assms(1)] order_refl assms(3), of "t - s"] assms
  by simp

lemma multi_strong_markov_indep:
  assumes "0 \<le> s" "s \<le> t"
  shows "prob_space.indep_set Mfin (sets (G s))
    (sets (vimage_algebra (space Mfin) (\<lambda>w i. R i t w - R i s w) (PiM UNIV (\<lambda>_. borel))))"
proof (rule prob_space.indep_setI[OF prob_space_Mfin])
  let ?P = "PiM UNIV (\<lambda>_::'i. borel :: real measure)"
  let ?Z = "\<lambda>w i. R i t w - R i s w"
  have Zm: "?Z \<in> M \<rightarrow>\<^sub>M ?P" by (rule multi_restart_measurable)
  have vim: "sets (vimage_algebra (space Mfin) ?Z ?P) = {?Z -` V \<inter> space M | V. V \<in> sets ?P}"
    by (simp add: sets_vimage_algebra2 space_PiM_UNIV_borel)
  show "sets (G s) \<subseteq> sets Mfin" using subalgebra_G[of s] by (simp add: subalgebra_def)
  show "sets (vimage_algebra (space Mfin) ?Z ?P) \<subseteq> sets Mfin"
    unfolding vim using measurable_sets[OF Zm] by auto
  fix a b assume a: "a \<in> sets (G s)" and b: "b \<in> sets (vimage_algebra (space Mfin) ?Z ?P)"
  then obtain V where V: "V \<in> sets ?P" and bV: "b = ?Z -` V \<inter> space M" unfolding vim by auto
  have aM: "a \<in> sets M" using a subalgebra_G[of s] by (auto simp: subalgebra_def)
  have bM: "b \<in> sets M" using measurable_sets[OF Zm V] bV by simp
  have afin: "a \<inter> fin \<in> sets (G s)" using a fin_in_G[OF assms(1)] by auto
  have bset: "b = {w \<in> space M. ?Z w \<in> V}" using bV by auto
  have key: "measure M ((a \<inter> fin) \<inter> {w \<in> space M. ?Z w \<in> V}) =
      measure M (a \<inter> fin) * measure (PiM UNIV (\<lambda>_. centered_normal (t - s))) V"
    using multi_strong_markov_increment[OF assms(1) _ afin _ V, of "t - s"] assms by simp
  have "measure Mfin (a \<inter> b) = measure M (fin \<inter> (a \<inter> b)) / measure M fin"
    using aM bM by (intro measure_Mfin) auto
  also have "fin \<inter> (a \<inter> b) = (a \<inter> fin) \<inter> {w \<in> space M. ?Z w \<in> V}" using bset by auto
  also have "measure M \<dots> = measure M (fin \<inter> a) * measure (PiM UNIV (\<lambda>_. centered_normal (t - s))) V"
    using key by (simp add: Int_commute)
  also have "measure (PiM UNIV (\<lambda>_. centered_normal (t - s))) V = measure Mfin b"
    using multi_restart_increment_fin[OF assms V] bM measure_fin_pos by (simp add: measure_Mfin bset)
  also have "measure M (fin \<inter> a) * measure Mfin b / measure M fin = measure Mfin a * measure Mfin b"
    using aM by (simp add: measure_Mfin)
  finally show "measure Mfin (a \<inter> b) = measure Mfin a * measure Mfin b" .
qed

lemma multi_restart_increment_law:
  assumes "0 \<le> s" "s \<le> t"
  shows "distr Mfin (PiM UNIV (\<lambda>_. borel)) (\<lambda>w i. R i t w - R i s w) = PiM UNIV (\<lambda>_. centered_normal (t - s))"
proof (rule measure_eqI)
  let ?P = "PiM UNIV (\<lambda>_::'i. borel :: real measure)"
  let ?NN = "PiM UNIV (\<lambda>_::'i. centered_normal (t - s))"
  let ?Z = "\<lambda>w i. R i t w - R i s w"
  have Zm: "?Z \<in> M \<rightarrow>\<^sub>M ?P" by (rule multi_restart_measurable)
  then have ZQ: "?Z \<in> Mfin \<rightarrow>\<^sub>M ?P" by (simp add: measurable_cong_sets[OF sets_uniform_measure refl])
  have NN: "prob_space ?NN" by (rule prob_space_PiM) (rule prob_space_centered_normal)
  show "sets (distr Mfin ?P ?Z) = sets ?NN"
    by (simp, rule sets_PiM_cong) (simp_all add: sets_centered_normal)
  fix V assume "V \<in> sets (distr Mfin ?P ?Z)"
  then have V: "V \<in> sets ?P" by simp
  have "measure (distr Mfin ?P ?Z) V = measure Mfin (?Z -` V \<inter> space M)"
    using measure_distr[OF ZQ V] by simp
  also have "\<dots> = measure M (fin \<inter> (?Z -` V \<inter> space M)) / measure M fin"
    by (rule measure_Mfin[OF measurable_sets[OF Zm V]])
  also have "fin \<inter> (?Z -` V \<inter> space M) = fin \<inter> {w \<in> space M. ?Z w \<in> V}" by auto
  also have "measure M (fin \<inter> {w \<in> space M. ?Z w \<in> V}) / measure M fin = measure ?NN V"
    using multi_restart_increment_fin[OF assms V] measure_fin_pos by simp
  finally have eq: "measure (distr Mfin ?P ?Z) V = measure ?NN V" .
  have "prob_space (distr Mfin ?P ?Z)" by (rule prob_space.prob_space_distr[OF prob_space_Mfin ZQ])
  with eq show "emeasure (distr Mfin ?P ?Z) V = emeasure ?NN V"
    by (simp add: finite_measure.emeasure_eq_measure[OF prob_space.finite_measure] NN)
qed

lemma restart_adapted_G:
  assumes uv: "0 \<le> u" "u \<le> v"
  shows "R i u \<in> borel_measurable (G v)"
proof -
  have "R i u \<in> borel_measurable (G u)"
    using ito_strong_markov.restart_adapted[OF component_strong_markov[of i] uv(1)] by (simp add: source)
  moreover have "subalgebra (G v) (G u)"
    using ito_strong_markov.G_mono[OF component_strong_markov[of i] uv(1,2)] uv
    by (simp add: subalgebra_def source)
  ultimately show ?thesis by (rule measurable_from_subalg[rotated])
qed

text \<open>Independence of the past: the joint increments of all drivers after \<open>\<tau>\<close> are jointly
  independent of \<open>F_(\<tau>+)\<close>, under the law conditioned on \<open>{\<tau> < \<infinity>}\<close>.\<close>

theorem multi_restart_indep_past:
  assumes "set l \<subseteq> {0..}" "sorted l" "l \<noteq> []" "l ! 0 = 0"
  shows "prob_space.indep_sets Mfin (\<lambda>k. if k = 0 then sets (ito_pre_sigma_plus M F \<tau>)
    else sets (vimage_algebra (space Mfin) (\<lambda>w i. R i (l ! k) w - R i (l ! (k - 1)) w) (PiM UNIV (\<lambda>_. borel)))) {0..<length l}"
proof -
  have l0: "0 \<le> l ! k" if "k < length l" for k
    using subsetD[OF assms(1) nth_mem[OF that]] by simp
  have lmono: "l ! i \<le> l ! j" if "i \<le> j" "j < length l" for i j
    using assms(2) that by (simp add: sorted_nth_mono)
  have ind: "prob_space.indep_sets Mfin (\<lambda>k. if k = 0 then sets (G (l ! 0))
      else sets (vimage_algebra (space Mfin) (\<lambda>w i. R i (l ! k) w - R i (l ! (k - 1)) w) (PiM UNIV (\<lambda>_. borel)))) {0..<length l}"
  proof (rule filtered_probability_space.indep_sets_increments_filtration_gen[OF filtered_Mfin assms(1,2)])
    fix k j assume kj: "1 \<le> k" "k \<le> j" "j < length l"
    show "(\<lambda>w i. R i (l ! k) w - R i (l ! (k - 1)) w) \<in> G (l ! j) \<rightarrow>\<^sub>M PiM UNIV (\<lambda>_. borel)"
    proof (rule measurable_PiM_single')
      show "(\<lambda>w. R i (l ! k) w - R i (l ! (k - 1)) w) \<in> borel_measurable (G (l ! j))" for i
        using kj by (intro borel_measurable_diff restart_adapted_G l0 lmono) auto
    qed (simp add: space_PiM)
  next
    fix k assume k: "1 \<le> k" "k < length l"
    show "prob_space.indep_set Mfin (sets (G (l ! (k - 1))))
        (sets (vimage_algebra (space Mfin) (\<lambda>w i. R i (l ! k) w - R i (l ! (k - 1)) w) (PiM UNIV (\<lambda>_. borel))))"
      using k by (intro multi_strong_markov_indep l0 lmono) auto
  qed
  have G0: "G (l ! 0) = ito_pre_sigma_plus M F \<tau>" using assms(4) by simp
  from ind[unfolded G0] show ?thesis .
qed

text \<open>Main theorem: the restarted drivers form a multidimensional Brownian motion relative to
  the shifted strict-past filtration, under the law conditioned on \<open>{\<tau> < \<infinity>}\<close>.\<close>

theorem multi_restarted_relative_multi_brownian: "relative_multi_brownian Mfin G (\<lambda>i. restarted i)"
proof -
  note SM = component_strong_markov
  have src: "proc_source (restarted i) = Mfin" for i
    using ito_strong_markov.restarted_source[OF SM[of i]] fin_pos by (simp add: source)
  have app: "process (restarted i) t = R i t" if "0 \<le> t" for i t
    using ito_strong_markov.restarted_apply[OF SM[of i] _ that] fin_pos by (simp add: source)
  show ?thesis
  proof (intro relative_multi_brownian.intro relative_multi_brownian_axioms.intro filtered_Mfin)
    show "proc_source (restarted i) = Mfin" for i by (rule src)
    show "relative_brownian_motion (restarted i) G" for i
      using ito_strong_markov.restarted_relative_brownian_motion[OF SM[of i]] fin_pos by (simp add: source)
    fix s t :: real assume st: "0 \<le> s" "s \<le> t"
    have t: "0 \<le> t" using st by simp
    have eq: "(\<lambda>w i. process (restarted i) t w - process (restarted i) s w) = (\<lambda>w i. R i t w - R i s w)"
      by (simp add: app st(1) t)
    show "prob_space.indep_set Mfin (sets (G s)) (sets (vimage_algebra (space Mfin)
        (\<lambda>w i. process (restarted i) t w - process (restarted i) s w) (PiM UNIV (\<lambda>_. borel))))"
      unfolding eq by (rule multi_strong_markov_indep[OF st])
    have eqi: "(\<lambda>i w. process (restarted i) t w - process (restarted i) s w) = (\<lambda>i w. R i t w - R i s w)"
      by (simp add: app st(1) t)
    have Rm: "(\<lambda>w. R i t w - R i s w) \<in> borel_measurable Mfin" for i
      by (simp add: measurable_cong_sets[OF sets_uniform_measure refl])
    have marg: "distr Mfin borel (\<lambda>w. R i t w - R i s w) = centered_normal (t - s)" for i
      using ito_strong_markov.restart_normal_increments[OF SM[of i] _ st] fin_pos by (simp add: source)
    show "prob_space.indep_vars Mfin (\<lambda>_. borel)
        (\<lambda>i w. process (restarted i) t w - process (restarted i) s w) UNIV"
      unfolding eqi
      using prob_space.indep_vars_iff_distr_eq_PiM[OF prob_space_Mfin UNIV_not_empty, where M'="\<lambda>_. borel"
          and X="\<lambda>i w. R i t w - R i s w"] Rm multi_restart_increment_law[OF st]
      by (simp add: restrict_UNIV marg)
  qed
qed

end

end

end
