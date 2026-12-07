theory Indep_Freeze
  imports "HOL-Probability.Probability"
begin

section \<open>Freezing an independent parameter\<close>

text \<open>If @{term f} is jointly measurable for the parameter space and a sub-algebra
  @{term G} that is independent of a sub-algebra @{term H} for which @{term \<pi>} is
  measurable, the expectation of @{term "f (\<pi> w) w"} integrates the expectations
  @{term "\<integral>\<^sup>+ w. f p w \<partial>M"} against the law of @{term \<pi>}. The proof identifies the
  joint law of the identity on @{term G} and @{term \<pi>} with the product of the marginals
  (independence on rectangles) and applies Tonelli.\<close>

lemma (in prob_space) indep_freeze:
  fixes f :: "'p \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes subG: "subalgebra M G" and subH: "subalgebra M H"
    and ind: "indep_set (sets G) (sets H)"
    and f: "(\<lambda>(p, w). f p w) \<in> borel_measurable (P \<Otimes>\<^sub>M G)"
    and \<pi>: "\<pi> \<in> H \<rightarrow>\<^sub>M P"
  shows "(\<integral>\<^sup>+ w. f (\<pi> w) w \<partial>M) = (\<integral>\<^sup>+ p. (\<integral>\<^sup>+ w. f p w \<partial>M) \<partial>distr M P \<pi>)"
proof -
  have idG: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M G"
    using subG by (auto simp: subalgebra_def measurable_def)
  have \<pi>M: "\<pi> \<in> M \<rightarrow>\<^sub>M P"
    by (rule measurable_from_subalg[OF subH \<pi>])
  define G' where "G' = distr M G (\<lambda>w. w)"
  define P' where "P' = distr M P \<pi>"
  have pG: "prob_space G'" unfolding G'_def using idG by (rule prob_space_distr)
  have pP: "prob_space P'" unfolding P'_def using \<pi>M by (rule prob_space_distr)
  have jm: "(\<lambda>w. (w, \<pi> w)) \<in> M \<rightarrow>\<^sub>M G \<Otimes>\<^sub>M P"
    using idG \<pi>M by measurable
  have prod: "G' \<Otimes>\<^sub>M P' = distr M (G \<Otimes>\<^sub>M P) (\<lambda>w. (w, \<pi> w))"
  proof (rule pair_measure_eqI)
    show "sigma_finite_measure G'" "sigma_finite_measure P'"
      using pG pP by (auto intro: prob_space_imp_sigma_finite)
    show "sets (G' \<Otimes>\<^sub>M P') = sets (distr M (G \<Otimes>\<^sub>M P) (\<lambda>w. (w, \<pi> w)))"
      unfolding G'_def P'_def sets_distr by (rule sets_pair_measure_cong) simp_all
  next
    fix A B assume A: "A \<in> sets G'" and B: "B \<in> sets P'"
    then have A': "A \<in> sets G" and B': "B \<in> sets P" by (auto simp: G'_def P'_def)
    have AM: "A \<in> events" using A' subG by (auto simp: subalgebra_def)
    have AM2: "A \<subseteq> space M" using AM sets.sets_into_space by blast
    have BH: "\<pi> -` B \<inter> space M \<in> sets H"
      using \<pi> B' subH by (auto simp: subalgebra_def measurable_def)
    have "emeasure (distr M (G \<Otimes>\<^sub>M P) (\<lambda>w. (w, \<pi> w))) (A \<times> B) = emeasure M (A \<inter> (\<pi> -` B \<inter> space M))"
      using A' B' jm AM2 by (subst emeasure_distr) (auto intro!: arg_cong[where f="emeasure M"])
    also have "\<dots> = emeasure M A * emeasure M (\<pi> -` B \<inter> space M)"
      using indep_setD[OF ind A' BH] AM BH subH
      by (auto simp: emeasure_eq_measure subalgebra_def ennreal_mult)
    also have "\<dots> = emeasure G' A * emeasure P' B"
      using A' B' idG \<pi>M AM2 by (simp add: G'_def P'_def emeasure_distr Int_absorb2)
    finally show "emeasure G' A * emeasure P' B = emeasure (distr M (G \<Otimes>\<^sub>M P) (\<lambda>w. (w, \<pi> w))) (A \<times> B)" ..
  qed
  interpret pair_sigma_finite G' P'
    using pG pP by (auto simp: pair_sigma_finite_def intro: prob_space_imp_sigma_finite)
  have f': "(\<lambda>(w, p). f p w) \<in> borel_measurable (G \<Otimes>\<^sub>M P)"
    using measurable_pair_swap[OF f] by (simp add: case_prod_beta)
  have "(\<integral>\<^sup>+ w. f (\<pi> w) w \<partial>M) = (\<integral>\<^sup>+ z. (\<lambda>(w, p). f p w) z \<partial>distr M (G \<Otimes>\<^sub>M P) (\<lambda>w. (w, \<pi> w)))"
    using f' jm by (simp add: nn_integral_distr)
  also have "\<dots> = (\<integral>\<^sup>+ z. (\<lambda>(w, p). f p w) z \<partial>(G' \<Otimes>\<^sub>M P'))"
    by (simp add: prod)
  also have "\<dots> = (\<integral>\<^sup>+ p. (\<integral>\<^sup>+ w. f p w \<partial>G') \<partial>P')"
    using f' by (subst nn_integral_snd[symmetric]) (auto simp: G'_def P'_def)
  also have "\<dots> = (\<integral>\<^sup>+ p. (\<integral>\<^sup>+ w. f p w \<partial>M) \<partial>P')"
  proof (rule nn_integral_cong)
    fix p assume "p \<in> space P'"
    then have "p \<in> space P" by (simp add: P'_def)
    then have "f p \<in> borel_measurable G"
      using measurable_Pair2[OF f] by simp
    then show "(\<integral>\<^sup>+ w. f p w \<partial>G') = (\<integral>\<^sup>+ w. f p w \<partial>M)"
      unfolding G'_def using idG by (simp add: nn_integral_distr)
  qed
  finally show ?thesis by (simp add: P'_def)
qed

text \<open>The event form. The constant is placed inside the frozen function, so no measurability
  of a section integral is needed: both integrals of the frozen function are integrals of
  indicators of measurable sets.\<close>

lemma (in prob_space) indep_freeze_event_le:
  fixes K :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and u :: "'p \<Rightarrow> ennreal"
  assumes subG: "subalgebra M G" and subH: "subalgebra M H"
    and ind: "indep_set (sets G) (sets H)"
    and K: "Measurable.pred (P \<Otimes>\<^sub>M G) (\<lambda>(p, w). K p w)"
    and \<pi>: "\<pi> \<in> H \<rightarrow>\<^sub>M P" and A: "A \<in> sets H" and u: "u \<in> borel_measurable P"
    and bnd: "\<And>p. p \<in> space P \<Longrightarrow> ennreal c * emeasure M {w\<in>space M. K p w} \<le> u p"
  shows "ennreal c * emeasure M {w\<in>space M. w \<in> A \<and> K (\<pi> w) w}
           \<le> (\<integral>\<^sup>+w. indicator A w * u (\<pi> w) \<partial>M)"
proof -
  let ?P' = "count_space (UNIV :: bool set) \<Otimes>\<^sub>M P"
  let ?\<pi>' = "\<lambda>w. (w \<in> A, \<pi> w)"
  let ?f = "\<lambda>q w. if fst q \<and> K (snd q) w then ennreal c else 0"
  let ?u' = "\<lambda>q. if fst q then u (snd q) else 0"
  have AM: "A \<in> events" using A subH by (auto simp: subalgebra_def)
  have \<pi>H': "?\<pi>' \<in> H \<rightarrow>\<^sub>M ?P'"
  proof -
    have "(\<lambda>w. w \<in> A) \<in> H \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_count_space_eq2_countable[THEN iffD2]) (use A in \<open>auto simp: measurable_def\<close>)
    then show ?thesis using \<pi> by (rule measurable_Pair)
  qed
  have \<pi>M': "?\<pi>' \<in> M \<rightarrow>\<^sub>M ?P'" by (rule measurable_from_subalg[OF subH \<pi>H'])
  have fm: "(\<lambda>(q, w). ?f q w) \<in> borel_measurable (?P' \<Otimes>\<^sub>M G)"
  proof -
    have 1: "Measurable.pred (?P' \<Otimes>\<^sub>M G) (\<lambda>z. fst (fst z))"
      by (intro pred_intros_countable measurable_compose[OF measurable_fst measurable_fst]) measurable
    have 2: "Measurable.pred (?P' \<Otimes>\<^sub>M G) (\<lambda>z. K (snd (fst z)) (snd z))"
    proof -
      have "(\<lambda>z. (snd (fst z), snd z)) \<in> ?P' \<Otimes>\<^sub>M G \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M G"
        by (intro measurable_Pair measurable_compose[OF measurable_fst measurable_snd] measurable_snd)
      from measurable_compose[OF this K] show ?thesis by (simp add: case_prod_beta)
    qed
    show ?thesis unfolding case_prod_beta by (intro measurable_If) (use 1 2 in \<open>auto simp: pred_def\<close>)
  qed
  have um': "?u' \<in> borel_measurable ?P'"
  proof -
    have "(\<lambda>q. u (snd q)) \<in> borel_measurable ?P'"
      by (rule measurable_compose[OF measurable_snd u])
    moreover have "Measurable.pred ?P' fst" by (intro measurable_fst)
    ultimately show ?thesis by (intro measurable_If) (auto simp: pred_def)
  qed
  have Sm: "{w\<in>space M. w \<in> A \<and> K (\<pi> w) w} \<in> events"
  proof -
    have "(\<lambda>w. (\<pi> w, w)) \<in> M \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M G"
      using measurable_from_subalg[OF subH \<pi>] subG
      by (intro measurable_Pair) (auto simp: subalgebra_def measurable_def)
    from measurable_compose[OF this K] have "Measurable.pred M (\<lambda>w. K (\<pi> w) w)" by simp
    then show ?thesis using AM by (auto simp: pred_def intro!: sets.Int)
  qed
  have frz: "(\<integral>\<^sup>+w. ?f (?\<pi>' w) w \<partial>M) = (\<integral>\<^sup>+q. (\<integral>\<^sup>+w. ?f q w \<partial>M) \<partial>distr M ?P' ?\<pi>')"
    by (rule indep_freeze[OF subG subH ind fm \<pi>H'])
  have lhs: "(\<integral>\<^sup>+w. ?f (?\<pi>' w) w \<partial>M) = ennreal c * emeasure M {w\<in>space M. w \<in> A \<and> K (\<pi> w) w}"
  proof -
    have "(\<integral>\<^sup>+w. ?f (?\<pi>' w) w \<partial>M) = (\<integral>\<^sup>+w. ennreal c * indicator {w\<in>space M. w \<in> A \<and> K (\<pi> w) w} w \<partial>M)"
      by (intro nn_integral_cong) (auto simp: indicator_def)
    also have "\<dots> = ennreal c * emeasure M {w\<in>space M. w \<in> A \<and> K (\<pi> w) w}"
      by (rule nn_integral_cmult_indicator[OF Sm])
    finally show ?thesis .
  qed
  have rhs1: "(\<integral>\<^sup>+q. (\<integral>\<^sup>+w. ?f q w \<partial>M) \<partial>distr M ?P' ?\<pi>') \<le> (\<integral>\<^sup>+q. ?u' q \<partial>distr M ?P' ?\<pi>')"
  proof (rule nn_integral_mono)
    fix q assume q: "q \<in> space (distr M ?P' ?\<pi>')"
    then have qs: "snd q \<in> space P" by (auto simp: space_pair_measure)
    show "(\<integral>\<^sup>+w. ?f q w \<partial>M) \<le> ?u' q"
    proof (cases "fst q")
      case True
      have "(\<integral>\<^sup>+w. ?f q w \<partial>M) = (\<integral>\<^sup>+w. ennreal c * indicator {w\<in>space M. K (snd q) w} w \<partial>M)"
        using True by (intro nn_integral_cong) (auto simp: indicator_def)
      also have "\<dots> = ennreal c * emeasure M {w\<in>space M. K (snd q) w}"
      proof (rule nn_integral_cmult_indicator)
        have "(\<lambda>w. (snd q, w)) \<in> M \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M G"
          using qs subG by (intro measurable_Pair) (auto simp: subalgebra_def measurable_def)
        from measurable_compose[OF this K] show "{w\<in>space M. K (snd q) w} \<in> events"
          by (simp add: pred_def)
      qed
      also have "\<dots> \<le> u (snd q)" by (rule bnd[OF qs])
      finally show ?thesis using True by simp
    qed simp
  qed
  have rhs2: "(\<integral>\<^sup>+q. ?u' q \<partial>distr M ?P' ?\<pi>') = (\<integral>\<^sup>+w. indicator A w * u (\<pi> w) \<partial>M)"
  proof -
    have "(\<integral>\<^sup>+q. ?u' q \<partial>distr M ?P' ?\<pi>') = (\<integral>\<^sup>+w. ?u' (?\<pi>' w) \<partial>M)"
      by (rule nn_integral_distr[OF \<pi>M'], simp add: um')
    also have "\<dots> = (\<integral>\<^sup>+w. indicator A w * u (\<pi> w) \<partial>M)"
      by (intro nn_integral_cong) (simp add: indicator_def)
    finally show ?thesis .
  qed
  show ?thesis using lhs frz rhs1 rhs2 by simp
qed

end
