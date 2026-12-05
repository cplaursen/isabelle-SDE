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

end
