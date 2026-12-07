theory Ito_Vector_Filtration_Transfer
  imports Ito_Integral.Ito_Filtration_Transfer Ito_Integral.Ito_Local_Lipschitz_SDE_Vector
begin

section \<open>Transfer of vector SDEs for one Brownian driver\<close>

text \<open>The scalar integral witnesses transfer without changing the state, drift, or
  stochastic integrals. The transfer therefore applies separately to every basis coordinate.\<close>

context
  fixes W :: "(real, 'a, real) stochastic_process" and G F :: "real \<Rightarrow> 'a measure"
  assumes G: "relative_brownian_motion W G" and F: "relative_brownian_motion W F"
    and sub: "\<And>t. 0 \<le> t \<Longrightarrow> sets (G t) \<subseteq> sets (F t)"
begin

lemma transfer_strong_solution_md_on:
  assumes sol: "ito_strong_solution_md_on (proc_source W) G (\<lambda>_::unit. process W) (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
  shows "ito_strong_solution_md_on (proc_source W) F (\<lambda>_::unit. process W) (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
proof -
  have T: "0 \<le> T"
    using sol unfolding ito_strong_solution_md_on_def ito_horizon_def ito_horizon_axioms_def by blast
  interpret FT: brownian_horizon W F T by (intro brownian_horizon.intro F brownian_horizon_axioms.intro T)
  have init: "\<xi> \<in> borel_measurable (G 0)" and ad: "adapted_on {0..T} G Y borel"
    using sol unfolding ito_strong_solution_md_on_def by blast+
  show ?thesis
    unfolding ito_strong_solution_md_on_def
  proof (intro conjI allI)
    show "ito_horizon (proc_source W) F (process W) (\<lambda>t _. t) T" by (rule FT.energy.ito_horizon_axioms)
    show "\<xi> \<in> borel_measurable (F 0)"
      by (rule transfer_measurable[OF G F sub order_refl init])
    show "adapted_on {0..T} F Y borel"
      by (rule transfer_adapted_on[OF G F sub ad]) auto
  qed (use sol transfer_sde_integral_witness[OF G F sub T] in \<open>unfold ito_strong_solution_md_on_def; blast\<close>)+
qed

theorem transfer_strong_solution_md:
  assumes "ito_strong_solution_md (proc_source W) G (\<lambda>_::unit. process W) (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
  shows "ito_strong_solution_md (proc_source W) F (\<lambda>_::unit. process W) (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
  using assms transfer_strong_solution_md_on unfolding ito_strong_solution_md_def by blast

end

context relative_brownian_motion
begin

text \<open>The local solution in the augmented natural filtration keeps the same path and
  lifetime in the ambient augmented filtration.\<close>

lemma ito_lsde_props_md_natural_transfer:
  assumes props: "natural_driver.ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta>"
  shows "ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta>"
proof -
  let ?N = "ito_augment M past"
  let ?A = "ito_augment M F"
  note transfer = natural_driver.relative_brownian_motion_ito_augment relative_brownian_motion_ito_augment natural_augment_sets_subset
  have sol: "ito_lsde_solution_md M ?N (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    and st: "ito_stopping_time M ?N \<zeta>" and pr: "progressive_process M ?N 0 Y"
    using props unfolding natural_driver.ito_lsde_props_md_def by blast+
  have "ito_lsde_solution_md M ?A (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    using sol unfolding ito_lsde_solution_md_def by (blast intro: transfer_strong_solution_md[OF transfer])
  moreover have "ito_stopping_time M ?A \<zeta>"
    using st natural_augment_sets_subset unfolding ito_stopping_time_def by blast
  moreover have "progressive_process M ?A 0 Y" by (rule transfer_progressive[OF transfer pr])
  ultimately show ?thesis using props unfolding natural_driver.ito_lsde_props_md_def ito_lsde_props_md_def by blast
qed

end

end
