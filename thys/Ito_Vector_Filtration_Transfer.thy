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

section \<open>Transfer for several Brownian drivers\<close>

context
  fixes M :: "'a measure" and G F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
  assumes G: "relative_multi_brownian M G W"
    and F: "relative_multi_brownian M F W"
    and sub: "\<And>t. 0 \<le> t \<Longrightarrow> sets (G t) \<subseteq> sets (F t)"
begin

lemma transfer_strong_solution_multi_md_on:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes sol: "ito_strong_solution_md_on M G (\<lambda>i. process (W i))
    (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
  shows "ito_strong_solution_md_on M F (\<lambda>i. process (W i))
    (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
proof -
  interpret Gm: relative_multi_brownian M G W by (rule G)
  interpret Fm: relative_multi_brownian M F W by (rule F)
  let ?i = "undefined::'i"
  obtain P J where h: "\<forall>i. ito_horizon M G (process (W i)) (\<lambda>t _. t) T"
    and init: "\<xi> \<in> borel_measurable (G 0)"
    and ad: "adapted_on {0..T} G Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and wit: "\<forall>i. \<forall>c\<in>Basis.
      ito_sde_integral_witness M G (process (W i)) (\<lambda>t _. t) T
        (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}.
      Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    using sol unfolding ito_strong_solution_md_on_def by blast
  have h0: "ito_horizon M G (process (W ?i)) (\<lambda>t _. t) T"
    by (rule spec[OF h])
  have T0: "0 \<le> T" by (rule ito_horizon.horizon_nonnegative[OF h0])
  have hF: "ito_horizon M F (process (W i)) (\<lambda>t _. t) T" for i
    by (intro ito_horizon.intro[OF Fm.component_driver[of i]]
        ito_horizon_axioms.intro T0)
  have initF: "\<xi> \<in> borel_measurable (F 0)"
    by (rule transfer_measurable[OF Gm.component[of ?i] Fm.component[of ?i] sub
          order_refl init])
  have adF: "adapted_on {0..T} F Y borel"
    by (rule transfer_adapted_on[OF Gm.component[of ?i] Fm.component[of ?i] sub ad]) auto
  have witF: "ito_sde_integral_witness M F (process (W i)) (\<lambda>t _. t) T
      (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    if c: "c \<in> Basis" for i c
  proof -
    have wG: "ito_sde_integral_witness (proc_source (W i)) G
        (process (W i)) (\<lambda>t _. t) T
        (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
      using wit c unfolding Gm.source by blast
    show ?thesis
      using transfer_sde_integral_witness[OF Gm.component[of i]
        Fm.component[of i] sub T0 wG]
      unfolding Gm.source .
  qed
  show ?thesis unfolding ito_strong_solution_md_on_def
    by (intro conjI allI ballI exI[of _ P] exI[of _ J] hF initF adF cont drift witF eq)
qed

theorem transfer_strong_solution_multi_md:
  assumes "ito_strong_solution_md M G (\<lambda>i. process (W i))
    (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
  shows "ito_strong_solution_md M F (\<lambda>i. process (W i))
    (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
  using assms transfer_strong_solution_multi_md_on
  unfolding ito_strong_solution_md_def by blast

end

context
  fixes M :: "'a measure" and G F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
  assumes G: "relative_multi_brownian M G W"
    and F: "relative_multi_brownian M F W"
    and sub: "\<And>t. 0 \<le> t \<Longrightarrow> sets (G t) \<subseteq> sets (F t)"
begin

lemma transfer_lsde_props_multi_md:
  assumes props: "relative_multi_brownian.ito_lsde_props_multi_md M G W D b \<sigma> \<xi> Y \<zeta>"
  shows "relative_multi_brownian.ito_lsde_props_multi_md M F W D b \<sigma> \<xi> Y \<zeta>"
proof -
  interpret Gm: relative_multi_brownian M G W by (rule G)
  interpret Fm: relative_multi_brownian M F W by (rule F)
  let ?AG = "ito_augment M G"
  let ?AF = "ito_augment M F"
  let ?X = "\<lambda>i. process (W i)"
  have AG: "relative_multi_brownian M ?AG W"
    by (rule relative_multi_brownian_ito_augment[OF G])
  have AF: "relative_multi_brownian M ?AF W"
    by (rule relative_multi_brownian_ito_augment[OF F])
  have subA: "\<And>t. 0 \<le> t \<Longrightarrow> sets (?AG t) \<subseteq> sets (?AF t)"
    unfolding Gm.sets_ito_augment Fm.sets_ito_augment
    by (rule sigma_sets_mono') (use sub in blast)
  have solG: "ito_lsde_solution_md M ?AG ?X D \<xi> b \<sigma> Y \<zeta>"
    and stopG: "ito_stopping_time M ?AG \<zeta>"
    and progG: "progressive_process M ?AG 0 Y"
    using props unfolding Gm.ito_lsde_props_multi_md_def by blast+
  have solF: "ito_lsde_solution_md M ?AF ?X D \<xi> b \<sigma> Y \<zeta>"
  proof (unfold ito_lsde_solution_md_def, intro conjI)
    show "\<forall>U\<in>ito_lsde_inner D. \<forall>b' \<sigma>' L.
      L-lipschitz_on UNIV b' \<longrightarrow> (\<forall>i. L-lipschitz_on UNIV (\<sigma>' i)) \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> i x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M ?AF ?X (\<lambda>_ t _. t) \<xi>
        (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
    proof (intro ballI allI impI)
      fix U b' \<sigma>' L
      assume U: "U \<in> ito_lsde_inner D"
        and lip: "L-lipschitz_on UNIV b'" "\<forall>i. L-lipschitz_on UNIV (\<sigma>' i)"
        and agree: "\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> i x)"
      obtain Z where zG: "ito_strong_solution_md M ?AG ?X (\<lambda>_ t _. t) \<xi>
          (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z"
        and eq: "AE w in M. \<forall>t\<ge>0.
          ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w"
        using solG U lip agree unfolding ito_lsde_solution_md_def by blast
      have zF: "ito_strong_solution_md M ?AF ?X (\<lambda>_ t _. t) \<xi>
          (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z"
        by (rule transfer_strong_solution_multi_md[OF AG AF subA zG])
      show "\<exists>Z. ito_strong_solution_md M ?AF ?X (\<lambda>_ t _. t) \<xi>
        (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
        by (intro exI[of _ Z] conjI zF eq)
    qed
  qed (use solG in \<open>unfold ito_lsde_solution_md_def; blast\<close>)+
  have stopF: "ito_stopping_time M ?AF \<zeta>"
    using stopG subA unfolding ito_stopping_time_def by blast
  interpret Ga: relative_multi_brownian M ?AG W by (rule AG)
  interpret Fa: relative_multi_brownian M ?AF W by (rule AF)
  let ?i = "undefined::'i"
  have progG': "progressive_process (proc_source (W ?i)) ?AG 0 Y"
    using progG by (simp only: Ga.source)
  have progF: "progressive_process M ?AF 0 Y"
    using transfer_progressive[OF Ga.component[of ?i] Fa.component[of ?i] subA progG']
    unfolding Ga.source .
  show ?thesis
    using props solF stopF progF
    unfolding Gm.ito_lsde_props_multi_md_def Fm.ito_lsde_props_multi_md_def by blast
qed

end

end
