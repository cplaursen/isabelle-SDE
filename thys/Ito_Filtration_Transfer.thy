theory Ito_Filtration_Transfer
  imports Ito_Integral.Ito_Local_Lipschitz_SDE
begin

section \<open>Strong solutions in a smaller filtration\<close>

text \<open>Let the Brownian motion @{term W} be a relative Brownian motion for two filtrations
  @{term G} and @{term F} with @{term "G t"} contained in @{term "F t"}. A strong solution
  for @{term G} is then a strong solution for @{term F}. The elementary integrands of
  @{term G} are elementary for @{term F} with the same Riemann sums, and for the identity
  clock both bracket energies are the product measure of Lebesgue measure and @{term M},
  restricted to the respective predictable traces. So the energy of @{term G} is the
  restriction of the energy of @{term F}, and the approximating sequences of a
  @{term G}-integral also approximate the @{term F}-integral.\<close>

lemma ito_on_cells_mono:
  assumes "ito_on_cells P a bs" "ito_partition a T bs"
    and "\<And>s b. a \<le> s \<Longrightarrow> s < b \<Longrightarrow> P s b \<Longrightarrow> Q s b"
  shows "ito_on_cells Q a bs"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have ab: "a < b" and pb: "ito_partition b T bs" using Cons.prems(2) by simp_all
  have "ito_on_cells Q b bs"
    by (rule Cons.IH) (use Cons.prems(1) pb ab Cons.prems(3) in auto)
  then show ?case using Cons.prems(1,3) ab by simp
qed

lemma predictable_sigma_filtration_mono:
  assumes G: "filtered_probability_space M G" and F: "filtered_probability_space M F"
    and sub: "\<And>t. 0 \<le> t \<Longrightarrow> sets (G t) \<subseteq> sets (F t)"
  shows "subalgebra (linearly_filtered_measure.\<Sigma>\<^sub>P M F (0::real)) (linearly_filtered_measure.\<Sigma>\<^sub>P M G (0::real))"
proof -
  interpret G: filtered_probability_space M G by (rule G)
  interpret F: filtered_probability_space M F by (rule F)
  have "sets G.afp.\<Sigma>\<^sub>P \<subseteq> sets F.afp.\<Sigma>\<^sub>P"
    unfolding G.afp.sets_predictable_sigma F.afp.sets_predictable_sigma
    by (rule sigma_sets_mono') (use sub in blast)
  then show ?thesis unfolding subalgebra_def by simp
qed

context
  fixes W :: "(real, 'a, real) stochastic_process" and G F :: "real \<Rightarrow> 'a measure"
  assumes G: "relative_brownian_motion W G" and F: "relative_brownian_motion W F"
    and sub: "\<And>t. 0 \<le> t \<Longrightarrow> sets (G t) \<subseteq> sets (F t)"
begin

interpretation G: relative_brownian_motion W G by (rule G)
interpretation F: relative_brownian_motion W F by (rule F)

lemma transfer_measurable:
  assumes "0 \<le> t" "f \<in> measurable (G t) N"
  shows "f \<in> measurable (F t) N"
proof (rule measurable_from_subalg[OF _ assms(2)])
  show "subalgebra (F t) (G t)" using sub[OF assms(1)] by (simp add: subalgebra_def G.space_F F.space_F)
qed

lemma transfer_adapted_on:
  assumes "adapted_on I G Y N" "I \<subseteq> {0..}"
  shows "adapted_on I F Y N"
  using assms transfer_measurable unfolding adapted_on_def by blast

lemma transfer_predictable_sigma: "subalgebra F.afp.\<Sigma>\<^sub>P G.afp.\<Sigma>\<^sub>P"
  by (rule predictable_sigma_filtration_mono[OF G.filtered_probability_space_axioms
        F.filtered_probability_space_axioms sub])

lemma transfer_predictable:
  assumes "predictable_process (proc_source W) G 0 P"
  shows "predictable_process (proc_source W) F 0 P"
proof -
  interpret P: predictable_process "proc_source W" G 0 P by (rule assms)
  show ?thesis
    by (intro predictable_process.intro F.afp.linearly_filtered_measure_axioms predictable_process_axioms.intro
        measurable_from_subalg[OF transfer_predictable_sigma P.predictable])
qed

lemma transfer_progressive:
  assumes "progressive_process (proc_source W) G 0 J"
  shows "progressive_process (proc_source W) F 0 J"
proof -
  interpret J: progressive_process "proc_source W" G 0 J by (rule assms)
  show ?thesis
  proof (intro progressive_process.intro F.afp.filtered_measure_axioms progressive_process_axioms.intro)
    fix t :: real assume t: "0 \<le> t"
    have sF: "subalgebra (F t) (G t)" using sub[OF t] by (simp add: subalgebra_def G.space_F F.space_F)
    have i: "(\<lambda>w. w) \<in> F t \<rightarrow>\<^sub>M G t" by (rule measurable_from_subalg[OF sF measurable_ident_sets[OF refl]])
    have "(\<lambda>z. (fst z, snd z)) \<in> restrict_space borel {0..t} \<Otimes>\<^sub>M F t \<rightarrow>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M G t"
      by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd i])
    then have id: "(\<lambda>z. z) \<in> restrict_space borel {0..t} \<Otimes>\<^sub>M F t \<rightarrow>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M G t"
      by simp
    show "(\<lambda>(i, x). J i x) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
      using measurable_compose[OF id J.progressive[OF t]] by simp
  qed
qed

subsection \<open>The bracket energies\<close>

context
  fixes T :: real assumes T: "0 \<le> T"
begin

interpretation GT: brownian_horizon W G T by (intro brownian_horizon.intro G brownian_horizon_axioms.intro T)
interpretation FT: brownian_horizon W F T by (intro brownian_horizon.intro F brownian_horizon_axioms.intro T)

lemma transfer_trace: "subalgebra FT.energy.predictable_trace GT.energy.predictable_trace"
proof -
  have s: "sets G.afp.\<Sigma>\<^sub>P \<subseteq> sets F.afp.\<Sigma>\<^sub>P" and sp: "space G.afp.\<Sigma>\<^sub>P = space F.afp.\<Sigma>\<^sub>P"
    using transfer_predictable_sigma unfolding subalgebra_def by auto
  show ?thesis
    unfolding subalgebra_def sets_restrict_space space_restrict_space using s sp by auto
qed

lemma transfer_energy:
  "GT.energy.bracket_energy = restr_to_subalg FT.energy.bracket_energy GT.energy.predictable_trace"
proof -
  have sa: "subalgebra FT.energy.bracket_energy GT.energy.predictable_trace"
    using transfer_trace unfolding subalgebra_def by (simp add: FT.energy.energy_carrier_predictable)
  show ?thesis
  proof (rule measure_eqI)
    show "sets GT.energy.bracket_energy = sets (restr_to_subalg FT.energy.bracket_energy GT.energy.predictable_trace)"
      by (simp add: sets_restr_to_subalg[OF sa])
    fix Q assume "Q \<in> sets GT.energy.bracket_energy"
    then have q: "Q \<in> sets GT.energy.predictable_trace" by simp
    have qF: "Q \<in> sets FT.energy.predictable_trace"
      using q transfer_trace unfolding subalgebra_def by blast
    show "emeasure GT.energy.bracket_energy Q = emeasure (restr_to_subalg FT.energy.bracket_energy GT.energy.predictable_trace) Q"
      by (simp add: emeasure_restr_to_subalg[OF sa q] GT.brownian_energy_event[OF q] FT.brownian_energy_event[OF qF])
  qed
qed

lemma transfer_energy_subalgebra: "subalgebra FT.energy.bracket_energy GT.energy.bracket_energy"
  using transfer_trace unfolding subalgebra_def by simp

lemma transfer_L2:
  assumes "f \<in> ito_L2_space GT.energy.bracket_energy"
  shows "f \<in> ito_L2_space FT.energy.bracket_energy"
proof -
  have sa: "subalgebra FT.energy.bracket_energy GT.energy.predictable_trace"
    using transfer_trace unfolding subalgebra_def by (simp add: FT.energy.energy_carrier_predictable)
  have m: "f \<in> borel_measurable GT.energy.predictable_trace" and i: "integrable GT.energy.bracket_energy (\<lambda>x. (f x)\<^sup>2)"
    using assms unfolding ito_L2_space_iff by (simp_all add: measurable_cong_sets[OF GT.energy.sets_bracket_energy refl])
  show ?thesis unfolding ito_L2_space_iff
  proof
    show "f \<in> borel_measurable FT.energy.bracket_energy" by (rule measurable_from_subalg[OF sa m])
    show "integrable FT.energy.bracket_energy (\<lambda>x. (f x)\<^sup>2)"
      by (rule integrable_from_subalg[OF sa]) (use i in \<open>simp add: transfer_energy\<close>)
  qed
qed

lemma transfer_L2_dist:
  assumes f: "f \<in> ito_L2_space GT.energy.bracket_energy" and g: "g \<in> ito_L2_space GT.energy.bracket_energy"
  shows "ito_L2_dist FT.energy.bracket_energy f g = ito_L2_dist GT.energy.bracket_energy f g"
proof -
  have sa: "subalgebra FT.energy.bracket_energy GT.energy.predictable_trace"
    using transfer_trace unfolding subalgebra_def by (simp add: FT.energy.energy_carrier_predictable)
  have m: "(\<lambda>x. (f x - g x)\<^sup>2) \<in> borel_measurable GT.energy.predictable_trace"
    using f g unfolding ito_L2_space_iff
    by (simp add: measurable_cong_sets[OF GT.energy.sets_bracket_energy refl]) (intro borel_measurable_power borel_measurable_diff; blast)
  have "(ito_L2_dist FT.energy.bracket_energy f g)\<^sup>2 = (ito_L2_dist GT.energy.bracket_energy f g)\<^sup>2"
    unfolding ito_L2_dist_sq[OF transfer_L2[OF f] transfer_L2[OF g]] ito_L2_dist_sq[OF f g]
    by (simp add: transfer_energy integral_subalgebra2[OF sa m])
  then show ?thesis by (simp add: Norm_nonneg power2_eq_iff_nonneg)
qed

lemma transfer_AE:
  assumes "AE z in GT.energy.bracket_energy. P z"
  shows "AE z in FT.energy.bracket_energy. P z"
proof -
  have sa: "subalgebra FT.energy.bracket_energy GT.energy.predictable_trace"
    using transfer_trace unfolding subalgebra_def by (simp add: FT.energy.energy_carrier_predictable)
  show ?thesis by (rule AE_restr_to_subalg[OF sa]) (subst transfer_energy[symmetric], rule assms)
qed

lemma transfer_energy_grid:
  assumes "GT.energy.ito_energy_grid bs C"
  shows "FT.energy.ito_energy_grid bs C"
  using assms unfolding GT.energy.ito_energy_grid_def FT.energy.ito_energy_grid_def
  by (auto elim!: ito_on_cells_mono[where Q="\<lambda>s b. C b \<in> borel_measurable (F s)"] intro: transfer_measurable)

lemma transfer_terminal_approx:
  assumes H: "H \<in> ito_L2_space GT.energy.bracket_energy" and a: "GT.energy.ito_terminal_approx H Y"
  shows "FT.energy.ito_terminal_approx H Y"
proof -
  obtain bs C where Y: "Y \<in> ito_L2_space (proc_source W)" and g: "\<And>n. GT.energy.ito_energy_grid (bs n) (C n)"
    and h: "(\<lambda>n. ito_L2_dist GT.energy.bracket_energy (GT.energy.ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    and y: "(\<lambda>n. ito_L2_dist (proc_source W) (ito_grid_sum (process W) 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    using a unfolding GT.energy.ito_terminal_approx_def by blast
  have d: "ito_L2_dist FT.energy.bracket_energy (GT.energy.ito_grid_input (bs n) (C n)) H =
      ito_L2_dist GT.energy.bracket_energy (GT.energy.ito_grid_input (bs n) (C n)) H" for n
    by (rule transfer_L2_dist[OF GT.energy.ito_energy_grid_L2(1)[OF g] H])
  have h': "(\<lambda>n. ito_L2_dist FT.energy.bracket_energy (GT.energy.ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    using h by (simp only: d)
  show ?thesis
    unfolding FT.energy.ito_terminal_approx_def
    by (intro conjI Y exI[of _ bs] exI[of _ C] allI transfer_energy_grid g y h')
qed

end

lemma transfer_integral_at:
  assumes t: "0 \<le> t" and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy (proc_source W) G (\<lambda>t _. t) t)"
    and J: "J \<in> ito_horizon.ito_integral_at (proc_source W) G (process W) (\<lambda>t _. t) H t"
  shows "J \<in> ito_horizon.ito_integral_at (proc_source W) F (process W) (\<lambda>t _. t) H t"
proof -
  interpret GT: brownian_horizon W G t by (intro brownian_horizon.intro G brownian_horizon_axioms.intro t)
  interpret FT: brownian_horizon W F t by (intro brownian_horizon.intro F brownian_horizon_axioms.intro t)
  obtain H' where H': "H' \<in> ito_L2_space GT.energy.bracket_energy" "AE z in GT.energy.bracket_energy. H' z = H z"
    and a: "GT.energy.ito_terminal_approx H' J"
    using J unfolding GT.energy.ito_terminal_integral_def ito_L2_class_def by blast
  have "H' \<in> ito_L2_class FT.energy.bracket_energy H"
    unfolding ito_L2_class_def using transfer_L2[OF t H'(1)] transfer_AE[OF t H'(2)] by blast
  then show ?thesis
    unfolding FT.energy.ito_terminal_integral_def using transfer_terminal_approx[OF t H'(1) a] by blast
qed

subsection \<open>Strong solutions\<close>

lemma transfer_sde_integral_witness:
  assumes T: "0 \<le> T"
    and w: "ito_sde_integral_witness (proc_source W) G (process W) (\<lambda>t _. t) T \<sigma> Y P J"
  shows "ito_sde_integral_witness (proc_source W) F (process W) (\<lambda>t _. t) T \<sigma> Y P J"
proof -
  interpret GT: brownian_horizon W G T by (intro brownian_horizon.intro G brownian_horizon_axioms.intro T)
  interpret FT: brownian_horizon W F T by (intro brownian_horizon.intro F brownian_horizon_axioms.intro T)
  have P: "predictable_process (proc_source W) G 0 P"
    and HL: "case_prod P \<in> ito_L2_space GT.energy.bracket_energy"
    using w unfolding ito_sde_integral_witness_def by blast+
  show ?thesis
    unfolding ito_sde_integral_witness_def
  proof (intro conjI ballI)
    show "predictable_process (proc_source W) F 0 P" by (rule transfer_predictable[OF P])
    show "case_prod P \<in> ito_L2_space FT.energy.bracket_energy" by (rule transfer_L2[OF T HL])
    show "progressive_process (proc_source W) F 0 J"
      by (rule transfer_progressive) (use w in \<open>simp add: ito_sde_integral_witness_def\<close>)
    fix t assume t: "t \<in> {0..T}"
    have Ht: "case_prod P \<in> ito_L2_space (ito_horizon.bracket_energy (proc_source W) G (\<lambda>t _. t) t)"
      by (rule GT.energy.horizon_input_L2) (use t HL in auto)
    show "J t \<in> ito_horizon.ito_integral_at (proc_source W) F (process W) (\<lambda>t _. t) (case_prod P) t"
      by (rule transfer_integral_at[OF _ Ht]) (use t w in \<open>auto simp: ito_sde_integral_witness_def\<close>)
  qed (use w in \<open>unfold ito_sde_integral_witness_def; blast\<close>)+
qed

lemma transfer_strong_solution_on:
  assumes sol: "ito_strong_solution_on (proc_source W) G (process W) (\<lambda>t _. t) T \<xi> b \<sigma> Y"
  shows "ito_strong_solution_on (proc_source W) F (process W) (\<lambda>t _. t) T \<xi> b \<sigma> Y"
proof -
  have T: "0 \<le> T" using sol unfolding ito_strong_solution_on_def ito_horizon_def ito_horizon_axioms_def by blast
  interpret FT: brownian_horizon W F T by (intro brownian_horizon.intro F brownian_horizon_axioms.intro T)
  obtain P J where w: "ito_sde_integral_witness (proc_source W) G (process W) (\<lambda>t _. t) T \<sigma> Y P J"
    and eq: "AE w in proc_source W. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    using sol unfolding ito_strong_solution_on_def by blast
  have wF: "ito_sde_integral_witness (proc_source W) F (process W) (\<lambda>t _. t) T \<sigma> Y P J"
    by (rule transfer_sde_integral_witness[OF T w])
  show ?thesis
    unfolding ito_strong_solution_on_def
  proof (intro conjI exI)
    show "ito_horizon (proc_source W) F (process W) (\<lambda>t _. t) T" by (rule FT.energy.ito_horizon_axioms)
    show "\<xi> \<in> borel_measurable (F 0)"
      by (rule transfer_measurable[OF order_refl]) (use sol in \<open>simp add: ito_strong_solution_on_def\<close>)
    show "adapted_on {0..T} F Y borel"
      by (rule transfer_adapted_on) (use sol in \<open>auto simp: ito_strong_solution_on_def\<close>)
  qed (use sol wF eq in \<open>simp_all add: ito_strong_solution_on_def\<close>)
qed

theorem transfer_strong_solution:
  assumes "ito_strong_solution (proc_source W) G (process W) (\<lambda>t _. t) \<xi> b \<sigma> Y"
  shows "ito_strong_solution (proc_source W) F (process W) (\<lambda>t _. t) \<xi> b \<sigma> Y"
  using assms transfer_strong_solution_on unfolding ito_strong_solution_def by blast

end

subsection \<open>The augmented natural filtration\<close>

context relative_brownian_motion
begin

lemma natural_filtration_sets_subset: "sets (past t) \<subseteq> sets (F t)"
  unfolding natural_filtration_def sets_family_vimage_algebra
proof (rule sets.sigma_sets_subset')
  show "(\<Union>f\<in>{X i |i. i \<in> {0..t}}. {f -` A \<inter> space M |A. A \<in> sets borel}) \<subseteq> sets (F t)"
  proof safe
    fix i A assume i: "i \<in> {0..t}" and A: "A \<in> sets (borel :: real measure)"
    have "X i \<in> borel_measurable (F i)" using adaptedD[OF adapted_W] i by simp
    then have "X i -` A \<inter> space (F i) \<in> sets (F i)" using A by (rule measurable_sets)
    then show "X i -` A \<inter> space M \<in> sets (F t)" using sets_F_mono[of i t] i by (auto simp: space_F)
  qed
qed (metis sets.top space_F)

lemma natural_augment_sets_subset: "sets (ito_augment M past t) \<subseteq> sets (ito_augment M F t)"
  unfolding natural.sets_ito_augment sets_ito_augment
  by (rule sigma_sets_mono') (use natural_filtration_sets_subset in blast)

text \<open>A strong solution in the augmented natural filtration of the Brownian motion is a strong
  solution in the augmentation of any filtration for which it is a relative Brownian motion.\<close>

corollary ito_strong_solution_natural_transfer:
  assumes "ito_strong_solution M (ito_augment M past) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
  shows "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
  by (rule transfer_strong_solution[OF natural_driver.relative_brownian_motion_ito_augment
        relative_brownian_motion_ito_augment natural_augment_sets_subset assms])

end

end
