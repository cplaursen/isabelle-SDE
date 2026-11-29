theory Ito_Local_SDE_Comparison
  imports Ito_Local_SDE Ito_SDE
begin

section \<open>Finite-energy and local strong solutions on a common horizon\<close>

lemma (in filtered_probability_space) martingale_imp_ito_raw_local_martingale_witness:
  assumes "martingale M F 0 Z"
  shows "ito_raw_local_martingale_witness M F Z"
  unfolding ito_raw_local_martingale_witness_def
  by (rule exI[of _ "\<lambda>(n::nat) w. top"], rule exI[of _ "\<lambda>n. Z"])
    (simp add: ito_stopping_time_const mono_def assms)

lemma (in ito_driver) ito_driver_imp_ito_local_driver:
  "ito_local_driver M F X A"
proof -
  interpret D: ito_driver M F "\<lambda>t w. X t w - X 0 w" A by (rule ito_driver_centered)
  show ?thesis unfolding ito_local_driver_def
    by (intro conjI bracket.ito_bracket_axioms X_continuous
        martingale_imp_ito_raw_local_martingale_witness D.X_martingale D.compensated_martingale)
qed

context ito_horizon
begin

lemma predictable_L2_iff_expected_path_energy_finite:
  assumes P: "predictable_process M F 0 P"
  shows "case_prod P \<in> ito_L2_space bracket_energy \<longleftrightarrow>
    (\<integral>\<^sup>+w. bracket.ito_path_energy P T w \<partial>M) < top"
proof -
  note energy = predictable_bracket_energy_square[OF P]
  have sq: "(\<lambda>z. (case_prod P z)^2) \<in> borel_measurable bracket_energy"
    using energy(1) by measurable
  show ?thesis
    by (simp add: ito_L2_space_iff integrable_iff_bounded real_norm_def energy sq)
qed

lemma predictable_expected_path_energy_cong:
  assumes P: "predictable_process M F 0 P" and Q: "predictable_process M F 0 Q"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. P s w = Q s w"
  shows "(\<integral>\<^sup>+w. bracket.ito_path_energy P T w \<partial>M) =
    (\<integral>\<^sup>+w. bracket.ito_path_energy Q T w \<partial>M)"
proof -
  note p = predictable_bracket_energy_square[OF P] and q = predictable_bracket_energy_square[OF Q]
  have [measurable]: "case_prod P \<in> borel_measurable bracket_energy"
    "case_prod Q \<in> borel_measurable bracket_energy"
    by (rule p(1), rule q(1))
  have ae: "AE z in bracket_energy. case_prod P z = case_prod Q z"
  proof (rule bracket_energy_AE_from_samples)
    show "Measurable.pred bracket_energy (\<lambda>z. case_prod P z = case_prod Q z)" by measurable
    show "AE w in M. \<forall>t\<in>{0<..T}. case_prod P (t,w) = case_prod Q (t,w)"
      using agree by eventually_elim auto
  qed
  have "(\<integral>\<^sup>+z. ennreal ((case_prod P z)^2) \<partial>bracket_energy) =
    (\<integral>\<^sup>+z. ennreal ((case_prod Q z)^2) \<partial>bracket_energy)"
    by (rule nn_integral_cong_AE) (use ae in \<open>eventually_elim; simp\<close>)
  then show ?thesis by (simp only: p(2) q(2))
qed

lemma predictable_L2_cong_on_horizon:
  assumes P: "predictable_process M F 0 P" and Q: "predictable_process M F 0 Q"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. P s w = Q s w"
  shows "case_prod P \<in> ito_L2_space bracket_energy \<longleftrightarrow> case_prod Q \<in> ito_L2_space bracket_energy"
  by (simp only: predictable_L2_iff_expected_path_energy_finite[OF P]
      predictable_L2_iff_expected_path_energy_finite[OF Q] predictable_expected_path_energy_cong[OF P Q agree])

lemma predictable_L2_imp_AE_path_energy_finite:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
  shows "AE w in M. bracket.ito_path_energy P T w < top"
proof -
  obtain k where past: "k \<in> borel_measurable (F T)"
    and eq: "AE w in M. k w = bracket.ito_path_energy P T w"
    using bracket.path_energy_past_version[OF P horizon_nonnegative] by blast
  have bound: "(\<integral>\<^sup>+w. bracket.ito_path_energy P T w \<partial>M) < top"
    using L2 by (rule predictable_L2_iff_expected_path_energy_finite[OF P, THEN iffD1])
  have "integral\<^sup>N M k \<noteq> \<infinity>" using nn_integral_cong_AE[OF eq] bound by simp
  from nn_integral_PInf_AE[OF measurable_F_imp_M[OF past] this] eq
  show ?thesis by eventually_elim (simp add: less_top)
qed

end

lemma ito_strong_solution_on_imp_local:
  assumes sol: "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  shows "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
proof -
  obtain P K where H: "ito_horizon M F X A T" and init: "\<xi> \<in> borel_measurable (F 0)"
    and ad: "adapted_on {0..T} F Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and K: "ito_sde_integral_witness M F X A T \<sigma> Y P K"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + K t w"
    using sol unfolding ito_strong_solution_on_def by blast
  interpret H: ito_horizon M F X A T by (rule H)
  note k = H.ito_sde_integral_witnessD[OF K]
  have P: "predictable_process M F 0 P" using K unfolding ito_sde_integral_witness_def by blast
  obtain L where L: "local_ito_integral_rep M F X A (ito_horizon_cut T P) L"
    using H.ito_horizon_cut_local_integral_exists[OF P k(2)] by blast
  have K_cont: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using k(6) by eventually_elim (auto intro: continuous_on_subset)
  have LK: "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
    by (rule H.ito_horizon_cut_local_integral_compare[OF P k(2) L k(7) K_cont])
  have witness: "ito_local_sde_integral_witness M F X A T \<sigma> Y P L"
    by (rule ito_local_sde_integral_witnessI[OF P _ H.predictable_L2_imp_AE_path_energy_finite[OF P k(2)] L],
        rule k(1))
  show ?thesis
  proof (rule ito_local_strong_solution_onI[OF H.ito_driver_imp_ito_local_driver H.horizon_nonnegative
        init ad cont drift witness])
    show "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + L t w"
      using eq LK by eventually_elim auto
  qed
qed

context ito_horizon
begin

lemma ito_local_strong_solution_on_imp_finite:
  assumes sol: "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
    and Q: "predictable_process M F 0 Q"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Y s w)"
    and energy: "(\<integral>\<^sup>+w. bracket.ito_path_energy Q T w \<partial>M) < top"
  shows "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
proof -
  obtain P L where init: "\<xi> \<in> borel_measurable (F 0)"
    and ad: "adapted_on {0..T} F Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and L: "ito_local_sde_integral_witness M F X A T \<sigma> Y P L"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + L t w"
    using sol by (rule ito_local_strong_solution_onE) blast
  note l = ito_local_sde_integral_witnessD[OF L]
  have PQ: "AE w in M. \<forall>s\<in>{0..T}. P s w = Q s w"
    using l(2) agree by eventually_elim auto
  have L2: "case_prod P \<in> ito_L2_space bracket_energy"
    using energy by (simp only: predictable_L2_cong_on_horizon[OF l(1) Q PQ]
        predictable_L2_iff_expected_path_energy_finite[OF Q])
  obtain K where K: "ito_sde_integral_witness M F X A T \<sigma> Y P K"
    by (rule ito_sde_integral_witness_exists[where \<sigma>=\<sigma> and Y=Y, OF l(1,2) L2]) blast
  note k = ito_sde_integral_witnessD[OF K]
  have K_cont: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using k(6) by eventually_elim (auto intro: continuous_on_subset)
  have LK: "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
    by (rule ito_horizon_cut_local_integral_compare[OF l(1) L2 l(4) k(7) K_cont])
  show ?thesis
  proof (rule ito_strong_solution_onI[OF init ad cont drift K])
    show "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + K t w"
      using eq LK by eventually_elim auto
  qed
qed

corollary ito_strong_solution_on_iff_local_finite_energy:
  "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y \<longleftrightarrow>
    ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y \<and>
    (\<exists>Q. predictable_process M F 0 Q \<and> (AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Y s w)) \<and>
      (\<integral>\<^sup>+w. bracket.ito_path_energy Q T w \<partial>M) < top)"
proof
  assume sol: "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  then obtain P K where K: "ito_sde_integral_witness M F X A T \<sigma> Y P K"
    unfolding ito_strong_solution_on_def by blast
  have P: "predictable_process M F 0 P" using K unfolding ito_sde_integral_witness_def by blast
  note k = ito_sde_integral_witnessD[OF K]
  show "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y \<and>
    (\<exists>Q. predictable_process M F 0 Q \<and> (AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Y s w)) \<and>
      (\<integral>\<^sup>+w. bracket.ito_path_energy Q T w \<partial>M) < top)"
    using ito_strong_solution_on_imp_local[OF sol] P k(1)
      predictable_L2_iff_expected_path_energy_finite[OF P, THEN iffD1, OF k(2)] by blast
qed (blast intro: ito_local_strong_solution_on_imp_finite)

end

lemma (in ito_driver) ito_strong_solution_on_iff_local_zero_horizon:
  "ito_strong_solution_on M F X A 0 \<xi> b \<sigma> Y \<longleftrightarrow>
    ito_local_strong_solution_on M F X A 0 \<xi> b \<sigma> Y"
proof (intro iffI)
  assume "ito_strong_solution_on M F X A 0 \<xi> b \<sigma> Y"
  then show "ito_local_strong_solution_on M F X A 0 \<xi> b \<sigma> Y"
    by (rule ito_strong_solution_on_imp_local)
next
  interpret Z: ito_horizon M F X A 0 by unfold_locales simp
  assume sol: "ito_local_strong_solution_on M F X A 0 \<xi> b \<sigma> Y"
  then obtain P L where "ito_local_sde_integral_witness M F X A 0 \<sigma> Y P L"
    by (rule ito_local_strong_solution_onE) blast
  note P = ito_local_sde_integral_witnessD(1,2)[OF this]
  show "ito_strong_solution_on M F X A 0 \<xi> b \<sigma> Y"
    by (rule Z.ito_local_strong_solution_on_imp_finite[OF sol P]) (simp add: bracket.ito_path_energy_zero)
qed

end
