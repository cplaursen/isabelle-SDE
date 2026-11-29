theory Ito_Local_SDE
  imports Ito_Local_Bridge
begin

section \<open>Strong solutions with locally finite path energy\<close>

text \<open>Each stopped process has a true martingale version. The centered driver
  and its compensated square may use different raw stopping sequences.\<close>

definition ito_raw_local_martingale_witness where
  "ito_raw_local_martingale_witness M F (Z :: real \<Rightarrow> 'a \<Rightarrow> real) \<longleftrightarrow>
    (\<exists>\<rho> U. (\<forall>n::nat. ito_stopping_time M F (\<rho> n)) \<and>
      (\<forall>w. mono (\<lambda>n. \<rho> n w)) \<and>
      (AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w) \<and>
      (\<forall>n. martingale M F 0 (U n)) \<and>
      (\<forall>n. AE w in M. \<forall>t\<ge>0. U n t w = Z (ito_stop (\<rho> n) t w) w))"

lemma ito_raw_local_martingale_witnessE:
  assumes "ito_raw_local_martingale_witness M F Z"
  obtains \<rho> U where
    "\<And>n::nat. ito_stopping_time M F (\<rho> n)" "\<And>w. mono (\<lambda>n. \<rho> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
    "\<And>n. martingale M F 0 (U n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U n t w = Z (ito_stop (\<rho> n) t w) w"
  using assms unfolding ito_raw_local_martingale_witness_def by blast

definition ito_local_driver where
  "ito_local_driver M F X A \<longleftrightarrow>
    ito_bracket M F A \<and> (AE w in M. continuous_on {0..} (\<lambda>t. X t w)) \<and>
    ito_raw_local_martingale_witness M F (\<lambda>t w. X t w - X 0 w) \<and>
    ito_raw_local_martingale_witness M F (\<lambda>t w. (X t w - X 0 w)^2 - A t w)"

text \<open>The diffusion version agrees also at time zero; only the input to the
  integral is cut to the interval \<open>{0<..T}\<close>.\<close>

definition ito_local_sde_integral_witness where
  "ito_local_sde_integral_witness M F X A T \<sigma> Y P J \<longleftrightarrow>
    predictable_process M F 0 P \<and>
    (AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)) \<and>
    (AE w in M. ito_bracket.ito_path_energy M A P T w < top) \<and>
    local_ito_integral_rep M F X A (ito_horizon_cut T P) J"

lemma ito_local_sde_integral_witnessI:
  assumes "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    "AE w in M. ito_bracket.ito_path_energy M A P T w < top"
    "local_ito_integral_rep M F X A (ito_horizon_cut T P) J"
  shows "ito_local_sde_integral_witness M F X A T \<sigma> Y P J"
  using assms unfolding ito_local_sde_integral_witness_def by blast

lemma ito_local_sde_integral_witnessD:
  assumes "ito_local_sde_integral_witness M F X A T \<sigma> Y P J"
  shows "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    "AE w in M. ito_bracket.ito_path_energy M A P T w < top"
    "local_ito_integral_rep M F X A (ito_horizon_cut T P) J"
  using assms unfolding ito_local_sde_integral_witness_def by blast+

lemma ito_local_sde_integral_witness_exists:
  assumes driver: "ito_local_driver M F X A" and T: "0 \<le> T"
    and P: "predictable_process M F 0 P"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    and fin: "AE w in M. ito_bracket.ito_path_energy M A P T w < top"
  obtains J where "ito_local_sde_integral_witness M F X A T \<sigma> Y P J"
proof -
  let ?D = "\<lambda>t w. X t w - X 0 w"
  let ?C = "\<lambda>t w. (?D t w)^2 - A t w"
  from driver have bracket: "ito_bracket M F A"
    and Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and centered: "ito_raw_local_martingale_witness M F ?D"
    and compensated: "ito_raw_local_martingale_witness M F ?C"
    unfolding ito_local_driver_def by blast+
  interpret B: ito_bracket M F A by (rule bracket)
  obtain \<rho> U where D: "\<And>n::nat. ito_stopping_time M F (\<rho> n)" "\<And>w. mono (\<lambda>n. \<rho> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "\<And>n. martingale M F 0 (U n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U n t w = ?D (ito_stop (\<rho> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF centered]) blast
  obtain \<tau> V where C: "\<And>n::nat. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w" "\<And>n. martingale M F 0 (V n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. V n t w = ?C (ito_stop (\<tau> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF compensated]) blast
  let ?Q = "ito_horizon_cut T P"
  have cut_pred: "predictable_process M F 0 ?Q"
    by (rule B.predictable_ito_horizon_cut[OF P])
  have cut_fin: "AE w in M. B.ito_path_energy ?Q (real (Suc n)) w < top" for n
    using B.ito_horizon_cut_path_energy_finite[OF P T fin] by eventually_elim simp
  obtain J where "local_ito_integral_rep M F X A ?Q J"
    using B.local_ito_integral_rep_exists[OF Xc D(1) C(1) D(2) C(2) D(3) C(3)
        D(4) C(4) D(5) C(5) cut_pred cut_fin] by blast
  then show thesis by (intro that[of J] ito_local_sde_integral_witnessI P agree fin)
qed

definition ito_local_strong_solution_on where
  "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y \<longleftrightarrow>
    ito_local_driver M F X A \<and> 0 \<le> T \<and> \<xi> \<in> borel_measurable (F 0) \<and>
    adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
    (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
    (\<exists>P J. ito_local_sde_integral_witness M F X A T \<sigma> Y P J \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w =
        \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w))"

definition ito_local_strong_solution where
  "ito_local_strong_solution M F X A \<xi> b \<sigma> Y \<longleftrightarrow>
    (\<forall>T\<ge>0. ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y)"

lemma ito_local_strong_solution_onI:
  assumes "ito_local_driver M F X A" "0 \<le> T"
    "\<xi> \<in> borel_measurable (F 0)" "adapted_on {0..T} F Y borel"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    "ito_local_sde_integral_witness M F X A T \<sigma> Y P J"
    "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
  shows "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  using assms unfolding ito_local_strong_solution_on_def by blast

lemma ito_local_strong_solution_onE:
  assumes "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  obtains P J where "ito_local_driver M F X A" "0 \<le> T"
    "\<xi> \<in> borel_measurable (F 0)" "adapted_on {0..T} F Y borel"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    "ito_local_sde_integral_witness M F X A T \<sigma> Y P J"
    "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
  using assms unfolding ito_local_strong_solution_on_def by blast

lemma ito_local_strong_solutionI:
  assumes "\<And>T. 0 \<le> T \<Longrightarrow> ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  shows "ito_local_strong_solution M F X A \<xi> b \<sigma> Y"
  using assms unfolding ito_local_strong_solution_def by blast

lemma ito_local_strong_solutionD:
  assumes "ito_local_strong_solution M F X A \<xi> b \<sigma> Y" "0 \<le> T"
  shows "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  using assms unfolding ito_local_strong_solution_def by blast

lemma ito_local_strong_solution_on_initial:
  assumes sol: "ito_local_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  shows "AE w in M. Y 0 w = \<xi> w"
proof -
  obtain P J where T: "0 \<le> T" and J: "ito_local_sde_integral_witness M F X A T \<sigma> Y P J"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    using sol by (rule ito_local_strong_solution_onE) blast
  have J0: "J 0 = 0"
    using ito_local_sde_integral_witnessD(4)[OF J] unfolding local_ito_integral_rep_def by blast
  have t0: "0 \<in> {0..T}" using T by simp
  show ?thesis using eq
    by eventually_elim (drule bspec[OF _ t0], simp add: J0 zero_fun_def set_lebesgue_integral_def)
qed

end
