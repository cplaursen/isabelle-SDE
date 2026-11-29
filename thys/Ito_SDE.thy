theory Ito_SDE
  imports Ito_S2 Ito_Brownian
begin

section \<open>Strong solutions of stochastic differential equations\<close>

text \<open>The stochastic term uses a predictable version of the diffusion,
  agreeing simultaneously on the horizon, with finite expected bracket
  energy. Its normalized representative is progressive in the raw filtration.
  The drift needs pathwise Lebesgue integrability, not a moment condition.\<close>

definition ito_sde_integral_witness where
  "ito_sde_integral_witness M F X A T \<sigma> Y P J \<longleftrightarrow>
    predictable_process M F 0 P \<and>
    (AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)) \<and>
    case_prod P \<in> ito_L2_space (ito_horizon.bracket_energy M F A T) \<and>
    J 0 = 0 \<and> (\<forall>t\<ge>T. J t = J T) \<and> progressive_process M F 0 J \<and>
    (AE w in M. continuous_on {0..} (\<lambda>t. J t w)) \<and>
    (\<forall>t\<in>{0..T}. J t \<in> ito_horizon.ito_integral_at M F X A (case_prod P) t)"

definition ito_strong_solution_on where
  "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y \<longleftrightarrow>
    ito_horizon M F X A T \<and> \<xi> \<in> borel_measurable (F 0) \<and>
    adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
    (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
    (\<exists>P J. ito_sde_integral_witness M F X A T \<sigma> Y P J \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w =
        \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w))"

definition ito_strong_solution where
  "ito_strong_solution M F X A \<xi> b \<sigma> Y \<longleftrightarrow>
    (\<forall>T\<ge>0. ito_strong_solution_on M F X A T \<xi> b \<sigma> Y)"

lemma ito_strong_solutionD:
  assumes "ito_strong_solution M F X A \<xi> b \<sigma> Y" "0 \<le> T"
  shows "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  using assms unfolding ito_strong_solution_def by blast

context ito_horizon
begin

lemma ito_sde_integral_witnessD:
  assumes "ito_sde_integral_witness M F X A T \<sigma> Y P J"
  shows "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    "case_prod P \<in> ito_L2_space bracket_energy"
    "J 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
    "progressive_process M F 0 J" "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod P) t"
  using assms unfolding ito_sde_integral_witness_def by blast+

lemma ito_sde_integral_witness_exists:
  assumes "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    "case_prod P \<in> ito_L2_space bracket_energy"
  obtains J where "ito_sde_integral_witness M F X A T \<sigma> Y P J"
proof -
  obtain J where J: "J 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
    "progressive_process M F 0 J" "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod P) t"
    by (rule ito_integral_process_progressive_exists[OF assms(3)]) blast
  show thesis
    by (rule that[of J], unfold ito_sde_integral_witness_def,
        intro conjI assms J allI impI ballI)
qed

lemma ito_sde_integral_witness_unique:
  assumes P: "ito_sde_integral_witness M F X A T \<sigma> Y P J"
    and Q: "ito_sde_integral_witness M F X A T \<sigma> Z Q I"
    and eq: "AE w in M. \<forall>s\<in>{0..T}. \<sigma> s (Y s w) = \<sigma> s (Z s w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = I t w"
proof -
  note J = ito_sde_integral_witnessD[OF P] and I = ito_sde_integral_witnessD[OF Q]
  have [measurable]: "case_prod P \<in> borel_measurable bracket_energy" "case_prod Q \<in> borel_measurable bracket_energy"
    using J(2) I(2) by (simp_all add: ito_L2_space_iff)
  have ae: "AE z in bracket_energy. case_prod P z = case_prod Q z"
  proof (rule bracket_energy_AE_from_samples)
    show "Measurable.pred bracket_energy (\<lambda>z. case_prod P z = case_prod Q z)" by measurable
    show "AE w in M. \<forall>t\<in>{0<..T}. case_prod P (t, w) = case_prod Q (t, w)"
      using J(1) I(1) eq by eventually_elim auto
  qed
  show ?thesis
  proof (rule ito_integral_process_cong_energy_AE[OF J(2) I(2) ae J(7) I(7)])
    show "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
      using J(6) by eventually_elim (auto intro: continuous_on_subset)
    show "AE w in M. continuous_on {0..T} (\<lambda>t. I t w)"
      using I(6) by eventually_elim (auto intro: continuous_on_subset)
  qed
qed

lemma ito_strong_solution_onI:
  assumes "\<xi> \<in> borel_measurable (F 0)" "adapted_on {0..T} F Y borel"
    "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    "ito_sde_integral_witness M F X A T \<sigma> Y P J"
    "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
  shows "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  using ito_horizon_axioms assms unfolding ito_strong_solution_on_def by blast

lemma ito_strong_solution_on_initial:
  assumes "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  shows "AE w in M. Y 0 w = \<xi> w"
proof -
  obtain P J where J: "J 0 = 0" and eq:
    "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    using assms unfolding ito_strong_solution_on_def ito_sde_integral_witness_def by blast
  have t0: "0 \<in> {0..T}" using horizon_nonnegative by simp
  show ?thesis using eq
    by eventually_elim (drule bspec[OF _ t0], simp add: J zero_fun_def set_lebesgue_integral_def)
qed

lemma ito_strong_solution_on_drift_prefix:
  assumes "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
  shows "AE w in M. \<forall>t\<in>{0..T}. set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w))"
proof -
  from assms have "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    unfolding ito_strong_solution_on_def by blast
  then show ?thesis
  proof eventually_elim
    fix w assume drift: "set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    show "\<forall>t\<in>{0..T}. set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w))"
      by (intro ballI set_integrable_subset[OF drift]) auto
  qed
qed

lemma ito_strong_solution_on_cong:
  assumes Y: "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
    and Z: "adapted_on {0..T} F Z borel"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  shows "ito_strong_solution_on M F X A T \<xi> b \<sigma> Z"
proof -
  obtain P J where init: "\<xi> \<in> borel_measurable (F 0)"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and J: "ito_sde_integral_witness M F X A T \<sigma> Y P J"
    and sol: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    using Y unfolding ito_strong_solution_on_def by blast
  show ?thesis
  proof (rule ito_strong_solution_onI[OF init Z, where P=P and J=J])
    show "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
      using cont eq by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. Y t w"], auto)
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))"
      using drift eq by eventually_elim (subst set_integrable_cong[where f'="\<lambda>s. b s (Y s w)"], auto)
    have p: "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
      using J unfolding ito_sde_integral_witness_def by blast
    have p': "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Z s w)"
      using p eq by eventually_elim auto
    show "ito_sde_integral_witness M F X A T \<sigma> Z P J"
      using J p' unfolding ito_sde_integral_witness_def by blast
    show "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + J t w"
      using sol eq
    proof eventually_elim
      fix w assume sol: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
        and eq: "\<forall>t\<in>{0..T}. Y t w = Z t w"
      show "\<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + J t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(LINT s:{0<..t}|lborel. b s (Z s w)) = (LINT s:{0<..t}|lborel. b s (Y s w))"
          by (rule set_lebesgue_integral_cong) (use t eq in auto)
        then show "Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + J t w"
          using sol eq t by simp
      qed
    qed
  qed
qed

lemma ito_strong_solution_on_restrict:
  assumes Y: "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
    and S: "0 \<le> S" "S \<le> T"
  shows "ito_strong_solution_on M F X A S \<xi> b \<sigma> Y"
proof -
  interpret small: ito_horizon M F X A S by unfold_locales (rule S(1))
  have sub: "{0..S} \<subseteq> {0..T}" using S by auto
  obtain P J where init: "\<xi> \<in> borel_measurable (F 0)"
    and ad: "adapted_on {0..T} F Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and J: "ito_sde_integral_witness M F X A T \<sigma> Y P J"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    using Y unfolding ito_strong_solution_on_def by blast
  note j = ito_sde_integral_witnessD[OF J]
  have pred: "predictable_process M F 0 P" using J unfolding ito_sde_integral_witness_def by blast
  have agree: "AE w in M. \<forall>s\<in>{0..S}. P s w = \<sigma> s (Y s w)"
    using j(1) by eventually_elim (use sub in blast)
  obtain I where I: "ito_sde_integral_witness M F X A S \<sigma> Y P I"
    by (rule small.ito_sde_integral_witness_exists[where \<sigma>=\<sigma> and Y=Y,
          OF pred agree horizon_input_L2[OF S j(2)]]) blast
  note i = small.ito_sde_integral_witnessD[OF I]
  have ji: "AE w in M. \<forall>t\<in>{0..S}. J t w = I t w"
  proof (rule ito_integral_process_restrict_horizon[OF S j(2) j(7) i(7)])
    show "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
      using j(6) by eventually_elim (auto intro: continuous_on_subset)
    show "AE w in M. continuous_on {0..S} (\<lambda>t. I t w)"
      using i(6) by eventually_elim (auto intro: continuous_on_subset)
  qed
  show ?thesis
  proof (rule small.ito_strong_solution_onI[OF init adapted_on_mono[OF ad sub] _ _ I])
    show "AE w in M. continuous_on {0..S} (\<lambda>t. Y t w)"
      using cont by eventually_elim (rule continuous_on_subset[OF _ sub])
    show "AE w in M. set_integrable lborel {0<..S} (\<lambda>s. b s (Y s w))"
      using ito_strong_solution_on_drift_prefix[OF Y] by eventually_elim (use S in auto)
    show "AE w in M. \<forall>t\<in>{0..S}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + I t w"
      using eq ji by eventually_elim (use sub in auto)
  qed
qed

subsection \<open>Additive equations\<close>

lemma ito_sde_constant_drift:
  fixes a t :: real
  shows "set_integrable lborel {0<..t} (\<lambda>_. a)"
    and "0 \<le> t \<Longrightarrow> (LINT s:{0<..t}|lborel. a) = a * t"
proof -
  have sets: "{0<..t} \<in> sets lborel" by simp
  have finite: "emeasure lborel {0<..t} < \<infinity>"
    by (cases "0 \<le> t") (simp_all add: greaterThanAtMost_empty)
  show "set_integrable lborel {0<..t} (\<lambda>_. a)"
    unfolding set_integrable_def by (rule integrable_indicator[OF sets finite])
  show "(LINT s:{0<..t}|lborel. a) = a * t" if "0 \<le> t"
    using that by (simp add: set_integral_const[OF sets less_imp_neq[OF finite]] mult.commute)
qed

lemma ito_sde_additive_integral_witness:
  obtains J where "ito_sde_integral_witness M F X A T (\<lambda>_ _. c) Y (\<lambda>_ _. c) J"
    "AE w in M. \<forall>t\<in>{0..T}. J t w = c * (X t w - X 0 w)"
proof -
  let ?P = "\<lambda>(_::real) (_::'a). c::real"
  let ?bs = "if T = 0 then [] else [T]"
  let ?G = "ito_grid_sum X 0 ?bs ?P"
  have pred: "predictable_process M F 0 ?P" by (rule afp.predictable_process_const') simp
  have L2: "case_prod ?P \<in> ito_L2_space bracket_energy"
    using finite_measure.integrable_const[OF finite_bracket_energy, of "c^2"]
    by (simp add: case_prod_unfold ito_L2_space_iff)
  obtain J where J: "ito_sde_integral_witness M F X A T (\<lambda>_ _. c) Y ?P J"
    by (rule ito_sde_integral_witness_exists[OF pred _ L2, where \<sigma>="\<lambda>_ _. c" and Y=Y]) auto
  note cls = ito_sde_integral_witnessD(7)[OF J]
  have part: "ito_partition 0 T ?bs" using horizon_nonnegative by auto
  have g: "ito_energy_grid ?bs ?P"
    by (intro ito_energy_grid_bounded[OF part, where K="\<lambda>_. \<bar>c\<bar>"]) auto
  have ge: "AE z in bracket_energy. case_prod ?P z = ito_grid_input ?bs ?P z"
    by (rule AE_I2, unfold space_bracket_energy) (auto simp: case_prod_unfold split: if_splits)
  have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using ito_sde_integral_witnessD(6)[OF J] by eventually_elim (auto intro: continuous_on_subset)
  have gc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?G t w)"
    using ito_grid_sum_process(5)[OF g] by eventually_elim (auto intro: continuous_on_subset)
  have jg: "AE w in M. \<forall>t\<in>{0..T}. J t w = ?G t w"
  proof (rule ito_integral_process_cong_energy_AE[OF L2 ito_energy_grid_L2(1)[OF g] ge cls _ jc gc])
    fix t assume "t \<in> {0..T}"
    then show "?G t \<in> ito_integral_at (ito_grid_input ?bs ?P) t"
      by (intro ito_grid_sum_fixed_time_class[OF _ _ g]) auto
  qed
  have eq: "AE w in M. \<forall>t\<in>{0..T}. J t w = c * (X t w - X 0 w)"
    using jg by eventually_elim (auto simp: ito_grid_sum_constant[OF part] min.absorb1 min.absorb2)
  show thesis by (rule that[OF J eq])
qed

lemma ito_additive_strong_solution_on:
  assumes init: "\<xi> \<in> borel_measurable (F 0)"
  shows "ito_strong_solution_on M F X A T \<xi> (\<lambda>_ _. a) (\<lambda>_ _. c)
    (\<lambda>t w. \<xi> w + a * t + c * (X t w - X 0 w))"
proof -
  let ?Y = "\<lambda>t w. \<xi> w + a * t + c * (X t w - X 0 w)"
  obtain J where J: "ito_sde_integral_witness M F X A T (\<lambda>_ _. c) ?Y (\<lambda>_ _. c) J"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. J t w = c * (X t w - X 0 w)"
    by (rule ito_sde_additive_integral_witness) blast
  note X_measurable = adapted_process.adapted[OF martingale.axioms(2)[OF X_martingale]]
  show ?thesis
  proof (rule ito_strong_solution_onI[OF init _ _ _ J])
    show "adapted_on {0..T} F ?Y borel"
    unfolding adapted_on_def
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      have t0: "0 \<le> t" using t by simp
      from measurable_F_mono[OF t0 init] measurable_F_mono[OF t0 X_measurable[OF order_refl]]
        X_measurable[OF t0]
      show "?Y t \<in> borel_measurable (F t)" by measurable
    qed
    show "AE w in M. continuous_on {0..T} (\<lambda>t. ?Y t w)"
      using X_continuous
    proof eventually_elim
      fix w assume "continuous_on {0..} (\<lambda>t. X t w)"
      then have "continuous_on {0..T} (\<lambda>t. X t w)" by (rule continuous_on_subset) auto
      then show "continuous_on {0..T} (\<lambda>t. ?Y t w)" by (intro continuous_intros)
    qed
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>_. a)"
      by (rule AE_I2, rule ito_sde_constant_drift)
    show "AE w in M. \<forall>t\<in>{0..T}. ?Y t w = \<xi> w + (LINT s:{0<..t}|lborel. a) + J t w"
      using eq by eventually_elim (auto simp: ito_sde_constant_drift)
  qed
qed

lemma ito_additive_strong_solution_on_unique:
  assumes "ito_strong_solution_on M F X A T \<xi> (\<lambda>_ _. a) (\<lambda>_ _. c) Y"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + a * t + c * (X t w - X 0 w)"
proof -
  obtain P J where J: "ito_sde_integral_witness M F X A T (\<lambda>_ _. c) Y P J"
    and sol: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. a) + J t w"
    using assms unfolding ito_strong_solution_on_def by blast
  obtain I where I: "ito_sde_integral_witness M F X A T (\<lambda>_ _. c) Y (\<lambda>_ _. c) I"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. I t w = c * (X t w - X 0 w)"
    by (rule ito_sde_additive_integral_witness) blast
  have "AE w in M. \<forall>t\<in>{0..T}. J t w = I t w"
    by (rule ito_sde_integral_witness_unique[OF J I]) simp
  with sol eq show ?thesis by eventually_elim (auto simp: ito_sde_constant_drift)
qed

end

subsection \<open>Solutions on all nonnegative times\<close>

text \<open>The state is the same on every horizon; the finite-energy integral
  witnesses may depend on the horizon. No total energy bound is required.\<close>

lemma ito_strong_solution_iff_integer_horizons:
  "ito_strong_solution M F X A \<xi> b \<sigma> Y \<longleftrightarrow>
    (\<forall>n::nat. ito_strong_solution_on M F X A (real n) \<xi> b \<sigma> Y)"
proof
  assume "ito_strong_solution M F X A \<xi> b \<sigma> Y"
  then show "\<forall>n::nat. ito_strong_solution_on M F X A (real n) \<xi> b \<sigma> Y"
    by (intro allI ito_strong_solutionD) simp_all
next
  assume Y: "\<forall>n::nat. ito_strong_solution_on M F X A (real n) \<xi> b \<sigma> Y"
  show "ito_strong_solution M F X A \<xi> b \<sigma> Y"
    unfolding ito_strong_solution_def
  proof (intro allI impI)
    fix T :: real assume T: "0 \<le> T"
    obtain n :: nat where n: "T \<le> real n" using real_arch_simple by blast
    have Yn: "ito_strong_solution_on M F X A (real n) \<xi> b \<sigma> Y" using Y by blast
    have "ito_horizon M F X A (real n)" using Yn unfolding ito_strong_solution_on_def by blast
    then show "ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
      by (rule ito_horizon.ito_strong_solution_on_restrict[OF _ Yn T n])
  qed
qed

lemma ito_strong_solution_adapted:
  assumes Y: "ito_strong_solution M F X A \<xi> b \<sigma> Y"
  shows "adapted F Y borel"
  unfolding adapted_def adapted_on_def
proof (intro ballI)
  fix t :: real assume "t \<in> {0..}"
  then have t: "0 \<le> t" "t \<in> {0..t}" by simp_all
  have "adapted_on {0..t} F Y borel"
    using ito_strong_solutionD[OF Y t(1)] unfolding ito_strong_solution_on_def by blast
  then show "Y t \<in> borel_measurable (F t)" by (rule adapted_onD[OF _ t(2)])
qed

lemma ito_strong_solution_continuous:
  assumes Y: "ito_strong_solution M F X A \<xi> b \<sigma> Y"
  shows "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
proof -
  have paths: "AE w in M. continuous_on {0..real n} (\<lambda>t. Y t w)" for n :: nat
    using Y[unfolded ito_strong_solution_iff_integer_horizons, rule_format, of n]
    unfolding ito_strong_solution_on_def by blast
  have "AE w in M. \<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
    unfolding AE_all_countable by (rule allI paths)+
  then show ?thesis
  proof eventually_elim
    fix w assume path: "\<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
    show "continuous_on {0..} (\<lambda>t. Y t w)"
    proof (rule continuous_onI)
      fix t e :: real assume t: "t \<in> {0..}" and e: "0 < e"
      obtain n :: nat where "t + 1 \<le> real n" using real_arch_simple by blast
      then have n: "t < real n" by simp
      have "t \<in> {0..real n}" using t n by simp
      from continuous_onE[OF path[rule_format, of n] this e]
      obtain d where d: "0 < d" and near:
        "\<And>s. s \<in> {0..real n} \<Longrightarrow> dist s t \<le> d \<Longrightarrow> dist (Y s w) (Y t w) < e" by blast
      show "\<exists>d>0. \<forall>s\<in>{0..}. dist s t < d \<longrightarrow> dist (Y s w) (Y t w) \<le> e"
      proof (intro exI[of _ "min d (real n - t)"] conjI ballI impI)
        show "0 < min d (real n - t)" using d n by simp
        fix s assume s: "s \<in> {0..}" and dis: "dist s t < min d (real n - t)"
        have "s \<in> {0..real n}" using s dis by (auto simp: dist_real_def)
        then show "dist (Y s w) (Y t w) \<le> e" by (rule less_imp_le[OF near]) (use dis in simp)
      qed
    qed
  qed
qed

context brownian_horizon
begin

corollary brownian_additive_strong_solution_on:
  assumes "\<xi> \<in> borel_measurable (F 0)"
  shows "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_ _. a) (\<lambda>_ _. c)
    (\<lambda>t w. \<xi> w + a * t + c * (X t w - X 0 w))"
  by (rule energy.ito_additive_strong_solution_on[OF assms])

corollary brownian_additive_strong_solution_on_unique:
  assumes "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_ _. a) (\<lambda>_ _. c) Y"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + a * t + c * (X t w - X 0 w)"
  by (rule energy.ito_additive_strong_solution_on_unique[OF assms])

end

end
