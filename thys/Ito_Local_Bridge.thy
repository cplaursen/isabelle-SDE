theory Ito_Local_Bridge
  imports Ito_Localization
begin

section \<open>Deterministic horizon cutoff\<close>

definition ito_horizon_cut :: "real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  where "ito_horizon_cut T P s w = (if s \<in> {0<..T} then P s w else 0)"

context filtered_probability_space
begin

lemma predictable_ito_horizon_cut:
  assumes P: "predictable_process M F 0 P"
  shows "predictable_process M F 0 (ito_horizon_cut T P)"
proof -
  let ?C = "{z. fst z \<in> {0<..T}}"
  have rect: "{0<..T} \<times> space M \<in> sets afp.\<Sigma>\<^sub>P"
  proof (cases "0 < T")
    case True
    have "space M \<in> sets (F 0)" using sets.top[of "F 0"] by (simp add: space_F)
    with True show ?thesis unfolding afp_predictable_sigma_sets
      by (intro sigma_sets.Basic) blast
  qed simp
  have "?C \<inter> space afp.\<Sigma>\<^sub>P = {0<..T} \<times> space M" by auto
  then have "?C \<inter> space afp.\<Sigma>\<^sub>P \<in> sets afp.\<Sigma>\<^sub>P" using rect by simp
  then have measurable_cut: "(\<lambda>z. if z \<in> ?C then case_prod P z else 0) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    by (intro measurable_If_set predictable_process.predictable[OF P]) simp_all
  have cut: "case_prod (ito_horizon_cut T P) = (\<lambda>z. if z \<in> ?C then case_prod P z else 0)"
    by (rule ext) (simp only: case_prod_beta ito_horizon_cut_def mem_Collect_eq)
  show ?thesis by unfold_locales (simp only: cut measurable_cut)
qed

end

context ito_horizon
begin

lemma ito_horizon_cut_bracket_energy_AE:
  assumes u: "u \<in> {0..T}"
  shows "AE z in ito_horizon.bracket_energy M F A u. case_prod (ito_horizon_cut T P) z = case_prod P z"
proof -
  interpret U: ito_horizon M F X A u by unfold_locales (use u in simp)
  show ?thesis by (rule AE_I2) (use u in \<open>auto simp: ito_horizon_cut_def case_prod_unfold\<close>)
qed

end

context ito_bracket
begin

lemma ito_path_energy_horizon_cut:
  assumes P: "predictable_process M F 0 P" and T: "0 \<le> T" and u: "0 \<le> u" and w: "w \<in> space M"
  shows "ito_path_energy (ito_horizon_cut T P) u w = ito_path_energy P (min u T) w"
proof -
  let ?v = "min u T"
  have v: "0 \<le> ?v" "?v \<le> u" using T u by simp_all
  interpret U: ito_bracket_prefix M F A u
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro u)
  interpret S: ito_bracket_prefix M F A "?v"
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro v(1))
  let ?g = "\<lambda>s. ennreal ((P (max 0 (min u s)) w)^2)"
  have g: "?g \<in> borel_measurable (U.bracket_kernel w)"
    by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
      (use predictable_clamped_slice[OF P u w] in \<open>simp cong: measurable_cong_sets\<close>)
  have ind: "(indicator {..?v} :: real \<Rightarrow> ennreal) \<in> borel_measurable (U.bracket_kernel w)"
    by measurable
  have "ito_path_energy P ?v w = (\<integral>\<^sup>+s. ?g s \<partial>S.bracket_kernel w)"
    unfolding ito_path_energy_def
    by (rule nn_integral_cong_AE) (use S.AE_bracket_kernel_horizon in
        \<open>eventually_elim; auto simp: min.absorb2 max.absorb2\<close>)
  also have "\<dots> = (\<integral>\<^sup>+s. indicator {..?v} s * ?g s \<partial>U.bracket_kernel w)"
    unfolding U.bracket_kernel_restrict_prefix[OF v] by (rule nn_integral_density[OF ind g])
  also have "\<dots> = ito_path_energy (ito_horizon_cut T P) u w"
    unfolding ito_path_energy_def
    by (rule nn_integral_cong_AE) (use U.AE_bracket_kernel_horizon in
        \<open>eventually_elim; auto simp: ito_horizon_cut_def indicator_def min.absorb2 max.absorb2\<close>)
  finally show ?thesis by (rule sym)
qed

lemma ito_horizon_cut_path_energy_finite:
  assumes P: "predictable_process M F 0 P" and T: "0 \<le> T"
    and fin: "AE w in M. ito_path_energy P T w < top"
  shows "AE w in M. \<forall>u\<ge>0. ito_path_energy (ito_horizon_cut T P) u w < top"
  using fin AE_space
proof eventually_elim
  fix w assume fin: "ito_path_energy P T w < top" and w: "w \<in> space M"
  show "\<forall>u\<ge>0. ito_path_energy (ito_horizon_cut T P) u w < top"
  proof (intro allI impI)
    fix u :: real assume u: "0 \<le> u"
    have "min u T \<in> {0..T}" using T u by simp
    then show "ito_path_energy (ito_horizon_cut T P) u w < top"
      unfolding ito_path_energy_horizon_cut[OF P T u w] by (rule path_energy_prefix_regular(1)[OF P T w fin])
  qed
qed

end

context ito_horizon
begin

lemma ito_horizon_cut_bracket_energy_square:
  assumes P: "predictable_process M F 0 P" and u: "0 \<le> u"
  shows "(\<integral>\<^sup>+z. ennreal ((case_prod (ito_horizon_cut T P) z)^2) \<partial>ito_horizon.bracket_energy M F A u) =
    (\<integral>\<^sup>+z. ennreal ((case_prod P z)^2) \<partial>ito_horizon.bracket_energy M F A (min u T))"
proof -
  interpret U: ito_horizon M F X A u by unfold_locales (rule u)
  interpret V: ito_horizon M F X A "min u T" by unfold_locales (simp add: u horizon_nonnegative)
  let ?Q = "ito_horizon_cut T P"
  have "(\<integral>\<^sup>+z. ennreal ((case_prod ?Q z)^2) \<partial>U.bracket_energy) =
    (\<integral>\<^sup>+w. bracket.ito_path_energy ?Q u w \<partial>M)"
    by (rule U.predictable_bracket_energy_square(2)[OF predictable_ito_horizon_cut[OF P]])
  also have "\<dots> = (\<integral>\<^sup>+w. bracket.ito_path_energy P (min u T) w \<partial>M)"
    by (rule nn_integral_cong_AE, rule AE_I2, rule bracket.ito_path_energy_horizon_cut[OF P horizon_nonnegative u])
  also have "\<dots> = (\<integral>\<^sup>+z. ennreal ((case_prod P z)^2) \<partial>V.bracket_energy)"
    by (rule V.predictable_bracket_energy_square(2)[OF P, symmetric])
  finally show ?thesis .
qed

lemma ito_horizon_cut_L2:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy" and u: "0 \<le> u"
  shows "case_prod (ito_horizon_cut T P) \<in> ito_L2_space (ito_horizon.bracket_energy M F A u)"
proof -
  interpret U: ito_horizon M F X A u by unfold_locales (rule u)
  let ?Q = "ito_horizon_cut T P"
  let ?V = "ito_horizon.bracket_energy M F A (min u T)"
  have "case_prod P \<in> ito_L2_space ?V"
    by (rule horizon_input_L2[OF _ _ L2]) (simp_all add: u horizon_nonnegative)
  then have "(\<integral>\<^sup>+z. ennreal ((case_prod P z)^2) \<partial>?V) < top"
    by (simp add: ito_L2_space_iff integrable_iff_bounded real_norm_def)
  then have fin: "(\<integral>\<^sup>+z. ennreal ((case_prod ?Q z)^2) \<partial>U.bracket_energy) < top"
    unfolding ito_horizon_cut_bracket_energy_square[OF P u] .
  have m: "case_prod ?Q \<in> borel_measurable U.bracket_energy"
    by (rule U.predictable_bracket_energy_square(1)[OF predictable_ito_horizon_cut[OF P]])
  have "integrable U.bracket_energy (\<lambda>z. (case_prod ?Q z)^2)"
    unfolding integrable_iff_bounded using m fin by (simp add: real_norm_def)
  then show ?thesis using m by (simp add: ito_L2_space_iff)
qed

end

lemma ito_horizon_cut_zero [simp]: "ito_horizon_cut 0 P s w = 0"
  by (simp add: ito_horizon_cut_def)

lemma (in ito_bracket) ito_path_energy_horizon_cut_zero [simp]:
  "ito_path_energy (ito_horizon_cut 0 P) u w = 0"
  by (simp add: ito_path_energy_def)

section \<open>Comparison with the finite-energy integral\<close>

context ito_driver
begin

lemma ito_driver_centered:
  "ito_driver M F (\<lambda>t w. X t w - X 0 w) A"
proof -
  let ?D = "\<lambda>t w. X t w - X 0 w"
  let ?V = "\<lambda>t w. X 0 w * X t w"
  interpret X: martingale M F 0 X by (rule X_martingale)
  have zero: "0 \<le> (0::real)" by simp
  have Vi: "integrable M (?V t)" if "0 \<le> t" for t
    by (rule integrable_real_product_of_squares[OF X.random_variable[OF zero] X.random_variable[OF that]
          X_square_integrable[OF zero] X_square_integrable[OF that]])
  have V: "martingale M F 0 ?V"
  proof (rule afp.martingale_of_set_integral_eq[OF _ Vi])
    show "adapted_process M F 0 ?V"
      unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
      by (intro ballI borel_measurable_times X.adapted measurable_F_mono[OF _ X.adapted[OF zero]]) simp_all
    fix E s t assume s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    have EM: "E \<in> sets M" using E subalgebra_F[of s] by (auto simp: subalgebra_def)
    let ?h = "\<lambda>w. indicator E w * X 0 w"
    have h: "?h \<in> borel_measurable (F s)"
      by (intro borel_measurable_times borel_measurable_indicator E measurable_F_mono[OF s X.adapted[OF zero]])
    have seti: "set_integrable M E (?V r)" if "0 \<le> r" for r
      unfolding set_integrable_def by (rule integrable_mult_indicator[OF EM Vi[OF that]])
    have diff: "?h w * (X t w - X s w) = indicator E w *\<^sub>R (?V t w - ?V s w)" for w
      by (simp add: algebra_simps)
    have "integrable M (\<lambda>w. ?h w * (X t w - X s w))"
      unfolding diff using set_integral_diff(1)[OF seti[OF t] seti[OF s]] by (simp only: set_integrable_def)
    from weighted_increment_zero(2)[OF s st h this] show
      "set_lebesgue_integral M E (?V s) = set_lebesgue_integral M E (?V t)"
      unfolding diff using set_integral_diff(2)[OF seti[OF t] seti[OF s]]
      by (simp add: set_lebesgue_integral_def)
  qed
  have sq0: "martingale M F 0 (\<lambda>_ w. (X 0 w)^2)"
    by (intro afp.martingale_const_fun X_square_integrable zero borel_measurable_power X.adapted)
  have double: "martingale M F 0 (\<lambda>t w. 2 * ?V t w)"
    using martingale.scaleR_const[OF V, of 2] by (simp only: real_scaleR_def)
  have id: "((X t w)^2 - A t w) - 2 * ?V t w + (X 0 w)^2 = (?D t w)^2 - A t w" for t w
    by (simp add: power2_eq_square algebra_simps)
  have comp: "martingale M F 0 (\<lambda>t w. (?D t w)^2 - A t w)"
    using martingale.add[OF martingale.diff[OF compensated_martingale double] sq0]
    by (simp only: id)
  have cont: "AE w in M. continuous_on {0..} (\<lambda>t. ?D t w)"
    using X_continuous by eventually_elim (intro continuous_intros)
  show ?thesis
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro
        martingale_centered[OF X_martingale] integrable_squared_increment[OF zero]
        cont A_predictable A_paths A_integrable comp)
qed

end

lemma ito_grid_sum_subtract_constant:
  "ito_grid_sum (\<lambda>r w. X r w - Z w) a bs C u w = ito_grid_sum X a bs C u w"
  by (induction bs arbitrary: a) simp_all

context ito_horizon
begin

lemma ito_terminal_integral_centered:
  assumes h: "h \<in> ito_L2_space bracket_energy"
  shows "ito_horizon.ito_terminal_integral M F (\<lambda>t w. X t w - X 0 w) A T (ito_L2_class bracket_energy h) =
    ito_terminal_integral (ito_L2_class bracket_energy h)"
proof -
  let ?D = "\<lambda>t w. X t w - X 0 w"
  interpret D: ito_horizon M F ?D A T
    by (intro ito_horizon.intro[OF ito_driver_centered] ito_horizon_axioms.intro horizon_nonnegative)
  have sums: "ito_grid_sum ?D 0 bs C T = ito_grid_sum X 0 bs C T" for bs C
    by (rule ext, rule ito_grid_sum_subtract_constant)
  obtain Y where Y: "ito_terminal_approx h Y" using ito_terminal_approx_exists[OF h] by blast
  have "D.ito_terminal_approx h Y"
    using Y by (simp only: D.ito_terminal_approx_def ito_terminal_approx_def sums)
  from D.ito_terminal_integral_class[OF h this] ito_terminal_integral_class[OF h Y]
  show ?thesis by simp
qed

lemma ito_horizon_cut_local_stages:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
  shows "local_ito_integral_stages M F X A (ito_horizon_cut T P)
    (\<lambda>(i::nat) w. (top::ennreal)) (\<lambda>i t w. X t w - X 0 w) (\<lambda>i. A)"
  unfolding local_ito_integral_stages_def
  by (simp add: ito_stopping_time_const ito_driver_centered ito_horizon_cut_L2[OF P L2])

lemma ito_horizon_cut_local_integral_exists:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
  shows "\<exists>L. local_ito_integral_rep M F X A (ito_horizon_cut T P) L"
  by (rule bracket.local_ito_integral_rep_from_stages[OF ito_horizon_cut_local_stages[OF P L2]]) blast

lemma ito_horizon_cut_integral_at_centered:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
    and t: "t \<in> {0..T}"
  shows "ito_horizon.ito_integral_at M F (\<lambda>r w. X r w - X 0 w) A (case_prod (ito_horizon_cut T P)) t =
    ito_integral_at (case_prod P) t"
proof -
  have t0: "0 \<le> t" and tT: "t \<le> T" using t by auto
  interpret U: ito_horizon M F X A t by unfold_locales (rule t0)
  let ?q = "case_prod (ito_horizon_cut T P)"
  have q: "?q \<in> ito_L2_space U.bracket_energy" by (rule ito_horizon_cut_L2[OF P L2 t0])
  have cls: "ito_L2_class U.bracket_energy ?q = ito_L2_class U.bracket_energy (case_prod P)"
    using ito_L2_class_eq_iff[OF q horizon_input_L2[OF t0 tT L2]] ito_horizon_cut_bracket_energy_AE[OF t]
    by blast
  show ?thesis using U.ito_terminal_integral_centered[OF q] by (simp only: cls)
qed

lemma ito_horizon_cut_local_integral_compare:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
    and L: "local_ito_integral_rep M F X A (ito_horizon_cut T P) L"
    and K: "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod P) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
proof -
  let ?D = "\<lambda>t w. X t w - X 0 w"
  let ?Q = "ito_horizon_cut T P"
  have slice: "K t \<in> ito_horizon.ito_integral_at M F ?D A (case_prod ?Q) t" if "t \<in> {0..T}" for t
    by (unfold ito_horizon_cut_integral_at_centered[OF P L2 that], rule K(1)[OF that])
  have "AE w in M. \<forall>t\<in>{0..T}. L (ito_stop (\<lambda>_. top) t w) w = K t w"
    by (rule bracket.local_ito_integral_rep_stopped_horizon[where i=0,
          OF L ito_horizon_cut_local_stages[OF P L2] horizon_nonnegative slice K(2)])
  then show ?thesis by eventually_elim simp
qed

lemma ito_horizon_cut_local_integral_normalized:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
  obtains K where "K 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> K u = K T"
    "progressive_process M F 0 K" "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod P) t"
    "\<And>L. local_ito_integral_rep M F X A (ito_horizon_cut T P) L \<Longrightarrow>
      AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
proof -
  obtain K where K: "K 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> K u = K T"
    "progressive_process M F 0 K" "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod P) t"
    by (rule ito_integral_process_progressive_exists[OF L2]) blast
  have c: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using K(4) by eventually_elim (auto intro: continuous_on_subset)
  show thesis by (rule that[OF K ito_horizon_cut_local_integral_compare[OF P L2 _ K(5) c]])
qed

end

section \<open>Comparison up to a stopping time\<close>

context ito_horizon
begin

lemma ito_integral_process_input_cutoff:
  assumes a: "ito_stopping_time M F a" and h: "h \<in> ito_L2_space bracket_energy"
    and Y: "progressive_process M F 0 Y" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at h t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and V: "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> ito_integral_at (ito_cutoff M a h) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. V t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. V t w = Y (ito_stop a t w) w"
proof -
  obtain U B where D: "ito_driver M F U B" and eq: "AE w in M. \<forall>t\<ge>0.
    U t w = X (ito_stop a t w) w \<and> B t w = A (ito_stop a t w) w"
    by (rule ito_stopped_driver[OF a]) blast
  interpret D: ito_horizon M F U B T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  have L2: "h \<in> ito_L2_space D.bracket_energy"
    by (rule stopped_bracket_energy_L2[OF a D _ h]) (use eq in \<open>eventually_elim, blast\<close>)
  obtain Z where Z: "adapted F Z borel" "\<And>t. T \<le> t \<Longrightarrow> Z t = Z T"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> D.ito_integral_at h t"
    "AE w in M. continuous_on {0..} (\<lambda>t. Z t w)"
    by (rule D.ito_integral_process_exists[OF L2]) blast
  have c: "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
    using Z(4) by eventually_elim (auto intro: continuous_on_subset)
  have "AE w in M. \<forall>t\<in>{0..T}. Z t w = V t w"
    by (rule ito_integral_process_cutoff[OF a D eq L2 V(1) Z(3) V(2) c])
  moreover have "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y (ito_stop a t w) w"
    by (rule ito_integral_process_stopped[OF a D eq h L2 Y Z(1-3) c])
  ultimately show ?thesis by eventually_elim auto
qed

end

context ito_bracket
begin

lemma local_ito_integral_stages_cutoff:
  assumes st: "local_ito_integral_stages M F X A H b U B" and a: "ito_stopping_time M F a"
  shows "local_ito_integral_stages M F X A (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)) b U B"
proof -
  let ?C = "\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)"
  have cut: "case_prod ?C = ito_cutoff M a (case_prod H)"
    by (rule ext) (simp add: case_prod_unfold)
  have L2: "case_prod ?C \<in> ito_L2_space (ito_horizon.bracket_energy M F (B i) u)"
    if "0 \<le> u" for i u
  proof -
    note stage = local_ito_integral_stagesD[OF st]
    interpret I: ito_horizon M F "U i" "B i" u
      by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro that)
    show ?thesis unfolding cut by (rule I.ito_cutoff_L2[OF a stage(6)[OF that]])
  qed
  show ?thesis using st L2 unfolding local_ito_integral_stages_def by blast
qed

lemma local_ito_integral_rep_cutoff_exists:
  assumes J: "local_ito_integral_rep M F X A H J" and a: "ito_stopping_time M F a"
  shows "\<exists>V. local_ito_integral_rep M F X A (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)) V"
proof -
  obtain b U B where st: "local_ito_integral_stages M F X A H b U B"
    using J unfolding local_ito_integral_rep_def by blast
  show ?thesis
    by (rule local_ito_integral_rep_from_stages[OF local_ito_integral_stages_cutoff[OF st a]]) blast
qed

lemma local_ito_integral_rep_cutoff:
  assumes J: "local_ito_integral_rep M F X A H J" and a: "ito_stopping_time M F a"
    and V: "local_ito_integral_rep M F X A (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)) V"
    and T: "0 \<le> T"
  shows "AE w in M. \<forall>t\<in>{0..T}. V t w = J (ito_stop a t w) w"
proof -
  let ?h = "case_prod H" and ?C = "\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)"
  have cut: "case_prod ?C = ito_cutoff M a ?h" by (rule ext) (simp add: case_prod_unfold)
  obtain b U B where st: "local_ito_integral_stages M F X A H b U B"
    using J unfolding local_ito_integral_rep_def by blast
  note stage = local_ito_integral_stagesD[OF st]
  note stC = local_ito_integral_stages_cutoff[OF st a]
  have cap: "ito_stop a t w \<in> {0..T}" if "t \<in> {0..T}" for t w
    using that ito_stop_le[of t a w] by auto
  have stopped: "AE w in M. \<forall>t\<in>{0..T}. V (ito_stop (b i) t w) w =
    J (ito_stop (b i) (ito_stop a t w) w) w" for i
  proof -
    interpret I: ito_horizon M F "U i" "B i" T
      by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro T)
    have h: "?h \<in> ito_L2_space I.bracket_energy" by (rule stage(6)[OF T])
    obtain Y where Y: "progressive_process M F 0 Y" "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> I.ito_integral_at ?h t"
      "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
      by (rule I.ito_integral_process_progressive_exists[OF h]) blast
    obtain W where W: "\<And>t. t \<in> {0..T} \<Longrightarrow> W t \<in> I.ito_integral_at (case_prod ?C) t"
      "AE w in M. continuous_on {0..} (\<lambda>t. W t w)"
      by (rule I.ito_integral_process_progressive_exists[OF local_ito_integral_stagesD(6)[OF stC T]]) blast
    have Yc: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
      and Wc: "AE w in M. continuous_on {0..T} (\<lambda>t. W t w)"
      using Y(4) W(2) by (eventually_elim; auto intro: continuous_on_subset)+
    have je: "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop (b i) t w) w = Y t w"
      by (rule local_ito_integral_rep_stopped_horizon[OF J st T Y(3) Yc])
    have ve: "AE w in M. \<forall>t\<in>{0..T}. V (ito_stop (b i) t w) w = W t w"
      by (rule local_ito_integral_rep_stopped_horizon[OF V stC T W(1) Wc])
    have we: "AE w in M. \<forall>t\<in>{0..T}. W t w = Y (ito_stop a t w) w"
      by (rule I.ito_integral_process_input_cutoff[OF a h Y(1-3) Yc W(1)[unfolded cut] Wc])
    show ?thesis using je ve we by eventually_elim (metis cap)
  qed
  have all: "AE w in M. \<forall>i. \<forall>t\<in>{0..T}. V (ito_stop (b i) t w) w =
    J (ito_stop (b i) (ito_stop a t w) w) w"
    unfolding AE_all_countable by (intro allI stopped)
  show ?thesis using all stage(3)
  proof eventually_elim
    fix w assume eq: "\<forall>i. \<forall>t\<in>{0..T}. V (ito_stop (b i) t w) w =
      J (ito_stop (b i) (ito_stop a t w) w) w"
      and ex: "\<forall>u\<ge>0. \<exists>i. ennreal u < b i w"
    obtain i where i: "ennreal T < b i w" using ex T by blast
    have id: "ito_stop (b i) u w = u" if "u \<in> {0..T}" for u
    proof (rule ito_stop_unreached)
      show "0 \<le> u" using that by simp
      show "ennreal u \<le> b i w"
        by (rule order_trans[OF ennreal_leI less_imp_le[OF i]]) (use that in simp)
    qed
    show "\<forall>t\<in>{0..T}. V t w = J (ito_stop a t w) w"
    proof
      fix t assume t: "t \<in> {0..T}"
      show "V t w = J (ito_stop a t w) w"
        using eq[rule_format, OF t, of i] by (simp only: id[OF t] id[OF cap[OF t]])
    qed
  qed
qed

lemma local_ito_integral_rep_input_cong:
  assumes P: "predictable_process M F 0 P" and Q: "predictable_process M F 0 Q"
    and agree: "AE w in M. \<forall>s>0. P s w = Q s w"
    and V: "local_ito_integral_rep M F X A P V"
  shows "local_ito_integral_rep M F X A Q V"
proof -
  obtain b U B where st: "local_ito_integral_stages M F X A P b U B" and v:
    "\<And>i u. 0 \<le> u \<Longrightarrow> (\<lambda>w. V (ito_stop (b i) u w) w)
      \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod P) u"
    using V unfolding local_ito_integral_rep_def by blast
  note stage = local_ito_integral_stagesD[OF st]
  have beq: "AE w in M. \<forall>u\<ge>0. B i u w = A (ito_stop (b i) u w) w" for i
    using stage(5) by eventually_elim blast
  have L2: "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M F (B i) u)"
    and eq: "ito_horizon.ito_integral_at M F (U i) (B i) (case_prod P) u =
      ito_horizon.ito_integral_at M F (U i) (B i) (case_prod Q) u" if u: "0 \<le> u" for i u
  proof -
    interpret U: ito_bracket_prefix M F A u
      by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro u)
    have ag: "AE w in M. \<forall>s\<in>{0<..ito_stop (b i) u w}. P s w = Q s w"
      using agree by eventually_elim auto
    note cong = U.stopped_bracket_support_integral_cong[OF stage(4) beq P Q ag stage(6)[OF u]]
    show "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M F (B i) u)" by (rule cong(1))
    show "ito_horizon.ito_integral_at M F (U i) (B i) (case_prod P) u =
      ito_horizon.ito_integral_at M F (U i) (B i) (case_prod Q) u"
      by (rule cong(2)) (use u in simp)
  qed
  have stQ: "local_ito_integral_stages M F X A Q b U B"
    using st L2 unfolding local_ito_integral_stages_def by blast
  have vQ: "(\<lambda>w. V (ito_stop (b i) u w) w) \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod Q) u"
    if "0 \<le> u" for i u using v[OF that, of i] by (simp only: eq[OF that])
  show ?thesis using V stQ vQ unfolding local_ito_integral_rep_def by blast
qed

lemma local_ito_integral_rep_compare_stop:
  assumes J: "local_ito_integral_rep M F X A H J" and K: "local_ito_integral_rep M F X A G K"
    and H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and T: "0 \<le> T" and a: "ito_stopping_time M F a"
    and agree: "AE w in M. \<forall>s\<in>{0<..ito_stop a T w}. H s w = G s w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop a t w) w = K (ito_stop a t w) w"
proof -
  let ?d = "\<lambda>w. min (a w) (ennreal T)"
  let ?C = "\<lambda>P s w. ito_cutoff M ?d (case_prod P) (s,w)"
  have d: "ito_stopping_time M F ?d" by (rule ito_stopping_time_min[OF a ito_stopping_time_const])
  have ag: "AE w in M. \<forall>s>0. ?C H s w = ?C G s w" using agree
  proof eventually_elim
    fix w assume eq: "\<forall>s\<in>{0<..ito_stop a T w}. H s w = G s w"
    show "\<forall>s>0. ?C H s w = ?C G s w"
    proof (intro allI impI)
      fix s :: real assume s: "0 < s"
      show "?C H s w = ?C G s w"
      proof (cases "(s,w) \<in> ito_stop_event M ?d")
        case True
        then have "ennreal s \<le> ennreal (ito_stop a T w)"
          by (simp add: ito_stop_event_def min.commute)
        then have "s \<in> {0<..ito_stop a T w}"
          using s by (simp only: ennreal_le_iff[OF ito_stop_nonneg] greaterThanAtMost_iff)
        then show ?thesis using True eq by (simp add: ito_cutoff_def)
      qed (simp add: ito_cutoff_def)
    qed
  qed
  obtain V W where V: "local_ito_integral_rep M F X A (?C H) V"
    and W: "local_ito_integral_rep M F X A (?C G) W"
    using local_ito_integral_rep_cutoff_exists[OF J d] local_ito_integral_rep_cutoff_exists[OF K d] by blast
  have V': "local_ito_integral_rep M F X A (?C G) V"
    by (rule local_ito_integral_rep_input_cong[OF predictable_ito_cutoff[OF d H] predictable_ito_cutoff[OF d G] ag V])
  have cap: "ito_stop ?d t w = ito_stop a t w" if "t \<in> {0..T}" for t w
  proof -
    have le: "ennreal t \<le> ennreal T" by (rule ennreal_leI) (use that in simp)
    have "ennreal (ito_stop ?d t w) = ennreal (ito_stop a t w)"
      by (simp only: ennreal_ito_stop min.assoc[symmetric] min.absorb1[OF order_trans[OF min.cobounded1 le]])
    then show ?thesis by (simp only: ennreal_inj ito_stop_nonneg)
  qed
  show ?thesis using local_ito_integral_rep_cutoff[OF J d V T] local_ito_integral_rep_cutoff[OF K d W T]
    local_ito_integral_rep_unique[OF V' W] by eventually_elim (auto simp: cap)
qed

lemma local_ito_integral_rep_compare_horizon:
  assumes J: "local_ito_integral_rep M F X A H J" and K: "local_ito_integral_rep M F X A G K"
    and H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and T: "0 \<le> T" and agree: "AE w in M. \<forall>s\<in>{0<..T}. H s w = G s w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = K t w"
proof -
  let ?a = "\<lambda>_::'a. top :: ennreal"
  have ag: "AE w in M. \<forall>s\<in>{0<..ito_stop ?a T w}. H s w = G s w" using agree T by simp
  from local_ito_integral_rep_compare_stop[OF J K H G T ito_stopping_time_const ag]
  show ?thesis by eventually_elim simp
qed

lemma ito_horizon_cut_local_integral_restrict:
  assumes P: "predictable_process M F 0 P" and S: "0 \<le> S" "S \<le> T"
    and J: "local_ito_integral_rep M F X A (ito_horizon_cut T P) J"
    and K: "local_ito_integral_rep M F X A (ito_horizon_cut S P) K"
  shows "AE w in M. \<forall>t\<in>{0..S}. J t w = K t w"
proof (rule local_ito_integral_rep_compare_horizon[OF J K predictable_ito_horizon_cut[OF P]
      predictable_ito_horizon_cut[OF P] S(1)], rule AE_I2)
  fix w show "\<forall>s\<in>{0<..S}. ito_horizon_cut T P s w = ito_horizon_cut S P s w"
    using S by (auto simp: ito_horizon_cut_def)
qed

end

context ito_horizon
begin

lemma local_ito_integral_rep_cutoff_finite:
  assumes H: "predictable_process M F 0 H" and J: "local_ito_integral_rep M F X A H J"
    and a: "ito_stopping_time M F a"
    and L2: "case_prod (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)) \<in> ito_L2_space bracket_energy"
  obtains K where "K 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> K u = K T"
    "progressive_process M F 0 K" "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w))) t"
    "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop a t w) w = K t w"
proof -
  let ?P = "\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)"
  have P: "predictable_process M F 0 ?P" by (rule predictable_ito_cutoff[OF a H])
  obtain V where V: "local_ito_integral_rep M F X A ?P V"
    using bracket.local_ito_integral_rep_cutoff_exists[OF J a] by blast
  obtain L where L: "local_ito_integral_rep M F X A (ito_horizon_cut T ?P) L"
    using ito_horizon_cut_local_integral_exists[OF P L2] by blast
  have agree: "AE w in M. \<forall>s\<in>{0<..T}. ?P s w = ito_horizon_cut T ?P s w"
    by (rule AE_I2) (simp add: ito_horizon_cut_def)
  have VL: "AE w in M. \<forall>t\<in>{0..T}. V t w = L t w"
    by (rule bracket.local_ito_integral_rep_compare_horizon[OF V L P predictable_ito_horizon_cut[OF P]
          horizon_nonnegative agree])
  obtain K where K: "K 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> K u = K T"
    "progressive_process M F 0 K" "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod ?P) t"
    "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
    by (rule ito_horizon_cut_local_integral_normalized[OF P L2]) (use L in blast)
  have compare: "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop a t w) w = K t w"
    using bracket.local_ito_integral_rep_cutoff[OF J a V horizon_nonnegative] VL K(6) by eventually_elim auto
  show thesis by (rule that[OF K(1-5) compare])
qed

end

end
