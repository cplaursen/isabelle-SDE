theory Ito_Examples
  imports Ito_Brownian_Local_Uniqueness Ito_Formula Ito_Covariation
begin

section \<open>Regression targets\<close>

lemma (in filtered_probability_space) constant_in_time_martingale_bracket:
  fixes x :: "'a \<Rightarrow> real"
  assumes past: "x \<in> borel_measurable (F 0)" and sq: "integrable M (\<lambda>w. (x w)^2)"
  obtains A where "ito_driver M F (\<lambda>_. x) A" "AE w in M. \<forall>t\<ge>0. A t w = 0"
proof -
  have X: "martingale M F 0 (\<lambda>_. x)"
    by (rule afp.martingale_const_fun[OF square_integrable_imp_integrable[OF measurable_F_imp_M[OF past] sq] past])
  have c: "AE w in M. continuous_on {0..} (\<lambda>(_::real). x w)" by simp
  obtain A where A: "ito_driver M F (\<lambda>_. x) A"
    and moment: "\<And>t. 0 \<le> t \<Longrightarrow> expectation (A t) = expectation (\<lambda>w. (x w - x w)^2)"
    by (rule continuous_square_integrable_martingale_bracket[OF X _ c]) (rule sq, rule that, assumption+)
  have zero: "ito_driver M F (\<lambda>_. x) (\<lambda>_ _. 0)"
  proof (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro X sq c)
    show "predictable_process M F 0 (\<lambda>(_::real) (_::'a). (0::real))" by (rule afp.predictable_process_const') simp
    show "AE w in M. (0::real) = 0 \<and> continuous_on {0..} (\<lambda>(_::real). (0::real)) \<and>
      (\<forall>s t::real. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> (0::real) \<le> 0)" by simp
    show "integrable M (\<lambda>_. (0::real))" if "0 \<le> t" for t :: real by simp
    show "martingale M F 0 (\<lambda>_ w. (x w)^2 - 0)"
      by (simp only: diff_zero, intro afp.martingale_const_fun sq borel_measurable_power past)
  qed
  from ito_driver.supplied_bracket_unique[OF A zero] show thesis by (rule that[OF A])
qed

lemma fair_coin_sampled_qvar_second_moment:
  defines "M \<equiv> uniform_count_measure (UNIV :: bool set)"
    and "Y \<equiv> \<lambda>(s::real) b. if s < 1 then 0 else if b then 1 else -1 :: real"
    and "t \<equiv> \<lambda>k::nat. if k \<in> {1, 2} then 1 else 0 :: real"
  shows "integrable M (\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2)"
    and "integral\<^sup>L M (\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2) = 1"
    and "integral\<^sup>L M (\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2) \<le> 10"
proof -
  let ?G = "sigma (UNIV :: bool set) {}"
  let ?F = "\<lambda>s::real. if s < 1 then ?G else M"
  have G: "sets ?G = {{}, UNIV}" by (simp add: sets_measure_of sigma_sets_empty_eq)
  interpret P: filtered_probability_space M ?F
  proof (intro filtered_probability_space.intro filtered_probability_space_axioms.intro filtration.intro)
    show "prob_space M" unfolding M_def by (rule prob_space_uniform_count_measure) simp_all
    show "space (?F s) = space M" for s unfolding M_def by (simp add: space_measure_of space_uniform_count_measure)
    show "sets (?F s) \<subseteq> sets (?F u)" if "s \<le> u" for s u
      using that by (auto simp: M_def G)
    show "subalgebra M (?F s)" for s
      by (simp add: subalgebra_def M_def G space_measure_of space_uniform_count_measure)
  qed
  have m: "Y s \<in> borel_measurable (?F s)" for s
    unfolding Y_def by (cases "s < 1") (simp_all add: M_def)
  have i: "integrable M (Y s)" for s
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. 1::real"])
    show "integrable M (\<lambda>_. 1::real)" by (rule P.integrable_const)
    show "Y s \<in> borel_measurable M" by (rule P.measurable_F_imp_M[OF m])
    show "AE b in M. norm (Y s b) \<le> norm (1::real)" by (intro AE_I2) (simp add: Y_def)
  qed
  have e: "integral\<^sup>L M (Y s) = 0" for s
    by (simp add: M_def integral_uniform_count_measure UNIV_bool Y_def)
  have mart: "martingale M ?F 0 Y"
  proof (rule P.afp.martingale_of_set_integral_eq[OF P.adapted_iff_afp_adapted_process[THEN iffD1]])
    show "adapted ?F Y borel" using m by (simp add: adapted_def adapted_on_def)
    show "integrable M (Y s)" if "0 \<le> s" for s by (rule i)
    fix B s u assume "0 \<le> s" and su: "s \<le> u" and B: "B \<in> sets (?F s)"
    show "set_lebesgue_integral M B (Y s) = set_lebesgue_integral M B (Y u)"
    proof (cases "s < 1")
      case True
      with B G have "B = {} \<or> B = space M" by (auto simp: M_def space_uniform_count_measure)
      then show ?thesis
        by (elim disjE) (simp add: set_lebesgue_integral_def, simp add: set_integral_space i e)
    next
      case False
      with su have "Y s = Y u" by (auto simp: Y_def)
      then show ?thesis by simp
    qed
  qed
  have sq: "integrable M (\<lambda>b. (Y u b)^2)" if "0 \<le> u" for u
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. 1::real"])
    show "integrable M (\<lambda>_. 1::real)" by (rule P.integrable_const)
    show "(\<lambda>b. (Y u b)^2) \<in> borel_measurable M" using P.measurable_F_imp_M[OF m] by measurable
    show "AE b in M. norm ((Y u b)^2) \<le> norm (1::real)" by (intro AE_I2) (simp add: Y_def)
  qed
  have zero: "AE b in M. Y 0 b = 0" by (simp add: Y_def)
  have t0: "t 0 = 0" by (simp add: t_def)
  have mono: "mono_on {..2} t"
    unfolding mono_on_def t_def by (auto simp: le_Suc_eq numeral_eq_Suc)
  have bounded: "AE b in M. \<bar>Y u b\<bar> \<le> 1" if "u \<in> {0..t 2}" for u
    by (intro AE_I2) (simp add: Y_def)
  note bound = P.bounded_martingale_sampled_qvar_second_moment[OF mart sq zero t0 mono bounded]
  show "integrable M (\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2)" by (rule bound(1))
  have end_sq: "(\<lambda>b. (Y (t 2) b)^2) = (\<lambda>_. 1)" by (auto simp: fun_eq_iff t_def Y_def)
  show "integral\<^sup>L M (\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2) \<le> 10"
    using bound(2) by (simp add: end_sq P.prob_space)
  have "(\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2) = (\<lambda>_. 1)"
    by (auto simp: fun_eq_iff qvar_def numeral_eq_Suc Y_def t_def)
  then show "integral\<^sup>L M (\<lambda>b. (qvar (\<lambda>k. Y (t k)) 2 b)^2) = 1" by (simp add: P.prob_space)
qed

lemma capped_dyadic_qvar_unfinished_cell_example:
  shows "capped_dyadic_qvar (\<lambda>t (_::unit). t) 1 0 (3/4) () = 9/16"
    and "capped_dyadic_qvar (\<lambda>t (_::unit). t) 1 1 (3/4) () = 5/16"
    and "capped_dyadic_qvar (\<lambda>t (_::unit). t) 0 n t () = 0"
  by (simp_all add: capped_dyadic_qvar_def qvar_def numeral_eq_Suc sum.lessThan_Suc power2_eq_square min_def field_simps)

lemma capped_dyadic_qvar_Cauchy_zero_horizon:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes F: "filtered_probability_space M F" and Y: "martingale M F 0 Y"
    and zero: "AE w in M. Y 0 w = 0"
  obtains D :: "nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> real" where "\<And>m n. D m n \<in> ito_L2_space M"
    "AE w in M. \<forall>m n. 0 \<le> D m n w"
    "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. (\<integral>w. (D m n w)^2 \<partial>M) < e"
proof -
  have bound: "AE w in M. \<forall>t\<in>{0..0}. \<bar>Y t w\<bar> \<le> 0"
    using zero by eventually_elim simp
  have cont: "AE w in M. continuous_on {0..0} (\<lambda>t. Y t w)" by simp
  from filtered_probability_space.bounded_martingale_capped_dyadic_qvar_Cauchy[OF F Y order_refl order_refl zero bound cont]
  obtain D where D: "\<And>m n. D m n \<in> ito_L2_space M" "\<And>m n w. 0 \<le> D m n w"
    "AE w in M. \<forall>m n. \<forall>t\<in>{0..0}. \<bar>capped_dyadic_qvar Y 0 m t w - capped_dyadic_qvar Y 0 n t w\<bar> \<le> D m n w"
    "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. (\<integral>w. (D m n w)^2 \<partial>M) < e" by blast
  show thesis by (rule that[OF D(1) _ D(4)]) (intro AE_I2 allI D(2))
qed

lemma bounded_martingale_capped_dyadic_bracket_zero_horizon:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes F: "filtered_probability_space M F" and Y: "martingale M F 0 Y"
    and zero: "AE w in M. Y 0 w = 0"
  obtains A and S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "ito_driver M F (\<lambda>t. Y (min t 0)) A"
    "AE w in M. (\<forall>t\<ge>0. A t w = 0) \<and> (\<forall>n. S n w = 0)"
proof -
  have bound: "AE w in M. \<forall>t\<in>{0..0}. \<bar>Y t w\<bar> \<le> 0" using zero by eventually_elim simp
  have cont: "AE w in M. continuous_on {0..0} (\<lambda>t. Y t w)" by simp
  obtain A S where A: "ito_driver M F (\<lambda>t. Y (min t 0)) A"
    and freeze: "AE w in M. \<forall>t\<ge>0. A t w = A 0 w"
    and sup: "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..0}. \<bar>capped_dyadic_qvar Y 0 n t w - A t w\<bar>)"
    by (rule filtered_probability_space.bounded_martingale_capped_dyadic_bracket[OF F Y order_refl order_refl zero bound cont]) blast
  have ae: "AE w in M. (\<forall>t\<ge>0. A t w = 0) \<and> (\<forall>n. S n w = 0)"
    using freeze sup ito_driver.A_paths[OF A] by eventually_elim simp
  show thesis by (rule that[OF A ae])
qed

lemma bounded_martingale_capped_dyadic_bracket_constant:
  assumes F: "filtered_probability_space M F"
  obtains A and S :: "nat \<Rightarrow> 'a \<Rightarrow> real" and r :: "nat \<Rightarrow> nat" where
    "ito_driver M F (\<lambda>_ _. 0) A"
    "AE w in M. (\<forall>t\<ge>0. A t w = 0) \<and> (\<forall>n. S n w = 0)"
    "(\<lambda>n. \<integral>w. (S n w)^2 \<partial>M) \<longlonglongrightarrow> 0"
    "strict_mono r"
    "AE w in M. uniform_limit {0..1} (\<lambda>j t. capped_dyadic_qvar (\<lambda>_ _. 0) 1 (r j) t w) (\<lambda>t. A t w) sequentially"
proof -
  interpret filtered_probability_space M F by (rule F)
  let ?Y = "\<lambda>(_::real) (_::'a). (0::real)"
  have Y: "martingale M F 0 ?Y" by (rule afp.martingale_const)
  have zero: "AE w in M. ?Y 0 w = 0" by simp
  have b: "AE w in M. \<forall>t\<in>{0..1}. \<bar>?Y t w\<bar> \<le> 0" by simp
  have c: "AE w in M. continuous_on {0..1} (\<lambda>t. ?Y t w)" by simp
  obtain A S r where A: "ito_driver M F ?Y A"
    and sup: "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..1}. \<bar>capped_dyadic_qvar ?Y 1 n t w - A t w\<bar>)"
    and mean: "(\<lambda>n. \<integral>w. (S n w)^2 \<partial>M) \<longlonglongrightarrow> 0"
    and r: "strict_mono r"
    and uniform: "AE w in M. uniform_limit {0..1} (\<lambda>j t. capped_dyadic_qvar ?Y 1 (r j) t w) (\<lambda>t. A t w) sequentially"
    by (rule bounded_martingale_capped_dyadic_bracket[OF Y zero_le_one order_refl zero b c]) blast
  have zero_driver: "ito_driver M F ?Y ?Y"
  proof (intro ito_driver.intro F ito_driver_axioms.intro)
    show "predictable_process M F 0 ?Y" by (rule afp.predictable_process_const') simp
    show "martingale M F 0 (\<lambda>t w. (?Y t w)^2 - ?Y t w)" using Y by simp
  qed (use Y in auto)
  have ae: "AE w in M. (\<forall>t\<ge>0. A t w = 0) \<and> (\<forall>n. S n w = 0)"
    using ito_driver.supplied_bracket_unique[OF A zero_driver] sup
    by eventually_elim (simp add: capped_dyadic_qvar_def qvar_def)
  show thesis by (rule that[OF A ae mean r uniform])
qed

lemma ito_stop_boundary_example:
  assumes "0 \<le> t"
  shows "ito_stop (\<lambda>_. 0) t w = 0"
    and "ito_stop (\<lambda>_. top) t w = t"
    and "ito_stop \<tau> 0 w = 0"
  using assms by simp_all

lemma ito_stop_optional_sampling_zero_horizon:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes F: "filtered_probability_space M F" and stop: "ito_stopping_time M F \<tau>"
    and Y: "martingale M F 0 Y" and prog: "progressive_process M F 0 Y"
  shows "integrable M (Y 0)"
    and "AE w in M. Y 0 w = cond_exp M (filtration.pre_sigma (space M) F (ito_stop \<tau> 0)) (Y 0) w"
proof -
  interpret F: filtered_probability_space M F by (rule F)
  have c: "AE w in M. continuous_on {0..0} (\<lambda>t. Y t w)"
    by simp
  from F.ito_stop_optional_sampling(1,3)[OF stop order_refl Y prog c]
  show "integrable M (Y 0)"
    and "AE w in M. Y 0 w = cond_exp M (F.pre_sigma (ito_stop \<tau> 0)) (Y 0) w"
    by simp_all
qed

lemma ito_stopped_driver_zero_example:
  assumes "ito_driver M F X A"
  obtains U B where "ito_driver M F U B"
    "AE w in M. \<forall>t\<ge>0. U t w = X 0 w \<and> B t w = 0"
proof -
  interpret X: ito_driver M F X A by (rule assms)
  have stop: "ito_stopping_time M F (\<lambda>_. 0)" by (rule X.ito_stopping_time_const)
  show thesis
  proof (rule X.ito_stopped_driver[OF stop])
    fix U B assume U: "ito_driver M F U B"
      and B: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop (\<lambda>_. 0) t w) w \<and> B t w = A (ito_stop (\<lambda>_. 0) t w) w"
    show thesis
      by (rule that[OF U]) (use B X.A_paths in \<open>eventually_elim, auto\<close>)
  qed
qed

lemma ito_stopped_energy_infinite_example:
  assumes "ito_horizon M F X A T"
  obtains U B where "ito_driver M F U B"
    "ito_horizon.bracket_energy M F B T = ito_horizon.bracket_energy M F A T"
proof -
  interpret X: ito_horizon M F X A T by (rule assms)
  have stop: "ito_stopping_time M F (\<lambda>_. top)" by (rule X.ito_stopping_time_const)
  show thesis
  proof (rule X.ito_stopped_driver[OF stop])
    fix U B assume U: "ito_driver M F U B"
      and B: "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop (\<lambda>_. top) t w) w \<and> B t w = A (ito_stop (\<lambda>_. top) t w) w"
    have "AE w in M. \<forall>t\<ge>0. B t w = A t w" using B by eventually_elim auto
    from X.bracket_energy_AE_bracket_cong[OF U this] show thesis by (rule that[OF U])
  qed
qed

lemma ito_stopped_two_cell_grid_example:
  shows "ito_grid_sum (\<lambda>t w. X (ito_stop (\<lambda>_. ennreal 2) t w) w) 0 [1,3] C 3 w =
    C 1 w * (X 1 w - X 0 w) + C 3 w * (X 2 w - X 1 w)"
proof -
  have "ito_stop (\<lambda>_. ennreal 2) 3 w = 2" and "ito_stop (\<lambda>_. ennreal 2) 1 w = 1"
    unfolding ito_stop_def by (simp_all add: min_def)
  then show ?thesis by simp
qed

lemma ito_terminal_cutoff_zero_stop_example:
  assumes D: "ito_horizon M F X A T" and S: "ito_driver M F U B"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = X 0 w \<and> B t w = A 0 w"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
  shows "ito_horizon.ito_terminal_integral M F U B T (ito_L2_class (ito_horizon.bracket_energy M F B T) H) =
    ito_L2_class M 0"
proof -
  interpret D: ito_horizon M F X A T by (rule D)
  let ?s = "\<lambda>_::'a. (0::ennreal)"
  have stop: "ito_stopping_time M F ?s" by (rule D.ito_stopping_time_const)
  have eq': "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop ?s t w) w \<and> B t w = A (ito_stop ?s t w) w"
    using eq by (simp only: ito_stop_zero)
  have b: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop ?s t w) w"
    using eq' by eventually_elim auto
  have L2: "ito_cutoff M ?s H \<in> ito_L2_space D.bracket_energy"
    by (rule D.stopped_bracket_energy_cutoff_L2(1)[OF stop S b H])
  have z: "AE z in D.bracket_energy. ito_cutoff M ?s H z = 0"
    by (rule AE_I2) (auto simp: ito_cutoff_def ito_stop_event_def le_zero_eq)
  have "ito_L2_class D.bracket_energy (ito_cutoff M ?s H) = ito_L2_class D.bracket_energy 0"
    by (rule ito_L2_class_eq_iff[THEN iffD2, OF L2 _]) (use z in simp_all)
  then show ?thesis
    unfolding D.ito_terminal_integral_cutoff[OF stop S eq' H] by (simp add: D.ito_terminal_integral_zero)
qed

text \<open>Splitting the first cell of a two-cell integrand copies its old
  coefficient to the new endpoint, leaving the stopped sum unchanged.
  The coefficients need not be equal on the two original cells.\<close>

lemma ito_split_first_cell_example:
  fixes C :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "D \<equiv> \<lambda>u. if u = 1 then C 2 else C u"
  shows "ito_grid_sum X 0 [1,2,3] D t w = ito_grid_sum X 0 [2,3] C t w"
proof (rule ito_representation_independent[where T=3])
  show "ito_partition 0 3 [1,2,3]" "ito_partition 0 3 [2,3]" by simp_all
  show "ito_step 0 [1,2,3] D u w = ito_step 0 [2,3] C u w" if "u \<in> {0<..3}" for u
    using that by (auto simp: D_def)
qed

lemma ito_grid_sum_constant_refinement_example:
  assumes "0 \<le> t"
  shows "ito_grid_sum X 0 [1,3] (\<lambda>_ _. c) t w = c * (X (min t 3) w - X 0 w)"
proof -
  let ?C = "\<lambda>(_::real) _. c"
  have grid: "ito_partition 0 3 [3]" by simp
  have cells: "constant_on_cells 0 [3] (\<lambda>s. ?C s w)" by simp
  have knots: "{1} \<subseteq> {0<..3::real}" by simp
  have sorted: "sorted_list_of_set (set [3] \<union> {1::real}) = [1,3]"
    by (simp add: insert_commute sorted_list_of_set_insert)
  have "ito_grid_sum X 0 [1,3] ?C t w = ito_grid_sum X 0 [3] ?C t w"
    using ito_refine_grid[where H="?C" and X=X and t=t and w=w, OF grid cells _ knots, unfolded sorted]
    by simp
  then show ?thesis using ito_grid_sum_constant[OF grid, of X c t w] assms by simp
qed

lemma ito_zero_horizon_terminal_isometry:
  assumes "ito_horizon M F X A 0"
  shows "integrable M (\<lambda>w. (ito_grid_sum X 0 [] C 0 w)^2)"
    and "integral\<^sup>L (ito_horizon.bracket_energy M F A 0) (\<lambda>z. (ito_step 0 [] C (fst z) (snd z))^2) = 0"
proof -
  interpret H: ito_horizon M F X A 0 by (rule assms)
  have grid: "ito_partition 0 0 []" "ito_past_measurable F 0 [] C" "ito_finite_energy M A 0 [] C" by simp_all
  show "integrable M (\<lambda>w. (ito_grid_sum X 0 [] C 0 w)^2)"
    by (rule H.ito_elementary_terminal_isometry(3)[OF grid])
  show "integral\<^sup>L H.bracket_energy (\<lambda>z. (ito_step 0 [] C (fst z) (snd z))^2) = 0"
    using H.ito_elementary_terminal_isometry(4)[OF grid] by simp
qed

lemma ito_zero_horizon_integral_process:
  assumes horizon: "ito_horizon M F X A 0"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F A 0)"
  obtains Y :: "real \<Rightarrow> 'a \<Rightarrow> real" where "\<forall>t\<ge>0. Y t = 0" "martingale M F 0 Y"
    "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
proof -
  interpret zero: ito_horizon M F X A 0 by (rule horizon)
  show thesis
  proof (rule zero.ito_integral_process_exists[OF H])
    fix Y assume Y: "Y 0 = 0" "\<And>t. 0 \<le> t \<Longrightarrow> Y t = Y 0" "adapted F Y borel"
      "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
      "\<And>t. t \<in> {0..0} \<Longrightarrow> Y t \<in> zero.ito_integral_at H t"
    have m: "martingale M F 0 Y"
      by (rule zero.ito_integral_process_martingale(1)[OF H Y(3)]) (auto intro: Y(2,5))
    have z: "Y t = 0" if "0 \<le> t" for t using Y(2)[OF that] Y(1) by simp
    show thesis by (rule that[OF _ m Y(4)]) (intro allI impI z)
  qed
qed

lemma (in filtered_probability_space) unit_clock_path_energy_rational_versions:
  obtains k G where "G \<in> sets M" "AE w in M. w \<in> G"
    "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
    "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = ennreal (4 * q)"
proof -
  let ?A = "\<lambda>t::real. \<lambda>w::'a. t"
  let ?H = "\<lambda>t::real. \<lambda>w::'a. (2::real)"
  have Ap: "predictable_process M F 0 ?A" by (rule afp.predictable_process_const') simp
  have Hp: "predictable_process M F 0 ?H" by (rule afp.predictable_process_const') measurable
  have paths: "AE w in M. ?A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?A t w) \<and>
    (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?A s w \<le> ?A t w)" by simp
  interpret A: ito_bracket M F ?A
    by (intro ito_bracket.intro ito_bracket_axioms.intro filtered_probability_space_axioms Ap paths)
  have eq: "A.ito_path_energy ?H t w = ennreal (4 * t)" if t: "0 \<le> t" and w: "w \<in> A.bracket_good" for t w
  proof -
    interpret T: ito_bracket_prefix M F ?A t
      by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro A.ito_bracket_axioms t)
    show ?thesis by (simp add: A.ito_path_energy_def T.bracket_kernel_total T.bracket_clock_def
      t w power2_eq_square ennreal_mult)
  qed
  have fin: "AE w in M. A.ito_path_energy ?H (real (Suc n)) w < top" for n
    using A.bracket_good_properties[THEN conjunct2, THEN conjunct1] by eventually_elim (simp add: eq)
  show thesis
  proof (rule A.path_energy_rational_versions[OF Hp fin])
    fix k G
    assume G: "G \<in> sets M" "AE w in M. w \<in> G" "\<And>w. w \<in> G \<Longrightarrow> w \<in> A.bracket_good"
      and km: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
      and k: "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = A.ito_path_energy ?H q w"
    have obs: "k q w = ennreal (4 * q)" if r: "q \<in> \<rat>" and q: "0 \<le> q" and w: "w \<in> G" for q w
      by (rule trans[OF k[OF r q w] eq[OF q G(3)[OF w]]])
    show thesis by (rule that[of G k]) (fact G(1) G(2) km obs)+
  qed
qed

lemma ito_announced_stop_unit_clock:
  assumes "0 \<le> t"
  shows "ito_announced_stop (\<lambda>q _. ennreal q) (ito_level_ladder 1) w \<le> ennreal t \<longleftrightarrow> 1 \<le> t"
  by (rule ito_level_stop_continuous_path[where D="\<lambda>t. t"])
    (auto intro!: continuous_intros simp: assms)

lemma ito_announced_stop_collapsed_crossings:
  "ito_announced_stop (\<lambda>q _. if 1 < q then 2 else 0) (ito_level_ladder 1) w = top"
proof -
  let ?d = "\<lambda>q::real. \<lambda>_. if 1 < q then 2 else (0::ennreal)"
  have cross: "ito_rational_crossing ?d (ito_level_ladder 1 j) w = 1" for j
  proof (rule antisym)
    show "ito_rational_crossing ?d (ito_level_ladder 1 j) w \<le> 1"
    proof (rule ccontr)
      assume "\<not> ito_rational_crossing ?d (ito_level_ladder 1 j) w \<le> 1"
      then have lt: "1 < ito_rational_crossing ?d (ito_level_ladder 1 j) w" by simp
      obtain a where a: "1 < a" "ennreal a \<le> ito_rational_crossing ?d (ito_level_ladder 1 j) w"
      proof (cases "ito_rational_crossing ?d (ito_level_ladder 1 j) w" rule: ennreal_cases)
        case (real r)
        have "ennreal 1 < ennreal r" using lt real(2) by simp
        then have "1 < r" by (subst (asm) ennreal_less_iff) simp_all
        then show thesis by (rule that[of r]) (simp add: real(2))
      next
        case top
        show thesis by (rule that[of 2]) (simp_all add: top)
      qed
      obtain q where q: "q \<in> \<rat>" "1 < q" "q < a" using Rats_dense_in_real[OF a(1)] by blast
      have "ito_rational_crossing ?d (ito_level_ladder 1 j) w < ennreal a"
        unfolding ito_rational_crossing_def Inf_less_iff
      proof (intro bexI[of _ "ennreal q"])
        show "ennreal q < ennreal a" using q by (simp add: ennreal_less_iff)
        have "ennreal (ito_level_ladder 1 j) < ennreal 2"
          using ito_level_ladder(1,3)[of 1 j] by (simp add: ennreal_less_iff)
        then show "ennreal q \<in> {ennreal q |q::real. q \<in> \<rat> \<and> 0 \<le> q \<and> ennreal (ito_level_ladder 1 j) < ?d q w}"
          using q by (intro CollectI exI[of _ q]) (auto simp: ennreal_numeral)
      qed
      then show False using a(2) by simp
    qed
    show "1 \<le> ito_rational_crossing ?d (ito_level_ladder 1 j) w"
      unfolding ito_rational_crossing_def
      by (rule Inf_greatest, clarify) (auto split: if_splits simp: ennreal_le_iff2[symmetric, of 1, simplified])
  qed
  show ?thesis by (simp add: ito_announced_stop_def cross strict_mono_Suc_iff)
qed

lemma ito_bounded_local_driver_nonzero_initial:
  assumes F: "filtered_probability_space M F" and stop: "ito_stopping_time M F \<tau>"
  obtains U B where "ito_driver M F U B" "AE w in M. \<forall>t\<ge>0. U t w = 0 \<and> B t w = 0"
proof -
  interpret F: filtered_probability_space M F by (rule F)
  have mart: "martingale M F 0 (\<lambda>_ _. 0::real)" by (rule F.afp.martingale_zero)
  have pred: "predictable_process M F 0 (\<lambda>_ _. 0::real)"
    by (rule F.afp.predictable_process_const') measurable
  have Ac: "AE w in M. (0::real) = 0 \<and> continuous_on {0..} (\<lambda>t::real. 0::real) \<and>
    (\<forall>s t::real. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> (0::real) \<le> 0)" by simp
  let ?X = "\<lambda>(_::real) _. (7::real)"
  have Xc: "AE w in M. continuous_on {0..} (\<lambda>t. ?X t w)" by simp
  have below: "\<And>w. w \<in> space M \<Longrightarrow> \<tau> w \<le> \<tau> w" by simp
  have Ye: "AE w in M. \<forall>t\<ge>0. 0 = ?X (ito_stop \<tau> t w) w - ?X 0 w" by simp
  have Ce: "AE w in M. \<forall>t\<ge>0. 0 = (?X (ito_stop \<tau> t w) w - ?X 0 w)^2 - 0" by simp
  have bound: "AE w in M. \<forall>t::real\<ge>0. (0::real) \<le> 0" by simp
  from F.ito_bounded_local_driver[OF stop below below Xc pred Ac mart mart Ye Ce bound]
  obtain U B where D: "ito_driver M F U B" "AE w in M. \<forall>t\<ge>0. U t w = 7 - 7 \<and> B t w = 0" .
  from D(2) show thesis by (intro that[OF D(1)]) simp
qed

subsection \<open>Brownian and scaled Brownian regressions\<close>

subsubsection \<open>Additive Brownian SDEs\<close>

lemma (in brownian_horizon) brownian_additive_strong_solution_on_initial_event:
  fixes \<xi> :: "'a \<Rightarrow> real" and U :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes B: "B \<in> sets (F 0)"
  defines "\<xi> \<equiv> \<lambda>w. 1 + (indicator B w :: real)"
    and "U \<equiv> \<lambda>t w. \<xi> w - t + 2 * (X t w - X 0 w)"
  shows "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_ _. -1) (\<lambda>_ _. 2) U"
    and "U 0 w = \<xi> w" "0 < \<xi> w"
    and "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_ _. -1) (\<lambda>_ _. 2) Y \<Longrightarrow>
      AE w in M. \<forall>t\<in>{0..T}. Y t w = U t w"
proof -
  have init: "\<xi> \<in> borel_measurable (F 0)" unfolding \<xi>_def using B by measurable
  show "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_ _. -1) (\<lambda>_ _. 2) U"
    using brownian_additive_strong_solution_on[OF init, of "-1" 2] by (simp add: U_def)
  show "U 0 w = \<xi> w" "0 < \<xi> w" by (simp_all add: U_def \<xi>_def indicator_def)
  assume "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_ _. -1) (\<lambda>_ _. 2) Y"
  then show "AE w in M. \<forall>t\<in>{0..T}. Y t w = U t w"
    using brownian_additive_strong_solution_on_unique by (fastforce simp: U_def)
qed

context
begin

private lemma decreasing_affine_bounded_variation:
  "ito_bounded_variation (\<lambda>s. c - s) T"
  unfolding ito_bounded_variation_def bdd_above_def
proof (intro exI[of _ T] ballI)
  fix r assume "r \<in> ito_variation_sums (\<lambda>s. c - s) 0 T"
  then obtain N p where p: "mono_on {..N} p" "0 \<le> p 0" "p N \<le> T"
    and r: "r = (\<Sum>k<N. \<bar>(c - p (Suc k)) - (c - p k)\<bar>)"
    unfolding ito_variation_sums_def by blast
  have "r = (\<Sum>k<N. p (Suc k) - p k)"
    unfolding r proof (rule sum.cong[OF refl])
    fix k assume "k \<in> {..<N}"
    then have "p k \<le> p (Suc k)" by (intro mono_onD[OF p(1)]) auto
    then show "\<bar>(c - p (Suc k)) - (c - p k)\<bar> = p (Suc k) - p k"
      by (simp add: abs_of_nonpos)
  qed
  also have "\<dots> = p N - p 0" by (rule sum_lessThan_telescope)
  also have "\<dots> \<le> T" using p(2,3) by linarith
  finally show "r \<le> T" .
qed

context
begin

private abbreviation "canonical_M \<equiv> proc_source brownian_process"
private abbreviation "canonical_X \<equiv> process brownian_process"
private abbreviation "canonical_F \<equiv> real_natural_filtration canonical_M canonical_X"

lemma brownian_process_additive_strong_solution_on:
  assumes "0 \<le> T"
  defines "U \<equiv> \<lambda>t w. 7 - t + 2 * (canonical_X t w - canonical_X 0 w)"
  shows "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T
    (\<lambda>_. 7) (\<lambda>_ _. -1) (\<lambda>_ _. 2) U"
    and "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T
      (\<lambda>_. 7) (\<lambda>_ _. -1) (\<lambda>_ _. 2) Y \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<in>{0..T}. Y t w = U t w"
proof -
  interpret B: brownian_horizon brownian_process canonical_F T
    by (rule brownian_process_horizon[OF assms(1)])
  have init: "(\<lambda>_. 7::real) \<in> borel_measurable (canonical_F 0)" by simp
  show "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T
    (\<lambda>_. 7) (\<lambda>_ _. -1) (\<lambda>_ _. 2) U"
    using B.brownian_additive_strong_solution_on[OF init, where a="-1" and c=2]
    by (simp add: U_def)
  assume "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T
    (\<lambda>_. 7) (\<lambda>_ _. -1) (\<lambda>_ _. 2) Y"
  from B.brownian_additive_strong_solution_on_unique[OF this]
  show "AE w in canonical_M. \<forall>t\<in>{0..T}. Y t w = U t w" by (simp add: U_def)
qed

lemma brownian_process_additive_strong_solution_zero_horizon:
  fixes Y
  defines "\<xi> \<equiv> \<lambda>w. 7::real"
    and "b \<equiv> \<lambda>(s::real) (x::real). -1::real"
    and "\<sigma> \<equiv> \<lambda>(s::real) (x::real). 2::real"
    and "U \<equiv> \<lambda>t w. 7 - t + 2 * (canonical_X t w - canonical_X 0 w)"
  shows "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 0 \<xi> b \<sigma> U"
    and "U 0 w = \<xi> w"
    and "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 0 \<xi> b \<sigma> Y \<Longrightarrow>
      AE w in canonical_M. Y 0 w = \<xi> w"
    and "(LINT s:{0<..(0::real)}|lborel. b s (Y s w)) = 0"
    and "ito_sde_integral_witness canonical_M canonical_F canonical_X (\<lambda>t _. t) 0 \<sigma> Y P J \<Longrightarrow>
      (\<forall>t\<ge>0. J t = 0) \<and>
      ito_horizon.ito_integral_at canonical_M canonical_F canonical_X (\<lambda>t _. t) (case_prod P) 0 =
        ito_L2_class canonical_M 0"
proof -
  interpret B: brownian_horizon brownian_process canonical_F 0 by (rule brownian_process_horizon) simp
  show "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 0 \<xi> b \<sigma> U"
    using brownian_process_additive_strong_solution_on(1)[where T=0]
    by (simp add: \<xi>_def b_def \<sigma>_def U_def)
  show "U 0 w = \<xi> w" by (simp add: U_def \<xi>_def)
  show "(LINT s:{0<..(0::real)}|lborel. b s (Y s w)) = 0" by (simp add: set_lebesgue_integral_def)
  show "AE w in canonical_M. Y 0 w = \<xi> w"
    if "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 0 \<xi> b \<sigma> Y"
    by (rule B.energy.ito_strong_solution_on_initial[OF that])
  assume "ito_sde_integral_witness canonical_M canonical_F canonical_X (\<lambda>t _. t) 0 \<sigma> Y P J"
  note J = B.energy.ito_sde_integral_witnessD[OF this]
  have "J t = 0" if "0 \<le> t" for t using J(4)[OF that] J(3) by (rule trans)
  then show "(\<forall>t\<ge>0. J t = 0) \<and> B.energy.ito_integral_at (case_prod P) 0 = ito_L2_class canonical_M 0"
    by (intro conjI allI impI B.energy.ito_integral_at_zero[OF J(2)])
qed

lemma brownian_process_strong_solution_iff_local_zero_horizon:
  "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 0
      (\<lambda>_. 7) (\<lambda>_ _. -1) (\<lambda>_ _. 2) Y \<longleftrightarrow>
    ito_local_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 0
      (\<lambda>_. 7) (\<lambda>_ _. -1) (\<lambda>_ _. 2) Y"
  by (rule ito_driver.ito_strong_solution_on_iff_local_zero_horizon[OF brownian_process_driver])

subsubsection \<open>Finite-horizon S²\<close>

lemma brownian_S2_zero_horizon:
  fixes U
  defines "Y \<equiv> \<lambda>t w. if t = 0 then 7::real else U t w"
  shows "Y \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 0"
    and "ito_S2_sup 0 Y w = 7"
    and "filtered_probability_space.ito_S2_dist canonical_M 0 Y (\<lambda>_ _. 7) = 0"
    and "filtered_probability_space.ito_S2_evaluation canonical_M 0
      (filtered_probability_space.ito_S2_class canonical_M canonical_F 0 Y) = ito_L2_class canonical_M (\<lambda>_. 7)"
proof -
  note fps = ito_driver.axioms(1)[OF brownian_process_driver]
  have z: "(0::real) \<in> {0..0}" by simp
  have c: "(\<lambda>_ _. 7) \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 0"
    by (rule filtered_probability_space.ito_S2_const[OF fps]) (simp_all add: ito_L2_space_iff)
  show Y: "Y \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 0"
    by (simp add: filtered_probability_space.ito_S2_space_zero_horizon[OF fps] Y_def ito_L2_space_iff)
  show "ito_S2_sup 0 Y w = 7" by (simp add: Y_def)
  show "filtered_probability_space.ito_S2_dist canonical_M 0 Y (\<lambda>_ _. 7) = 0"
    unfolding filtered_probability_space.ito_S2_dist_zero_horizon[OF fps Y c] by (simp add: Y_def)
  show "filtered_probability_space.ito_S2_evaluation canonical_M 0
     (filtered_probability_space.ito_S2_class canonical_M canonical_F 0 Y) = ito_L2_class canonical_M (\<lambda>_. 7)"
    unfolding filtered_probability_space.ito_S2_evaluation_class[OF fps z Y] by (simp add: Y_def)
qed

lemma brownian_S2_nonzero_initial:
  defines "Y \<equiv> \<lambda>(t::real) w. 7 + t"
  shows "Y \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 1"
    and "u \<in> {0..1} \<Longrightarrow> ito_S2_sup u Y w = 7 + u"
    and "u \<in> {0..1} \<Longrightarrow> ito_S2_sup u Y \<in> borel_measurable (canonical_F u)"
    and "(filtered_probability_space.ito_S2_norm canonical_M 1 Y)^2 = 64"
    and "filtered_probability_space.ito_S2_class canonical_M canonical_F 1 Y
      \<in> filtered_probability_space.ito_S2_initial_space canonical_M canonical_F 1 (\<lambda>_. 7)"
proof -
  note fps = ito_driver.axioms(1)[OF brownian_process_driver]
  have c: "continuous_on {0..s} (\<lambda>t. Y t w)" for s w unfolding Y_def by (intro continuous_intros)
  have su: "ito_S2_sup u Y w = 7 + u" if "0 \<le> u" for u w
  proof (rule antisym)
    show "ito_S2_sup u Y w \<le> 7 + u"
      by (rule ito_S2_sup_le[OF that]) (use that in \<open>auto simp: Y_def\<close>)
    have "\<bar>Y u w\<bar> \<le> ito_S2_sup u Y w" by (rule ito_S2_value_le[OF that]) (use c that in auto)
    then show "7 + u \<le> ito_S2_sup u Y w" using that by (simp add: Y_def)
  qed
  show "u \<in> {0..1} \<Longrightarrow> ito_S2_sup u Y w = 7 + u" by (intro su) simp
  have a: "adapted_on {0..1} canonical_F Y borel" by (simp add: adapted_on_def Y_def)
  show "u \<in> {0..1} \<Longrightarrow> ito_S2_sup u Y \<in> borel_measurable (canonical_F u)"
    by (intro filtered_probability_space.ito_S2_sup_measurable_F[OF fps _ a])
  have sup1: "ito_S2_sup 1 Y = (\<lambda>_. 8)" by (rule ext) (simp add: su)
  show Y: "Y \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 1"
    by (rule filtered_probability_space.ito_S2_spaceI[OF fps a]) (simp_all add: c sup1 ito_L2_space_iff)
  have one: "(0::real) \<le> 1" by simp
  note prob = prob_space.prob_space[OF filtered_probability_space.axioms(1)[OF fps]]
  show "(filtered_probability_space.ito_S2_norm canonical_M 1 Y)^2 = 64"
    unfolding filtered_probability_space.ito_S2_norm_sq[OF fps one Y] sup1 by (simp add: prob)
  have xi: "(\<lambda>_. 7) \<in> ito_L2_space canonical_M" by (simp add: ito_L2_space_iff)
  show "filtered_probability_space.ito_S2_class canonical_M canonical_F 1 Y
    \<in> filtered_probability_space.ito_S2_initial_space canonical_M canonical_F 1 (\<lambda>_. 7)"
    unfolding filtered_probability_space.ito_S2_initial_class_iff[OF fps one Y xi] by (simp add: Y_def)
qed

subsubsection \<open>Brownian strong solutions by factorial contraction\<close>

private lemma brownian_picard_two_cell_data:
  assumes T: "0 \<le> T"
    and b: "b = (\<lambda>t x. if t \<le> 1 then x else 0)"
    and \<sigma>: "\<sigma> = (\<lambda>t x. if t \<le> 1 then 0 else -x)"
  shows "brownian_picard brownian_process canonical_F T (\<lambda>_. 2) b \<sigma> 1 1"
proof (rule canonical.natural_driver.brownian_picard_on_nonnegative[OF T])
  show "(\<lambda>_. 2::real) \<in> borel_measurable (canonical_F 0)" by simp
  show "(\<lambda>_. 2::real) \<in> ito_L2_space canonical_M" by (simp add: ito_L2_space_iff)
  show "(0::real) \<le> 1" by simp
  show "(\<lambda>t. b t x) \<in> borel_measurable borel" for x unfolding b by measurable
  show "(\<lambda>t. \<sigma> t x) \<in> borel_measurable borel" for x unfolding \<sigma> by measurable
  show "\<bar>b t x - b t y\<bar> \<le> 1 * \<bar>x-y\<bar>" for t x y unfolding b by simp
  show "\<bar>\<sigma> t x - \<sigma> t y\<bar> \<le> 1 * \<bar>x-y\<bar>" for t x y unfolding \<sigma> by (simp add: abs_minus_commute)
  show "\<bar>b t x\<bar> \<le> 1 * (1 + \<bar>x\<bar>)" for t x unfolding b by simp
  show "\<bar>\<sigma> t x\<bar> \<le> 1 * (1 + \<bar>x\<bar>)" for t x unfolding \<sigma> by simp
qed simp

lemma brownian_picard_two_cell_strong_solution:
  fixes b \<sigma> :: "real \<Rightarrow> real \<Rightarrow> real"
  defines "b \<equiv> \<lambda>t x. if t \<le> 1 then x else 0"
    and "\<sigma> \<equiv> \<lambda>t x. if t \<le> 1 then 0 else -x"
  obtains Y where
    "Y \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 2"
    "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Y"
    "AE w in canonical_M. Y 0 w = 2"
    "\<And>Z. ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      Z \<in> filtered_probability_space.ito_S2_space canonical_M canonical_F 2"
    "\<And>Z. ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<in>{0..2}. Y t w = Z t w"
proof -
  interpret P: brownian_picard brownian_process canonical_F 2 "\<lambda>_. 2" b \<sigma> 1 1
    by (rule brownian_picard_two_cell_data) (simp_all add: b_def \<sigma>_def)
  obtain Y where Y: "Y \<in> P.picard_S2_space"
    "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Y"
    by (rule P.brownian_strong_solution_on_S2_exists) blast
  show thesis
    by (rule that[OF Y P.energy.ito_strong_solution_on_initial[OF Y(2)]
      P.brownian_strong_solution_on_imp_S2 P.brownian_strong_solution_on_unique[OF Y(2)]])
qed

lemma brownian_picard_two_cell_strong_solution_global:
  fixes b \<sigma> :: "real \<Rightarrow> real \<Rightarrow> real"
  defines "b \<equiv> \<lambda>t x. if t \<le> 1 then x else 0"
    and "\<sigma> \<equiv> \<lambda>t x. if t \<le> 1 then 0 else -x"
  obtains Y where
    "ito_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Y"
    "adapted canonical_F Y borel"
    "AE w in canonical_M. continuous_on {0..} (\<lambda>t. Y t w)"
    "\<And>Z. ito_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<ge>0. Y t w = Z t w"
    "\<And>Z. ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<in>{0..2}. Y t w = Z t w"
proof -
  have pic: "brownian_picard brownian_process canonical_F (real n) (\<lambda>_. 2) b \<sigma> 1 1" for n :: nat
    by (rule brownian_picard_two_cell_data) (simp_all add: b_def \<sigma>_def)
  obtain Y where Y: "ito_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Y"
    by (rule canonical.natural_driver.brownian_strong_solution_exists[OF pic]) blast
  interpret P: brownian_picard brownian_process canonical_F 2 "\<lambda>_. 2" b \<sigma> 1 1
    by (rule brownian_picard_two_cell_data) (simp_all add: b_def \<sigma>_def)
  have Y2: "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Y"
    by (rule ito_strong_solutionD[OF Y]) simp
  show thesis
    by (rule that[OF Y ito_strong_solution_adapted[OF Y] ito_strong_solution_continuous[OF Y]
      canonical.natural_driver.brownian_strong_solution_unique[OF pic Y] P.brownian_strong_solution_on_unique[OF Y2]])
qed

lemma brownian_picard_two_cell_local_strong_solution_global:
  fixes b \<sigma> :: "real \<Rightarrow> real \<Rightarrow> real"
  defines "b \<equiv> \<lambda>t x. if t \<le> 1 then x else 0"
    and "\<sigma> \<equiv> \<lambda>t x. if t \<le> 1 then 0 else -x"
  obtains Y where
    "ito_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Y"
    "ito_local_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Y"
    "\<And>Z. ito_local_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<ge>0. Y t w = Z t w"
    "\<And>Z. ito_local_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<in>{0..2}. Y t w = Z t w"
proof -
  have pic: "brownian_picard brownian_process canonical_F (real n) (\<lambda>_. 2) b \<sigma> 1 1" for n :: nat
    by (rule brownian_picard_two_cell_data) (simp_all add: b_def \<sigma>_def)
  obtain Y where finiteY: "ito_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Y"
    and localY: "ito_local_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Y"
    and unique: "\<And>Z. ito_local_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) b \<sigma> Z \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<ge>0. Y t w = Z t w"
    by (rule canonical.natural_driver.brownian_local_strong_solution_exists_unique[OF pic]) blast
  interpret P: brownian_picard brownian_process canonical_F 2 "\<lambda>_. 2" b \<sigma> 1 1
    by (rule brownian_picard_two_cell_data) (simp_all add: b_def \<sigma>_def)
  have Y2: "ito_local_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 2) b \<sigma> Y"
    by (rule ito_local_strong_solutionD[OF localY]) simp
  show thesis by (rule that[OF finiteY localY unique P.brownian_local_strong_solution_on_unique[OF Y2]])
qed

lemma brownian_martingale_ito_stop:
  assumes stop: "ito_stopping_time canonical_M canonical_F \<tau>"
  obtains Y where "predictable_process canonical_M canonical_F 0 Y"
    "martingale canonical_M canonical_F 0 (\<lambda>t w. Y (ito_stop \<tau> t w) w)"
    "AE w in canonical_M. \<forall>t\<ge>0. Y (ito_stop \<tau> t w) w = canonical_X (ito_stop \<tau> t w) w"
proof -
  have c: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. canonical_X t w)"
    by (rule ito_driver.X_continuous[OF brownian_process_driver])
  from filtered_probability_space.martingale_ito_stop_predictable_version[OF
    canonical.natural.filtered_probability_space_axioms stop canonical.natural_driver.brownian_martingale c]
  obtain Y where Y: "predictable_process canonical_M canonical_F 0 Y"
    "martingale canonical_M canonical_F 0 (\<lambda>t w. Y (ito_stop \<tau> t w) w)"
    "AE w in canonical_M. \<forall>t\<ge>0. Y (ito_stop \<tau> t w) w = canonical_X (ito_stop \<tau> t w) w"
    .
  show thesis by (rule that[OF Y])
qed

lemma brownian_local_integral_compare_exhaustions:
  obtains J K U B V C where
    "local_ito_integral_stages canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2)
      (\<lambda>n _. ennreal (real (Suc n))) U B"
    "local_ito_integral_stages canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2)
      (\<lambda>n _. ennreal (real (Suc (Suc n)))) V C"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2) J"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2) K"
    "AE w in canonical_M. \<forall>t\<ge>0. J t w = K t w"
    "\<And>i. martingale canonical_M canonical_F 0 (\<lambda>t w. J (ito_stop (\<lambda>_. ennreal (real (Suc i))) t w) w)"
    "\<And>T. 0 \<le> T \<Longrightarrow> J T \<in> ito_horizon.ito_integral_at canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_. 2) T"
    "AE w in canonical_M. \<forall>t\<in>{0..1}. J t w = 2 * canonical_X t w"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 2::real"
  let ?h = "\<lambda>_. 2::real"
  let ?a = "\<lambda>m n (_::real \<Rightarrow> real). ennreal (real (m + Suc n))"
  note bracket = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  have L2: "case_prod ?H \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F B T)"
    if D: "ito_driver canonical_M canonical_F U B" and T: "0 \<le> T" for U B T
  proof -
    interpret T: ito_horizon canonical_M canonical_F U B T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro T)
    show ?thesis using finite_measure.integrable_const[OF T.finite_bracket_energy, of "(2::real)^2"]
      by (simp add: case_prod_unfold ito_L2_space_iff)
  qed
  have admissible: "\<exists>U B. local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H (?a m) U B" for m
  proof -
    have stop: "ito_stopping_time canonical_M canonical_F (?a m n)" for n by (rule filtered_probability_space.ito_stopping_time_const[OF canonical.natural.filtered_probability_space_axioms])
    have mono: "mono (\<lambda>n. ?a m n w)" for w by (rule monoI ennreal_leI)+ simp
    have ex: "AE w in canonical_M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?a m n w"
    proof (intro AE_I2 allI impI)
      fix t :: real and w assume t: "0 \<le> t"
      obtain n :: nat where "t < real n" using reals_Archimedean2 by blast
      then have "t < real (m + Suc n)" by linarith
      then show "\<exists>n. ennreal t < ?a m n w" by (intro exI[of _ n]) (simp only: ennreal_less_iff[OF t])
    qed
    let ?P = "\<lambda>n U B. ito_driver canonical_M canonical_F U B \<and>
      (AE w in canonical_M. \<forall>t\<ge>0. U t w = canonical_X (ito_stop (?a m n) t w) w - canonical_X 0 w \<and>
        B t w = ?A (ito_stop (?a m n) t w) w)"
    have witnesses: "\<exists>U B. ?P n U B" for n
    proof (rule ito_driver.ito_stopped_driver[OF brownian_process_driver stop])
      fix U B assume D: "ito_driver canonical_M canonical_F U B" and e: "AE w in canonical_M. \<forall>t\<ge>0.
        U t w = canonical_X (ito_stop (?a m n) t w) w \<and> B t w = ?A (ito_stop (?a m n) t w) w"
      have "AE w in canonical_M. \<forall>t\<ge>0. U t w = canonical_X (ito_stop (?a m n) t w) w - canonical_X 0 w \<and>
        B t w = ?A (ito_stop (?a m n) t w) w" using e init by eventually_elim simp
      then show "\<exists>U B. ?P n U B" using D by blast
    qed
    have "\<forall>n. \<exists>U B. ?P n U B" by (intro allI witnesses)
    from choice[OF this] obtain U where "\<forall>n. \<exists>B. ?P n (U n) B" ..
    from choice[OF this] obtain B where p: "\<forall>n. ?P n (U n) (B n)" ..
    have eq: "AE w in canonical_M. \<forall>n t. 0 \<le> t \<longrightarrow>
      U n t w = canonical_X (ito_stop (?a m n) t w) w - canonical_X 0 w \<and>
      B n t w = ?A (ito_stop (?a m n) t w) w" unfolding AE_all_countable using p by blast
    have "local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H (?a m) U B"
      unfolding local_ito_integral_stages_def using stop mono ex p eq L2 by blast
    then show ?thesis by blast
  qed
  obtain U B where ub: "local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H (?a 0) U B"
    using admissible[of 0] by blast
  obtain V C where vc: "local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H (?a 1) V C"
    using admissible[of 1] by blast
  obtain J where j: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    and jm: "\<And>i. martingale canonical_M canonical_F 0 (\<lambda>t w. J (ito_stop (?a 0 i) t w) w)"
    by (rule ito_bracket.local_ito_integral_rep_from_stages[OF bracket ub]) blast
  obtain K where k: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H K"
    by (rule ito_bracket.local_ito_integral_rep_from_stages[OF bracket vc]) blast
  have cmp: "AE w in canonical_M. \<forall>t\<ge>0. J t w = K t w"
    by (rule ito_bracket.local_ito_integral_rep_unique[OF bracket j k])
  let ?inf = "\<lambda>(_::nat) _. (top::ennreal)"
  have st: "ito_stopping_time canonical_M canonical_F (?inf n)" for n by (rule filtered_probability_space.ito_stopping_time_const[OF canonical.natural.filtered_probability_space_axioms])
  have eq: "AE w in canonical_M. \<forall>n t. 0 \<le> t \<longrightarrow>
    canonical_X t w = canonical_X (ito_stop (?inf n) t w) w - canonical_X 0 w \<and> t = ito_stop (?inf n) t w"
    using init by eventually_elim simp
  have uncut: "local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H ?inf (\<lambda>_. canonical_X) (\<lambda>_. ?A)"
    unfolding local_ito_integral_stages_def using st eq L2[OF brownian_process_driver] brownian_process_driver
    by (simp add: mono_def)
  have cls: "J T \<in> ito_horizon.ito_integral_at canonical_M canonical_F canonical_X ?A ?h T" if t: "0 \<le> T" for T
    using ito_bracket.local_ito_integral_rep_stopped(1)[OF bracket j uncut t] t by (simp add: case_prod_unfold)
  interpret one: ito_horizon canonical_M canonical_F canonical_X ?A 1
    by (intro ito_horizon.intro[OF brownian_process_driver] ito_horizon_axioms.intro) simp
  let ?G = "ito_grid_sum canonical_X 0 [1] (\<lambda>_ _. 2)"
  let ?g = "case_prod (ito_step 0 [1] (\<lambda>_ _. 2))"
  have grid: "one.ito_energy_grid [1] (\<lambda>_ _. 2)"
    by (rule one.ito_energy_grid_bounded[where K="\<lambda>_. 2"]) simp_all
  have inp: "AE z in one.bracket_energy. ?g z = case_prod ?H z"
  proof (rule AE_I2)
    fix z assume z: "z \<in> space one.bracket_energy"
    obtain t w where zw: "z = (t,w)" by (cases z) blast
    from z have t: "t \<in> {0<..1}" by (simp add: one.space_bracket_energy zw)
    show "?g z = case_prod ?H z"
      unfolding zw case_prod_conv ito_step.simps using t by simp
  qed
  have C: "AE w in canonical_M. continuous_on {0..1} (\<lambda>t. ?G t w)"
    using one.ito_grid_sum_process(5)[OF grid] by eventually_elim (auto intro: continuous_on_subset)
  have G: "?G t \<in> one.ito_integral_at ?g t" if "t \<in> {0..1}" for t
    by (rule one.ito_grid_sum_fixed_time_class[OF _ _ grid]) (use that in auto)
  have jc: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)"
    using j unfolding local_ito_integral_rep_def by blast
  have j1: "AE w in canonical_M. continuous_on {0..1} (\<lambda>t. J t w)"
    using jc by eventually_elim (auto intro: continuous_on_subset)
  have eq: "AE w in canonical_M. \<forall>t\<in>{0..1}. ?G t w = J t w"
    by (rule one.ito_integral_process_cong_energy_AE[OF one.ito_energy_grid_L2(1)[OF grid] L2[OF brownian_process_driver] inp G _ C j1])
      (use cls in \<open>auto simp: case_prod_unfold\<close>)
  have actual: "AE w in canonical_M. \<forall>t\<in>{0..1}. J t w = 2 * canonical_X t w"
    using eq init by eventually_elim (auto simp: min.absorb1 min.absorb2)
  show thesis by (rule that[OF _ _ j k cmp _ cls actual]) (use ub vc jm in \<open>simp_all add: add_Suc_right numeral_eq_Suc\<close>)
qed

lemma brownian_local_energy_exhaustion:
  obtains \<tau> U B where
    "\<And>n::nat. ito_driver canonical_M canonical_F (U n) (B n)"
    "AE w in canonical_M. \<forall>n T. 0 \<le> T \<longrightarrow>
      ito_bracket.ito_path_energy canonical_M (B n) (\<lambda>_ _. 2) T w = ennreal (4 * ito_stop (\<tau> n) T w)"
    "\<And>n. (\<integral>\<^sup>+z. 4 \<partial>ito_horizon.bracket_energy canonical_M canonical_F (B n) 0) = 0"
    "\<And>n. \<exists>J. J 0 = 0 \<and> (AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)) \<and>
      (\<forall>t\<in>{0..1}. J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F (U n) (B n) (\<lambda>_. 2) t)"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 2::real"
  have A: "ito_bracket canonical_M canonical_F ?A" by (rule canonical.natural_driver.driver.bracket.ito_bracket_axioms)
  note good = ito_bracket.bracket_good_properties[OF A, THEN conjunct2, THEN conjunct1]
  let ?K = "ito_bracket.ito_path_energy canonical_M ?A ?H"
  let ?s = "\<lambda>_::nat. \<lambda>_. \<infinity>::ennreal"
  have stop: "ito_stopping_time canonical_M canonical_F (?s n)" for n by (rule filtered_probability_space.ito_stopping_time_const[OF canonical.natural.filtered_probability_space_axioms])
  have mono: "mono (\<lambda>n. ?s n w)" for w by (rule monoI) simp
  have ex: "AE w in canonical_M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?s n w" by simp
  have Y: "martingale canonical_M canonical_F 0 canonical_X" by (rule ito_driver.X_martingale[OF brownian_process_driver])
  have C: "martingale canonical_M canonical_F 0 (\<lambda>t w. (canonical_X t w)^2 - t)" by (rule ito_driver.compensated_martingale[OF brownian_process_driver])
  from constructed_brownian_motion.init_0 have Ye: "AE w in canonical_M. \<forall>t\<ge>0.
    canonical_X t w = canonical_X (ito_stop (?s n) t w) w - canonical_X 0 w" for n
    by eventually_elim simp
  from constructed_brownian_motion.init_0 have Ce: "AE w in canonical_M. \<forall>t\<ge>0.
    (canonical_X t w)^2 - t = (canonical_X (ito_stop (?s n) t w) w - canonical_X 0 w)^2 - ?A (ito_stop (?s n) t w) w" for n
    by eventually_elim simp
  have H: "predictable_process canonical_M canonical_F 0 ?H" by (rule canonical.natural.afp.predictable_process_const') measurable
  have eq: "?K T w = ennreal (4 * T)" if T: "0 \<le> T" and w: "w \<in> ito_bracket.bracket_good canonical_M ?A" for T w
  proof -
    interpret T: ito_bracket_prefix canonical_M canonical_F ?A T
      by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro A T)
    show ?thesis by (simp add: ito_bracket.ito_path_energy_def[OF A] T.bracket_kernel_total T.bracket_clock_def
      T w power2_eq_square ennreal_mult)
  qed
  have fin: "AE w in canonical_M. ?K (real (Suc n)) w < top" for n
    using good by eventually_elim (simp add: eq)
  obtain \<tau> U B where U: "\<And>n::nat. ito_driver canonical_M canonical_F (U n) (B n)"
    and path: "AE w in canonical_M. \<forall>n T. 0 \<le> T \<longrightarrow>
      ito_bracket.ito_path_energy canonical_M (B n) ?H T w = ?K (ito_stop (\<tau> n) T w) w"
    and L2: "\<And>n T. 0 \<le> T \<Longrightarrow> case_prod ?H \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F (B n) T)"
  proof (rule ito_bracket.local_energy_driver_exhaustion[OF A ito_driver.X_continuous[OF brownian_process_driver] stop stop mono mono ex ex Y C Ye Ce H fin])
    fix \<tau> U B
    assume U: "\<And>n::nat. ito_driver canonical_M canonical_F (U n) (B n)"
      and ae: "AE w in canonical_M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
        (\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = canonical_X (ito_stop (\<tau> n) t w) w - canonical_X 0 w \<and>
          B n t w = ?A (ito_stop (\<tau> n) t w) w \<and>
          ito_bracket.ito_path_energy canonical_M (B n) ?H t w = ?K (ito_stop (\<tau> n) t w) w \<and>
          ?K (ito_stop (\<tau> n) t w) w \<le> ennreal (real (Suc n)))"
      and L: "\<And>n T. 0 \<le> T \<Longrightarrow> case_prod ?H \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F (B n) T)"
    show thesis by (rule that[of U B \<tau>, OF U _ L]) (use ae in \<open>eventually_elim, blast\<close>)
  qed
  show thesis
  proof (rule that[of U B \<tau>, OF U])
    show "AE w in canonical_M. \<forall>n T. 0 \<le> T \<longrightarrow>
      ito_bracket.ito_path_energy canonical_M (B n) ?H T w = ennreal (4 * ito_stop (\<tau> n) T w)"
      using path good
      by eventually_elim (simp add: eq)
    show "(\<integral>\<^sup>+z. 4 \<partial>ito_horizon.bracket_energy canonical_M canonical_F (B n) 0) = 0" for n
    proof -
      interpret Z: ito_horizon canonical_M canonical_F "U n" "B n" 0
        by (intro ito_horizon.intro[OF U] ito_horizon_axioms.intro order_refl)
      from Z.predictable_bracket_energy_square(2)[OF H] show ?thesis
        by (simp add: case_prod_unfold power2_eq_square)
    qed
    show "\<exists>J. J 0 = 0 \<and> (AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)) \<and>
      (\<forall>t\<in>{0..1}. J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F (U n) (B n) (\<lambda>_. 2) t)" for n
    proof -
      interpret S: ito_horizon canonical_M canonical_F "U n" "B n" 1
        by (intro ito_horizon.intro[OF U] ito_horizon_axioms.intro zero_le_one)
      have L: "(\<lambda>_. 2) \<in> ito_L2_space S.bracket_energy"
        using L2[OF zero_le_one, of n] by (simp add: case_prod_unfold)
      show ?thesis
      proof (rule S.ito_integral_process_exists[OF L])
        fix J assume J: "J 0 = 0" "AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)"
          "\<And>t. t \<in> {0..1} \<Longrightarrow> J t \<in> S.ito_integral_at (\<lambda>_. 2) t"
        show ?thesis by (intro exI[of _ J] conjI ballI J)
      qed
    qed
  qed
qed

lemma brownian_elementary_terminal_isometry:
  assumes T: "0 \<le> T"
    and grid: "ito_partition 0 T bs" "ito_past_measurable canonical_F 0 bs C"
      "ito_finite_energy canonical_M (\<lambda>t _. t) 0 bs C"
  shows "integral\<^sup>L canonical_M (\<lambda>w. (ito_grid_sum canonical_X 0 bs C T w)^2) =
    integral\<^sup>L (restr_to_subalg
      (restrict_space (lborel \<Otimes>\<^sub>M canonical_M) ({0<..T} \<times> space canonical_M))
      (ito_horizon.predictable_trace canonical_M canonical_F T))
      (\<lambda>z. (ito_step 0 bs C (fst z) (snd z))^2)"
proof -
  interpret B: brownian_horizon brownian_process canonical_F T
    by (rule brownian_process_horizon[OF T])
  show ?thesis using B.energy.ito_elementary_terminal_isometry(4)[OF grid]
    by (simp only: B.brownian_energy_eq_product_trace)
qed

private abbreviation "two_cell_coeff \<equiv> \<lambda>(b::real) w. if b = 1 then (2::real) else -1"

private lemma deterministic_clock_two_cell_second_moment:
  assumes H: "ito_horizon M F X (\<lambda>t _. k * t) 3" and k: "0 \<le> k"
  shows "integral\<^sup>L M (\<lambda>w. (ito_grid_sum X 0 [1,3] two_cell_coeff 3 w)^2) = 6 * k"
proof -
  interpret H: ito_horizon M F X "\<lambda>t _. k * t" 3 by (rule H)
  have part: "ito_partition 0 3 [1,3]" and past: "ito_past_measurable F 0 [1,3] two_cell_coeff"
    by simp_all
  have en: "ito_finite_energy M (\<lambda>t _. k * t) 0 [1,3] two_cell_coeff"
    by (rule H.bounded_ito_finite_energy[OF order_refl part past, where K="\<lambda>_. 2"]) simp
  let ?f = "\<lambda>z. (ito_step 0 [1,3] two_cell_coeff (fst z) (snd z))^2"
  have m: "?f \<in> borel_measurable H.bracket_energy"
    by (rule borel_measurable_power[OF H.measurable_ito_step_bracket_energy[OF order_refl part past, unfolded case_prod_unfold]])
  have nn: "AE z in H.bracket_energy. 0 \<le> ?f z" by simp
  have nonneg: "0 \<le> 6 * k" using k by simp
  have energy: "ito_grid_energy M (\<lambda>t _. k * t) 0 [1,3] two_cell_coeff = ennreal (6 * k)"
    using k by (simp add: H.emeasure_space_1 ennreal_plus_if algebra_simps)
  show ?thesis using H.ito_elementary_terminal_isometry(4)[OF part past en]
    by (simp only: integral_eq_nn_integral[OF m nn]
        H.ito_step_energy_eq_grid_energy[OF order_refl part past] energy enn2real_ennreal[OF nonneg])
qed

lemma brownian_two_cell_second_moment:
  "integral\<^sup>L canonical_M (\<lambda>w. (ito_grid_sum canonical_X 0 [1,3] two_cell_coeff 3 w)^2) = 6"
proof -
  interpret B: brownian_horizon brownian_process canonical_F 3
    by (rule brownian_process_horizon) simp
  have H: "ito_horizon canonical_M canonical_F canonical_X (\<lambda>t _. 1 * t) 3"
    using B.energy.ito_horizon_axioms by simp
  show ?thesis using deterministic_clock_two_cell_second_moment[OF H] by simp
qed

text \<open>The deterministic input t on (0,1] uses the completed integral,
  rather than a step representation. Its Brownian terminal second moment is 1/3.\<close>

lemma brownian_time_input_terminal_second_moment:
  obtains Y where
    "Y \<in> ito_horizon.ito_terminal_integral canonical_M canonical_F canonical_X (\<lambda>t _. t) 1
      (ito_L2_class (ito_horizon.bracket_energy canonical_M canonical_F (\<lambda>t _. t) 1) fst)"
    "integrable canonical_M (\<lambda>w. (Y w)^2)"
    "integral\<^sup>L canonical_M (\<lambda>w. (Y w)^2) = 1/3"
proof -
  interpret B: brownian_horizon brownian_process canonical_F 1 by (rule brownian_process_horizon) simp
  let ?N = B.energy.bracket_energy
  have pred: "predictable_process canonical_M canonical_F 0 (\<lambda>t _. t)"
    by (rule canonical.natural.afp.predictable_process_const') measurable
  have m: "(fst :: (real \<times> _) \<Rightarrow> real) \<in> borel_measurable ?N"
    using measurable_restrict_space1[OF predictable_process.predictable[OF pred], of B.energy.energy_carrier]
    by (simp add: case_prod_unfold cong: measurable_cong_sets)
  have sq [measurable]: "(\<lambda>z. (fst z)^2) \<in> borel_measurable ?N" by (rule borel_measurable_power[OF m])
  have i: "integrable ?N (\<lambda>z. (fst z)^2)"
  proof (rule finite_measure.integrable_const_bound[OF B.energy.finite_bracket_energy _ sq, where B=1])
    show "AE z in ?N. norm ((fst z)^2) \<le> 1"
      by (rule AE_I2) (auto intro!: power_le_one simp: abs_of_nonneg)
  qed
  have H: "fst \<in> ito_L2_space ?N" using m i by (simp add: ito_L2_space_iff)
  obtain Y where Y: "Y \<in> ito_L2_space canonical_M"
    and eq: "B.energy.ito_terminal_integral (ito_L2_class ?N fst) = ito_L2_class canonical_M Y"
    by (rule B.energy.ito_terminal_integral_L2[OF H])
  have val: "Y \<in> B.energy.ito_terminal_integral (ito_L2_class ?N fst)"
    unfolding eq using Y by (simp add: ito_L2_class_def)
  let ?h = "\<lambda>t::real. t^2 * indicator {0..1} t"
  let ?f = "\<lambda>z. ennreal ((fst z)^2)"
  have f: "?f \<in> borel_measurable ?N" by measurable
  have u: "{0<..1::real} \<inter> space (density lborel (indicator {0<..1::real})) \<in>
      sets (density lborel (indicator {0<..1::real}))" by simp
  have rhs: "(\<integral>\<^sup>+t. ennreal (t^2) \<partial>restrict_space (density lborel (indicator {0<..1})) {0<..1}) =
      (\<integral>\<^sup>+t. ennreal (?h t) \<partial>lborel)"
    unfolding nn_integral_restrict_space[OF u]
    by (subst nn_integral_density) (auto intro!: nn_integral_cong simp: indicator_def)
  have good: "AE w in canonical_M. w \<in> ito_driver.bracket_good canonical_M (\<lambda>t _. t)"
    using ito_driver.bracket_good_properties[OF brownian_process_driver] by blast
  then have "AE w in canonical_M. (\<integral>\<^sup>+t. ?f (t,w) \<partial>B.energy.horizon_kernel w) = (\<integral>\<^sup>+t. ennreal (?h t) \<partial>lborel)"
    by eventually_elim (simp add: B.brownian_path_kernel rhs)
  then have "integral\<^sup>N ?N ?f = (\<integral>\<^sup>+w. (\<integral>\<^sup>+t. ennreal (?h t) \<partial>lborel) \<partial>canonical_M)"
    unfolding B.energy.bracket_energy_nn_integral[OF f] by (rule nn_integral_cong_AE)
  then have nn: "integral\<^sup>N ?N ?f = (\<integral>\<^sup>+t. ennreal (?h t) \<partial>lborel)"
    by (simp add: proc_source.emeasure_space_1)
  have h [measurable]: "?h \<in> borel_measurable lborel" by measurable
  have nonneg: "AE t in lborel. 0 \<le> ?h t" by (rule AE_I2) (simp add: indicator_def)
  have nonneg_sq: "AE z in ?N. 0 \<le> (fst z)^2" by simp
  have "integral\<^sup>L ?N (\<lambda>z. (fst z)^2) = integral\<^sup>L lborel ?h"
    by (simp only: integral_eq_nn_integral[OF sq nonneg_sq] integral_eq_nn_integral[OF h nonneg] nn)
  also have "\<dots> = (1/3 :: real)" using integral_power[of 0 1 2] by simp
  finally have "integral\<^sup>L canonical_M (\<lambda>w. (Y w)^2) = 1/3"
    using B.energy.ito_terminal_integral_second_moment(2)[OF H val] by simp
  then show thesis by (rule that[OF val B.energy.ito_terminal_integral_second_moment(1)[OF H val]])
qed

text \<open>Scale the driver itself, leaving the integrand unchanged. This
  checks that the isometry uses the supplied bracket rather than the unit
  clock of the Brownian adapter.\<close>

private lemma scaled_brownian_horizon:
  fixes k :: real
  assumes T: "0 \<le> T"
  shows "ito_horizon canonical_M canonical_F (\<lambda>t w. k * canonical_X t w) (\<lambda>t _. k^2 * t) T"
proof -
  have driver: "ito_driver canonical_M canonical_F (\<lambda>t w. k * canonical_X t w) (\<lambda>t _. k^2 * t)"
  proof (intro ito_driver.intro canonical.natural.filtered_probability_space_axioms ito_driver_axioms.intro)
    show "martingale canonical_M canonical_F 0 (\<lambda>t w. k * canonical_X t w)"
      using martingale.scaleR_const[OF canonical.natural_driver.brownian_martingale, of k] by simp
    show "integrable canonical_M (\<lambda>w. (k * canonical_X t w)^2)" if "0 \<le> t" for t
      using canonical.coordinate_moment_integrable[OF that, of 2] by (simp add: power_mult_distrib)
    show "AE w in canonical_M. continuous_on {0..} (\<lambda>t. k * canonical_X t w)"
      using ito_driver.X_continuous[OF brownian_process_driver] by eventually_elim (intro continuous_intros)
    show "predictable_process canonical_M canonical_F 0 (\<lambda>t _. k^2 * t)"
      by (rule canonical.natural.afp.predictable_process_const') measurable
    show "AE w in canonical_M. k^2 * 0 = (0::real) \<and> continuous_on {0..} (\<lambda>t::real. k^2 * t) \<and>
      (\<forall>(s::real) t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> k^2 * s \<le> k^2 * t)"
      by (intro AE_I2 conjI allI impI continuous_intros) (simp_all add: mult_left_mono)
    show "integrable canonical_M (\<lambda>_. k^2 * t)" if "0 \<le> t" for t by simp
    have eq: "(k * x)^2 - k^2 * t = k^2 * (x^2 - t)" for x t :: real
      by (simp add: power_mult_distrib algebra_simps)
    show "martingale canonical_M canonical_F 0 (\<lambda>t w. (k * canonical_X t w)^2 - k^2 * t)"
      unfolding eq using martingale.scaleR_const[OF canonical.natural_driver.brownian_compensated_martingale, of "k^2"] by simp
  qed
  show ?thesis by (intro ito_horizon.intro driver ito_horizon_axioms.intro T)
qed

private lemma scaled_brownian_three_horizon:
  "ito_horizon canonical_M canonical_F (\<lambda>t w. 2 * canonical_X t w) (\<lambda>t _. 4 * t) 3"
  using scaled_brownian_horizon[of 3 2] by (simp add: power2_eq_square)

text \<open>The sum of W and 2W has clock 9t, not 5t. The non-step input t
  checks linearity of the completed integrals on all prefixes at once.\<close>

lemma brownian_time_input_driver_linear:
  defines "C \<equiv> \<lambda>k a t. ito_horizon.ito_terminal_integral canonical_M canonical_F
      (\<lambda>s w. k * canonical_X s w) (\<lambda>s _. a * s) t
      (ito_L2_class (ito_horizon.bracket_energy canonical_M canonical_F (\<lambda>s _. a * s) t) fst)"
  obtains I J K where
    "\<And>t. t \<in> {0..1} \<Longrightarrow> I t \<in> C 1 1 t"
    "\<And>t. t \<in> {0..1} \<Longrightarrow> J t \<in> C 2 4 t"
    "\<And>t. t \<in> {0..1} \<Longrightarrow> K t \<in> C 3 9 t"
    "AE w in canonical_M. \<forall>t\<in>{0..1}. K t w = I t w + J t w"
    "integral\<^sup>L canonical_M (\<lambda>w. (I 1 w)^2) = 1/3"
proof -
  interpret W: ito_horizon canonical_M canonical_F canonical_X "\<lambda>t _. t" 1
    by (intro ito_horizon.intro brownian_process_driver ito_horizon_axioms.intro) simp
  interpret V: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" 1
    using scaled_brownian_horizon[of 1 2] by (simp add: power2_eq_square)
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t w. 3 * canonical_X t w" "\<lambda>t _. 9 * t" 1
    using scaled_brownian_horizon[of 1 3] by (simp add: power2_eq_square)
  have eq: "(\<lambda>t w. 1 * canonical_X t w + 1 * (2 * canonical_X t w)) = (\<lambda>t w. 3 * canonical_X t w)"
    by (rule ext)+ simp
  have Z: "ito_horizon canonical_M canonical_F (\<lambda>t w. 1 * canonical_X t w + 1 * (2 * canonical_X t w)) (\<lambda>t _. 9 * t) 1"
    unfolding eq by (rule S.ito_horizon_axioms)
  have H: "fst \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F A 1)"
    if dr: "ito_horizon canonical_M canonical_F X A 1" for X A
  proof -
    interpret R: ito_horizon canonical_M canonical_F X A 1 by (rule dr)
    have pred: "predictable_process canonical_M canonical_F 0 (\<lambda>t _. t)"
      by (rule canonical.natural.afp.predictable_process_const') measurable
    have m: "(fst :: (real \<times> _) \<Rightarrow> real) \<in> borel_measurable R.bracket_energy"
      using measurable_restrict_space1[OF predictable_process.predictable[OF pred], of R.energy_carrier]
      by (simp add: case_prod_unfold cong: measurable_cong_sets)
    have sq: "(\<lambda>z. (fst z)^2) \<in> borel_measurable R.bracket_energy" by (rule borel_measurable_power[OF m])
    have i: "integrable R.bracket_energy (\<lambda>z. (fst z)^2)"
    proof (rule finite_measure.integrable_const_bound[OF R.finite_bracket_energy _ sq, where B=1])
      show "AE z in R.bracket_energy. norm ((fst z)^2) \<le> 1"
        by (rule AE_I2) (auto intro!: power_le_one simp: abs_of_nonneg)
    qed
    show ?thesis using m i by (simp add: ito_L2_space_iff)
  qed
  note h = H[OF W.ito_horizon_axioms] H[OF V.ito_horizon_axioms] H[OF S.ito_horizon_axioms]
  obtain I where I: "\<And>t. t \<in> {0..1} \<Longrightarrow> I t \<in> W.ito_integral_at fst t"
    and cI: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. I t w)"
    by (rule W.ito_integral_process_exists[OF h(1)]) blast
  obtain J where J: "\<And>t. t \<in> {0..1} \<Longrightarrow> J t \<in> V.ito_integral_at fst t"
    and cJ: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)"
    by (rule V.ito_integral_process_exists[OF h(2)]) blast
  obtain K where K: "\<And>t. t \<in> {0..1} \<Longrightarrow> K t \<in> S.ito_integral_at fst t"
    and cK: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. K t w)"
    by (rule S.ito_integral_process_exists[OF h(3)]) blast
  have cont: "AE w in canonical_M. continuous_on {0..1} (\<lambda>t. L t w)"
    if "AE w in canonical_M. continuous_on {0..} (\<lambda>t. L t w)" for L :: "real \<Rightarrow> _ \<Rightarrow> real"
    using that by eventually_elim (rule continuous_on_subset, auto)
  have ae: "AE w in canonical_M. \<forall>t\<in>{0..1}. K t w = I t w + J t w"
    using ito_integral_process_driver_linear[OF W.ito_horizon_axioms V.ito_horizon_axioms Z h,
      unfolded eq, OF I J K cont[OF cI] cont[OF cJ] cont[OF cK]] by simp
  obtain U where U: "U \<in> W.ito_integral_at fst 1" and m: "integral\<^sup>L canonical_M (\<lambda>w. (U w)^2) = 1/3"
    by (rule brownian_time_input_terminal_second_moment) blast
  have I1: "I 1 \<in> W.ito_integral_at fst 1" by (rule I) simp
  obtain R where eqR: "W.ito_integral_at fst 1 = ito_L2_class canonical_M R"
    using W.ito_integral_at_class[OF _ _ h(1), of 1] by auto
  have l2: "I 1 \<in> ito_L2_space canonical_M" "U \<in> ito_L2_space canonical_M"
    using I1[unfolded eqR] U[unfolded eqR] by (simp_all add: ito_L2_class_def)
  have meas: "(\<lambda>w. (I 1 w)^2) \<in> borel_measurable canonical_M" "(\<lambda>w. (U w)^2) \<in> borel_measurable canonical_M"
    using l2 unfolding ito_L2_space_iff by (blast intro: borel_measurable_power)+
  have ae1: "AE w in canonical_M. I 1 w = U w"
    using I1[unfolded eqR] U[unfolded eqR] unfolding ito_L2_class_def
    by (auto elim!: eventually_elim2)
  have "integral\<^sup>L canonical_M (\<lambda>w. (I 1 w)^2) = integral\<^sup>L canonical_M (\<lambda>w. (U w)^2)"
    by (rule integral_cong_AE[OF meas]) (use ae1 in \<open>eventually_elim; simp\<close>)
  with m have moment: "integral\<^sup>L canonical_M (\<lambda>w. (I 1 w)^2) = 1/3" by simp
  show thesis using I J K ae moment by (intro that[of I J K]) (simp_all add: C_def)
qed

lemma scaled_brownian_supplied_bracket_unique:
  assumes "ito_driver canonical_M canonical_F (\<lambda>t w. 2 * canonical_X t w) B"
  shows "AE w in canonical_M. \<forall>t\<ge>0. B t w = 4 * t"
proof -
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  show ?thesis using S.supplied_bracket_unique[OF assms] by eventually_elim auto
qed

lemma shifted_scaled_brownian_capped_dyadic_qvar:
  assumes T: "0 \<le> T"
  defines "X \<equiv> \<lambda>t w. 2 * canonical_X t w + 7"
  obtains A and S :: "nat \<Rightarrow> _ \<Rightarrow> real" where
    "ito_driver canonical_M canonical_F X A"
    "AE w in canonical_M. \<forall>t\<ge>0. A t w = 4 * t"
    "\<And>n. S n \<in> borel_measurable canonical_M" "\<And>n w. 0 \<le> S n w"
    "AE w in canonical_M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - 4 * t\<bar>)"
    "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure canonical_M {w\<in>space canonical_M. e < S n w}) \<longlonglongrightarrow> 0"
proof -
  interpret W: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  interpret WM: martingale canonical_M canonical_F 0 "\<lambda>t w. 2 * canonical_X t w" by (rule W.X_martingale)
  have const: "martingale canonical_M canonical_F 0 (\<lambda>_ _. (7::real))" by (rule canonical.natural.afp.martingale_const_fun) simp_all
  have X: "martingale canonical_M canonical_F 0 X" unfolding X_def
    by (rule martingale.add[OF W.X_martingale const])
  have sq: "integrable canonical_M (\<lambda>w. (X t w)^2)" if t: "0 \<le> t" for t
  proof -
    have L: "(\<lambda>w. 2 * canonical_X t w) \<in> ito_L2_space canonical_M"
      using W.X_square_integrable[OF t] WM.random_variable[OF t] by (simp add: ito_L2_space_iff)
    have K: "(\<lambda>_. (7::real)) \<in> ito_L2_space canonical_M"
      by (simp add: ito_L2_space_iff)
    show ?thesis using spaceN_add[OF L K] by (simp add: X_def ito_L2_space_iff plus_fun_def)
  qed
  have c: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. X t w)"
    using ito_driver.X_continuous[OF brownian_process_driver] unfolding X_def by eventually_elim (intro continuous_intros)
  note F = canonical.natural.filtered_probability_space_axioms
  obtain A where A: "ito_driver canonical_M canonical_F X A"
    by (rule filtered_probability_space.continuous_square_integrable_martingale_bracket[OF F X _ c])
      ((rule sq, assumption) | (rule that, assumption))+
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  have cent: "ito_driver canonical_M canonical_F (\<lambda>t w. X t w - X 0 w) (\<lambda>t _. 4 * t)"
    by (rule filtered_probability_space.ito_driver_martingale_cong[OF F W.ito_driver_axioms
          filtered_probability_space.martingale_centered[OF F X]])
      (use init in \<open>eventually_elim, simp add: X_def\<close>)
  have known: "ito_driver canonical_M canonical_F X (\<lambda>t _. 4 * t)"
    by (rule filtered_probability_space.ito_driver_uncenter[OF F X _ c cent]) (rule sq, assumption)
  have id: "AE w in canonical_M. \<forall>t\<ge>0. A t w = 4 * t"
    by (rule ito_driver.supplied_bracket_unique[OF A known])
  obtain S where Sm: "\<And>n. S n \<in> borel_measurable canonical_M" and S0: "\<And>n w. 0 \<le> S n w"
    and sup: "AE w in canonical_M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
    and lim: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure canonical_M {w\<in>space canonical_M. e < S n w}) \<longlonglongrightarrow> 0"
    by (rule ito_driver.capped_dyadic_qvar_uniform_in_probability[OF A T]) (rule that, assumption+)
  have sup': "AE w in canonical_M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - 4 * t\<bar>)"
    using id sup
  proof eventually_elim
    fix w assume clock: "\<forall>t\<ge>0. A t w = 4 * t"
      and errors: "\<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
    show "\<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - 4 * t\<bar>)"
    proof
      fix n
      show "S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - 4 * t\<bar>)"
        unfolding errors[rule_format, of n] by (rule SUP_cong[OF refl]) (use clock in auto)
    qed
  qed
  show thesis by (rule that[OF A id Sm S0 sup' lim]) assumption
qed

lemma scaled_brownian_two_cell_second_moment:
  "integral\<^sup>L canonical_M (\<lambda>w. (ito_grid_sum (\<lambda>t v. 2 * canonical_X t v) 0 [1,3] two_cell_coeff 3 w)^2) = 24"
  using deterministic_clock_two_cell_second_moment[OF scaled_brownian_three_horizon] by simp

lemma scaled_brownian_stopped_support_zero_stop:
  defines "H \<equiv> \<lambda>(s::real) (w::real \<Rightarrow> real). (0::real)"
    and "G \<equiv> \<lambda>(s::real) (w::real \<Rightarrow> real). (1::real)"
  obtains U B where "ito_driver canonical_M canonical_F U B"
    "AE w in canonical_M. \<forall>t\<ge>0. U t w = 2 * canonical_X 0 w \<and> B t w = 0"
    "case_prod G \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F B 3)"
    "AE z in ito_horizon.bracket_energy canonical_M canonical_F B 3. case_prod H z = case_prod G z"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> ito_horizon.ito_integral_at canonical_M canonical_F U B (case_prod G) t =
      ito_L2_class canonical_M 0"
    "\<And>s w. 0 < s \<Longrightarrow> H s w \<noteq> G s w"
proof -
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  let ?\<tau> = "\<lambda>_::real \<Rightarrow> real. (0::ennreal)"
  have stop: "ito_stopping_time canonical_M canonical_F ?\<tau>" by (rule filtered_probability_space.ito_stopping_time_const[OF canonical.natural.filtered_probability_space_axioms])
  obtain U B where D: "ito_driver canonical_M canonical_F U B"
    and id: "AE w in canonical_M. \<forall>t\<ge>0. U t w = 2 * canonical_X 0 w \<and> B t w = 0"
    proof (rule S.ito_stopped_driver[OF stop])
    fix U B assume D: "ito_driver canonical_M canonical_F U B"
      and id: "AE w in canonical_M. \<forall>t\<ge>0. U t w = 2 * canonical_X (ito_stop ?\<tau> t w) w \<and> B t w = 4 * ito_stop ?\<tau> t w"
    show thesis by (rule that[OF D]) (use id in \<open>eventually_elim, simp\<close>)
  qed
  interpret R: ito_horizon canonical_M canonical_F U B 3
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
  have eq: "AE w in canonical_M. \<forall>t\<ge>0. B t w = 4 * ito_stop ?\<tau> t w"
    using id by eventually_elim simp
  have pred: "predictable_process canonical_M canonical_F 0 H" "predictable_process canonical_M canonical_F 0 G"
    unfolding H_def G_def by (rule canonical.natural.afp.predictable_process_const', simp)+
  have ag: "AE w in canonical_M. \<forall>s\<in>{0<..ito_stop ?\<tau> 3 w}. H s w = G s w" by simp
  have zero: "case_prod H = 0" by (simp add: H_def fun_eq_iff case_prod_unfold)
  have h: "case_prod H \<in> ito_L2_space R.bracket_energy" unfolding zero by simp
  note cong = S.prefix.stopped_bracket_support_integral_cong[OF D eq pred ag h]
  have ae: "AE z in R.bracket_energy. case_prod H z = case_prod G z"
    by (rule S.prefix.stopped_bracket_support_energy_AE[OF D eq pred ag])
  show thesis
  proof (rule that[OF D id cong(1) ae])
    fix t :: real assume t: "t \<in> {0..3}"
    interpret p: ito_horizon canonical_M canonical_F U B t
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) (use t in auto)
    show "R.ito_integral_at (case_prod G) t = ito_L2_class canonical_M 0"
      unfolding cong(2)[OF t, symmetric] zero by (rule p.ito_terminal_integral_zero)
  next
    show "H s w \<noteq> G s w" if "0 < s" for s w by (simp add: H_def G_def)
  qed
qed

lemma scaled_brownian_two_cell_process_maximal:
  defines "J \<equiv> ito_grid_sum (\<lambda>t v. 2 * canonical_X t v) 0 [1,3] two_cell_coeff"
  obtains D where "D \<in> ito_L2_space canonical_M"
    "AE w in canonical_M. D w = (SUP t\<in>{0..3}. \<bar>J t w\<bar>)"
    "integral\<^sup>L canonical_M (\<lambda>w. (D w)^2) \<le> 96"
proof -
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t v. 2 * canonical_X t v" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  let ?H = "case_prod (ito_step 0 [1,3] two_cell_coeff)"
  have p: "ito_partition 0 3 [1,3]" "ito_past_measurable canonical_F 0 [1,3] two_cell_coeff" by simp_all
  have g: "S.ito_energy_grid [1,3] two_cell_coeff"
    by (intro S.ito_energy_grid_bounded[OF p, where K="\<lambda>_. 2"]) simp
  note J = S.ito_grid_sum_process[OF g, folded J_def]
  have adap: "adapted canonical_F J borel"
    using adapted_process.adapted[OF martingale.axioms(2)[OF J(3)]]
    unfolding adapted_def adapted_on_def by blast
  have c: "AE w in canonical_M. continuous_on {0..3} (\<lambda>t. J t w)"
    using J(5) by eventually_elim (auto intro: continuous_on_subset)
  have rep: "J t \<in> S.ito_integral_at ?H t" if "t \<in> {0..3}" for t
    unfolding J_def by (rule S.ito_grid_sum_fixed_time_class[OF _ _ g]) (use that in auto)
  have E: "integral\<^sup>L S.bracket_energy (\<lambda>z. (?H z)^2) = 24"
    using S.ito_terminal_integral_second_moment(2)[OF S.ito_energy_grid_L2(1)[OF g] rep[of 3]]
      scaled_brownian_two_cell_second_moment[folded J_def] by simp
  show thesis
  proof (rule S.ito_integral_process_maximal[OF S.ito_energy_grid_L2(1)[OF g] adap J(2) rep c])
    fix D assume "D \<in> ito_L2_space canonical_M" "\<forall>w. 0 \<le> D w"
      "AE w in canonical_M. \<forall>t\<in>{0..3}. \<bar>J t w\<bar> \<le> D w"
      "AE w in canonical_M. D w = (SUP t\<in>{0..3}. \<bar>J t w\<bar>)"
      "integral\<^sup>L canonical_M (\<lambda>w. (D w)^2) \<le> 4 * integral\<^sup>L S.bracket_energy (\<lambda>z. (?H z)^2)"
    then show thesis by (intro that[of D]) (simp_all add: E)
  qed
qed

lemma stopped_scaled_brownian_square_formula:
  obtains \<tau> U B P I where
    "ito_stopping_time canonical_M canonical_F \<tau>"
    "\<not> (AE w in canonical_M. \<tau> w \<le> ennreal 1)"
    "ito_horizon canonical_M canonical_F U B 1"
    "predictable_process canonical_M canonical_F 0 P"
    "progressive_process canonical_M canonical_F 0 I"
    "\<And>t. t \<in> {0..1} \<Longrightarrow> I t \<in>
      ito_horizon.ito_integral_at canonical_M canonical_F U B (case_prod P) t"
    "AE w in canonical_M. \<forall>t\<ge>0. P t w = U t w \<and>
      U t w = 2 * canonical_X (ito_stop \<tau> t w) w + 7 \<and> B t w = 4 * ito_stop \<tau> t w"
    "AE w in canonical_M. \<forall>t\<in>{0..1}. 2 * I t w =
      (2 * canonical_X (ito_stop \<tau> t w) w + 7)^2 - 7^2 - 4 * ito_stop \<tau> t w"
proof -
  interpret W: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  note F = canonical.natural.filtered_probability_space_axioms
  obtain \<tau> V B where stop: "\<And>j. ito_stopping_time canonical_M canonical_F (\<tau> j)"
    and stage: "\<And>j. ito_driver canonical_M canonical_F (V j) (B j)"
    and samples: "AE w in canonical_M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> V j t w = 2 * canonical_X (ito_stop (\<tau> j) t w) w - 2 * canonical_X 0 w \<and>
        \<bar>V j t w\<bar> \<le> real (Suc j)) \<and>
      (\<forall>j k t. j \<le> k \<longrightarrow> 0 \<le> t \<longrightarrow> B j t w = B k (ito_stop (\<tau> j) t w) w)"
    by (rule filtered_probability_space.martingale_bounded_bracket_stages[OF F W.X_martingale W.X_continuous]) blast
  obtain j where live: "\<not> (AE w in canonical_M. \<tau> j w \<le> ennreal 1)"
  proof (rule ccontr)
    assume "\<not> thesis"
    then have "\<forall>j. AE w in canonical_M. \<tau> j w \<le> ennreal 1" using that(1) by blast
    then have all: "AE w in canonical_M. \<forall>j. \<tau> j w \<le> ennreal 1" by (rule AE_all_countable[THEN iffD2])
    have some: "AE w in canonical_M. \<exists>j. ennreal 1 < \<tau> j w"
      using samples by eventually_elim (meson zero_le_one)
    from all some have "AE w in canonical_M. False" by eventually_elim (metis not_le)
    then show False by simp
  qed
  let ?V = "V j"
  let ?U = "\<lambda>t w. ?V t w + 7"
  let ?B = "B j"
  let ?s = "ito_stop (\<tau> j)"
  interpret V: ito_driver canonical_M canonical_F ?V ?B by (rule stage)
  interpret VM: martingale canonical_M canonical_F 0 ?V by (rule V.X_martingale)
  have stage_samples: "AE w in canonical_M. \<forall>t\<ge>0. ?V t w = 2 * canonical_X (?s t w) w - 2 * canonical_X 0 w \<and>
    \<bar>?V t w\<bar> \<le> real (Suc j)"
    using samples by eventually_elim blast
  have v: "AE w in canonical_M. \<forall>t\<ge>0. ?V t w = 2 * canonical_X (?s t w) w \<and> \<bar>?V t w\<bar> \<le> real (Suc j)"
    using stage_samples constructed_brownian_motion.init_0 by eventually_elim (simp only: mult_zero_right diff_zero)
  have v0: "AE w in canonical_M. ?V 0 w = 0"
    using v constructed_brownian_motion.init_0 by eventually_elim (simp add: ito_stop_def)
  have B: "AE w in canonical_M. \<forall>t\<ge>0. ?B t w = 4 * ?s t w"
    by (rule filtered_probability_space.stopped_bracket_compare[OF F W.ito_driver_axioms V.ito_driver_axioms stop]) (use v in \<open>eventually_elim, simp\<close>)
  have U: "martingale canonical_M canonical_F 0 ?U"
    by (rule martingale.add[OF V.X_martingale canonical.natural.afp.martingale_const_fun]) simp_all
  have sq: "integrable canonical_M (\<lambda>w. (?U t w)^2)" if t: "0 \<le> t" for t
  proof -
    have vt: "?V t \<in> ito_L2_space canonical_M"
      using VM.random_variable[OF t] V.X_square_integrable[OF t] by (simp add: ito_L2_space_iff)
    have k: "(\<lambda>_. 7 :: real) \<in> ito_L2_space canonical_M" by (simp add: ito_L2_space_iff)
    show ?thesis using spaceN_add[OF vt k] by (simp add: ito_L2_space_iff plus_fun_def)
  qed
  have c: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. ?U t w)"
    using V.X_continuous by eventually_elim (intro continuous_intros)
  have center: "ito_driver canonical_M canonical_F (\<lambda>t w. ?U t w - ?U 0 w) ?B"
    by (rule filtered_probability_space.ito_driver_martingale_cong[OF F V.ito_driver_axioms
      filtered_probability_space.martingale_centered[OF F U]])
      (use v0 in \<open>eventually_elim, simp\<close>)
  have Udriver: "ito_driver canonical_M canonical_F ?U ?B"
    by (rule filtered_probability_space.ito_driver_uncenter[OF F U _ c center]) (rule sq, assumption)
  interpret U: ito_horizon canonical_M canonical_F ?U ?B 1
    by (intro ito_horizon.intro Udriver ito_horizon_axioms.intro) simp
  let ?K = "real (Suc j) + 7"
  have K: "0 \<le> ?K" by simp
  have bound: "AE w in canonical_M. \<forall>t\<in>{0..1}. \<bar>?U t w\<bar> \<le> ?K"
    using v
  proof eventually_elim
    fix w assume v: "\<forall>t\<ge>0. ?V t w = 2 * canonical_X (?s t w) w \<and> \<bar>?V t w\<bar> \<le> real (Suc j)"
    show "\<forall>t\<in>{0..1}. \<bar>?U t w\<bar> \<le> ?K"
    proof
      fix t :: real assume "t \<in> {0..1}"
      then have "\<bar>?V t w\<bar> \<le> real (Suc j)" using v by auto
      moreover have "\<bar>?U t w\<bar> \<le> \<bar>?V t w\<bar> + 7" using abs_triangle_ineq[of "?V t w" "7::real"] by simp
      ultimately show "\<bar>?U t w\<bar> \<le> ?K" by linarith
    qed
  qed
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and I: "progressive_process canonical_M canonical_F 0 I"
    and eq: "AE w in canonical_M. \<forall>t\<ge>0. P t w = ?U t w"
    and rep: "\<And>t. t \<in> {0..1} \<Longrightarrow> I t \<in> U.ito_integral_at (case_prod P) t"
    and square: "AE w in canonical_M. \<forall>t\<in>{0..1}. (?U t w)^2 - (?U 0 w)^2 = 2 * I t w + ?B t w"
    by (rule U.bounded_driver_square_formula[OF K bound]) auto
  show thesis
  proof (rule that[OF stop[of j] live U.ito_horizon_axioms P I rep])
    show "AE w in canonical_M. \<forall>t\<ge>0. P t w = ?U t w \<and>
      ?U t w = 2 * canonical_X (?s t w) w + 7 \<and> ?B t w = 4 * ?s t w"
      using eq v B by eventually_elim simp
    show "AE w in canonical_M. \<forall>t\<in>{0..1}. 2 * I t w =
      (2 * canonical_X (?s t w) w + 7)^2 - 7^2 - 4 * ?s t w"
      using square v v0 B by eventually_elim (auto simp: algebra_simps)
  qed
qed

lemma bounded_driver_square_formula_zero_horizon:
  assumes D: "ito_driver M F X A" and K: "0 \<le> K" and b: "AE w in M. \<bar>X 0 w\<bar> \<le> K"
  obtains P I where "predictable_process M F 0 P" "progressive_process M F 0 I"
    "\<And>t. 0 \<le> t \<Longrightarrow> I t = 0"
    "I 0 \<in> ito_horizon.ito_integral_at M F X A (case_prod P) 0"
    "AE w in M. (X 0 w)^2 = (X 0 w)^2 + 2 * I 0 w + A 0 w"
proof -
  interpret D: ito_horizon M F X A 0 by (intro ito_horizon.intro D ito_horizon_axioms.intro) simp
  have bound: "AE w in M. \<forall>t\<in>{0..0}. \<bar>X t w\<bar> \<le> K" using b by simp
  obtain P I where P: "predictable_process M F 0 P" and I: "progressive_process M F 0 I"
    and zero: "I 0 = 0" and freeze: "\<And>t. 0 \<le> t \<Longrightarrow> I t = I 0"
    and rep: "\<And>t. t \<in> {0..0} \<Longrightarrow> I t \<in> D.ito_integral_at (case_prod P) t"
    and eq: "AE w in M. \<forall>t\<in>{0..0}. (X t w)^2 - (X 0 w)^2 = 2 * I t w + A t w"
    by (rule D.bounded_driver_square_formula[OF K bound]) (rule that, assumption+)
  have rep0: "I 0 \<in> D.ito_integral_at (case_prod P) 0" by (rule rep) simp
  show thesis
  proof (rule that[OF P I _ rep0])
    show "I t = 0" if "0 \<le> t" for t using freeze[OF that] zero by simp
    show "AE w in M. (X 0 w)^2 = (X 0 w)^2 + 2 * I 0 w + A 0 w"
      using eq by eventually_elim simp
  qed
qed

private abbreviation "crossing_outer_coeff \<equiv> \<lambda>(b::real) w. if b = 2 then (-1::real) else 3"
private abbreviation "crossing_product_coeff \<equiv> \<lambda>(b::real) w. if b = 1 then (-2::real) else if b = 2 then 1 else -3"

lemma scaled_brownian_crossing_grid_association:
  defines "X \<equiv> \<lambda>t w. 2 * canonical_X t w"
  shows "ito_grid_sum (ito_grid_sum X 0 [1,3] two_cell_coeff) 0 [2,3] crossing_outer_coeff t w =
    ito_grid_sum X 0 [1,2,3] crossing_product_coeff t w"
    "ito_grid_sum X 0 [1,2,3] crossing_product_coeff (5/2) w =
      -2 * (X 1 w - X 0 w) + (X 2 w - X 1 w) - 3 * (X (5/2) w - X 2 w)"
proof -
  have grid: "sorted_list_of_set (set [1,3] \<union> set [2,3] :: real set) = [1,2,3]"
    by (rule sorted_distinct_set_unique[OF sorted_sorted_list_of_set distinct_sorted_list_of_set])
      (simp_all only: set_sorted_list_of_set finite_Un finite_set, auto)
  have p: "ito_partition 0 3 [1,3]" and q: "ito_partition 0 3 [2,3]" by simp_all
  show "ito_grid_sum (ito_grid_sum X 0 [1,3] two_cell_coeff) 0 [2,3] crossing_outer_coeff t w =
    ito_grid_sum X 0 [1,2,3] crossing_product_coeff t w"
    unfolding ito_grid_sum_associate_refine[OF p q, unfolded grid]
    by (rule ito_grid_sum_cong) auto
  show "ito_grid_sum X 0 [1,2,3] crossing_product_coeff (5/2) w =
      -2 * (X 1 w - X 0 w) + (X 2 w - X 1 w) - 3 * (X (5/2) w - X 2 w)"
    by (simp add: min_def algebra_simps)
qed

lemma scaled_brownian_crossing_grid_process_association:
  defines "X \<equiv> \<lambda>t w. 2 * canonical_X t w"
    and "H \<equiv> ito_step 0 [1,3] two_cell_coeff"
    and "G \<equiv> case_prod (ito_step 0 [2,3] crossing_outer_coeff)"
  obtains J K I where "ito_driver canonical_M canonical_F J K" "progressive_process canonical_M canonical_F 0 I"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F X (\<lambda>t _. 4*t) (case_prod H) t"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at canonical_M canonical_F J K G t"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at canonical_M canonical_F X (\<lambda>t _. 4*t)
      (\<lambda>z. G z * case_prod H z) t"
    "AE w in canonical_M. (\<forall>t\<in>{0..3}. I t w = ito_grid_sum X 0 [1,2,3] crossing_product_coeff t w \<and>
      I t w = ito_grid_sum J 0 [2,3] crossing_outer_coeff t w) \<and>
      I (5/2) w = -2 * (X 1 w - X 0 w) + (X 2 w - X 1 w) - 3 * (X (5/2) w - X 2 w)"
proof -
  interpret S: ito_horizon canonical_M canonical_F X "\<lambda>t _. 4*t" 3
    unfolding X_def by (rule scaled_brownian_three_horizon)
  have p: "ito_partition 0 3 [1,3]" "ito_past_measurable canonical_F 0 [1,3] two_cell_coeff" by simp_all
  have q: "ito_partition 0 3 [2,3]" "ito_past_measurable canonical_F 0 [2,3] crossing_outer_coeff" by simp_all
  have r: "ito_partition 0 3 [1,2,3]" "ito_past_measurable canonical_F 0 [1,2,3] crossing_product_coeff" by simp_all
  have H: "predictable_process canonical_M canonical_F 0 H" unfolding H_def by (rule S.ito_step_predictable[OF p])
  have hg: "S.ito_energy_grid [1,3] two_cell_coeff"
    by (intro S.ito_energy_grid_bounded[OF p, where K="\<lambda>_. 2"]) simp
  have HL: "case_prod H \<in> ito_L2_space S.bracket_energy" unfolding H_def by (rule S.ito_energy_grid_L2(1)[OF hg])
  obtain J K where D: "ito_driver canonical_M canonical_F J K"
    and J: "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> S.ito_integral_at (case_prod H) t"
    and clock: "AE w in canonical_M. \<forall>t\<ge>0. S.bracket.ito_path_energy H (min t 3) w < top \<and>
      K t w = enn2real (S.bracket.ito_path_energy H (min t 3) w)"
    by (rule S.ito_integral_process_bracket_exists[OF H HL]) blast
  interpret U: ito_horizon canonical_M canonical_F J K 3
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
  have qg: "U.ito_energy_grid [2,3] crossing_outer_coeff"
    by (intro U.ito_energy_grid_bounded[OF q, where K="\<lambda>_. 3"]) simp
  have GL: "G \<in> ito_L2_space U.bracket_energy" unfolding G_def by (rule U.ito_energy_grid_L2(1)[OF qg])
  obtain I where I: "progressive_process canonical_M canonical_F 0 I"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> U.ito_integral_at G t"
    "AE w in canonical_M. continuous_on {0..} (\<lambda>t. I t w)"
    by (rule U.ito_integral_process_progressive_exists[OF GL]) blast
  let ?p = "\<lambda>z. G z * case_prod H z"
  have rep: "I t \<in> S.ito_integral_at ?p t" if t: "t \<in> {0..3}" for t
  proof -
    have "U.ito_integral_at G t = S.ito_integral_at ?p t"
      by (rule S.ito_integral_at_associate[OF H HL D J clock GL t]) assumption
    with I(2)[OF t] show ?thesis by simp
  qed
  let ?R = "ito_grid_sum X 0 [1,2,3] crossing_product_coeff"
  have rg: "S.ito_energy_grid [1,2,3] crossing_product_coeff"
    by (intro S.ito_energy_grid_bounded[OF r, where K="\<lambda>_. 3"]) simp
  have prod: "?p = case_prod (ito_step 0 [1,2,3] crossing_product_coeff)"
    by (rule ext, rename_tac z, case_tac z) (auto simp: H_def G_def)
  have Z: "?R t \<in> S.ito_integral_at ?p t" if t: "t \<in> {0..3}" for t
    using t unfolding prod by (auto intro: S.ito_grid_sum_fixed_time_class[OF _ _ rg])
  have cont: "AE w in canonical_M. continuous_on {0..3} (\<lambda>t. I t w)"
    "AE w in canonical_M. continuous_on {0..3} (\<lambda>t. ?R t w)"
    using I(3) S.ito_grid_sum_process(5)[OF rg] by (eventually_elim; auto intro: continuous_on_subset)+
  have eq: "AE w in canonical_M. \<forall>t\<in>{0..3}. I t w = ?R t w"
    by (rule S.ito_integral_process_associate(1)[OF H HL D J clock GL I(2) Z cont]) assumption+
  have eqJ: "AE w in canonical_M. \<forall>t\<in>{0..3}. I t w = ito_grid_sum J 0 [2,3] crossing_outer_coeff t w"
    by (rule U.ito_integral_process_grid[OF qg _ cont(1)]) (rule I(2)[unfolded G_def], assumption)
  show thesis
  proof (rule that[OF D I(1)])
    show "J t \<in> S.ito_integral_at (case_prod H) t" if "t \<in> {0..3}" for t by (rule J[OF that])
    show "I t \<in> U.ito_integral_at G t" if "t \<in> {0..3}" for t by (rule I(2)[OF that])
    show "I t \<in> S.ito_integral_at ?p t" if "t \<in> {0..3}" for t by (rule rep[OF that])
  next
    from eq eqJ show "AE w in canonical_M. (\<forall>t\<in>{0..3}. I t w = ?R t w \<and>
        I t w = ito_grid_sum J 0 [2,3] crossing_outer_coeff t w) \<and>
        I (5/2) w = -2 * (X 1 w - X 0 w) + (X 2 w - X 1 w) - 3 * (X (5/2) w - X 2 w)"
    proof eventually_elim
      fix w assume W: "\<forall>t\<in>{0..3}. I t w = ?R t w" "\<forall>t\<in>{0..3}. I t w = ito_grid_sum J 0 [2,3] crossing_outer_coeff t w"
      have half: "(5/2::real) \<in> {0..3}" by simp
      have "I (5/2) w = -2 * (X 1 w - X 0 w) + (X 2 w - X 1 w) - 3 * (X (5/2) w - X 2 w)"
        using bspec[OF W(1) half] scaled_brownian_crossing_grid_association(2)[of w] unfolding X_def by simp
      with W show "(\<forall>t\<in>{0..3}. I t w = ?R t w \<and> I t w = ito_grid_sum J 0 [2,3] crossing_outer_coeff t w) \<and>
        I (5/2) w = -2 * (X 1 w - X 0 w) + (X 2 w - X 1 w) - 3 * (X (5/2) w - X 2 w)"
        by blast
    qed
  qed
qed

lemma scaled_brownian_two_cell_integral_bracket:
  obtains J K where "ito_driver canonical_M canonical_F J K"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    "AE w in canonical_M. \<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
    "\<And>C. ito_driver canonical_M canonical_F J C \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<ge>0. C t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
proof -
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t v. 2 * canonical_X t v" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  let ?H = "ito_step 0 [1,3] two_cell_coeff"
  let ?k = "\<lambda>t::real. 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
  have p: "ito_partition 0 3 [1,3]" "ito_past_measurable canonical_F 0 [1,3] two_cell_coeff" by simp_all
  have g: "S.ito_energy_grid [1,3] two_cell_coeff"
    by (intro S.ito_energy_grid_bounded[OF p, where K="\<lambda>_. 2"]) simp
  obtain J K where D: "ito_driver canonical_M canonical_F J K"
    and rep: "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> S.ito_integral_at (case_prod ?H) t"
    and eq: "AE w in canonical_M. \<forall>t\<ge>0. S.bracket.ito_path_energy ?H (min t 3) w < top \<and>
      K t w = enn2real (S.bracket.ito_path_energy ?H (min t 3) w)"
    by (rule S.ito_integral_process_bracket_exists[OF S.ito_step_predictable[OF p] S.ito_energy_grid_L2(1)[OF g]]) blast
  have path: "S.bracket.ito_path_energy ?H u w = ennreal (?k u)"
    if u: "u \<in> {0..3}" and good: "w \<in> S.bracket_good" for u w
  proof -
    have u0: "0 \<le> u" using u by simp
    interpret U: ito_bracket_prefix canonical_M canonical_F "\<lambda>t _. 4 * t" u
      by (intro ito_bracket_prefix.intro[OF S.bracket.ito_bracket_axioms] ito_bracket_prefix_axioms.intro u0)
    let ?N = "U.bracket_kernel w"
    let ?a = "\<lambda>s. 4 * indicator {0<..1::real} s :: ennreal"
    let ?b = "\<lambda>s. indicator {1<..3::real} s :: ennreal"
    have sq: "ennreal ((?H s w)^2) = ?a s + ?b s" for s
      by (auto simp: indicator_def power2_eq_square)
    have cells: "{0<..1::real} \<in> sets ?N" "{1<..3::real} \<in> sets ?N" by simp_all
    have ma: "?a \<in> borel_measurable ?N"
      by (intro borel_measurable_times_ennreal borel_measurable_const borel_measurable_indicator[OF cells(1)])
    have mb: "?b \<in> borel_measurable ?N" by (rule borel_measurable_indicator[OF cells(2)])
    have clock: "U.bracket_clock w s = 4 * s" if "s \<in> {0..u}" for s
      using that good by (simp add: U.bracket_clock_def min.absorb1 max.absorb2)
    have a: "emeasure ?N {0<..1} = ennreal (4 * min u 1)" using u0
      by (simp add: U.bracket_kernel_Ioc clock)
    have b: "emeasure ?N {1<..3} = ennreal (4 * max 0 (u - 1))"
      using u by (cases "1 \<le> u") (auto simp: U.bracket_kernel_Ioc clock min.absorb1 max.absorb2)
    have "S.bracket.ito_path_energy ?H u w = 4 * ennreal (4 * min u 1) + ennreal (4 * max 0 (u - 1))"
      unfolding S.bracket.ito_path_energy_def sq nn_integral_add[OF ma mb]
        nn_integral_cmult_indicator[OF cells(1)] nn_integral_indicator[OF cells(2)] a b by (rule refl)
    also have "\<dots> = ennreal (?k u)" using u
      by (simp add: min.absorb1 ennreal_mult' ennreal_plus)
    finally show ?thesis .
  qed
  have ke: "AE w in canonical_M. \<forall>t\<ge>0. K t w = ?k t"
    using eq S.bracket_good_properties[THEN conjunct2, THEN conjunct1]
  proof eventually_elim
    fix w assume eq: "\<forall>t\<ge>0. S.bracket.ito_path_energy ?H (min t 3) w < top \<and>
      K t w = enn2real (S.bracket.ito_path_energy ?H (min t 3) w)" and good: "w \<in> S.bracket_good"
    show "\<forall>t\<ge>0. K t w = ?k t"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have u: "min t 3 \<in> {0..3}" using t by simp
      have nonneg: "0 \<le> ?k (min t 3)" using t by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
      have "K t w = ?k (min t 3)" using eq[rule_format, OF t, THEN conjunct2]
        by (simp only: path[OF u good] enn2real_ennreal[OF nonneg])
      then show "K t w = ?k t" by (simp add: min.assoc)
    qed
  qed
  show thesis
  proof (rule that[OF D _ ke])
    fix t :: real assume "t \<in> {0..3}"
    then show "J t \<in> S.ito_integral_at (case_prod ?H) t" by (rule rep)
  next
    fix C assume C: "ito_driver canonical_M canonical_F J C"
    have same: "AE w in canonical_M. \<forall>t\<ge>0. C t w = K t w"
      by (rule ito_driver.supplied_bracket_unique[OF C D])
    show "AE w in canonical_M. \<forall>t\<ge>0. C t w = ?k t"
      using same ke
    proof eventually_elim
      fix w assume a: "\<forall>t\<ge>0. C t w = K t w" and b: "\<forall>t\<ge>0. K t w = ?k t"
      show "\<forall>t\<ge>0. C t w = ?k t" by (intro allI impI) (simp only: a[rule_format] b[rule_format])
    qed
  qed
qed


lemma scaled_brownian_two_cell_weighted_qvar:
  obtains J K r where "ito_driver canonical_M canonical_F J K" "strict_mono r"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    "AE w in canonical_M. uniform_limit {0..3}
      (\<lambda>j t. capped_dyadic_weighted_qvar J 3 (\<lambda>_ _. -2) (r j) t w)
      (\<lambda>t. -2 * (16 * min t 1 + 4 * max 0 (min t 3 - 1))) sequentially"
    "\<And>n t w. capped_dyadic_weighted_qvar J 0 (\<lambda>_ _. -2) n t w = 0"
proof -
  obtain J K where D: "ito_driver canonical_M canonical_F J K"
    and rep: "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    and clock: "AE w in canonical_M. \<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
    by (rule scaled_brownian_two_cell_integral_bracket) blast
  interpret J: ito_driver canonical_M canonical_F J K by (rule D)
  interpret K: ito_bracket_prefix canonical_M canonical_F K 3
    by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro J.bracket.ito_bracket_axioms) simp
  obtain r where r: "strict_mono r" and Q:
    "AE w in canonical_M. uniform_limit {0..3} (\<lambda>j t. capped_dyadic_qvar J 3 (r j) t w) (\<lambda>t. K t w) sequentially"
    by (rule ito_driver.capped_dyadic_qvar_uniform_AE_subsequence[OF D, where T=3]) (simp, blast)
  let ?W = "\<lambda>j t w. capped_dyadic_weighted_qvar J 3 (\<lambda>_ _. -2) (r j) t w"
  let ?I = "\<lambda>w t. LINT s:{0<..t}|K.bracket_kernel w. -2::real"
  let ?clock = "\<lambda>t::real. 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
  have U: "AE w in canonical_M. uniform_limit {0..3} (\<lambda>j t. ?W j t w) (?I w) sequentially"
    by (rule ito_driver.capped_dyadic_weighted_qvar_AE[OF D _ r Q]) (simp_all add: continuous_const)
  have limit: "AE w in canonical_M. uniform_limit {0..3} (\<lambda>j t. ?W j t w) (\<lambda>t. -2 * ?clock t) sequentially"
    using U clock J.bracket_good_properties[THEN conjunct2, THEN conjunct1]
  proof eventually_elim
    fix w assume U: "uniform_limit {0..3} (\<lambda>j t. ?W j t w) (?I w) sequentially"
      and clock: "\<forall>t\<ge>0. K t w = ?clock t" and good: "w \<in> J.bracket_good"
    have I: "?I w t = -2 * ?clock t" if t: "t \<in> {0..3}" for t
    proof -
      have em: "emeasure (K.bracket_kernel w) {0<..t} = ennreal (?clock t)"
        using t good clock by (simp add: K.bracket_kernel_Ioc K.bracket_clock_def min.absorb2 max.absorb2)
      have nonneg: "0 \<le> ?clock t" using t by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
      have mass: "measure (K.bracket_kernel w) {0<..t} = ?clock t"
        unfolding measure_def em by (rule enn2real_ennreal[OF nonneg])
      show ?thesis using mass em by (subst set_integral_const) (simp_all add: mult.commute)
    qed
    show "uniform_limit {0..3} (\<lambda>j t. ?W j t w) (\<lambda>t. -2 * ?clock t) sequentially"
      by (rule uniform_limit_cong'[THEN iffD1, OF _ I U]) simp
  qed
  show thesis by (rule that[OF D r _ limit]) (rule rep, assumption, simp)
qed

lemma scaled_brownian_two_cell_capped_dyadic_integral:
  obtains J K P I r where "ito_driver canonical_M canonical_F J K" "strict_mono r"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    "predictable_process canonical_M canonical_F 0 P" "progressive_process canonical_M canonical_F 0 I"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at canonical_M canonical_F J K (case_prod P) t"
    "\<And>w. capped_dyadic_stieltjes_sum 3 (\<lambda>s. 1 + min 2 \<bar>J s w\<bar>) (\<lambda>s. J s w) 1 2 =
      (1 + min 2 \<bar>J 0 w\<bar>) * (J (3/2) w - J 0 w) +
      (1 + min 2 \<bar>J (3/2) w\<bar>) * (J 2 w - J (3/2) w)"
    "AE w in canonical_M.
      let G = (\<lambda>s w. 1 + min 2 \<bar>J s w\<bar>) in
      (\<forall>t\<in>{0..3}. P t w = G t w) \<and>
      (\<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)) \<and>
      uniform_limit {0..3}
        (\<lambda>j. capped_dyadic_stieltjes_sum 3 (\<lambda>s. G s w) (\<lambda>s. J s w) (r j)) (\<lambda>t. I t w) sequentially \<and>
      uniform_limit {0..3} (\<lambda>j t. capped_dyadic_qvar J 3 (r j) t w) (\<lambda>t. K t w) sequentially \<and>
      uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar J 3 G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K 3 w. G s w) sequentially"
proof -
  obtain J K where D: "ito_driver canonical_M canonical_F J K"
    and rep: "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    and clock: "AE w in canonical_M. \<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
    by (rule scaled_brownian_two_cell_integral_bracket) blast
  interpret J: ito_horizon canonical_M canonical_F J K 3
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
  interpret Jm: martingale canonical_M canonical_F 0 J by (rule J.X_martingale)
  let ?G = "\<lambda>s w. 1 + min 2 \<bar>J s w\<bar>"
  have G: "adapted_on {0..3} canonical_F ?G borel"
    unfolding adapted_on_def by (intro ballI borel_measurable_add borel_measurable_min borel_measurable_abs
      borel_measurable_const Jm.adapted) simp
  have c: "AE w in canonical_M. continuous_on {0..3} (\<lambda>s. ?G s w)"
    using J.X_continuous
  proof eventually_elim
    fix w assume Jc: "continuous_on {0..} (\<lambda>s. J s w)"
    have "continuous_on {0..3} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF Jc]) simp
    then show "continuous_on {0..3} (\<lambda>s. ?G s w)" by (intro continuous_intros)
  qed
  have b: "AE w in canonical_M. \<forall>t\<in>{0..3}. \<bar>?G t w\<bar> \<le> 3"
    by (intro AE_I2 ballI) (simp add: abs_of_nonneg min_def)
  obtain P I E where P: "predictable_process canonical_M canonical_F 0 P"
    and eq: "AE w in canonical_M. \<forall>t\<in>{0..3}. P t w = ?G t w"
    and I: "progressive_process canonical_M canonical_F 0 I"
      "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> J.ito_integral_at (case_prod P) t"
    and E: "\<And>n. E n \<in> ito_L2_space canonical_M"
      "AE w in canonical_M. \<forall>n. \<forall>t\<in>{0..3}.
        \<bar>capped_dyadic_stieltjes_sum 3 (\<lambda>s. ?G s w) (\<lambda>s. J s w) n t - I t w\<bar> \<le> E n w"
      "(\<lambda>n. integral\<^sup>L canonical_M (\<lambda>w. (E n w)^2)) \<longlonglongrightarrow> 0"
    by (rule J.bounded_adapted_capped_dyadic_integral[OF G c _ b]) (simp, blast)
  let ?U = "\<lambda>r w. uniform_limit {0..3}
    (\<lambda>j. capped_dyadic_stieltjes_sum 3 (\<lambda>s. ?G s w) (\<lambda>s. J s w) (r j)) (\<lambda>t. I t w) sequentially"
  let ?Q = "\<lambda>r w. uniform_limit {0..3} (\<lambda>j t. capped_dyadic_qvar J 3 (r j) t w) (\<lambda>t. K t w) sequentially"
  obtain r where r: "strict_mono r" and UQ: "AE w in canonical_M. ?U r w \<and> ?Q r w"
    by (rule J.capped_dyadic_integral_qvar_uniform_AE_subsequence[OF E]) blast
  have W: "AE w in canonical_M. uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar J 3 ?G (r j) t w)
    (\<lambda>t. LINT s:{0<..t}|J.bracket_kernel w. ?G s w) sequentially"
    by (rule J.capped_dyadic_weighted_qvar_AE[OF J.horizon_nonnegative r _ c])
      (use UQ in \<open>eventually_elim, simp\<close>)
  have cell: "capped_dyadic_stieltjes_sum 3 (\<lambda>s. ?G s w) (\<lambda>s. J s w) 1 2 =
      ?G 0 w * (J (3/2) w - J 0 w) + ?G (3/2) w * (J 2 w - J (3/2) w)" for w
    by (simp add: capped_dyadic_stieltjes_sum_def numeral_2_eq_2 sum.lessThan_Suc min_def)
  show thesis
    by (rule that[OF D r _ P I(1) _ cell], rule rep, assumption, rule I(2), assumption)
      (use eq clock UQ W in \<open>simp only: Let_def, eventually_elim, simp\<close>)
qed

lemma scaled_brownian_signed_integral_clock_transport:
  fixes T :: real
  assumes T: "0 \<le> T"
  obtains J K where "ito_driver canonical_M canonical_F J K"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>s w. 2 * canonical_X s w) (\<lambda>s _. 4 * s) (\<lambda>_. -2) t"
    "AE w in canonical_M. \<forall>t\<in>{0..T}.
      set_integrable (ito_bracket_prefix.bracket_kernel canonical_M K T w) {0<..t} (\<lambda>_. -1::real) \<and>
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K T w. -1) = -16 * t"
proof -
  interpret D: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t w. 2 * canonical_X t w" "\<lambda>t _. 4 * t" T
    by (intro ito_horizon.intro[OF D.ito_driver_axioms] ito_horizon_axioms.intro T)
  interpret S: finite_measure S.bracket_energy by (rule S.finite_bracket_energy)
  let ?H = "\<lambda>(_::real) _. -2::real"
  have H: "predictable_process canonical_M canonical_F 0 ?H"
    by (rule canonical.natural.afp.predictable_process_const') measurable
  have L2: "case_prod ?H \<in> ito_L2_space S.bracket_energy"
    by (simp add: case_prod_unfold ito_L2_space_iff)
  obtain J K where K: "ito_driver canonical_M canonical_F J K"
    and rep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> S.ito_integral_at (case_prod ?H) t"
    and clock: "AE w in canonical_M. \<forall>t\<ge>0. D.bracket.ito_path_energy ?H (min t T) w < top \<and>
      K t w = enn2real (D.bracket.ito_path_energy ?H (min t T) w)"
    by (rule S.ito_integral_process_bracket_exists[OF H L2]) blast
  have rep': "J t \<in> S.ito_integral_at (\<lambda>_. -2) t" if "t \<in> {0..T}" for t
    using rep[OF that] by (simp only: case_prod_unfold)
  have cont: "AE w in canonical_M. continuous_on {0..T} (\<lambda>_. -1::real)" by simp
  note subst = S.integral_bracket_signed_substitution[OF H K clock cont]
  show thesis
  proof (rule that[OF K rep'])
    from subst D.bracket_good_properties[THEN conjunct2, THEN conjunct1]
    show "AE w in canonical_M. \<forall>t\<in>{0..T}.
      set_integrable (ito_bracket_prefix.bracket_kernel canonical_M K T w) {0<..t} (\<lambda>_. -1::real) \<and>
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K T w. -1) = -16 * t"
    proof eventually_elim
      fix w assume good: "w \<in> D.bracket_good" and subst: "\<forall>t\<in>{0..T}.
        set_integrable (ito_bracket_prefix.bracket_kernel canonical_M K T w) {0<..t} (\<lambda>_. -1::real) \<and>
        set_integrable (S.bracket_kernel w) {0<..t} (\<lambda>s. -1 * (?H s w)^2) \<and>
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K T w. -1) =
        (LINT s:{0<..t}|S.bracket_kernel w. -1 * (?H s w)^2)"
      have mass: "emeasure (S.bracket_kernel w) {0<..t} = ennreal (4 * t)" if "t \<in> {0..T}" for t
        using that good T by (simp add: S.bracket_kernel_Ioc S.bracket_clock_def min.absorb2 max.absorb2)
      have signed: "(LINT s:{0<..t}|S.bracket_kernel w. -1 * (?H s w)^2) = -16 * t" if t: "t \<in> {0..T}" for t
      proof -
        have I: "{0<..t} \<in> sets (S.bracket_kernel w)" by simp
        have fin: "emeasure (S.bracket_kernel w) {0<..t} \<noteq> \<infinity>" by (simp add: mass[OF t])
        have m: "measure (S.bracket_kernel w) {0<..t} = 4 * t"
          using t by (simp add: measure_def mass[OF t])
        from set_integral_const[OF I fin, where c="-1 * (-2::real)^2"]
        show ?thesis unfolding m by (simp add: algebra_simps)
      qed
      show "\<forall>t\<in>{0..T}.
        set_integrable (ito_bracket_prefix.bracket_kernel canonical_M K T w) {0<..t} (\<lambda>_. -1::real) \<and>
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K T w. -1) = -16 * t"
      proof (intro ballI)
        fix t assume t: "t \<in> {0..T}"
        from subst[rule_format, OF t] signed[OF t]
        show "set_integrable (ito_bracket_prefix.bracket_kernel canonical_M K T w) {0<..t} (\<lambda>_. -1::real) \<and>
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K T w. -1) = -16 * t" by simp
      qed
    qed
  qed
qed

lemma scaled_brownian_two_cell_scalar_ito_formula:
  obtains J K P I where "ito_driver canonical_M canonical_F J K"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    "predictable_process canonical_M canonical_F 0 P" "progressive_process canonical_M canonical_F 0 I"
    "case_prod P \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F K 3)"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at canonical_M canonical_F J K (case_prod P) t"
    "AE w in canonical_M. let Y = (\<lambda>s. 7 - s + J s w) in
      (\<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)) \<and>
      (\<forall>t\<in>{0..3}. P t w = cos (Y t) \<and>
        t + sin (Y t) - sin (Y 0) =
          t - (LINT s:{0<..t}|lborel. cos (Y s)) + I t w +
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K 3 w. - sin (Y s)) / 2)"
proof -
  obtain J K where D: "ito_driver canonical_M canonical_F J K"
    and rep: "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod (ito_step 0 [1,3] two_cell_coeff)) t"
    and clock: "AE w in canonical_M. \<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
    by (rule scaled_brownian_two_cell_integral_bracket) blast
  interpret D: ito_horizon canonical_M canonical_F J K 3
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
  let ?Y = "\<lambda>s w. 7 - s + J s w"
  have V: "adapted_on {0..3} canonical_F (\<lambda>s _. -s) borel"
    unfolding adapted_on_def by measurable
  have Vpaths: "AE w in canonical_M. continuous_on {0..3::real} (\<lambda>s. -s) \<and> ito_bounded_variation (\<lambda>s. -s) 3"
    using decreasing_affine_bounded_variation[of 0 3] by (auto intro!: continuous_intros)
  have dt: "((\<lambda>u::real. u + sin x) has_real_derivative 1) (at s)" for s x
    by (auto intro!: derivative_eq_intros)
  have dx: "((\<lambda>x. s + sin x) has_real_derivative cos x) (at x)" for s x
    by (auto intro!: derivative_eq_intros)
  have dxx: "(cos has_real_derivative - sin x) (at x)" for x :: real by simp
  have ct: "continuous_on ({0..3} \<times> {L..U}) (\<lambda>_::real \<times> real. 1::real)" for L U by (rule continuous_on_const)
  have cx: "continuous_on ({0..3::real} \<times> {L..U}) (\<lambda>z. cos (snd z))" for L U :: real by (intro continuous_intros)
  have cxx: "continuous_on ({0..3::real} \<times> {L..U}) (\<lambda>z. - sin (snd z))" for L U :: real by (intro continuous_intros)
  have bound: "\<exists>B\<ge>0. AE w in canonical_M. \<forall>s\<in>{0..3}. \<bar>cos (?Y s w)\<bar> \<le> B"
    by (rule exI[of _ 1]) simp
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and weight: "AE w in canonical_M. \<forall>t\<in>{0..3}. P t w = cos (?Y t w)"
    and L2: "case_prod P \<in> ito_L2_space D.bracket_energy" and I: "progressive_process canonical_M canonical_F 0 I"
    and Irep: "\<And>t. t \<in> {0..3} \<Longrightarrow> I t \<in> D.ito_integral_at (case_prod P) t"
    and formula: "AE w in canonical_M. \<forall>t\<in>{0..3}. t + sin (?Y t w) - sin (?Y 0 w) =
      (LINT s:{0<..t}|lborel. 1) + signed_stieltjes_integral 3 (\<lambda>s. cos (?Y s w)) (\<lambda>s. -s) t + I t w +
      (LINT s:{0<..t}|D.bracket_kernel w. - sin (?Y s w)) / 2"
    by (rule D.scalar_ito_formula_finite[where y="\<lambda>_. 7" and V="\<lambda>s _. -s" and
          f="\<lambda>s x. s + sin x" and ft="\<lambda>_ _. 1" and fx="\<lambda>_ x. cos x" and fxx="\<lambda>_ x. - sin x"])
      (use V Vpaths dt dx dxx ct cx cxx bound in \<open>simp_all add: case_prod_unfold\<close>)
  show thesis
  proof (rule that[OF D rep P I L2 Irep])
    from clock weight formula D.X_continuous
    show "AE w in canonical_M. let Y = (\<lambda>s. ?Y s w) in
      (\<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)) \<and>
      (\<forall>t\<in>{0..3}. P t w = cos (Y t) \<and> t + sin (Y t) - sin (Y 0) =
        t - (LINT s:{0<..t}|lborel. cos (Y s)) + I t w +
        (LINT s:{0<..t}|D.bracket_kernel w. - sin (Y s)) / 2)"
      unfolding Let_def
    proof eventually_elim
      fix w assume clock: "\<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)"
        and weight: "\<forall>t\<in>{0..3}. P t w = cos (?Y t w)"
        and formula: "\<forall>t\<in>{0..3}. t + sin (?Y t w) - sin (?Y 0 w) =
          (LINT s:{0<..t}|lborel. 1) + signed_stieltjes_integral 3 (\<lambda>s. cos (?Y s w)) (\<lambda>s. -s) t + I t w +
          (LINT s:{0<..t}|D.bracket_kernel w. - sin (?Y s w)) / 2"
        and J: "continuous_on {0..} (\<lambda>s. J s w)"
      show "(\<forall>t\<ge>0. K t w = 16 * min t 1 + 4 * max 0 (min t 3 - 1)) \<and>
        (\<forall>t\<in>{0..3}. P t w = cos (?Y t w) \<and> t + sin (?Y t w) - sin (?Y 0 w) =
          t - (LINT s:{0<..t}|lborel. cos (?Y s w)) + I t w +
          (LINT s:{0<..t}|D.bracket_kernel w. - sin (?Y s w)) / 2)"
      proof (intro conjI clock ballI)
        fix t :: real assume t: "t \<in> {0..3}"
        show "P t w = cos (?Y t w)" by (rule weight[rule_format, OF t])
        let ?g = "\<lambda>s. cos (?Y s w)"
        let ?Z = "interval_measure (\<lambda>_::real. 0)"
        have time: "(LINT s:{0<..t}|lborel. 1::real) = t"
          using t by (simp add: set_integral_const)
        have Jc: "continuous_on {0..3} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF J]) auto
        have gc: "continuous_on {0..3} ?g" by (intro continuous_intros Jc)
        have "{0<..t} \<in> null_sets ?Z"
          by (simp add: null_sets_def emeasure_interval_measure_Ioc_eq continuous_const)
        from AE_not_in[OF this] have "AE s in ?Z. indicator {0<..t} s *\<^sub>R ?g s = 0"
          by eventually_elim (simp add: indicator_def)
        then have zero: "(LINT s:{0<..t}|?Z. ?g s) = 0"
          unfolding set_lebesgue_integral_def by (rule integral_eq_zero_AE)
        have "signed_stieltjes_integral 3 ?g (\<lambda>s. -s) t - signed_stieltjes_integral 3 ?g (\<lambda>s. -s) 0 =
            (LINT s:{0<..t}|?Z. ?g s) - (LINT s:{0<..t}|interval_measure id. ?g s)"
          by (rule signed_stieltjes_integral_increment[OF D.horizon_nonnegative gc])
            (use t in \<open>auto simp: mono_def id_def intro: continuous_intros\<close>)
        then have drift: "signed_stieltjes_integral 3 ?g (\<lambda>s. -s) t = - (LINT s:{0<..t}|lborel. ?g s)"
          by (simp add: zero lborel_eq_real id_def)
        show "t + sin (?Y t w) - sin (?Y 0 w) = t - (LINT s:{0<..t}|lborel. ?g s) + I t w +
            (LINT s:{0<..t}|D.bracket_kernel w. - sin (?Y s w)) / 2"
          using formula[rule_format, OF t, unfolded time drift] by (simp only: diff_conv_add_uminus)
      qed
    qed
  qed
qed

lemma bounded_adapted_capped_dyadic_integral_zero_horizon:
  assumes "ito_driver M F J K" "adapted_on {0..0} F G borel"
    "0 \<le> B" "AE w in M. \<bar>G 0 w\<bar> \<le> B"
  obtains P I where "predictable_process M F 0 P"
    "progressive_process M F 0 I" "\<And>t. 0 \<le> t \<Longrightarrow> I t = 0"
    "I 0 \<in> ito_horizon.ito_integral_at M F J K (case_prod P) 0"
    "\<And>n t w. capped_dyadic_stieltjes_sum 0 (\<lambda>s. G s w) (\<lambda>s. J s w) n t = 0"
proof -
  interpret J: ito_horizon M F J K 0
    by (intro ito_horizon.intro[OF assms(1)] ito_horizon_axioms.intro) simp
  have c: "AE w in M. continuous_on {0..0} (\<lambda>s. G s w)" by simp
  have b: "AE w in M. \<forall>s\<in>{0..0}. \<bar>G s w\<bar> \<le> B" using assms(4) by simp
  obtain P I where P: "predictable_process M F 0 P" and I: "progressive_process M F 0 I" "I 0 = 0"
    "\<And>t. 0 \<le> t \<Longrightarrow> I t = I 0" "\<And>t. t \<in> {0..0} \<Longrightarrow> I t \<in> J.ito_integral_at (case_prod P) t"
    by (rule J.bounded_adapted_capped_dyadic_integral[OF assms(2) c assms(3) b]) blast
  have rep0: "I 0 \<in> J.ito_integral_at (case_prod P) 0" by (rule I(4)) simp
  show thesis by (rule that[OF P I(1) _ rep0]) (simp_all add: I(2,3) zero_fun_def)
qed

lemma brownian_local_integral_compensated_bracket:
  obtains J K where
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2) J"
    "ito_bracket canonical_M canonical_F K" "K 0 = 0"
    "AE w in canonical_M. \<forall>t\<ge>0. K t w = 4 * t"
    "\<And>i. martingale canonical_M canonical_F 0 (\<lambda>t w.
      (J (ito_stop (\<lambda>_. ennreal (real (Suc i))) t w) w)^2 - K (ito_stop (\<lambda>_. ennreal (real (Suc i))) t w) w)"
    "\<And>i. martingale canonical_M canonical_F 0 (\<lambda>t w.
      (J (ito_stop (\<lambda>_. ennreal (real (Suc (Suc i)))) t w) w)^2 - K (ito_stop (\<lambda>_. ennreal (real (Suc (Suc i)))) t w) w)"
    "\<And>L D. ito_bracket canonical_M canonical_F L \<Longrightarrow>
      (\<And>i. martingale canonical_M canonical_F 0 (D i)) \<Longrightarrow>
      (\<And>i. AE w in canonical_M. \<forall>t\<ge>0. D i t w =
        (J (ito_stop (\<lambda>_. ennreal (real (Suc (Suc i)))) t w) w)^2 - L (ito_stop (\<lambda>_. ennreal (real (Suc (Suc i)))) t w) w) \<Longrightarrow>
      AE w in canonical_M. \<forall>t\<ge>0. L t w = 4 * t"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 2::real"
  let ?a = "\<lambda>n::nat. \<lambda>_. ennreal (real (Suc n))"
  let ?b = "\<lambda>n::nat. \<lambda>_. ennreal (real (Suc (Suc n)))"
  note A = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  obtain J U B V C where st: "local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H ?a U B"
    and other: "local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H ?b V C"
    and J: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    by (rule brownian_local_integral_compare_exhaustions) blast
  have H: "predictable_process canonical_M canonical_F 0 ?H"
    by (rule canonical.natural.afp.predictable_process_const') measurable
  have eq: "ito_bracket.ito_path_energy canonical_M ?A ?H t w = ennreal (4 * t)"
    if t: "0 \<le> t" and w: "w \<in> ito_bracket.bracket_good canonical_M ?A" for t w
  proof -
    interpret T: ito_bracket_prefix canonical_M canonical_F ?A t
      by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro A t)
    show ?thesis by (simp add: ito_bracket.ito_path_energy_def[OF A] T.bracket_kernel_total T.bracket_clock_def
      t w power2_eq_square ennreal_mult)
  qed
  note good = ito_bracket.bracket_good_properties[OF A, THEN conjunct2, THEN conjunct1]
  have fin: "AE w in canonical_M. ito_bracket.ito_path_energy canonical_M ?A ?H (real (Suc n)) w < top" for n
    using good by eventually_elim (simp add: eq)
  show thesis
  proof (rule ito_bracket.local_ito_integral_rep_bracket[OF A J H fin])
    fix K assume K: "ito_bracket canonical_M canonical_F K" "K 0 = 0"
      and id: "AE w in canonical_M. \<forall>t\<ge>0. ito_bracket.ito_path_energy canonical_M ?A ?H t w < top \<and>
        K t w = enn2real (ito_bracket.ito_path_energy canonical_M ?A ?H t w)"
      and comp: "\<And>\<tau> U B i. local_ito_integral_stages canonical_M canonical_F canonical_X ?A ?H \<tau> U B \<Longrightarrow>
        martingale canonical_M canonical_F 0
          (\<lambda>t w. (J (ito_stop (\<tau> i) t w) w)^2 - K (ito_stop (\<tau> i) t w) w)"
    have clock: "AE w in canonical_M. \<forall>t\<ge>0. K t w = 4 * t"
      using good id by eventually_elim (simp add: eq)
    show thesis
    proof (rule that[OF J K clock comp[OF st] comp[OF other]])
      fix L D assume L: "ito_bracket canonical_M canonical_F L"
        and D: "\<And>i. martingale canonical_M canonical_F 0 (D i)"
        and de: "\<And>i. AE w in canonical_M. \<forall>t\<ge>0. D i t w =
          (J (ito_stop (?b i) t w) w)^2 - L (ito_stop (?b i) t w) w"
      note other_stage = local_ito_integral_stagesD[OF other]
      have "AE w in canonical_M. \<forall>t\<ge>0. L t w = enn2real (ito_bracket.ito_path_energy canonical_M ?A ?H t w)"
        by (rule ito_bracket.local_ito_integral_rep_bracket_unique[OF A J H fin
              ito_bracket.A_paths[OF L] other_stage(1) other_stage(3) D de])
      then show "AE w in canonical_M. \<forall>t\<ge>0. L t w = 4 * t"
        using good by eventually_elim (simp add: eq)
    qed
  qed
qed

lemma brownian_local_scalar_ito_formula_predictable_weight:
  obtains J P where
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2) J"
    "predictable_process canonical_M canonical_F 0 P"
    "predictable_process canonical_M canonical_F 0 (\<lambda>s w. P s w * 2)"
    "AE w in canonical_M. P 0 w = 24 \<and> P 1 w = 22 + 4 * canonical_X 1 w \<and>
      (\<forall>t\<ge>0. P t w = 2 * (12 - t + J t w) \<and>
        ito_bracket.ito_path_energy canonical_M (\<lambda>s _. s) (\<lambda>s v. P s v * 2) t w < top)"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 2::real"
  let ?V = "\<lambda>s::real. \<lambda>_. 7 - s"
  let ?fx = "\<lambda>_::real. \<lambda>x::real. 2 * x"
  note A = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  obtain J where J: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    and J1: "AE w in canonical_M. \<forall>t\<in>{0..1}. J t w = 2 * canonical_X t w"
    by (rule brownian_local_integral_compare_exhaustions) blast
  have J0: "J 0 w = 0" for w using J unfolding local_ito_integral_rep_def zero_fun_def by simp
  have H: "predictable_process canonical_M canonical_F 0 ?H"
    by (rule canonical.natural.afp.predictable_process_const') measurable
  have fin: "AE w in canonical_M. ito_bracket.ito_path_energy canonical_M ?A ?H (real (Suc k)) w < top" for k
  proof -
    interpret T: ito_bracket_prefix canonical_M canonical_F ?A "real (Suc k)"
      by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro A) simp
    show ?thesis
      by (simp only: ito_bracket.ito_path_energy_def[OF A] nn_integral_const T.space_bracket_kernel T.bracket_kernel_total)
        (simp add: ennreal_mult_less_top)
  qed
  have y: "(\<lambda>_. 5::real) \<in> borel_measurable (canonical_F 0)" by simp
  have V: "adapted canonical_F ?V borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in canonical_M. continuous_on {0..real (Suc k)} (\<lambda>s. ?V s w)" for k
    by (simp add: continuous_intros)
  have dxx: "(?fx s has_real_derivative 2) (at x)" for s x by (auto intro!: derivative_eq_intros)
  have cx: "continuous_on ({0..T} \<times> {L..U}) (case_prod ?fx)" for T L U :: real
    unfolding case_prod_unfold by (intro continuous_intros)
  obtain P where P: "predictable_process canonical_M canonical_F 0 P"
    and eq: "AE w in canonical_M. \<forall>t\<ge>0. P t w = ?fx t (5 + ?V t w + J t w)"
    and PH: "predictable_process canonical_M canonical_F 0 (\<lambda>s w. P s w * 2)"
    and pfin: "AE w in canonical_M. \<forall>t\<ge>0.
      ito_bracket.ito_path_energy canonical_M ?A (\<lambda>s v. P s v * 2) t w < top"
    by (rule ito_bracket.scalar_ito_formula_predictable_weight[OF A J H fin y V paths]) (auto intro: dxx cx)
  show thesis
  proof (rule that[OF J P PH])
    show "AE w in canonical_M. P 0 w = 24 \<and> P 1 w = 22 + 4 * canonical_X 1 w \<and>
      (\<forall>t\<ge>0. P t w = 2 * (12 - t + J t w) \<and>
        ito_bracket.ito_path_energy canonical_M ?A (\<lambda>s v. P s v * 2) t w < top)"
      using eq J1 pfin
    proof eventually_elim
      fix w assume eq: "\<forall>t\<ge>0. P t w = ?fx t (5 + ?V t w + J t w)"
        and one: "\<forall>t\<in>{0..1}. J t w = 2 * canonical_X t w"
        and fin: "\<forall>t\<ge>0. ito_bracket.ito_path_energy canonical_M ?A (\<lambda>s v. P s v * 2) t w < top"
      have p0: "P 0 w = 24" using eq[rule_format, of 0] by (simp add: J0)
      have p1: "P 1 w = 22 + 4 * canonical_X 1 w"
        using eq[rule_format, of 1] one[rule_format, of 1] by (simp add: algebra_simps)
      show "P 0 w = 24 \<and> P 1 w = 22 + 4 * canonical_X 1 w \<and>
        (\<forall>t\<ge>0. P t w = 2 * (12 - t + J t w) \<and>
          ito_bracket.ito_path_energy canonical_M ?A (\<lambda>s v. P s v * 2) t w < top)"
        by (rule conjI[OF p0], rule conjI[OF p1]) (use eq fin in \<open>simp add: algebra_simps\<close>)
    qed
  qed
qed

lemma brownian_local_scalar_ito_formula_nonzero_initial:
  obtains J P I where
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 2) J"
    "predictable_process canonical_M canonical_F 0 P"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>s w. P s w * 2) I"
    "I 0 = 0"
    "AE w in canonical_M. P 0 w = 24 \<and> P 1 w = 22 + 4 * canonical_X 1 w \<and>
      (\<forall>T\<ge>0. \<forall>t\<in>{0..min T 1}.
        (12 - t + 2 * canonical_X t w)^2 - 12^2 =
        signed_stieltjes_integral T (\<lambda>s. 2 * (12 - s + 2 * canonical_X s w)) (\<lambda>s. 7 - s) t + I t w + 4 * t)"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 2::real"
  let ?V = "\<lambda>s::real. \<lambda>_. 7 - s"
  let ?S = "\<lambda>_::nat. \<lambda>_. top::ennreal"
  let ?C = "\<lambda>t w. (canonical_X t w)^2 - t"
  note A = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  note D = brownian_process_driver
  have stop: "ito_stopping_time canonical_M canonical_F (?S n)" for n
    by (rule filtered_probability_space.ito_stopping_time_const[OF canonical.natural.filtered_probability_space_axioms])
  have mono: "mono (\<lambda>n. ?S n w)" for w by (simp add: mono_def)
  have ex: "AE w in canonical_M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?S n w" by simp
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  have Ye: "AE w in canonical_M. \<forall>t\<ge>0.
    canonical_X t w = canonical_X (ito_stop (?S n) t w) w - canonical_X 0 w" for n
    using init by eventually_elim simp
  have Ce: "AE w in canonical_M. \<forall>t\<ge>0.
    ?C t w = (canonical_X (ito_stop (?S n) t w) w - canonical_X 0 w)^2 - ?A (ito_stop (?S n) t w) w" for n
    using init by eventually_elim simp
  have H: "predictable_process canonical_M canonical_F 0 ?H"
    by (rule canonical.natural.afp.predictable_process_const') measurable
  have fin: "AE w in canonical_M. ito_bracket.ito_path_energy canonical_M ?A ?H (real (Suc k)) w < top" for k
  proof -
    interpret T: ito_bracket_prefix canonical_M canonical_F ?A "real (Suc k)"
      by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro A) simp
    show ?thesis
      by (simp only: ito_bracket.ito_path_energy_def[OF A] nn_integral_const T.space_bracket_kernel T.bracket_kernel_total)
        (simp add: ennreal_mult_less_top)
  qed
  obtain J where J: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    and J1: "AE w in canonical_M. \<forall>t\<in>{0..1}. J t w = 2 * canonical_X t w"
    by (rule brownian_local_integral_compare_exhaustions) blast
  let ?Y = "\<lambda>s w. 5 + ?V s w + J s w"
  have y: "(\<lambda>_. 5::real) \<in> borel_measurable (canonical_F 0)" by simp
  have V: "adapted canonical_F ?V borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in canonical_M. continuous_on {0..real (Suc k)} (\<lambda>s. ?V s w) \<and>
    ito_bounded_variation (\<lambda>s. ?V s w) (real (Suc k))" for k
    by (simp add: decreasing_affine_bounded_variation continuous_intros)
  have dt: "((\<lambda>u::real. x^2) has_real_derivative 0) (at s)" and dx: "((\<lambda>x. x^2) has_real_derivative 2*x) (at x)"
    and dxx: "((\<lambda>x. 2*x) has_real_derivative 2) (at x)" for s x
    by (auto intro!: derivative_eq_intros)
  have ct: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 0::real))"
    and cx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ x::real. 2*x))"
    and cxx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 2::real))" for T L U :: real
    unfolding case_prod_unfold by (intro continuous_intros)+
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and Peq: "AE w in canonical_M. \<forall>s\<ge>0. P s w = 2 * ?Y s w"
    and I: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A (\<lambda>s w. P s w * 2) I"
    and formula: "AE w in canonical_M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      (?Y t w)^2 - (?Y 0 w)^2 = (LINT s:{0<..t}|lborel. 0::real) +
        signed_stieltjes_integral T (\<lambda>s. 2 * ?Y s w) (\<lambda>s. ?V s w) t + I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. 2 * (?H s w)^2) / 2"
    by (rule ito_bracket.scalar_ito_formula_local[OF A ito_driver.X_continuous[OF D] stop stop mono mono ex ex
          ito_driver.X_martingale[OF D] ito_driver.compensated_martingale[OF D] Ye Ce H fin J y V paths,
          where f="\<lambda>_ x. x^2" and ft="\<lambda>_ _. 0" and fx="\<lambda>_ x. 2*x" and fxx="\<lambda>_ _. 2"])
      (assumption | rule dt dx dxx ct cx cxx that)+
  have I0: "I 0 = 0" using I unfolding local_ito_integral_rep_def by blast
  note good = ito_bracket.bracket_good_properties[OF A, THEN conjunct2, THEN conjunct1]
  show thesis
  proof (rule that[OF J P I I0])
    show "AE w in canonical_M. P 0 w = 24 \<and> P 1 w = 22 + 4 * canonical_X 1 w \<and>
      (\<forall>T\<ge>0. \<forall>t\<in>{0..min T 1}.
        (12 - t + 2 * canonical_X t w)^2 - 12^2 =
        signed_stieltjes_integral T (\<lambda>s. 2 * (12 - s + 2 * canonical_X s w)) (\<lambda>s. 7 - s) t + I t w + 4 * t)"
      using J1 Peq init formula good
    proof eventually_elim
      fix w assume j: "\<forall>t\<in>{0..1}. J t w = 2 * canonical_X t w"
        and p: "\<forall>s\<ge>0. P s w = 2 * ?Y s w" and init: "canonical_X 0 w = 0"
        and eq: "\<forall>T\<ge>0. \<forall>t\<in>{0..T}. (?Y t w)^2 - (?Y 0 w)^2 = (LINT s:{0<..t}|lborel. 0::real) +
          signed_stieltjes_integral T (\<lambda>s. 2 * ?Y s w) (\<lambda>s. ?V s w) t + I t w +
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. 2 * (?H s w)^2) / 2"
        and good: "w \<in> ito_bracket.bracket_good canonical_M ?A"
      have state: "?Y s w = 12 - s + 2 * canonical_X s w" if "s \<in> {0..1}" for s
        using j[rule_format, OF that] by simp
      have p0: "P 0 w = 24" and p1: "P 1 w = 22 + 4 * canonical_X 1 w"
        using state[of 0] state[of 1] p[rule_format, of 0] p[rule_format, of 1] init by simp_all
      show "P 0 w = 24 \<and> P 1 w = 22 + 4 * canonical_X 1 w \<and>
        (\<forall>T\<ge>0. \<forall>t\<in>{0..min T 1}.
          (12 - t + 2 * canonical_X t w)^2 - 12^2 =
          signed_stieltjes_integral T (\<lambda>s. 2 * (12 - s + 2 * canonical_X s w)) (\<lambda>s. 7 - s) t + I t w + 4 * t)"
      proof (intro conjI p0 p1 allI impI ballI)
        fix T t :: real assume T: "0 \<le> T" and t: "t \<in> {0..min T 1}"
        interpret T: ito_bracket_prefix canonical_M canonical_F ?A T
          by (intro ito_bracket_prefix.intro ito_bracket_prefix_axioms.intro A T)
        have t': "0 \<le> t" "t \<le> T" "t \<in> {0..1}" using t by auto
        have drift: "signed_stieltjes_integral T (\<lambda>s. 2 * ?Y s w) (\<lambda>s. ?V s w) t =
            signed_stieltjes_integral T (\<lambda>s. 2 * (12 - s + 2 * canonical_X s w)) (\<lambda>s. 7 - s) t"
          by (rule signed_stieltjes_integral_cong_prefix[OF t'(1) T]) (use state t'(3) in auto)
        have mass: "emeasure (T.bracket_kernel w) {0<..t} = ennreal t"
          using t' good T by (simp add: T.bracket_kernel_Ioc T.bracket_clock_def min.absorb2 max.absorb2)
        have quad: "(LINT s:{0<..t}|T.bracket_kernel w. 2 * (?H s w)^2) / 2 = 4 * t"
          using t' by (simp add: set_integral_const mass measure_def)
        have tT: "t \<in> {0..T}" using t'(1,2) by simp
        have zero: "(0::real) \<in> {0..1}" by simp
        from eq[rule_format, OF T tT, unfolded drift quad state[OF t'(3)] state[OF zero]] show
          "(12 - t + 2 * canonical_X t w)^2 - 12^2 =
            signed_stieltjes_integral T (\<lambda>s. 2 * (12 - s + 2 * canonical_X s w)) (\<lambda>s. 7 - s) t + I t w + 4 * t"
          by (simp add: init)
      qed
    qed
  qed
qed

private lemma local_ito_integral_infinite_stages:
  assumes D: "ito_driver M F X A" and init: "AE w in M. X 0 w = 0"
    and L2: "\<And>T. 0 \<le> T \<Longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F A T)"
  shows "local_ito_integral_stages M F X A H (\<lambda>_ _. top) (\<lambda>_. X) (\<lambda>_. A)"
proof -
  interpret D: ito_driver M F X A by (rule D)
  have stop: "ito_stopping_time M F (\<lambda>_. top)" by (rule D.ito_stopping_time_const)
  have eq: "AE w in M. \<forall>i::nat. \<forall>t\<ge>0.
    X t w = X (ito_stop (\<lambda>_. top) t w) w - X 0 w \<and> A t w = A (ito_stop (\<lambda>_. top) t w) w"
    using init by eventually_elim simp
  show ?thesis unfolding local_ito_integral_stages_def using D stop eq L2 by (simp add: mono_def)
qed

private lemma local_ito_scalar_formula_true_driver:
  assumes D: "ito_driver M F X A" and init: "AE w in M. X 0 w = 0"
    and H: "predictable_process M F 0 H"
    and L2: "\<And>T. 0 \<le> T \<Longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F A T)"
    and J: "local_ito_integral_rep M F X A H J"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      ito_bounded_variation (\<lambda>s. V s w) (real (Suc k))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
  obtains P I where "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<ge>0. P s w = fx s (y w + V s w + J s w)"
    "local_ito_integral_rep M F X A (\<lambda>s w. P s w * H s w) I"
    "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w)) +
      signed_stieltjes_integral T (\<lambda>s. fx s (y w + V s w + J s w)) (\<lambda>s. V s w) t + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. fxx s (y w + V s w + J s w) * (H s w)^2) / 2"
proof -
  interpret D: ito_driver M F X A by (rule D)
  let ?S = "\<lambda>_::nat. \<lambda>_. top::ennreal"
  let ?C = "\<lambda>t w. (X t w)^2 - A t w"
  note stages = local_ito_integral_stagesD[OF local_ito_integral_infinite_stages[OF D init L2]]
  have Ye: "AE w in M. \<forall>t\<ge>0. X t w = X (ito_stop (?S n) t w) w - X 0 w" for n
    using init by eventually_elim simp
  have Ce: "AE w in M. \<forall>t\<ge>0.
    ?C t w = (X (ito_stop (?S n) t w) w - X 0 w)^2 - A (ito_stop (?S n) t w) w" for n
    using init by eventually_elim simp
  have fin: "AE w in M. D.bracket.ito_path_energy H (real (Suc k)) w < top" for k
  proof -
    interpret T: ito_horizon M F X A "real (Suc k)" by unfold_locales simp
    show ?thesis by (rule T.path_energy_terminal_moment(2)[OF H L2]) simp
  qed
  show thesis
    by (rule D.bracket.scalar_ito_formula_local[OF D.X_continuous stages(1,1,2,2,3,3)
          D.X_martingale D.compensated_martingale Ye Ce H fin J y V paths dt dx dxx ct cx cxx])
      (assumption | rule that)+
qed

private lemma local_ito_half_square_formula:
  assumes D: "ito_driver M F X A" and init: "AE w in M. X 0 w = 0"
    and H: "predictable_process M F 0 H"
    and L2: "\<And>T. 0 \<le> T \<Longrightarrow> case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F A T)"
    and J: "local_ito_integral_rep M F X A H J"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      ito_bounded_variation (\<lambda>s. V s w) (real (Suc k))"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  obtains P I where "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<ge>0. P s w = Y s w"
    "local_ito_integral_rep M F X A (\<lambda>s w. P s w * H s w) I"
    "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      (Y t w)^2 / 2 - (Y 0 w)^2 / 2 =
      signed_stieltjes_integral T (\<lambda>s. Y s w) (\<lambda>s. V s w) t + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. (H s w)^2) / 2"
proof -
  have dt: "((\<lambda>_::real. x^2 / 2) has_real_derivative 0) (at s)"
    and dx: "((\<lambda>x. x^2 / 2) has_real_derivative x) (at x)"
    and dxx: "((\<lambda>x::real. x) has_real_derivative 1) (at x)" for s x :: real
    by (auto intro!: derivative_eq_intros)
  have ct: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 0::real))"
    and cx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ x::real. x))"
    and cxx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 1::real))" for T L U :: real
    unfolding case_prod_unfold by (intro continuous_intros)+
  show thesis
    by (rule local_ito_scalar_formula_true_driver[OF D init H L2 J y V paths dt dx dxx ct cx cxx])
      (assumption, use that in \<open>simp add: Y_def\<close>)
qed

private lemma brownian_unit_input_local_integral:
  obtains J where
    "predictable_process canonical_M canonical_F 0 (\<lambda>_ _. 1::real)"
    "\<And>T. 0 \<le> T \<Longrightarrow> case_prod (\<lambda>_ _. 1::real) \<in>
      ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F (\<lambda>t _. t) T)"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>_ _. 1) J"
    "AE w in canonical_M. \<forall>t\<ge>0. J t w = canonical_X t w"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 1::real"
  note D = brownian_process_driver
  note A = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  have H: "predictable_process canonical_M canonical_F 0 ?H"
    by (rule canonical.natural.afp.predictable_process_const') simp
  have L2: "case_prod ?H \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F ?A T)"
    if T: "0 \<le> T" for T
  proof -
    interpret T: ito_horizon canonical_M canonical_F canonical_X ?A T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro T)
    show ?thesis using finite_measure.integrable_const[OF T.finite_bracket_energy, of "1::real"]
      by (simp add: case_prod_unfold ito_L2_space_iff)
  qed
  note st = local_ito_integral_infinite_stages[OF D init L2]
  obtain J where J: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    and cls: "\<And>t. 0 \<le> t \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at
      canonical_M canonical_F canonical_X ?A (case_prod ?H) t"
    by (rule ito_bracket.local_ito_integral_rep_from_stages[OF A st]) auto
  have jc: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)"
    using J unfolding local_ito_integral_rep_def by blast
  have comp: "AE w in canonical_M. \<forall>t\<in>{0..real (Suc k)}. J t w = canonical_X t w" for k
  proof -
    let ?T = "real (Suc k)"
    let ?C = "\<lambda>_ _. 1::real"
    let ?G = "ito_grid_sum canonical_X 0 [?T] ?C"
    let ?g = "case_prod (ito_step 0 [?T] ?C)"
    interpret T: ito_horizon canonical_M canonical_F canonical_X ?A ?T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
    have g: "T.ito_energy_grid [?T] ?C" by (rule T.ito_energy_grid_bounded[where K="\<lambda>_. 1"]) simp_all
    have eq: "AE z in T.bracket_energy. ?g z = case_prod ?H z"
      by (rule AE_I2, unfold T.space_bracket_energy) (auto simp: case_prod_unfold)
    have C: "AE w in canonical_M. continuous_on {0..?T} (\<lambda>t. J t w)"
      using jc by eventually_elim (auto intro: continuous_on_subset)
    have G: "AE w in canonical_M. continuous_on {0..?T} (\<lambda>t. ?G t w)"
      using T.ito_grid_sum_process(5)[OF g] by eventually_elim (auto intro: continuous_on_subset)
    have lg: "case_prod ?H \<in> ito_L2_space T.bracket_energy" by (rule L2) simp
    have ge: "AE w in canonical_M. \<forall>t\<in>{0..?T}. ?G t w = J t w"
    proof (rule T.ito_integral_process_cong_energy_AE[OF T.ito_energy_grid_L2(1)[OF g] lg eq _ _ G C])
      fix t :: real assume t: "t \<in> {0..?T}"
      show "?G t \<in> T.ito_integral_at ?g t"
        by (rule T.ito_grid_sum_fixed_time_class[OF _ _ g]) (use t in auto)
      show "J t \<in> T.ito_integral_at (case_prod ?H) t" by (rule cls) (use t in auto)
    qed
    have pt: "ito_partition 0 ?T [?T]" by simp
    show ?thesis using ge init
    proof eventually_elim
      fix w assume ge: "\<forall>t\<in>{0..?T}. ?G t w = J t w" and z: "canonical_X 0 w = 0"
      show "\<forall>t\<in>{0..?T}. J t w = canonical_X t w"
      proof (intro ballI)
        fix t assume t: "t \<in> {0..?T}"
        from ge[rule_format, OF t] show "J t w = canonical_X t w"
          by (simp only: ito_grid_sum_constant[OF pt]) (use t in \<open>simp add: z min.absorb1 min.absorb2\<close>)
      qed
    qed
  qed
  have all: "AE w in canonical_M. \<forall>k::nat. \<forall>t\<in>{0..real (Suc k)}. J t w = canonical_X t w"
    unfolding AE_all_countable by (rule allI comp)+
  have j: "AE w in canonical_M. \<forall>t\<ge>0. J t w = canonical_X t w"
    using all by eventually_elim (meson ito_bracket.ito_integer_horizon[OF A])
  show thesis by (rule that[OF H L2 J j])
qed

lemma brownian_self_integral:
  obtains P I where "predictable_process canonical_M canonical_F 0 P"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) P I"
    "AE w in canonical_M. \<forall>t\<ge>0. P t w = canonical_X t w \<and> I t w = ((canonical_X t w)^2 - t) / 2"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 1::real"
  note D = brownian_process_driver
  note A = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  obtain J where H: "predictable_process canonical_M canonical_F 0 ?H"
    and L2: "\<And>T. 0 \<le> T \<Longrightarrow> case_prod ?H \<in>
      ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F ?A T)"
    and J: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    and j: "AE w in canonical_M. \<forall>t\<ge>0. J t w = canonical_X t w"
    by (rule brownian_unit_input_local_integral) blast
  have y: "(\<lambda>_. 0::real) \<in> borel_measurable (canonical_F 0)" by simp
  have V: "adapted canonical_F (\<lambda>_ _. 0::real) borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in canonical_M. continuous_on {0..real (Suc k)} (\<lambda>_::real. 0::real) \<and>
    ito_bounded_variation (\<lambda>_. 0) (real (Suc k))" for k
    by (intro AE_I2 conjI continuous_on_const)
      (auto simp: ito_bounded_variation_def ito_variation_sums_def bdd_above_def intro!: exI[of _ 0])
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and pe: "AE w in canonical_M. \<forall>t\<ge>0. P t w = J t w"
    and I: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A P I"
    and eq: "AE w in canonical_M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      (J t w)^2 / 2 - (J 0 w)^2 / 2 = I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. 1::real) / 2"
  proof (rule local_ito_half_square_formula[OF D init H _ J y V paths])
    fix T :: real assume "0 \<le> T"
    then show "case_prod ?H \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F ?A T)" by (rule L2)
  next
    fix P I assume P: "predictable_process canonical_M canonical_F 0 P"
      and pe: "AE w in canonical_M. \<forall>s\<ge>0. P s w = 0 + 0 + J s w"
      and I: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A (\<lambda>s w. P s w * 1) I"
      and eq: "AE w in canonical_M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
        (0 + 0 + J t w)^2 / 2 - (0 + 0 + J 0 w)^2 / 2 =
        signed_stieltjes_integral T (\<lambda>s. 0 + 0 + J s w) (\<lambda>_. 0) t + I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. (1::real)^2) / 2"
    show thesis by (rule that[OF P])
      (use pe I eq in \<open>simp_all add: signed_stieltjes_integral_def capped_dyadic_stieltjes_sum_def\<close>)
  qed
  have J0: "J 0 w = 0" for w using J unfolding local_ito_integral_rep_def zero_fun_def by simp
  show thesis
  proof (rule that[OF P I])
    show "AE w in canonical_M. \<forall>t\<ge>0. P t w = canonical_X t w \<and> I t w = ((canonical_X t w)^2 - t) / 2"
      using j pe eq ito_bracket.bracket_good_properties[OF A, THEN conjunct2, THEN conjunct1]
    proof eventually_elim
      fix w assume J: "\<forall>t\<ge>0. J t w = canonical_X t w" and P: "\<forall>t\<ge>0. P t w = J t w"
        and eq: "\<forall>T\<ge>0. \<forall>t\<in>{0..T}. (J t w)^2 / 2 - (J 0 w)^2 / 2 = I t w +
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. 1::real) / 2"
        and good: "w \<in> ito_bracket.bracket_good canonical_M ?A"
      show "\<forall>t\<ge>0. P t w = canonical_X t w \<and> I t w = ((canonical_X t w)^2 - t) / 2"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        interpret t: ito_bracket_prefix canonical_M canonical_F ?A t by unfold_locales (rule t)
        have mass: "(LINT s:{0<..t}|t.bracket_kernel w. 1::real) = t"
          using good t by (simp add: set_integral_const measure_def t.bracket_kernel_Ioc t.bracket_clock_def min.absorb2 max.absorb2)
        have tt: "t \<in> {0..t}" using t by simp
        have integral_value: "I t w = ((canonical_X t w)^2 - t) / 2"
          using eq[rule_format, OF t tt, unfolded mass J0 J[rule_format, OF t]] by (simp add: diff_divide_distrib; linarith)
        have "P t w = canonical_X t w" using P[rule_format, OF t] J[rule_format, OF t] by simp
        with integral_value show "P t w = canonical_X t w \<and> I t w = ((canonical_X t w)^2 - t) / 2" by simp
      qed
    qed
  qed
qed

lemma brownian_geometric_formula:
  fixes \<mu> \<sigma> :: real
  defines "G \<equiv> \<lambda>t w. exp ((\<mu> - \<sigma>^2 / 2) * t + \<sigma> * canonical_X t w)"
  obtains P I where "predictable_process canonical_M canonical_F 0 P"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) P I"
    "AE w in canonical_M. \<forall>t\<ge>0. P t w = \<sigma> * G t w \<and>
      set_integrable lborel {0<..t} (\<lambda>s. \<mu> * G s w) \<and>
      ito_bracket.ito_path_energy canonical_M (\<lambda>t _. t) P t w < top \<and>
      G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + I t w"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?H = "\<lambda>_::real. \<lambda>_. 1::real"
  let ?a = "\<mu> - \<sigma>^2 / 2"
  let ?f = "\<lambda>s z. exp (?a * s + \<sigma> * z)"
  note D = brownian_process_driver
  note A = canonical.natural_driver.driver.bracket.ito_bracket_axioms
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  obtain J where H: "predictable_process canonical_M canonical_F 0 ?H"
    and L2: "\<And>T. 0 \<le> T \<Longrightarrow> case_prod ?H \<in>
      ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F ?A T)"
    and J: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A ?H J"
    and j: "AE w in canonical_M. \<forall>t\<ge>0. J t w = canonical_X t w"
    by (rule brownian_unit_input_local_integral) blast
  have y: "(\<lambda>_. 0::real) \<in> borel_measurable (canonical_F 0)" by simp
  have V: "adapted canonical_F (\<lambda>_ _. 0::real) borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in canonical_M. continuous_on {0..real (Suc k)} (\<lambda>_::real. 0::real) \<and>
    ito_bounded_variation (\<lambda>_. 0) (real (Suc k))" for k
    by (intro AE_I2 conjI continuous_on_const)
      (auto simp: ito_bounded_variation_def ito_variation_sums_def bdd_above_def intro!: exI[of _ 0])
  have dt: "((\<lambda>u. ?f u z) has_real_derivative ?a * ?f s z) (at s)"
    and dx: "(?f s has_real_derivative \<sigma> * ?f s z) (at z)"
    and dxx: "((\<lambda>z. \<sigma> * ?f s z) has_real_derivative \<sigma>^2 * ?f s z) (at z)" for s z
    by (auto intro!: derivative_eq_intros simp: power2_eq_square algebra_simps)
  have ct: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>s z. ?a * ?f s z))"
    and cx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>s z. \<sigma> * ?f s z))"
    and cxx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>s z. \<sigma>^2 * ?f s z))" for T L U :: real
    unfolding case_prod_unfold by (intro continuous_intros)+
  have J0: "J 0 w = 0" for w using J unfolding local_ito_integral_rep_def zero_fun_def by simp
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and pe: "AE w in canonical_M. \<forall>t\<ge>0. P t w = \<sigma> * ?f t (J t w)"
    and I: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A P I"
    and eq: "AE w in canonical_M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      ?f t (J t w) - 1 = (LINT s:{0<..t}|lborel. ?a * ?f s (J s w)) + I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. \<sigma>^2 * ?f s (J s w)) / 2"
    by (rule local_ito_scalar_formula_true_driver[OF D init H L2 J y V paths dt dx dxx ct cx cxx])
      (assumption, use that in \<open>simp add: J0 signed_stieltjes_integral_def capped_dyadic_stieltjes_sum_def\<close>)
  show thesis
  proof (rule that[OF P I])
    show "AE w in canonical_M. \<forall>t\<ge>0. P t w = \<sigma> * G t w \<and>
      set_integrable lborel {0<..t} (\<lambda>s. \<mu> * G s w) \<and>
      ito_bracket.ito_path_energy canonical_M ?A P t w < top \<and>
      G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + I t w"
      using j pe eq canonical.natural_driver.driver.X_continuous
        ito_bracket.bracket_good_properties[OF A, THEN conjunct2, THEN conjunct1]
    proof eventually_elim
      fix w assume j: "\<forall>t\<ge>0. J t w = canonical_X t w"
        and p: "\<forall>t\<ge>0. P t w = \<sigma> * ?f t (J t w)"
        and eq: "\<forall>T\<ge>0. \<forall>t\<in>{0..T}.
          ?f t (J t w) - 1 = (LINT s:{0<..t}|lborel. ?a * ?f s (J s w)) + I t w +
            (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. \<sigma>^2 * ?f s (J s w)) / 2"
        and wc: "continuous_on {0..} (\<lambda>s. canonical_X s w)"
        and good: "w \<in> ito_bracket.bracket_good canonical_M ?A"
      show "\<forall>t\<ge>0. P t w = \<sigma> * G t w \<and>
        set_integrable lborel {0<..t} (\<lambda>s. \<mu> * G s w) \<and>
        ito_bracket.ito_path_energy canonical_M ?A P t w < top \<and>
        G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + I t w"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        interpret B: brownian_horizon brownian_process canonical_F t by (rule brownian_process_horizon[OF t])
        have prefix: "ito_bracket_prefix canonical_M canonical_F ?A t"
          by (intro ito_bracket_prefix.intro[OF A] ito_bracket_prefix_axioms.intro t)
        let ?K = "ito_bracket_prefix.bracket_kernel canonical_M ?A t w"
        let ?S = "{0<..t}"
        let ?g = "\<lambda>s. G s w"
        have state: "?f s (J s w) = ?g s" if "0 \<le> s" for s
          using j that unfolding G_def by simp
        have pred: "P s w = \<sigma> * ?g s" if "0 \<le> s" for s
          using p state[OF that] that by simp
        have gc: "continuous_on {0..t} ?g"
          unfolding G_def by (intro continuous_intros continuous_on_subset[OF wc]) auto
        have drift: "set_integrable lborel ?S (\<lambda>s. \<mu> * ?g s)"
          by (rule set_integrable_subset[OF borel_integrable_atLeastAtMost'[of 0 t]])
            (intro continuous_intros gc, auto)
        have energy: "ito_bracket.ito_path_energy canonical_M ?A P t w < top"
        proof -
          have "continuous_on {0..t} (\<lambda>s. (\<sigma> * ?g s)^2)" by (intro continuous_intros gc)
          then obtain C where C: "\<And>s. s \<in> {0..t} \<Longrightarrow> norm ((\<sigma> * ?g s)^2) \<le> C"
            using continuous_on_compact_bound[OF compact_Icc] by blast
          have "ito_bracket.ito_path_energy canonical_M ?A P t w \<le> (\<integral>\<^sup>+s. ennreal C \<partial>?K)"
            unfolding canonical.natural_driver.driver.bracket.ito_path_energy_def
          proof (rule nn_integral_mono_AE, use ito_bracket_prefix.AE_bracket_kernel_horizon[OF prefix, of w] in eventually_elim)
            fix s assume s: "s \<in> ?S"
            have "(P s w)^2 \<le> C" using s C[of s] by (auto simp: pred less_imp_le)
            then show "ennreal ((P s w)^2) \<le> ennreal C" by (rule ennreal_leI)
          qed
          also have "\<dots> < top"
            using finite_measure.emeasure_finite[OF ito_bracket_prefix.finite_bracket_kernel[OF prefix, of w], of "space ?K"]
            by (simp add: nn_integral_const ennreal_mult_less_top less_top)
          finally show ?thesis .
        qed
        have kernel: "(LINT s:?S|?K. \<sigma>^2 * ?g s) = (LINT s:?S|lborel. \<sigma>^2 * ?g s)"
          unfolding B.brownian_path_kernel[OF good]
          by (rule set_lebesgue_integral_density_indicator_superset) simp_all
        have tt: "t \<in> {0..t}" using t by simp
        have time: "(LINT s:?S|lborel. ?a * ?f s (J s w)) = (LINT s:?S|lborel. ?a * ?g s)"
          by (rule set_lebesgue_integral_cong) (auto simp: state less_imp_le)
        have correction: "(LINT s:?S|?K. \<sigma>^2 * ?f s (J s w)) =
          (LINT s:?S|?K. \<sigma>^2 * ?g s)"
          by (rule set_lebesgue_integral_cong) (auto simp: state less_imp_le)
        have formula: "?g t - 1 = (LINT s:?S|lborel. ?a * ?g s) + I t w +
          (LINT s:?S|lborel. \<sigma>^2 * ?g s) / 2"
          using eq[rule_format, OF t tt] unfolding state[OF t] time correction kernel .
        have combine: "?a * (LINT s:?S|lborel. ?g s) + \<sigma>^2 * (LINT s:?S|lborel. ?g s) / 2 =
          \<mu> * (LINT s:?S|lborel. ?g s)" by (simp add: field_simps)
        have "?g t = 1 + (LINT s:?S|lborel. \<mu> * ?g s) + I t w"
          using formula combine by simp
        then show "P t w = \<sigma> * ?g t \<and> set_integrable lborel ?S (\<lambda>s. \<mu> * ?g s) \<and>
          ito_bracket.ito_path_energy canonical_M ?A P t w < top \<and> ?g t = 1 + (LINT s:?S|lborel. \<mu> * ?g s) + I t w"
          using pred[OF t] drift energy by blast
      qed
    qed
  qed
qed

private lemma centered_normal_exponential_moment:
  assumes v: "0 < v"
  shows "integrable (centered_normal v) (\<lambda>x. exp (a * x))"
    and "(\<integral>x. exp (a * x) \<partial>centered_normal v) = exp (a^2 * v / 2)"
proof -
  have square: "- (x^2) / (2 * v) + a * x = a^2 * v / 2 - (x - a * v)^2 / (2 * v)" for x
    using v by (simp add: field_simps power2_eq_square)
  have tilt: "normal_density 0 (sqrt v) x * exp (a * x) =
      exp (a^2 * v / 2) * normal_density (a * v) (sqrt v) x" for x
  proof -
    let ?c = "1 / sqrt (2 * pi * v)"
    have "normal_density 0 (sqrt v) x * exp (a * x) = ?c * exp (- (x^2) / (2 * v) + a * x)"
      unfolding exp_add using v by (simp add: normal_density_def mult.assoc)
    also have "\<dots> = exp (a^2 * v / 2) * normal_density (a * v) (sqrt v) x"
      unfolding square diff_conv_add_uminus exp_add using v by (simp add: normal_density_def mult.left_commute)
    finally show ?thesis .
  qed
  show "integrable (centered_normal v) (\<lambda>x. exp (a * x))"
    using v by (simp add: centered_normal_def integrable_density tilt)
  show "(\<integral>x. exp (a * x) \<partial>centered_normal v) = exp (a^2 * v / 2)"
    using v by (simp add: centered_normal_def integral_density tilt)
qed

lemma brownian_geometric_second_moment:
  fixes \<mu> \<sigma> :: real
  assumes t: "0 \<le> t"
  defines "G \<equiv> \<lambda>t w. exp ((\<mu> - \<sigma>^2 / 2) * t + \<sigma> * canonical_X t w)"
  shows "integrable canonical_M (\<lambda>w. (G t w)^2)"
    and "(\<integral>w. (G t w)^2 \<partial>canonical_M) = exp ((2 * \<mu> + \<sigma>^2) * t)"
proof -
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  have "integrable canonical_M (\<lambda>w. (G t w)^2) \<and>
      (\<integral>w. (G t w)^2 \<partial>canonical_M) = exp ((2 * \<mu> + \<sigma>^2) * t)"
  proof (cases "t = 0")
    case True
    note P = filtered_probability_space.axioms(1)[OF canonical.natural.filtered_probability_space_axioms]
    have ae: "AE w in canonical_M. (1::real) = (G t w)^2"
      using init by eventually_elim (simp add: True G_def)
    have meas: "(\<lambda>w. (G t w)^2) \<in> borel_measurable canonical_M"
      unfolding G_def by measurable
    have int: "integrable canonical_M (\<lambda>w. (G t w)^2)"
      by (rule integrable_cong_AE_imp[OF finite_measure.integrable_const[OF prob_space.finite_measure[OF P]] meas ae])
    have "(\<integral>w. (1::real) \<partial>canonical_M) = (\<integral>w. (G t w)^2 \<partial>canonical_M)"
      by (rule integral_cong_AE[OF _ meas ae]) measurable
    with int show ?thesis by (simp add: True prob_space.prob_space[OF P])
  next
    case False
    with t have pos: "0 < t" by simp
    let ?D = "\<lambda>w. canonical_X t w - canonical_X 0 w"
    let ?f = "\<lambda>x. exp ((2 * \<sigma>) * x)"
    have D: "?D \<in> borel_measurable canonical_M"
      by (intro borel_measurable_diff canonical.coordinate_measurable)
    have f: "?f \<in> borel_measurable borel"
      by (intro borel_measurable_continuous_onI continuous_intros)
    have law: "distr canonical_M borel ?D = centered_normal t"
      using constructed_brownian_motion.normal_increments[of 0 t] t by simp
    have int_D: "integrable canonical_M (\<lambda>w. ?f (?D w))"
      using centered_normal_exponential_moment(1)[OF pos, of "2 * \<sigma>"]
      by (simp only: integrable_distr_eq[OF D f, unfolded law])
    have moment_D: "(\<integral>w. ?f (?D w) \<partial>canonical_M) = exp ((2 * \<sigma>)^2 * t / 2)"
      using centered_normal_exponential_moment(2)[OF pos, of "2 * \<sigma>"]
      by (simp only: integral_distr[OF D f, unfolded law])
    have meas_D: "(\<lambda>w. ?f (?D w)) \<in> borel_measurable canonical_M"
      by (rule measurable_comp[OF D f, unfolded comp_def])
    have meas_X: "(\<lambda>w. ?f (canonical_X t w)) \<in> borel_measurable canonical_M"
      by (rule measurable_comp[OF canonical.coordinate_measurable f, unfolded comp_def])
    have ae: "AE w in canonical_M. ?f (?D w) = ?f (canonical_X t w)"
      using init by eventually_elim simp
    have int_X: "integrable canonical_M (\<lambda>w. ?f (canonical_X t w))"
      by (rule integrable_cong_AE_imp[OF int_D meas_X ae])
    have moment_X: "(\<integral>w. ?f (canonical_X t w) \<partial>canonical_M) = exp ((2 * \<sigma>)^2 * t / 2)"
      using integral_cong_AE[OF meas_D meas_X ae] moment_D by simp
    let ?b = "2 * (\<mu> - \<sigma>^2 / 2) * t"
    have factor: "(G t w)^2 = exp ?b * ?f (canonical_X t w)" for w
      unfolding G_def exp_double[symmetric] exp_add[symmetric]
      by (rule arg_cong[where f=exp]) (simp add: algebra_simps)
    have int_G: "integrable canonical_M (\<lambda>w. (G t w)^2)"
      using int_X by (simp add: factor)
    have exponent: "?b + (2 * \<sigma>)^2 * t / 2 = (2 * \<mu> + \<sigma>^2) * t"
      by (simp add: field_simps power2_eq_square)
    have "(\<integral>w. (G t w)^2 \<partial>canonical_M) = exp ?b * exp ((2 * \<sigma>)^2 * t / 2)"
      by (simp add: factor moment_X)
    also have "\<dots> = exp ((2 * \<mu> + \<sigma>^2) * t)"
      unfolding exp_add[symmetric] exponent ..
    finally show ?thesis using int_G by simp
  qed
  then show "integrable canonical_M (\<lambda>w. (G t w)^2)"
    and "(\<integral>w. (G t w)^2 \<partial>canonical_M) = exp ((2 * \<mu> + \<sigma>^2) * t)" by simp_all
qed

lemma brownian_geometric_diffusion_energy:
  fixes \<mu> \<sigma> :: real
  assumes T: "0 \<le> T"
    and P: "predictable_process canonical_M canonical_F 0 P"
  defines "G \<equiv> \<lambda>t w. exp ((\<mu> - \<sigma>^2 / 2) * t + \<sigma> * canonical_X t w)"
  assumes agree: "AE w in canonical_M. \<forall>s\<in>{0..T}. P s w = \<sigma> * G s w"
  shows "(\<integral>\<^sup>+w. ito_bracket.ito_path_energy canonical_M (\<lambda>t _. t) P T w \<partial>canonical_M) =
      ennreal (\<sigma>^2 * (LINT s:{0<..T}|lborel. exp ((2 * \<mu> + \<sigma>^2) * s)))"
    and "(\<integral>\<^sup>+w. ito_bracket.ito_path_energy canonical_M (\<lambda>t _. t) P T w \<partial>canonical_M) < top"
    and "case_prod P \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F (\<lambda>t _. t) T)"
    and "integrable canonical_M (\<lambda>w. LINT s:{0<..T}|lborel. (P s w)^2)"
    and "(\<integral>w. (LINT s:{0<..T}|lborel. (P s w)^2) \<partial>canonical_M) =
      \<sigma>^2 * (LINT s:{0<..T}|lborel. exp ((2 * \<mu> + \<sigma>^2) * s))"
proof -
  interpret B: brownian_horizon brownian_process canonical_F T by (rule brownian_process_horizon[OF T])
  let ?R = "restrict_space lborel {0<..T}"
  let ?f = "\<lambda>s. exp ((2 * \<mu> + \<sigma>^2) * s)"
  let ?e = "LINT s:{0<..T}|lborel. ?f s"
  have moment: "(\<integral>\<^sup>+w. ennreal ((P s w)^2) \<partial>canonical_M) = ennreal (\<sigma>^2 * ?f s)"
    if s: "s \<in> {0..T}" for s
  proof -
    have s0: "0 \<le> s" using s by simp
    note G_sq = brownian_geometric_second_moment[OF s0, where \<mu>=\<mu> and \<sigma>=\<sigma>]
    have int: "integrable canonical_M (\<lambda>w. \<sigma>^2 * (G s w)^2)" using G_sq(1) by (simp add: G_def)
    have ae: "AE w in canonical_M. ennreal ((P s w)^2) = ennreal (\<sigma>^2 * (G s w)^2)"
      using agree by eventually_elim (drule bspec[OF _ s], simp add: power_mult_distrib)
    have "(\<integral>\<^sup>+w. ennreal ((P s w)^2) \<partial>canonical_M) =
        (\<integral>\<^sup>+w. ennreal (\<sigma>^2 * (G s w)^2) \<partial>canonical_M)"
      by (rule nn_integral_cong_AE[OF ae])
    also have "\<dots> = ennreal (\<sigma>^2 * ?f s)"
      by (subst nn_integral_eq_integral[OF int]) (simp_all add: G_def G_sq(2))
    finally show ?thesis .
  qed
  have sets: "{0<..T} \<inter> space lborel \<in> sets lborel" by measurable
  have "set_integrable lborel {0<..T} (\<lambda>s. \<sigma>^2 * ?f s)"
    by (rule set_integrable_subset[OF borel_integrable_atLeastAtMost'[of 0 T]]) (intro continuous_intros, auto)
  then have int: "integrable ?R (\<lambda>s. \<sigma>^2 * ?f s)"
    by (simp only: set_integrable_def integrable_restrict_space[OF sets])
  have bracket_square: "(\<integral>\<^sup>+z. ennreal ((case_prod P z)^2) \<partial>B.energy.bracket_energy) = ennreal (\<sigma>^2 * ?e)"
  proof -
    have "(\<integral>\<^sup>+z. ennreal ((case_prod P z)^2) \<partial>B.energy.bracket_energy) =
        (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((P s w)^2) \<partial>canonical_M) \<partial>?R)"
      by (rule B.brownian_predictable_square_prefix[OF P])
    also have "\<dots> = (\<integral>\<^sup>+s. ennreal (\<sigma>^2 * ?f s) \<partial>?R)"
      by (rule nn_integral_cong, rule moment) (auto simp: space_restrict_space)
    also have "\<dots> = ennreal (\<sigma>^2 * ?e)"
      by (subst nn_integral_eq_integral[OF int])
        (simp, simp only: integral_restrict_space[OF sets] set_lebesgue_integral_def[symmetric] set_integral_mult_right)
    finally show ?thesis .
  qed
  show energy: "(\<integral>\<^sup>+w. ito_bracket.ito_path_energy canonical_M (\<lambda>t _. t) P T w \<partial>canonical_M) = ennreal (\<sigma>^2 * ?e)"
    unfolding B.energy.predictable_bracket_energy_square(2)[OF P, symmetric] by (rule bracket_square)
  show energy_finite: "(\<integral>\<^sup>+w. ito_bracket.ito_path_energy canonical_M (\<lambda>t _. t) P T w \<partial>canonical_M) < top"
    unfolding energy by simp
  show L2: "case_prod P \<in> ito_L2_space B.energy.bracket_energy"
    by (rule B.energy.predictable_L2_iff_expected_path_energy_finite[OF P, THEN iffD2, OF energy_finite])
  note sq = B.brownian_predictable_square_integrals[OF P L2]
  show "integrable canonical_M (\<lambda>w. LINT s:{0<..T}|lborel. (P s w)^2)" by (rule sq(2))
  have sq_int: "integrable B.energy.bracket_energy (\<lambda>z. (case_prod P z)^2)"
    using L2 by (simp add: ito_L2_space_iff)
  have "0 \<le> \<sigma>^2 * ?e"
    unfolding set_lebesgue_integral_def by (intro mult_nonneg_nonneg zero_le_power2 integral_nonneg) simp
  then show "(\<integral>w. (LINT s:{0<..T}|lborel. (P s w)^2) \<partial>canonical_M) = \<sigma>^2 * ?e"
    using bracket_square unfolding sq(4) nn_integral_eq_integral[OF sq_int AE_I2[OF zero_le_power2]] by simp
qed

private lemma brownian_geometric_picard_data:
  fixes \<mu> \<sigma> :: real
  assumes T: "0 \<le> T"
  shows "brownian_picard brownian_process canonical_F T (\<lambda>_. 1)
    (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) (max (abs \<mu>) (abs \<sigma>))
    (max (abs \<mu>) (abs \<sigma>))"
proof (rule canonical.natural_driver.brownian_picard_on_nonnegative[OF T])
  let ?C = "max (abs \<mu>) (abs \<sigma>)"
  show "(\<lambda>_. 1::real) \<in> borel_measurable (canonical_F 0)" by simp
  show "(\<lambda>_. 1::real) \<in> ito_L2_space canonical_M" by (simp add: ito_L2_space_iff)
  show "0 \<le> ?C" by simp
  show "(\<lambda>t. \<mu> * x) \<in> borel_measurable borel" for x by simp
  show "(\<lambda>t. \<sigma> * x) \<in> borel_measurable borel" for x by simp
  have mu_bound: "abs \<mu> \<le> ?C" and sigma_bound: "abs \<sigma> \<le> ?C" by simp_all
  show "abs (\<mu> * x - \<mu> * y) \<le> ?C * abs (x-y)" for t x y
  proof -
    have factor: "\<mu> * x - \<mu> * y = \<mu> * (x-y)" by (simp add: algebra_simps)
    have "abs (\<mu> * x - \<mu> * y) = abs \<mu> * abs (x-y)"
      by (simp add: factor abs_mult)
    also have "... \<le> ?C * abs (x-y)" by (intro mult_right_mono) (simp_all add: mu_bound)
    finally show ?thesis .
  qed
  show "abs (\<sigma> * x - \<sigma> * y) \<le> ?C * abs (x-y)" for t x y
  proof -
    have factor: "\<sigma> * x - \<sigma> * y = \<sigma> * (x-y)" by (simp add: algebra_simps)
    have "abs (\<sigma> * x - \<sigma> * y) = abs \<sigma> * abs (x-y)"
      by (simp add: factor abs_mult)
    also have "... \<le> ?C * abs (x-y)" by (intro mult_right_mono) (simp_all add: sigma_bound)
    finally show ?thesis .
  qed
  show "abs (\<mu> * x) \<le> ?C * (1 + abs x)" for t x
    by (simp add: abs_mult; intro mult_mono; simp_all add: mu_bound)
  show "abs (\<sigma> * x) \<le> ?C * (1 + abs x)" for t x
    by (simp add: abs_mult; intro mult_mono; simp_all add: sigma_bound)
qed simp

lemma brownian_geometric_strong_solution_on:
  fixes \<mu> \<sigma> :: real
  assumes T: "0 \<le> T"
  defines "G \<equiv> \<lambda>t w. exp ((\<mu> - \<sigma>^2 / 2) * t + \<sigma> * canonical_X t w)"
  shows "ito_local_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T
      (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) G"
    and "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T
      (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) G"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?b = "\<lambda>_ x. \<mu> * x"
  let ?d = "\<lambda>_ x. \<sigma> * x"
  interpret B: ito_horizon canonical_M canonical_F canonical_X ?A T
    by (intro ito_horizon.intro[OF brownian_process_driver] ito_horizon_axioms.intro T)
  have driver: "ito_local_driver canonical_M canonical_F canonical_X ?A"
    by (rule ito_driver.ito_driver_imp_ito_local_driver[OF brownian_process_driver])
  have init: "(\<lambda>_. 1::real) \<in> borel_measurable (canonical_F 0)" by simp
  have adapted: "adapted_on {0..T} canonical_F G borel"
    unfolding adapted_on_def G_def
  proof (intro ballI)
    fix t assume "t \<in> {0..T}"
    then have "canonical_X t \<in> borel_measurable (canonical_F t)"
      by (intro adapted_process.adapted[OF martingale.axioms(2)[OF ito_driver.X_martingale[OF brownian_process_driver]]]) simp
    then show "(\<lambda>w. exp ((\<mu> - \<sigma>^2 / 2) * t + \<sigma> * canonical_X t w)) \<in> borel_measurable (canonical_F t)"
      by measurable
  qed
  have cont: "AE w in canonical_M. continuous_on {0..T} (\<lambda>t. G t w)"
    using ito_driver.X_continuous[OF brownian_process_driver] unfolding G_def
    by eventually_elim (intro continuous_intros, erule continuous_on_subset, auto)
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and I: "local_ito_integral_rep canonical_M canonical_F canonical_X ?A P I"
    and formula: "AE w in canonical_M. \<forall>t\<ge>0. P t w = \<sigma> * G t w \<and>
      set_integrable lborel {0<..t} (\<lambda>s. \<mu> * G s w) \<and>
      ito_bracket.ito_path_energy canonical_M ?A P t w < top \<and>
      G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + I t w"
    unfolding G_def
    by (rule brownian_geometric_formula[where \<mu>=\<mu> and \<sigma>=\<sigma>]) blast
  have agree: "AE w in canonical_M. \<forall>s\<in>{0..T}. P s w = \<sigma> * G s w"
    using formula by (rule eventually_mono) (use T in auto)
  have path_fin: "AE w in canonical_M. ito_bracket.ito_path_energy canonical_M ?A P T w < top"
    using formula
  proof eventually_elim
    fix w assume f: "\<forall>t\<ge>0. P t w = \<sigma> * G t w \<and>
      set_integrable lborel {0<..t} (\<lambda>s. \<mu> * G s w) \<and>
      canonical.natural_driver.driver.bracket.ito_path_energy P t w < top \<and>
      G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + I t w"
    show "ito_bracket.ito_path_energy canonical_M ?A P T w < top"
      using f T by (simp add: canonical.natural_driver.driver.bracket.ito_path_energy_def)
  qed
  have drift: "AE w in canonical_M. set_integrable lborel {0<..T} (\<lambda>s. \<mu> * G s w)"
    using formula
  proof eventually_elim
    fix w assume f: "\<forall>t\<ge>0. P t w = \<sigma> * G t w \<and>
      set_integrable lborel {0<..t} (\<lambda>s. \<mu> * G s w) \<and>
      canonical.natural_driver.driver.bracket.ito_path_energy P t w < top \<and>
      G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + I t w"
    show "set_integrable lborel {0<..T} (\<lambda>s. \<mu> * G s w)" using f T by auto
  qed
  obtain J where J: "ito_local_sde_integral_witness canonical_M canonical_F canonical_X ?A T ?d G P J"
    by (rule ito_local_sde_integral_witness_exists[where \<sigma>="?d" and Y=G,
          OF driver T P agree path_fin]) blast
  note cut_pred = filtered_probability_space.predictable_ito_horizon_cut[OF canonical.natural.filtered_probability_space_axioms P]
  have IJ: "AE w in canonical_M. \<forall>t\<in>{0..T}. I t w = J t w"
  proof (rule ito_bracket.local_ito_integral_rep_compare_horizon[OF
        canonical.natural_driver.driver.bracket.ito_bracket_axioms I ito_local_sde_integral_witnessD(4)[OF J]
        P cut_pred T])
    show "AE w in canonical_M. \<forall>s\<in>{0<..T}. P s w = ito_horizon_cut T P s w"
      by (intro AE_I2) (simp add: ito_horizon_cut_def)
  qed
  have eq: "AE w in canonical_M. \<forall>t\<in>{0..T}. G t w = 1 + (LINT s:{0<..t}|lborel. \<mu> * G s w) + J t w"
    using formula IJ by eventually_elim auto
  show sol: "ito_local_strong_solution_on canonical_M canonical_F canonical_X ?A T (\<lambda>_. 1) ?b ?d G"
    by (rule ito_local_strong_solution_onI[OF driver T init adapted cont drift J eq])
  have energy: "(\<integral>\<^sup>+w. ito_bracket.ito_path_energy canonical_M ?A P T w \<partial>canonical_M) < top"
    by (rule brownian_geometric_diffusion_energy(2)[OF T P, where \<mu>=\<mu> and \<sigma>=\<sigma>])
      (rule agree[unfolded G_def])
  show "ito_strong_solution_on canonical_M canonical_F canonical_X ?A T (\<lambda>_. 1) ?b ?d G"
    by (rule B.ito_local_strong_solution_on_imp_finite[OF sol P agree energy])
qed

lemma brownian_geometric_strong_solution:
  fixes \<mu> \<sigma> :: real
  defines "G \<equiv> \<lambda>t w. exp ((\<mu> - \<sigma>^2 / 2) * t + \<sigma> * canonical_X t w)"
  shows "ito_local_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t)
      (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) G"
    and "ito_strong_solution canonical_M canonical_F canonical_X (\<lambda>t _. t)
      (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) G"
  unfolding G_def
  by (rule ito_local_strong_solutionI, erule brownian_geometric_strong_solution_on(1))
    (unfold ito_strong_solution_def, intro allI impI, erule brownian_geometric_strong_solution_on(2))

lemma brownian_geometric_local_unique_on:
  fixes \<mu> \<sigma> :: real and Y :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real"
  assumes T: "0 \<le> T"
    and Y: "ito_local_strong_solution_on canonical_M canonical_F canonical_X
      (\<lambda>t _. t) T (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) Y"
  shows "AE w in canonical_M. \<forall>t\<in>{0..T}.
    Y t w = exp ((\<mu> - \<sigma>^2/2) * t + \<sigma> * canonical_X t w)"
proof -
  interpret P: brownian_picard brownian_process canonical_F T "\<lambda>_. 1"
      "\<lambda>_ x. \<mu> * x" "\<lambda>_ x. \<sigma> * x"
      "max (abs \<mu>) (abs \<sigma>)" "max (abs \<mu>) (abs \<sigma>)"
    by (rule brownian_geometric_picard_data[OF T])
  show ?thesis
    by (rule P.brownian_local_strong_solution_on_unique[OF Y
      brownian_geometric_strong_solution_on(1)[OF T, where \<mu>=\<mu> and \<sigma>=\<sigma>]])
qed

lemma brownian_geometric_finite_unique_on:
  fixes \<mu> \<sigma> :: real and Y :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real"
  assumes T: "0 \<le> T"
    and Y: "ito_strong_solution_on canonical_M canonical_F canonical_X
      (\<lambda>t _. t) T (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) Y"
  shows "AE w in canonical_M. \<forall>t\<in>{0..T}.
    Y t w = exp ((\<mu> - \<sigma>^2/2) * t + \<sigma> * canonical_X t w)"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  interpret B: ito_horizon canonical_M canonical_F canonical_X ?A T
    by (intro ito_horizon.intro[OF brownian_process_driver] ito_horizon_axioms.intro T)
  show ?thesis
    by (rule brownian_geometric_local_unique_on[OF T ito_strong_solution_on_imp_local[OF Y]])
qed

lemma brownian_geometric_local_unique:
  fixes \<mu> \<sigma> :: real and Y :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real"
  assumes Y: "ito_local_strong_solution canonical_M canonical_F canonical_X
    (\<lambda>t _. t) (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) Y"
  shows "AE w in canonical_M. \<forall>t\<ge>0.
    Y t w = exp ((\<mu> - \<sigma>^2/2) * t + \<sigma> * canonical_X t w)"
proof -
  have pic: "brownian_picard brownian_process canonical_F (real n) (\<lambda>_. 1)
      (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x)
      (max (abs \<mu>) (abs \<sigma>)) (max (abs \<mu>) (abs \<sigma>))" for n :: nat
    by (rule brownian_geometric_picard_data) simp
  show ?thesis
    by (rule canonical.natural_driver.brownian_local_strong_solution_unique[OF pic Y
      brownian_geometric_strong_solution(1)[where \<mu>=\<mu> and \<sigma>=\<sigma>]])
qed

lemma brownian_geometric_finite_unique:
  fixes \<mu> \<sigma> :: real and Y :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real"
  assumes Y: "ito_strong_solution canonical_M canonical_F canonical_X
    (\<lambda>t _. t) (\<lambda>_. 1) (\<lambda>_ x. \<mu> * x) (\<lambda>_ x. \<sigma> * x) Y"
  shows "AE w in canonical_M. \<forall>t\<ge>0.
    Y t w = exp ((\<mu> - \<sigma>^2/2) * t + \<sigma> * canonical_X t w)"
  by (rule brownian_geometric_local_unique, rule ito_local_strong_solutionI,
      rule ito_strong_solution_on_imp_local, rule ito_strong_solutionD[OF Y], assumption)

lemma brownian_geometric_unit_coefficients:
  defines "G \<equiv> \<lambda>t w. exp (t / 2 + canonical_X t w)"
  obtains P I where "predictable_process canonical_M canonical_F 0 P"
    "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) P I"
    "AE w in canonical_M. \<forall>t\<ge>0. P t w = G t w \<and>
      I t w = G t w - 1 - (LINT s:{0<..t}|lborel. G s w)"
proof -
  have coefficient: "((1::real) - 1^2 / 2) * t = t / 2" for t by (simp add: field_simps)
  have G_eq: "G t w = exp (t / 2 + canonical_X t w)" for t w by (simp add: G_def)
  show thesis
  proof (rule brownian_geometric_formula[where \<mu>=1 and \<sigma>=1, unfolded coefficient mult_1_left, folded G_eq])
    fix P I assume P: "predictable_process canonical_M canonical_F 0 P"
      and I: "local_ito_integral_rep canonical_M canonical_F canonical_X (\<lambda>t _. t) P I"
      and eq: "AE w in canonical_M. \<forall>t\<ge>0. P t w = G t w \<and>
        set_integrable lborel {0<..t} (\<lambda>s. G s w) \<and>
        ito_bracket.ito_path_energy canonical_M (\<lambda>t _. t) P t w < top \<and>
        G t w = 1 + (LINT s:{0<..t}|lborel. G s w) + I t w"
    show thesis
    proof (rule that[OF P I])
      show "AE w in canonical_M. \<forall>t\<ge>0. P t w = G t w \<and>
        I t w = G t w - 1 - (LINT s:{0<..t}|lborel. G s w)"
        using eq by eventually_elim (auto simp: algebra_simps)
    qed
  qed
qed

lemma brownian_ornstein_uhlenbeck_integrating_factor:
  fixes T k x c :: real
  assumes T: "0 \<le> T" and k: "0 < k"
  defines "H \<equiv> \<lambda>(s::real) _. c * exp (k * s)"
    and "U \<equiv> \<lambda>J t w. exp (-k * t) * (x + J t w)"
  obtains J I where
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F canonical_X
      (\<lambda>t _. t) (case_prod H) t"
    "ito_sde_integral_witness canonical_M canonical_F canonical_X (\<lambda>t _. t) T (\<lambda>_ _. c) (U J) (\<lambda>_ _. c) I"
    "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) T (\<lambda>_. x) (\<lambda>_ z. -k * z) (\<lambda>_ _. c) (U J)"
    "AE w in canonical_M. \<forall>t\<in>{0..T}. I t w = c * (canonical_X t w - canonical_X 0 w) \<and>
      U J t w = x + (LINT s:{0<..t}|lborel. -k * U J s w) + c * (canonical_X t w - canonical_X 0 w)"
proof -
  let ?A = "\<lambda>t::real. \<lambda>_. t"
  let ?f = "\<lambda>s z. exp (-k * s) * z"
  let ?C = "\<lambda>_ _. c"
  interpret B: ito_horizon canonical_M canonical_F canonical_X ?A T
    by (intro ito_horizon.intro[OF brownian_process_driver] ito_horizon_axioms.intro T)
  have H: "predictable_process canonical_M canonical_F 0 H"
    unfolding H_def by (rule canonical.natural.afp.predictable_process_const') measurable
  have hm: "case_prod H \<in> borel_measurable B.bracket_energy"
    by (rule B.predictable_bracket_energy_square(1)[OF H])
  have sq: "integrable B.bracket_energy (\<lambda>z. (case_prod H z)^2)"
  proof (rule finite_measure.integrable_const_bound[OF B.finite_bracket_energy _ borel_measurable_power[OF hm],
        where B="(\<bar>c\<bar> * exp (k * T))^2"])
    show "AE z in B.bracket_energy. norm ((case_prod H z)^2) \<le> (\<bar>c\<bar> * exp (k * T))^2"
    proof (rule AE_I2)
      fix z assume z: "z \<in> space B.bracket_energy"
      then have "fst z \<le> T" by auto
      then have "exp (k * fst z) \<le> exp (k * T)" using k by (simp add: mult_left_mono)
      then have "\<bar>c\<bar> * exp (k * fst z) \<le> \<bar>c\<bar> * exp (k * T)" by (intro mult_left_mono) simp_all
      then have "(\<bar>c\<bar> * exp (k * fst z))^2 \<le> (\<bar>c\<bar> * exp (k * T))^2" by (rule power_mono) simp
      then show "norm ((case_prod H z)^2) \<le> (\<bar>c\<bar> * exp (k * T))^2"
        by (simp add: H_def case_prod_unfold real_norm_def power_mult_distrib)
    qed
  qed
  have h: "case_prod H \<in> ito_L2_space B.bracket_energy" using hm sq by (simp add: ito_L2_space_iff)
  obtain J K where J0: "J 0 = 0"
    and rep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> B.ito_integral_at (case_prod H) t"
    and D: "ito_driver canonical_M canonical_F J K"
    and clock: "AE w in canonical_M. \<forall>t\<ge>0. ito_bracket.ito_path_energy canonical_M ?A H (min t T) w < top \<and>
      K t w = enn2real (ito_bracket.ito_path_energy canonical_M ?A H (min t T) w)"
    by (rule B.ito_integral_process_bracket_exists[OF H h]) blast
  let ?U = "U J"
  interpret D: ito_driver canonical_M canonical_F J K by (rule D)
  have y: "(\<lambda>_. x) \<in> borel_measurable (canonical_F 0)" by simp
  have V: "adapted_on {0..T} canonical_F (\<lambda>_ _. 0::real) borel" by (simp add: adapted_on_def)
  have paths: "AE w in canonical_M. continuous_on {0..T} (\<lambda>_::real. 0::real) \<and>
    ito_bounded_variation (\<lambda>_. 0) T"
    by (intro AE_I2 conjI continuous_on_const)
      (auto simp: ito_bounded_variation_def ito_variation_sums_def bdd_above_def intro!: exI[of _ 0])
  have dt: "((\<lambda>u. ?f u z) has_real_derivative -k * ?f s z) (at s)"
    and dx: "(?f s has_real_derivative exp (-k * s)) (at z)"
    and dxx: "((\<lambda>z::real. exp (-k * s)) has_real_derivative 0) (at z)" for s z
    by (auto intro!: derivative_eq_intros simp: algebra_simps)
  have ct: "continuous_on ({0..T} \<times> {L..R}) (case_prod (\<lambda>s z. -k * ?f s z))"
    and cx: "continuous_on ({0..T} \<times> {L..R}) (case_prod (\<lambda>s _. exp (-k * s)))"
    and cxx: "continuous_on ({0..T} \<times> {L..R}) (case_prod (\<lambda>_ _. 0::real))" for L R :: real
    unfolding case_prod_unfold by (intro continuous_intros)+
  have bound: "\<exists>B\<ge>0. AE w in canonical_M. \<forall>s\<in>{0..T}. \<bar>exp (-k * s)\<bar> \<le> B"
    by (rule exI[of _ 1], intro conjI AE_I2 ballI) (use k in \<open>auto simp: zero_le_mult_iff\<close>)
  obtain P Q where pe: "AE w in canonical_M. \<forall>s\<in>{0..T}. P s w = exp (-k * s)"
    and ph: "(\<lambda>z. case_prod P z * case_prod H z) \<in> ito_L2_space B.bracket_energy"
    and qc: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. Q t w)"
    and q: "\<And>t. t \<in> {0..T} \<Longrightarrow> Q t \<in> B.ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t"
    and formula: "AE w in canonical_M. \<forall>t\<in>{0..T}.
      ?U t w - x = (LINT s:{0<..t}|lborel. -k * ?U s w) + Q t w"
    by (rule B.scalar_ito_formula_finite_associate[OF H h D rep clock y V paths dt dx dxx ct cx cxx])
      (assumption | rule bound | (use that in \<open>simp add: U_def J0 zero_fun_def
        signed_stieltjes_integral_def capped_dyadic_stieltjes_sum_def\<close>))+
  obtain I where I: "ito_sde_integral_witness canonical_M canonical_F canonical_X ?A T (\<lambda>_ _. c) ?U ?C I"
    and inc: "AE w in canonical_M. \<forall>t\<in>{0..T}. I t w = c * (canonical_X t w - canonical_X 0 w)"
    by (rule B.ito_sde_additive_integral_witness) blast
  note Id = B.ito_sde_integral_witnessD[OF I]
  let ?p = "\<lambda>z. case_prod P z * case_prod H z"
  have eq: "AE z in B.bracket_energy. ?p z = case_prod ?C z"
  proof (rule B.bracket_energy_AE_from_samples)
    have m [measurable]: "?p \<in> borel_measurable B.bracket_energy"
      using ph by (simp add: ito_L2_space_iff)
    show "Measurable.pred B.bracket_energy (\<lambda>z. ?p z = case_prod ?C z)"
      by measurable
    show "AE w in canonical_M. \<forall>s\<in>{0<..T}. ?p (s, w) = case_prod ?C (s, w)"
      using pe by eventually_elim (auto simp: H_def exp_minus less_imp_le)
  qed
  have qi: "AE w in canonical_M. \<forall>t\<in>{0..T}. Q t w = I t w"
    by (rule B.ito_integral_process_cong_energy_AE[OF ph Id(2) eq q Id(7)])
      (assumption | (use qc Id(6) in \<open>eventually_elim; auto intro: continuous_on_subset\<close>))+
  have eqI: "AE w in canonical_M. \<forall>t\<in>{0..T}. ?U t w = x + (LINT s:{0<..t}|lborel. -k * ?U s w) + I t w"
    using formula qi by eventually_elim (auto intro!: diff_eq_eq[THEN iffD1] simp: add.commute)
  have ua: "adapted_on {0..T} canonical_F ?U borel"
    unfolding adapted_on_def U_def
  proof (intro ballI)
    fix t assume "t \<in> {0..T}"
    then have "J t \<in> borel_measurable (canonical_F t)"
      by (intro adapted_process.adapted[OF martingale.axioms(2)[OF D.X_martingale]]) simp
    then show "(\<lambda>w. exp (-k * t) * (x + J t w)) \<in> borel_measurable (canonical_F t)" by measurable
  qed
  have uc: "AE w in canonical_M. continuous_on {0..T} (\<lambda>s. ?U s w)"
    using D.X_continuous
  proof eventually_elim
    fix w assume "continuous_on {0..} (\<lambda>s. J s w)"
    then have "continuous_on {0..T} (\<lambda>s. J s w)" by (rule continuous_on_subset) auto
    then show "continuous_on {0..T} (\<lambda>s. ?U s w)" unfolding U_def by (intro continuous_intros)
  qed
  have drift: "AE w in canonical_M. set_integrable lborel {0<..T} (\<lambda>s. -k * ?U s w)"
    using uc by eventually_elim
      (rule set_integrable_subset[OF borel_integrable_atLeastAtMost'[of 0 T]], intro continuous_intros, auto)
  show thesis
  proof (rule that[OF rep I B.ito_strong_solution_onI[OF y ua uc drift I eqI]])
    show "AE w in canonical_M. \<forall>t\<in>{0..T}. I t w = c * (canonical_X t w - canonical_X 0 w) \<and>
      ?U t w = x + (LINT s:{0<..t}|lborel. -k * ?U s w) + c * (canonical_X t w - canonical_X 0 w)"
      using eqI inc by eventually_elim auto
  qed
qed

lemma brownian_ornstein_uhlenbeck_unit_coefficients:
  defines "U \<equiv> \<lambda>J t w. exp (-t) * (7 + J t w)"
  obtains J where
    "\<And>t. t \<in> {0..2} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F canonical_X
      (\<lambda>t _. t) (\<lambda>z. exp (fst z)) t"
    "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2 (\<lambda>_. 7) (\<lambda>_ z. -z) (\<lambda>_ _. 1) (U J)"
    "AE w in canonical_M. \<forall>t\<in>{0..2}.
      U J t w = 7 + (LINT s:{0<..t}|lborel. -U J s w) + canonical_X t w"
proof -
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  show thesis
  proof (rule brownian_ornstein_uhlenbeck_integrating_factor[where T=2 and k=1 and x=7 and c=1, simplified])
    fix J I
    assume cls: "\<And>t. 0 \<le> t \<and> t \<le> 2 \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F canonical_X
      (\<lambda>t _. t) (case_prod (\<lambda>s _. exp s)) t"
    let ?U = "\<lambda>(t::real) w. exp (-t) * (7 + J t w)"
    assume sol: "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2
      (\<lambda>_. 7) (\<lambda>_ z. -z) (\<lambda>_ _. 1) ?U"
    assume eq: "AE w in canonical_M. \<forall>t\<in>{0..2}. I t w = canonical_X t w - canonical_X 0 w \<and>
      ?U t w = 7 + (LINT s:{0<..t}|lborel. -?U s w) + (canonical_X t w - canonical_X 0 w)"
    show thesis
    proof (rule that[where J=J])
      fix t :: real assume "t \<in> {0..2}"
      then show "J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F canonical_X (\<lambda>t _. t) (\<lambda>z. exp (fst z)) t"
        using cls[unfolded case_prod_unfold] by simp
    next
      show "ito_strong_solution_on canonical_M canonical_F canonical_X (\<lambda>t _. t) 2
        (\<lambda>_. 7) (\<lambda>_ z. -z) (\<lambda>_ _. 1) (U J)" using sol unfolding U_def .
      show "AE w in canonical_M. \<forall>t\<in>{0..2}. U J t w = 7 + (LINT s:{0<..t}|lborel. -U J s w) + canonical_X t w"
        using eq init unfolding U_def by eventually_elim auto
    qed
  qed
qed

lemma scaled_brownian_stopped_two_cell_local_formula:
  defines "H \<equiv> ito_step 0 [1,2] two_cell_coeff"
    and "Y \<equiv> \<lambda>t w. 12 - t + 4 * canonical_X (min t 1) w -
      2 * (canonical_X (min t 2) w - canonical_X (min t 1) w)"
  obtains J P I where
    "ito_stopping_time canonical_M canonical_F (\<lambda>_. ennreal 2)"
    "\<And>w t. w \<in> space canonical_M \<Longrightarrow> case_prod H (t,w) =
      ito_cutoff canonical_M (\<lambda>_. ennreal 2) (case_prod (ito_step 0 [1,3] two_cell_coeff)) (t,w)"
    "local_ito_integral_rep canonical_M canonical_F (\<lambda>t w. 2 * canonical_X t w) (\<lambda>t _. 4 * t) H J"
    "predictable_process canonical_M canonical_F 0 P"
    "local_ito_integral_rep canonical_M canonical_F (\<lambda>t w. 2 * canonical_X t w) (\<lambda>t _. 4 * t)
      (\<lambda>s w. P s w * H s w) I"
    "AE w in canonical_M. \<forall>t\<ge>0. 12 - t + J t w = Y t w \<and> P t w = Y t w \<and>
      I t w = ((Y t w)^2 - 12^2) / 2 + (LINT s:{0<..t}|lborel. Y s w) -
        (16 * min t 1 + 4 * max 0 (min t 2 - 1)) / 2"
proof -
  let ?X = "\<lambda>t w. 2 * canonical_X t w"
  let ?A = "\<lambda>t::real. \<lambda>_. 4 * t"
  let ?V = "\<lambda>s::real. \<lambda>_. 7 - s"
  interpret S: ito_horizon canonical_M canonical_F ?X ?A 3 by (rule scaled_brownian_three_horizon)
  note D = S.ito_driver_axioms and A = S.bracket.ito_bracket_axioms
  have stop: "ito_stopping_time canonical_M canonical_F (\<lambda>_. ennreal 2)" by (rule filtered_probability_space.ito_stopping_time_const[OF canonical.natural.filtered_probability_space_axioms])
  have cut: "case_prod H (t,w) =
    ito_cutoff canonical_M (\<lambda>_. ennreal 2) (case_prod (ito_step 0 [1,3] two_cell_coeff)) (t,w)"
    if "w \<in> space canonical_M" for w t
    using that by (auto simp del: ennreal_numeral simp add: H_def ito_cutoff_def ito_stop_event_def indicator_def)
  have init: "AE w in canonical_M. canonical_X 0 w = 0" by (rule constructed_brownian_motion.init_0)
  have X0: "AE w in canonical_M. ?X 0 w = 0" using init by eventually_elim simp
  have H: "predictable_process canonical_M canonical_F 0 H"
    unfolding H_def by (rule S.ito_step_predictable[where U=2]) simp_all
  have hsq: "(H s w)^2 = 4 * indicator {0<..1} s + indicator {1<..2} s" for s w
    by (auto simp: H_def indicator_def)
  have L2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy canonical_M canonical_F ?A T)"
    if T: "0 \<le> T" for T
  proof -
    interpret T: ito_horizon canonical_M canonical_F ?X ?A T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro T)
    have m: "case_prod H \<in> borel_measurable T.bracket_energy" by (rule T.predictable_bracket_energy_square(1)[OF H])
    have b: "AE z in T.bracket_energy. norm ((case_prod H z)^2) \<le> 4"
      by (rule AE_I2) (auto simp: case_prod_unfold hsq indicator_def)
    have "integrable T.bracket_energy (\<lambda>z. (case_prod H z)^2)"
      by (rule finite_measure.integrable_const_bound[OF T.finite_bracket_energy b borel_measurable_power[OF m]])
    with m show ?thesis by (simp add: ito_L2_space_iff)
  qed
  note st = local_ito_integral_infinite_stages[OF D X0 L2]
  obtain J where J: "local_ito_integral_rep canonical_M canonical_F ?X ?A H J"
    and cls: "\<And>t. 0 \<le> t \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F ?X ?A (case_prod H) t"
    by (rule ito_bracket.local_ito_integral_rep_from_stages[OF A st]) auto
  let ?G = "ito_grid_sum ?X 0 [1,2] two_cell_coeff"
  have jc: "AE w in canonical_M. continuous_on {0..} (\<lambda>t. J t w)"
    using J unfolding local_ito_integral_rep_def by blast
  have cmp: "AE w in canonical_M. \<forall>t\<in>{0..real (Suc k)}. J t w = ?G t w" for k
  proof -
    let ?T = "max 2 (real (Suc k))"
    let ?bs = "if ?T = 2 then [1,2] else [1,2,?T]"
    let ?C = "\<lambda>b w. if b = 1 then 2 else if b = 2 then -1 else 0::real"
    let ?g = "case_prod (ito_step 0 ?bs ?C)" and ?K = "ito_grid_sum ?X 0 ?bs ?C"
    interpret T: ito_horizon canonical_M canonical_F ?X ?A ?T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
    have grid: "T.ito_energy_grid ?bs ?C"
      by (rule T.ito_energy_grid_bounded[where K="\<lambda>_. 2"]) (auto simp: max_def)
    have input: "?g z = case_prod H z" for z by (cases z) (simp add: H_def)
    have raw: "?K t w = ?G t w" for t w by simp
    have gc: "AE w in canonical_M. continuous_on {0..?T} (\<lambda>t. ?G t w)"
      using T.ito_grid_sum_process(5)[OF grid, unfolded raw]
      by eventually_elim (auto intro: continuous_on_subset)
    have comp: "AE w in canonical_M. \<forall>t\<in>{0..?T}. J t w = ?G t w"
    proof (rule T.ito_integral_process_unique[OF _ _ _])
      show "case_prod H \<in> ito_L2_space T.bracket_energy" by (rule L2) simp
      fix t assume t: "t \<in> {0..?T}"
      show "J t \<in> T.ito_integral_at (case_prod H) t" by (rule cls) (use t in auto)
      show "?G t \<in> T.ito_integral_at (case_prod H) t" unfolding raw[symmetric] input[symmetric]
        by (rule T.ito_grid_sum_fixed_time_class[OF _ _ grid]) (use t in auto)
    qed (use jc in \<open>eventually_elim; auto intro: continuous_on_subset\<close>, rule gc)
    then show ?thesis by eventually_elim (auto simp: max_def)
  qed
  have all: "AE w in canonical_M. \<forall>k::nat. \<forall>t\<in>{0..real (Suc k)}. J t w = ?G t w"
    unfolding AE_all_countable by (rule allI cmp)+
  have j: "AE w in canonical_M. \<forall>t\<ge>0. 12 - t + J t w = Y t w"
    using all init
  proof eventually_elim
    fix w assume all: "\<forall>k::nat. \<forall>t\<in>{0..real (Suc k)}. J t w = ?G t w" and z: "canonical_X 0 w = 0"
    show "\<forall>t\<ge>0. 12 - t + J t w = Y t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain k where k: "t \<in> {0..real (Suc k)}" by (rule S.bracket.ito_integer_horizon[OF t]) blast
      show "12 - t + J t w = Y t w"
        unfolding all[rule_format, OF k] Y_def using t z
        by (simp add: min.absorb2 algebra_simps)
    qed
  qed
  let ?Y = "\<lambda>s w. 5 + ?V s w + J s w"
  have y: "(\<lambda>_. 5::real) \<in> borel_measurable (canonical_F 0)" by simp
  have V: "adapted canonical_F ?V borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in canonical_M. continuous_on {0..real (Suc k)} (\<lambda>s. ?V s w) \<and>
    ito_bounded_variation (\<lambda>s. ?V s w) (real (Suc k))" for k
    by (simp add: decreasing_affine_bounded_variation continuous_intros)
  obtain P I where P: "predictable_process canonical_M canonical_F 0 P"
    and pe: "AE w in canonical_M. \<forall>s\<ge>0. P s w = ?Y s w"
    and I: "local_ito_integral_rep canonical_M canonical_F ?X ?A (\<lambda>s w. P s w * H s w) I"
    and eq: "AE w in canonical_M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      (?Y t w)^2 / 2 - (?Y 0 w)^2 / 2 = signed_stieltjes_integral T (\<lambda>s. ?Y s w) (\<lambda>s. ?V s w) t + I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. (H s w)^2) / 2"
    by (rule local_ito_half_square_formula[OF D X0 H _ J y V paths]) (rule L2 | assumption | rule that)+
  have J0: "J 0 w = 0" for w using J unfolding local_ito_integral_rep_def zero_fun_def by simp
  show thesis
  proof (rule that[OF stop cut J P I])
    show "AE w in canonical_M. \<forall>t\<ge>0. 12 - t + J t w = Y t w \<and> P t w = Y t w \<and>
      I t w = ((Y t w)^2 - 12^2) / 2 + (LINT s:{0<..t}|lborel. Y s w) -
        (16 * min t 1 + 4 * max 0 (min t 2 - 1)) / 2"
      using j pe eq jc S.bracket_good_properties[THEN conjunct2, THEN conjunct1]
    proof eventually_elim
      fix w assume j: "\<forall>t\<ge>0. 12 - t + J t w = Y t w"
        and p: "\<forall>t\<ge>0. P t w = ?Y t w"
        and eq: "\<forall>T\<ge>0. \<forall>t\<in>{0..T}.
          (?Y t w)^2 / 2 - (?Y 0 w)^2 / 2 = signed_stieltjes_integral T (\<lambda>s. ?Y s w) (\<lambda>s. ?V s w) t + I t w +
            (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M ?A T w. (H s w)^2) / 2"
        and jc: "continuous_on {0..} (\<lambda>s. J s w)" and good: "w \<in> S.bracket_good"
      have state: "?Y t w = Y t w" if "0 \<le> t" for t using j[rule_format, OF that] by simp
      show "\<forall>t\<ge>0. 12 - t + J t w = Y t w \<and> P t w = Y t w \<and>
        I t w = ((Y t w)^2 - 12^2) / 2 + (LINT s:{0<..t}|lborel. Y s w) -
          (16 * min t 1 + 4 * max 0 (min t 2 - 1)) / 2"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        let ?Z = "interval_measure (\<lambda>_::real. 0)"
        let ?g = "\<lambda>s. ?Y s w"
        have cont: "continuous_on {0..t} ?g"
          by (intro continuous_intros continuous_on_subset[OF jc]) auto
        have "{0<..t} \<in> null_sets ?Z"
          by (simp add: null_sets_def emeasure_interval_measure_Ioc_eq continuous_const)
        from AE_not_in[OF this] have "AE s in ?Z. indicator {0<..t} s *\<^sub>R ?g s = 0"
          by eventually_elim (simp add: indicator_def)
        then have zero: "(LINT s:{0<..t}|?Z. ?g s) = 0"
          unfolding set_lebesgue_integral_def by (rule integral_eq_zero_AE)
        have signed: "signed_stieltjes_integral t ?g (\<lambda>s. ?V s w) t - signed_stieltjes_integral t ?g (\<lambda>s. ?V s w) 0 =
          (LINT s:{0<..t}|?Z. ?g s) - (LINT s:{0<..t}|interval_measure id. ?g s)"
          by (rule signed_stieltjes_integral_increment[OF t cont]) (use t in \<open>auto simp: mono_def id_def intro: continuous_intros\<close>)
        have lebesgue: "(LINT s:{0<..t}|interval_measure id. ?g s) = (LINT s:{0<..t}|lborel. Y s w)"
          unfolding lborel_eq_real[folded id_def] set_lebesgue_integral_def
          by (rule Bochner_Integration.integral_cong[OF refl]) (auto simp: indicator_def intro!: j[rule_format] less_imp_le)
        have drift: "signed_stieltjes_integral t ?g (\<lambda>s. ?V s w) t = - (LINT s:{0<..t}|lborel. Y s w)"
          using signed by (simp only: signed_stieltjes_integral_zero(2)[OF t] diff_zero zero_diff zero lebesgue)
        interpret T: ito_bracket_prefix canonical_M canonical_F ?A t
          by (intro ito_bracket_prefix.intro[OF A] ito_bracket_prefix_axioms.intro t)
        let ?N = "T.bracket_kernel w"
        let ?B = "{0<..min t 1}" and ?C = "{1<..min t 2}"
        have a: "measure ?N ?B = 4 * min t 1" using good t
          by (simp add: measure_def T.bracket_kernel_Ioc T.bracket_clock_def min.assoc min.absorb1 max.absorb2)
        have b: "measure ?N ?C = 4 * max 0 (min t 2 - 1)" using good t
          by (cases "1 \<le> min t 2")
            (auto simp: measure_def T.bracket_kernel_Ioc T.bracket_clock_def min.assoc min.absorb1 max.absorb2)
        have split: "indicator {0<..t} s * (H s w)^2 = 4 * indicator ?B s + indicator ?C s" for s
          by (auto simp: hsq indicator_def)
        have quad: "(LINT s:{0<..t}|?N. (H s w)^2) = 16 * min t 1 + 4 * max 0 (min t 2 - 1)"
          unfolding set_lebesgue_integral_def real_scaleR_def split
          using finite_measure.emeasure_finite[OF T.finite_bracket_kernel[of w], of ?B]
            finite_measure.emeasure_finite[OF T.finite_bracket_kernel[of w], of ?C]
          by (subst Bochner_Integration.integral_add) (simp_all add: a b T.space_bracket_kernel T.sets_bracket_kernel less_top mult.assoc[symmetric])
        have tt: "t \<in> {0..t}" using t by simp
        have Y0: "?Y 0 w = 12" by (simp add: J0)
        have "I t w = ((Y t w)^2 - 12^2) / 2 + (LINT s:{0<..t}|lborel. Y s w) -
          (16 * min t 1 + 4 * max 0 (min t 2 - 1)) / 2"
          using eq[rule_format, OF t tt, unfolded drift quad state[OF t] Y0] by (simp add: diff_divide_distrib; linarith)
        with j[rule_format, OF t] p[rule_format, OF t] state[OF t] show
          "12 - t + J t w = Y t w \<and> P t w = Y t w \<and>
            I t w = ((Y t w)^2 - 12^2) / 2 + (LINT s:{0<..t}|lborel. Y s w) -
              (16 * min t 1 + 4 * max 0 (min t 2 - 1)) / 2" by simp
      qed
    qed
  qed
qed

lemma scaled_brownian_two_cell_finite_variation_weighted_qvar:
  defines "H \<equiv> ito_step 0 [1,3] two_cell_coeff"
  obtains J K r where "ito_driver canonical_M canonical_F J K" "strict_mono r"
    "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> ito_horizon.ito_integral_at canonical_M canonical_F
      (\<lambda>t v. 2 * canonical_X t v) (\<lambda>t _. 4 * t) (case_prod H) t"
    "AE w in canonical_M.
      let G = (\<lambda>s w. -(1 + (J s w)^2)); Y = (\<lambda>s w. 7 - s + J s w);
        I = (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K 3 w. G s w)
      in uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar J 3 G (r j) t w) I sequentially \<and>
         uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar Y 3 G (r j) t w) I sequentially"
proof -
  interpret S: ito_horizon canonical_M canonical_F "\<lambda>t v. 2 * canonical_X t v" "\<lambda>t _. 4 * t" 3
    by (rule scaled_brownian_three_horizon)
  have p: "ito_partition 0 3 [1,3]" "ito_past_measurable canonical_F 0 [1,3] two_cell_coeff" by simp_all
  have g: "S.ito_energy_grid [1,3] two_cell_coeff"
    by (intro S.ito_energy_grid_bounded[OF p, where K="\<lambda>_. 2"]) simp
  have pred: "predictable_process canonical_M canonical_F 0 H"
    unfolding H_def by (rule S.ito_step_predictable[OF p])
  have L2: "case_prod H \<in> ito_L2_space S.bracket_energy"
    unfolding H_def by (rule S.ito_energy_grid_L2(1)[OF g])
  show thesis
  proof (rule S.ito_integral_process_finite_variation_weighted_qvar[OF pred L2])
    fix J K and r :: "nat \<Rightarrow> nat"
    assume D: "ito_driver canonical_M canonical_F J K" and r: "strict_mono r"
      and rep: "\<And>t. t \<in> {0..3} \<Longrightarrow> J t \<in> S.ito_integral_at (case_prod H) t"
    let ?G = "\<lambda>s w. -(1 + (J s w)^2)"
    let ?I = "\<lambda>w t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K 3 w. ?G s w"
    let ?lim = "\<lambda>Z w. uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar Z 3 ?G (r j) t w) (?I w) sequentially"
    let ?Y = "\<lambda>s w. 7 - s + J s w"
    assume U: "\<And>y V G. (AE w in canonical_M. continuous_on {0..3} (\<lambda>s. V s w) \<and>
        ito_bounded_variation (\<lambda>s. V s w) 3 \<and> continuous_on {0..3} (\<lambda>s. G s w)) \<Longrightarrow>
      AE w in canonical_M. (\<forall>t\<ge>0. S.bracket.ito_path_energy H (min t 3) w < top \<and>
          K t w = enn2real (S.bracket.ito_path_energy H (min t 3) w)) \<and>
        uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar J 3 G (r j) t w)
          (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K 3 w. G s w) sequentially \<and>
        uniform_limit {0..3} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) 3 G (r j) t w)
          (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel canonical_M K 3 w. G s w) sequentially"
    have paths: "AE w in canonical_M. continuous_on {0..3::real} (\<lambda>s. -s) \<and>
        ito_bounded_variation (\<lambda>s. -s) 3 \<and> continuous_on {0..3} (\<lambda>s. ?G s w)"
      using ito_driver.X_continuous[OF D]
    proof eventually_elim
      fix w assume J: "continuous_on {0..} (\<lambda>s. J s w)"
      have c: "continuous_on {0..3} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF J]) auto
      have bv: "ito_bounded_variation (\<lambda>s. -s) 3"
        using decreasing_affine_bounded_variation[of 0 3] by simp
      show "continuous_on {0..3::real} (\<lambda>s. -s) \<and> ito_bounded_variation (\<lambda>s. -s) 3 \<and>
          continuous_on {0..3} (\<lambda>s. ?G s w)"
        by (intro conjI bv continuous_on_minus[OF continuous_on_id] continuous_intros c)
    qed
    have limit: "AE w in canonical_M. ?lim J w \<and> ?lim ?Y w"
      using U[OF paths, of "\<lambda>_. 7"]
      by eventually_elim simp
    show thesis by (rule that[OF D r rep], assumption, simp only: Let_def, rule limit)
  qed
qed

lemma scaled_brownian_two_cell_signed_product:
  fixes X A D H G :: "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real"
  defines "X \<equiv> \<lambda>t w. 2 * canonical_X t w" and "A \<equiv> \<lambda>t _. 4 * t"
    and "D \<equiv> \<lambda>(b::real) w. if b = 1 then (1::real) else 3"
    and "H \<equiv> ito_step 0 [1,3] two_cell_coeff" and "G \<equiv> ito_step 0 [1,3] D"
    and "J \<equiv> ito_grid_sum X 0 [1,3] two_cell_coeff" and "K \<equiv> ito_grid_sum X 0 [1,3] D"
    and "C \<equiv> \<lambda>t w. LINT s:{0<..min t 3}|ito_bracket_prefix.bracket_kernel canonical_M A 3 w.
      H s w * G s w"
  obtains P Q R S where "predictable_process canonical_M canonical_F 0 P"
    "predictable_process canonical_M canonical_F 0 Q"
    "AE w in canonical_M. \<forall>t\<in>{0..3}. P t w = J t w \<and> Q t w = K t w"
    "local_ito_integral_rep canonical_M canonical_F X A (ito_horizon_cut 3 (\<lambda>s w. P s w * G s w)) R"
    "local_ito_integral_rep canonical_M canonical_F X A (ito_horizon_cut 3 (\<lambda>s w. Q s w * H s w)) S"
    "AE w in canonical_M. \<forall>t\<in>{0..3}. C t w = 8 * min t 1 - 12 * max 0 (t - 1) \<and>
      J t w * K t w = R t w + S t w + C t w"
    "AE w in canonical_M. C (3/2) w = 2 \<and> C 3 w = -16"

proof -
  interpret U: ito_horizon canonical_M canonical_F X A 3
    unfolding X_def A_def by (rule scaled_brownian_three_horizon)
  have part: "ito_partition 0 3 [1,3]" by simp
  have hp: "ito_past_measurable canonical_F 0 [1,3] two_cell_coeff"
    and gp: "ito_past_measurable canonical_F 0 [1,3] D" by (simp_all add: D_def)
  have hg: "U.ito_energy_grid [1,3] two_cell_coeff"
    by (intro U.ito_energy_grid_bounded[OF part hp, where K="\<lambda>_. 2"]) simp
  have gg: "U.ito_energy_grid [1,3] D"
    by (intro U.ito_energy_grid_bounded[OF part gp, where K="\<lambda>_. 3"]) (simp add: D_def)
  note H = U.ito_step_predictable[OF part hp, folded H_def] U.ito_energy_grid_L2(1)[OF hg, folded H_def]
  note G = U.ito_step_predictable[OF part gp, folded G_def] U.ito_energy_grid_L2(1)[OF gg, folded G_def]
  have J: "J t \<in> U.ito_integral_at (case_prod H) t" and K: "K t \<in> U.ito_integral_at (case_prod G) t"
    if "t \<in> {0..3}" for t
    using that unfolding J_def K_def H_def G_def
    by (auto intro: U.ito_grid_sum_fixed_time_class[OF _ _ hg] U.ito_grid_sum_fixed_time_class[OF _ _ gg])
  have Jc: "AE w in canonical_M. continuous_on {0..3} (\<lambda>t. J t w)"
    and Kc: "AE w in canonical_M. continuous_on {0..3} (\<lambda>t. K t w)"
    using U.ito_grid_sum_process(5)[OF hg, folded J_def] U.ito_grid_sum_process(5)[OF gg, folded K_def]
    by (eventually_elim; auto intro: continuous_on_subset)+
  obtain P Q R S where P: "predictable_process canonical_M canonical_F 0 P"
    and Q: "predictable_process canonical_M canonical_F 0 Q"
    and versions: "AE w in canonical_M. \<forall>t\<in>{0..3}. P t w = J t w \<and> Q t w = K t w"
    and R: "local_ito_integral_rep canonical_M canonical_F X A (ito_horizon_cut 3 (\<lambda>s w. P s w * G s w)) R"
    and S: "local_ito_integral_rep canonical_M canonical_F X A (ito_horizon_cut 3 (\<lambda>s w. Q s w * H s w)) S"
    by (rule U.ito_cross_local_integrals[OF H G J Jc K Kc]) blast
  have product: "AE w in canonical_M. \<forall>t\<in>{0..3}. J t w * K t w = R t w + S t w + C t w"
  proof (rule U.ito_integral_product_rule[OF H G J Jc K Kc P Q versions R S]; (assumption)?)
    show "AE w in canonical_M. \<forall>t\<in>{0..3}. C t w = U.ito_cross_prefix H G t w"
      unfolding C_def U.ito_cross_prefix_def by (intro AE_I2 ballI refl)
  qed
  have signed: "AE w in canonical_M. \<forall>t\<in>{0..3}. C t w = 8 * min t 1 - 12 * max 0 (t - 1)"
    using U.bracket_good_properties[THEN conjunct2, THEN conjunct1]
      U.ito_cross_prefix_integrable[OF H(1) G(1) H(2) G(2)]
  proof eventually_elim
    fix w assume good: "w \<in> U.bracket_good"
      and integrable: "\<forall>t\<in>{0..3}. set_integrable (U.bracket_kernel w) {0<..t} (\<lambda>s. H s w * G s w) \<and>
        set_integrable (U.bracket_kernel w) {0<..t} (\<lambda>s. abs (H s w * G s w))"
    let ?N = "U.bracket_kernel w"
    let ?f = "\<lambda>s. H s w * G s w"
    have clock: "U.bracket_clock w s = 4 * s" if "s \<in> {0..3}" for s
      by (subst U.bracket_clock_def, simp only: good if_True)
        (use that in \<open>simp add: A_def min.absorb1 max.absorb2\<close>)
    have const: "(LINT s:{a<..b}|?N. c) = measure ?N {a<..b} * c" for a b and c :: real
      by (subst set_integral_const) (simp_all add: finite_measure.emeasure_finite[OF U.finite_bracket_kernel])
    show "\<forall>t\<in>{0..3}. C t w = 8 * min t 1 - 12 * max 0 (t - 1)"
    proof
      fix t :: real assume t: "t \<in> {0..3}"
      let ?u = "min t 1"
      have union: "{0<..?u} \<union> {?u<..t} = {0<..t}" using t by (auto simp: min_def)
      have int: "set_integrable ?N {0<..t} ?f" using integrable t by blast
      have left: "(LINT s:{0<..?u}|?N. ?f s) = (LINT s:{0<..?u}|?N. 2::real)"
        by (rule set_lebesgue_integral_cong) (auto simp: H_def G_def D_def)
      have right: "(LINT s:{?u<..t}|?N. ?f s) = (LINT s:{?u<..t}|?N. -3::real)"
        using t by (intro set_lebesgue_integral_cong) (auto simp: H_def G_def D_def min_def)
      have mass_left: "measure ?N {0<..?u} = 4 * ?u"
        using t by (simp add: measure_def U.bracket_kernel_Ioc clock min.absorb1 max.absorb2)
      have mass_right: "measure ?N {?u<..t} = 4 * max 0 (t - 1)"
        using t by (cases "t \<le> 1")
          (simp_all add: measure_def U.bracket_kernel_Ioc clock min.absorb1 min.absorb2 max.absorb1 max.absorb2 algebra_simps)
      have cap: "min t 3 = t" using t by (simp add: min.absorb1)
      have "C t w = (LINT s:{0<..?u}|?N. ?f s) + (LINT s:{?u<..t}|?N. ?f s)"
        unfolding C_def cap
        by (intro set_integral_Un[of "{0<..?u}" "{?u<..t}", unfolded union] set_integrable_subset[OF int])
          (auto simp: min_def)
      also have "\<dots> = 8 * ?u - 12 * max 0 (t - 1)"
        unfolding left right const mass_left mass_right by simp
      finally show "C t w = 8 * min t 1 - 12 * max 0 (t - 1)" .
    qed
  qed
  show thesis
  proof (rule that[OF P Q versions R S])
    show "AE w in canonical_M. \<forall>t\<in>{0..3}. C t w = 8 * min t 1 - 12 * max 0 (t - 1) \<and>
      J t w * K t w = R t w + S t w + C t w"
      using signed product by eventually_elim blast
    show "AE w in canonical_M. C (3/2) w = 2 \<and> C 3 w = -16"
      using signed by eventually_elim (frule bspec[where x="3/2"], drule bspec[where x=3], simp_all)
  qed
qed

end

lemma signed_weighted_qvar_unfinished_cell:
  "capped_dyadic_weighted_qvar (\<lambda>s (_::unit). s) 1 (\<lambda>s _. s - 1) 1 (3/4) () = -9/32"
  by (simp add: capped_dyadic_weighted_qvar_def numeral_2_eq_2 sum.lessThan_Suc min_def power2_eq_square)

lemma finite_variation_weighted_qvar_unfinished_cell:
  fixes J :: "real \<Rightarrow> unit \<Rightarrow> real" and V G :: "real \<Rightarrow> unit \<Rightarrow> real"
  defines "J \<equiv> \<lambda>s _. s" and "V \<equiv> \<lambda>s _. -s" and "G \<equiv> \<lambda>s _. s - 1"
  defines "Y \<equiv> \<lambda>s w. 7 + V s w + J s w"
  shows "capped_dyadic_weighted_qvar Y 1 G 1 (3/4) () - capped_dyadic_weighted_qvar J 1 G 1 (3/4) () = 9/32"
    and "uniform_limit {0..1} (\<lambda>n t. capped_dyadic_weighted_qvar Y 1 G n t () -
      capped_dyadic_weighted_qvar J 1 G n t ()) (\<lambda>_. 0) sequentially"
    and "capped_dyadic_weighted_qvar Y 0 G n t () - capped_dyadic_weighted_qvar J 0 G n t () = 0"
proof -
  show "capped_dyadic_weighted_qvar Y 1 G 1 (3/4) () - capped_dyadic_weighted_qvar J 1 G 1 (3/4) () = 9/32"
    unfolding J_def V_def G_def Y_def
    by (simp add: signed_weighted_qvar_unfinished_cell capped_dyadic_weighted_qvar_def
      numeral_2_eq_2 sum.lessThan_Suc min_def power2_eq_square)
  have bv: "ito_bounded_variation (\<lambda>s. V s ()) 1"
    using decreasing_affine_bounded_variation[of 0 1] by (simp add: V_def)
  show "uniform_limit {0..1} (\<lambda>n t. capped_dyadic_weighted_qvar Y 1 G n t () -
      capped_dyadic_weighted_qvar J 1 G n t ()) (\<lambda>_. 0) sequentially"
    unfolding Y_def
    by (rule capped_dyadic_weighted_qvar_finite_variation_error[where V=V and w="()", OF zero_le_one _ _ bv])
      (simp_all add: J_def V_def G_def continuous_on_minus[OF continuous_on_id] continuous_intros)
  show "capped_dyadic_weighted_qvar Y 0 G n t () - capped_dyadic_weighted_qvar J 0 G n t () = 0" by simp
qed

lemma decreasing_affine_stieltjes:
  defines "v \<equiv> \<lambda>s::real. 7 - s"
  shows "uniform_limit {0..1} (capped_dyadic_stieltjes_sum 1 id v)
    (signed_stieltjes_integral 1 id v) sequentially"
    and "capped_dyadic_stieltjes_sum 1 id v 1 (3/4) = -1/8"
    and "signed_stieltjes_integral 1 id v (3/4) - signed_stieltjes_integral 1 id v (1/2) = -5/32"
    and "signed_stieltjes_integral 1 (\<lambda>_. 1) v 2 = -1"
    and "signed_stieltjes_integral 0 id v t = 0"
proof -
  have bv: "ito_bounded_variation v 1" unfolding v_def by (rule decreasing_affine_bounded_variation)
  show "uniform_limit {0..1} (capped_dyadic_stieltjes_sum 1 id v) (signed_stieltjes_integral 1 id v) sequentially"
    by (rule signed_stieltjes_integral_uniform[OF zero_le_one _ _ bv]) (auto intro!: continuous_intros simp: v_def id_def)
  show "capped_dyadic_stieltjes_sum 1 id v 1 (3/4) = -1/8"
    by (simp add: capped_dyadic_stieltjes_sum_def v_def numeral_2_eq_2 sum.lessThan_Suc min_def)
  let ?Z = "interval_measure (\<lambda>_::real. 0)"
  let ?I = "{1/2<..3/4::real}"
  have "?I \<in> null_sets ?Z"
    by (simp add: null_sets_def emeasure_interval_measure_Ioc continuous_const)
  then have ae: "AE x in ?Z. x \<notin> ?I" by (rule AE_not_in)
  have zero: "(LINT x:?I|?Z. x) = 0" unfolding set_lebesgue_integral_def
  proof (rule integral_eq_zero_AE)
    show "AE x in ?Z. indicator ?I x *\<^sub>R x = 0"
      using ae by eventually_elim (simp add: indicator_def)
  qed
  have main: "signed_stieltjes_integral 1 id v (3/4) - signed_stieltjes_integral 1 id v (1/2) =
      (LINT x:{1/2<..3/4::real}|interval_measure (\<lambda>_. 0). x) - (LINT x:{1/2<..3/4::real}|lborel. x)"
    unfolding lborel_eq_real id_def
    by (rule signed_stieltjes_integral_increment) (auto intro!: continuous_intros simp: mono_def id_def v_def)
  have ioc: "(LBINT x=(1/2::real)..(3/4::real). x) = (LINT x:{1/2<..3/4::real}|lborel. x)"
    by (rule interval_integral_Ioc) simp
  have "(LBINT x=(1/2::real)..(3/4::real). x) = (3/4)^2/2 - (1/2)^2/2"
    by (rule interval_integral_FTC_finite[where F="\<lambda>x. x^2/2"])
       (auto intro!: continuous_intros derivative_eq_intros
         simp: has_real_derivative_iff_has_vector_derivative[symmetric])
  with ioc have "(LINT x:{1/2<..3/4::real}|lborel. x) = (3/4)^2/2 - (1/2)^2/2" by (metis)
  with main show "signed_stieltjes_integral 1 id v (3/4) - signed_stieltjes_integral 1 id v (1/2) = -5/32"
    by (simp add: zero power2_eq_square)
  show "signed_stieltjes_integral 1 (\<lambda>_. 1) v 2 = -1"
    by (simp add: signed_stieltjes_integral_constant v_def min_def)
  show "signed_stieltjes_integral 0 id v t = 0" by simp
qed

lemma scalar_ito_formula_rejected_initial_stage:
  assumes S: "filtered_probability_space M F"
  shows "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
    signed_stieltjes_integral T (\<lambda>s. 2 * (5 + (7 - s))) (\<lambda>s. 7 - s) t = (5 + (7 - t))^2 - 12^2"
proof -
  interpret S: filtered_probability_space M F by (rule S)
  let ?O = "\<lambda>(_::real) (_::'a). (0::real)"
  let ?V = "\<lambda>(s::real) (_::'a). 7 - s"
  let ?y = "\<lambda>(_::'a). (5::real)"
  let ?r = "\<lambda>n::nat. real (Suc n)"
  let ?\<tau> = "\<lambda>n (_::'a). if ?r n < 12 then 0 else ennreal (?r n)"
  let ?P = "\<lambda>s w. 2 * (?y w + ?V s w + ?O s w)"
  let ?f = "\<lambda>s x::real. (s::real) + x^2"
  have pred: "predictable_process M F 0 ?O" by (rule S.afp.predictable_process_const') simp
  have mart: "martingale M F 0 ?O" by (rule S.afp.martingale_const)
  have d: "ito_driver M F ?O ?O"
    by (intro ito_driver.intro S ito_driver_axioms.intro pred mart) (use mart in simp_all)
  interpret A: ito_bracket M F ?O by (intro ito_bracket.intro S ito_bracket_axioms.intro pred) simp
  have stop: "ito_stopping_time M F (?\<tau> i)" for i by (rule S.ito_stopping_time_const)
  have mono: "mono (\<lambda>i. ?\<tau> i w)" for w
    by (rule monoI) (auto simp: ennreal_leI split: if_splits)
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < ?\<tau> i w"
  proof (intro AE_I2 allI impI)
    fix w and t :: real assume t: "0 \<le> t"
    obtain i where i: "max 12 t < ?r i" using A.ito_integer_horizon_gt[of "max 12 t"] by blast
    have "\<not> ?r i < 12" "t < ?r i" using i by (auto simp: max_def split: if_splits)
    then have "ennreal t < ?\<tau> i w" by (simp only: if_False ennreal_less_iff[OF t])
    then show "\<exists>i. ennreal t < ?\<tau> i w" by blast
  qed
  have zero: "case_prod ?O = 0" by (simp add: fun_eq_iff case_prod_unfold)
  have st: "local_ito_integral_stages M F ?O ?O ?O ?\<tau> (\<lambda>_. ?O) (\<lambda>_. ?O)"
    unfolding local_ito_integral_stages_def zero using stop mono ex d by simp
  have rep: "local_ito_integral_rep M F ?O ?O ?O ?O"
  proof (unfold local_ito_integral_rep_def, intro conjI)
    interpret O: predictable_process M F 0 ?O by (rule pred)
    show "progressive_process M F 0 ?O" by (rule O.progressive_process_axioms)
    show "?O 0 = 0" by (simp add: fun_eq_iff)
    show "AE w in M. continuous_on {0..} (\<lambda>t. ?O t w)" by simp
    show "\<exists>\<tau> U B. local_ito_integral_stages M F ?O ?O ?O \<tau> U B \<and>
      (\<forall>i t. 0 \<le> t \<longrightarrow> (\<lambda>w. ?O (ito_stop (\<tau> i) t w) w) \<in>
        ito_horizon.ito_integral_at M F (U i) (B i) (case_prod ?O) t)"
    proof (intro exI[of _ ?\<tau>] exI[of _ "\<lambda>_. ?O"] conjI st allI impI)
      fix i t assume t: "0 \<le> (t::real)"
      interpret T: ito_horizon M F ?O ?O t
        by (intro ito_horizon.intro[OF d] ito_horizon_axioms.intro t)
      show "(\<lambda>w. ?O (ito_stop (?\<tau> i) t w) w) \<in> T.ito_integral_at (case_prod ?O) t"
        unfolding zero T.ito_terminal_integral_zero by (simp add: ito_L2_class_def zero_fun_def[symmetric])
    qed
  qed
  have p: "predictable_process M F 0 ?P"
    by (rule S.continuous_adapted_predictable) (auto simp: adapted_def adapted_on_def intro!: continuous_intros)
  have peq: "AE w in M. \<forall>s\<ge>0. ?P s w = 2 * (?y w + ?V s w + ?O s w)" by simp
  have b: "AE w in M. (\<forall>s\<in>{0..ito_stop (?\<tau> i) T w}. \<bar>?O s w\<bar> \<le> ?r i) \<and>
      (0 < ito_stop (?\<tau> i) T w \<longrightarrow> \<bar>?y w + ?V 0 w\<bar> \<le> ?r i \<and>
        (\<forall>s\<in>{0..ito_stop (?\<tau> i) T w}. \<bar>?V s w - ?V 0 w\<bar> \<le> ?r i))"
    if T: "0 \<le> T" for i T
  proof (cases "?r i < 12")
    case True
    then show ?thesis by simp
  next
    case False
    have "ito_stop (?\<tau> i) T w \<le> ?r i" for w by (subst ito_stop_sublevel[OF _ T]) (simp_all add: False)
    with False show ?thesis by (intro AE_I2) (auto simp: abs_of_nonneg intro: order_trans)
  qed
  have v: "adapted F ?V borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. ?V s w) \<and>
    ito_bounded_variation (\<lambda>s. ?V s w) (real (Suc k))" for k
    by (simp add: decreasing_affine_bounded_variation continuous_intros)
  have dt: "((\<lambda>u. ?f u x) has_real_derivative 1) (at s)" for s x by (auto intro!: derivative_eq_intros)
  have dx: "(?f s has_real_derivative 2*x) (at x)" for s x by (auto intro!: derivative_eq_intros)
  have dxx: "((\<lambda>x::real. 2*x) has_real_derivative 2) (at x)" for x by (auto intro!: derivative_eq_intros)
  have cx: "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>s x::real. 2*x))" for T L U :: real
    unfolding case_prod_unfold by (intro continuous_intros)
  have a: "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      ?f t (?y w + ?V t w + ?O t w) - ?f 0 (?y w + ?V 0 w + ?O 0 w) =
      (LINT s:{0<..t}|lborel. 1::real) + signed_stieltjes_integral T (\<lambda>s. 2*(?y w + ?V s w + ?O s w))
      (\<lambda>s. ?V s w) t + ?O t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M ?O T w. 2 * (?O s w)^2) / 2"
  proof (rule A.scalar_ito_formula_from_bounded_stages[where r="?r" and J="?O" and X="?O" and y="?y" and V="?V" and fx="\<lambda>s x. 2*x", OF pred p peq rep _ st])
    show "local_ito_integral_rep M F ?O ?O (\<lambda>s w. ?P s w * ?O s w) ?O"
      by (simp only: mult_zero_right rep)
    show "local_ito_integral_stages M F ?O ?O (\<lambda>s w. ?P s w * ?O s w) ?\<tau> (\<lambda>_. ?O) (\<lambda>_. ?O)"
      by (simp only: mult_zero_right st)
    show "0 \<le> ?r i" for i by simp
    show "AE w in M. (\<forall>s\<in>{0..ito_stop (?\<tau> i) T w}. \<bar>?O s w\<bar> \<le> ?r i) \<and>
      (0 < ito_stop (?\<tau> i) T w \<longrightarrow> \<bar>?y w + ?V 0 w\<bar> \<le> ?r i \<and>
        (\<forall>s\<in>{0..ito_stop (?\<tau> i) T w}. \<bar>?V s w - ?V 0 w\<bar> \<le> ?r i))"
      if "0 \<le> T" for i T by (rule b[OF that])
    show "?y \<in> borel_measurable (F 0)" by simp
    show "adapted F ?V borel" by (rule v)
    show "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. ?V s w) \<and>
      ito_bounded_variation (\<lambda>s. ?V s w) (real (Suc k))" for k by (rule paths)
    show "((\<lambda>u. ?f u x) has_real_derivative 1) (at s)" for s x by (rule dt)
    show "(?f s has_real_derivative 2*x) (at x)" for s x by (rule dx)
    show "((\<lambda>x::real. 2*x) has_real_derivative 2) (at x)" for x by (rule dxx)
    show "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 1::real))"
      "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>s x::real. 2*x))"
      "continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 2::real))" for T L U :: real
      using cx[of T L U] by (simp_all add: case_prod_unfold)
  qed
  show ?thesis using a
    by eventually_elim (simp add: set_integral_const)
qed


end

lemma (in ito_horizon) ito_trace_association_zero_horizon:
  assumes zero: "T = 0" and h: "h \<in> ito_L2_space bracket_energy"
  obtains J K where "ito_driver M F J K" "progressive_process M F 0 J"
    "\<And>t. 0 \<le> t \<Longrightarrow> J t = 0 \<and> K t = 0"
    "\<And>g. g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T) \<Longrightarrow>
      ito_horizon.ito_integral_at M F J K g 0 = ito_L2_class M 0 \<and>
      ito_integral_at (\<lambda>z. g z * h z) 0 = ito_L2_class M 0 \<and>
      (\<forall>V\<in>ito_horizon.ito_integral_at M F J K g 0. AE w in M. V w = 0) \<and>
      (\<exists>I. progressive_process M F 0 I \<and> (\<forall>t\<ge>0. I t = 0) \<and>
        I 0 \<in> ito_horizon.ito_integral_at M F J K g 0 \<and> I 0 \<in> ito_integral_at (\<lambda>z. g z * h z) 0)"
proof -
  obtain J K where JK: "J 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    and J: "progressive_process M F 0 J" and D: "ito_driver M F J K"
    and assoc: "\<And>g t. g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T) \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      ito_horizon.ito_integral_at M F J K g t = ito_integral_at (\<lambda>z. g z * h z) t"
    by (rule ito_integral_process_associate_trace_exists[OF h]) blast
  interpret S: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  show thesis
  proof (rule that[OF D J])
    fix t :: real assume "0 \<le> t"
    then have t: "T \<le> t" unfolding zero .
    show "J t = 0 \<and> K t = 0" unfolding JK(3,4)[OF t] zero JK(1,2) by simp
  next
    fix g assume g: "g \<in> ito_L2_space S.bracket_energy"
    have z: "(0::real) \<in> {0..T}" by (simp add: zero)
    obtain I where I: "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T" "progressive_process M F 0 I"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> S.ito_integral_at g t"
      by (rule S.ito_integral_process_progressive_exists[OF g]) blast
    have iz: "\<forall>t\<ge>0. I t = 0"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      from I(2)[unfolded zero, OF t] show "I t = 0" unfolding I(1) .
    qed
    show "S.ito_integral_at g 0 = ito_L2_class M 0 \<and>
      ito_integral_at (\<lambda>z. g z * h z) 0 = ito_L2_class M 0 \<and>
      (\<forall>V\<in>S.ito_integral_at g 0. AE w in M. V w = 0) \<and>
      (\<exists>I. progressive_process M F 0 I \<and> (\<forall>t\<ge>0. I t = 0) \<and>
        I 0 \<in> S.ito_integral_at g 0 \<and> I 0 \<in> ito_integral_at (\<lambda>z. g z * h z) 0)"
      using S.ito_integral_at_zero[OF g] assoc[OF g z] I(3) I(4)[OF z] iz
      by (intro conjI exI[of _ I]) (auto simp: ito_L2_class_def zero_fun_def)
  qed
qed

lemma (in ito_horizon) zero_horizon_integral_bracket_trace:
  assumes zero: "T = 0" and h: "h \<in> ito_L2_space bracket_energy"
  obtains J K where "ito_driver M F J K" "J 0 \<in> ito_integral_at h 0"
    "\<And>t. 0 \<le> t \<Longrightarrow> J t = 0" "\<And>t. 0 \<le> t \<Longrightarrow> K t = 0"
proof (rule ito_integral_process_bracket_trace_exists[OF h])
  fix H J K
  assume D: "ito_driver M F J K" and z: "J 0 = 0" "K 0 = 0"
    and f: "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    and rep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at h t"
  have "0 \<in> {0..T}" using zero by simp
  then show thesis by (rule that[OF D rep]) (use f z zero in metis)+
qed

subsection \<open>Deterministic capped Taylor regressions\<close>

lemma capped_dyadic_taylor_decreasing_cubic:
  fixes Y :: "real \<Rightarrow> real" and f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s. -s" and "f \<equiv> \<lambda>s x. s*x + x^3"
    and "ft \<equiv> \<lambda>s x. x" and "fx \<equiv> \<lambda>s x. s + 3*x^2" and "fxx \<equiv> \<lambda>s x. 6*x"
  shows "capped_dyadic_stieltjes_sum 2 (\<lambda>s. ft s (Y s)) id 2 (3/4) = -1/8"
    and "capped_dyadic_stieltjes_sum 2 (\<lambda>s. fx s (Y s)) Y 2 (3/4) = -5/16"
    and "capped_dyadic_weighted_qvar (\<lambda>s (_::unit). Y s) 2 (\<lambda>s _. fxx s (Y s)) 2 (3/4) () / 2 = -3/32"
    and "f (3/4) (Y (3/4)) - f 0 (Y 0) = -63/64"
    and "capped_dyadic_taylor_remainder 2 Y f ft fx fxx 2 (3/4) = -29/64"
    and "uniform_limit {0..2} (capped_dyadic_taylor_remainder 2 Y f ft fx fxx) (\<lambda>_. 0) sequentially"
proof -
  let ?t = "3/4::real"
  have N: "(2::nat)^2 = Suc (Suc (Suc (Suc 0)))" by (simp add: power2_eq_square eval_nat_numeral)
  have sum4: "(\<Sum>k<(2::nat)^2. g k) = g 0 + g 1 + g 2 + g 3" for g :: "nat \<Rightarrow> real"
    unfolding N by (simp only: sum.lessThan_Suc lessThan_0 sum.empty add_0_left One_nat_def numeral_2_eq_2 numeral_3_eq_3)
  show time: "capped_dyadic_stieltjes_sum 2 (\<lambda>s. ft s (Y s)) id 2 ?t = -1/8"
    and space: "capped_dyadic_stieltjes_sum 2 (\<lambda>s. fx s (Y s)) Y 2 ?t = -5/16"
    and quad: "capped_dyadic_weighted_qvar (\<lambda>s (_::unit). Y s) 2 (\<lambda>s _. fxx s (Y s)) 2 ?t () / 2 = -3/32"
    and endpts: "f ?t (Y ?t) - f 0 (Y 0) = -63/64"
    unfolding capped_dyadic_stieltjes_sum_def capped_dyadic_weighted_qvar_def Let_def sum4
    by (simp_all add: Y_def f_def ft_def fx_def fxx_def id_def min_def power2_eq_square power3_eq_cube)
  have t: "?t \<in> {0..2}" by simp
  show "capped_dyadic_taylor_remainder 2 Y f ft fx fxx 2 ?t = -29/64"
    using capped_dyadic_taylor_telescope[OF t, where f=f and Y=Y and ft=ft and fx=fx and fxx=fxx and n=2]
    unfolding time space quad endpts by linarith
  have qbound: "capped_dyadic_qvar (\<lambda>s (_::unit). Y s) 2 n t () \<le> t^2" if t: "t \<in> {0..2}" for n t
  proof -
    let ?c = "\<lambda>k::nat. min t (2 * real k / 2^n)"
    let ?d = "\<lambda>k. ?c (Suc k) - ?c k"
    have c: "mono ?c" by (intro monoI min.mono order_refl divide_right_mono mult_left_mono) simp_all
    have cv: "0 \<le> ?c k" for k using t by simp
    have ends: "?c 0 = 0" "?c (2^n) = t" using t by (simp_all add: min.absorb1 min.absorb2)
    have dn: "0 \<le> ?d k" for k using monoD[OF c, of k "Suc k"] by simp
    have dt: "?d k \<le> t" for k using cv[of k] min.cobounded1[of t "2 * real (Suc k) / 2^n"] by linarith
    have "capped_dyadic_qvar (\<lambda>s (_::unit). Y s) 2 n t () = (\<Sum>k<2^n. (?d k)^2)"
      unfolding capped_dyadic_qvar_def qvar_def Y_def
      by (intro sum.cong refl) (simp add: power2_diff algebra_simps)
    also have "\<dots> \<le> (\<Sum>k<2^n. t * ?d k)"
      unfolding power2_eq_square by (intro sum_mono mult_right_mono dt dn)
    also have "\<dots> = t^2"
      by (simp only: sum_distrib_left[symmetric] sum_lessThan_telescope[where f="?c"] ends diff_zero power2_eq_square)
    finally show ?thesis .
  qed
  have B: "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..2}. capped_dyadic_qvar (\<lambda>s (_::unit). Y s) 2 (id j) t () \<le> 4"
  proof (intro eventuallyI ballI)
    fix j and t :: real assume t: "t \<in> {0..2}"
    have "t^2 \<le> (2::real)^2" using t by (intro power_mono) auto
    then have "t^2 \<le> (4::real)" by simp
    then show "capped_dyadic_qvar (\<lambda>s (_::unit). Y s) 2 (id j) t () \<le> 4"
      by (rule order_trans[OF qbound[OF t]])
  qed
  have "uniform_limit {0..2} (\<lambda>j t. capped_dyadic_taylor_remainder 2 Y f ft fx fxx (id j) t) (\<lambda>_. 0) sequentially"
  proof (rule capped_dyadic_taylor_remainder_uniform[where L="-2" and U=0, OF _ _ _ _ _ _ _ _ _ B])
    show "0 \<le> (2::real)" "strict_mono (id::nat \<Rightarrow> nat)" by (simp_all add: strict_mono_def)
    show "continuous_on {0..2} Y" unfolding Y_def by (rule continuous_on_minus[OF continuous_on_id])
    show "Y ` {0..2} \<subseteq> {-2..0}" unfolding Y_def by auto
    show "continuous_on ({0..2} \<times> {-2..0}) (case_prod ft)" "continuous_on ({0..2} \<times> {-2..0}) (case_prod fxx)"
      unfolding ft_def fxx_def case_prod_unfold by (intro continuous_intros)+
    show "((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
      "(f s has_real_derivative fx s x) (at x)" "(fx s has_real_derivative fxx s x) (at x)" for s x
      unfolding f_def ft_def fx_def fxx_def
      by (auto intro!: derivative_eq_intros simp: algebra_simps power2_eq_square)
  qed
  then show "uniform_limit {0..2} (capped_dyadic_taylor_remainder 2 Y f ft fx fxx) (\<lambda>_. 0) sequentially" by simp
qed

lemma scalar_ito_formula_finite_zero_horizon:
  fixes f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V J Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes D: "ito_driver M F J K" and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..0} F V borel"
    and dt: "\<And>x. ((\<lambda>s. f s x) has_real_derivative ft 0 x) (at 0)"
    and dx: "\<And>x. (f 0 has_real_derivative fx 0 x) (at x)"
    and dxx: "\<And>x. (fx 0 has_real_derivative fxx 0 x) (at x)"
    and ct: "\<And>L U. continuous_on ({0..0} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>L U. continuous_on ({0..0} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>L U. continuous_on ({0..0} \<times> {L..U}) (case_prod fxx)"
    and B: "\<exists>B\<ge>0. AE w in M. \<bar>fx 0 (Y 0 w)\<bar> \<le> B"
  obtains P I where "predictable_process M F 0 P" "progressive_process M F 0 I"
    "I 0 \<in> ito_horizon.ito_integral_at M F J K (case_prod P) 0"
    "\<And>t. 0 \<le> t \<Longrightarrow> I t = 0"
    "\<And>w. (LINT s:{0<..0}|lborel. ft s (Y s w)) = 0"
    "\<And>w. signed_stieltjes_integral 0 (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) 0 = 0"
    "\<And>w. (LINT s:{0<..0}|ito_bracket_prefix.bracket_kernel M K 0 w. fxx s (Y s w)) / 2 = 0"
proof -
  interpret D: ito_horizon M F J K 0
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro) simp
  have BV: "ito_bounded_variation v 0" for v
    unfolding ito_bounded_variation_def bdd_above_def
  proof (intro exI[of _ 0] ballI)
    fix r assume "r \<in> ito_variation_sums v 0 0"
    then obtain N p where p: "mono_on {..N} p" "0 \<le> p 0" "p N \<le> 0"
      and r: "r = (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>)"
      unfolding ito_variation_sums_def by blast
    have p0: "p k = 0" if "k \<le> N" for k
      using mono_onD[OF p(1), of 0 k] mono_onD[OF p(1), of k N] that p(2,3) by auto
    show "r \<le> 0" unfolding r by (simp add: p0 less_imp_le)
  qed
  have paths: "AE w in M. continuous_on {0..0} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) 0"
    by (simp add: BV)
  have dt0: "((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx0: "(f s has_real_derivative fx s x) (at x)" and dxx0: "(fx s has_real_derivative fxx s x) (at x)"
    if "s \<in> {0..0}" for s x
    using that dt dx dxx by simp_all
  have B0: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..0}. \<bar>fx s (y w + V s w + J s w)\<bar> \<le> B"
    using B unfolding Y_def by simp
  obtain P I where P: "predictable_process M F 0 P"
    and I: "progressive_process M F 0 I" "I 0 = 0" "\<And>t. 0 \<le> t \<Longrightarrow> I t = I 0"
      "\<And>t. t \<in> {0..0} \<Longrightarrow> I t \<in> D.ito_integral_at (case_prod P) t"
    by (rule D.scalar_ito_formula_finite[OF y V paths dt0 dx0 dxx0 ct cx cxx B0]; (assumption | rule that, assumption+))
  have I0: "I 0 \<in> D.ito_integral_at (case_prod P) 0" by (rule I(4)) simp
  show thesis by (rule that[OF P I(1) I0]) (simp_all add: I(2,3) zero_fun_def set_lebesgue_integral_def)
qed

lemma capped_dyadic_taylor_zero_horizon:
  "capped_dyadic_taylor_remainder 0 Y f ft fx fxx n t = 0"
  "uniform_limit {0..0} (capped_dyadic_taylor_remainder 0 Y f ft fx fxx) (\<lambda>_. 0) sequentially"
  by (simp_all add: uniform_limit_iff)

subsection \<open>A Brownian Picard step with discontinuous time sections\<close>

lemma brownian_picard_two_cell:
  fixes W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and \<xi> :: "'a \<Rightarrow> real" and Y V :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and b \<sigma> :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes H: "brownian_horizon W F 2"
  defines "\<xi> \<equiv> \<lambda>(_::'a). 2::real"
    and "Y \<equiv> \<lambda>(_::real). \<xi>"
    and "b \<equiv> \<lambda>(t::real) (x::real). if t \<le> 1 then x else 0"
    and "\<sigma> \<equiv> \<lambda>(t::real) (x::real). if t \<le> 1 then 0 else -x"
    and "V \<equiv> \<lambda>t w. 2 + 2 * min t 1 - 2 * (process W (min t 2) w - process W (min t 1) w)"
  shows "brownian_picard.brownian_picard_class W F 2 \<xi> b \<sigma>
    (filtered_probability_space.ito_S2_class (proc_source W) F 2 Y) =
    filtered_probability_space.ito_S2_class (proc_source W) F 2 V"
    "V 1 w = 4"
    "filtered_probability_space.ito_S2_class_error (proc_source W) F 2
      (filtered_probability_space.ito_S2_class (proc_source W) F 2 V)
      (brownian_picard.brownian_picard_class W F 2 \<xi> b \<sigma>
        (filtered_probability_space.ito_S2_class (proc_source W) F 2 (\<lambda>t _. 2 + t))) 1 \<le> 10/3"
    "filtered_probability_space.ito_S2_class_error (proc_source W) F 2
      (filtered_probability_space.ito_S2_class (proc_source W) F 2 V)
      (brownian_picard.brownian_picard_class W F 2 \<xi> b \<sigma>
        (filtered_probability_space.ito_S2_class (proc_source W) F 2 (\<lambda>t _. 2 + t))) 0 = 0"
proof -
  interpret H: brownian_horizon W F 2 by (rule H)
  let ?M = "proc_source W"
  let ?X = "process W"
  note S = relative_brownian_motion.axioms(2)[OF brownian_horizon.axioms(1)[OF H]]
  note finite = prob_space.finite_measure[OF filtered_probability_space.axioms(1)[OF S]]
  interpret P: brownian_picard W F 2 \<xi> b \<sigma> 1 1
  proof (rule brownian_picard.intro[OF H], intro brownian_picard_axioms.intro)
    show "\<xi> \<in> borel_measurable (F 0)" by (simp add: \<xi>_def)
    show "\<xi> \<in> ito_L2_space ?M" by (simp add: \<xi>_def ito_L2_space_iff finite_measure.integrable_const[OF finite])
    show "(0::real) \<le> 1" by simp
    show "(\<lambda>t. b t x) \<in> borel_measurable borel" for x unfolding b_def by measurable
    show "(\<lambda>t. \<sigma> t x) \<in> borel_measurable borel" for x unfolding \<sigma>_def by measurable
    show "\<bar>b t x - b t y\<bar> \<le> 1 * \<bar>x-y\<bar>" for t x y unfolding b_def by simp
    show "\<bar>\<sigma> t x - \<sigma> t y\<bar> \<le> 1 * \<bar>x-y\<bar>" for t x y unfolding \<sigma>_def by (simp add: abs_minus_commute)
    show "\<bar>b t x\<bar> \<le> 1 * (1 + \<bar>x\<bar>)" for t x unfolding b_def by simp
    show "\<bar>\<sigma> t x\<bar> \<le> 1 * (1 + \<bar>x\<bar>)" for t x unfolding \<sigma>_def by simp
  qed simp
  have Y: "Y \<in> P.picard_S2_space" unfolding Y_def by (rule H.ito_S2_const[OF P.initial_measurable P.initial_L2])
  obtain U where U: "P.brownian_picard_rep Y U" by (rule P.brownian_picard_rep_exists[OF Y]) blast
  obtain Q J where J: "ito_sde_integral_witness ?M F ?X (\<lambda>t _. t) 2 \<sigma> Y Q J"
    and Ueq: "AE w in ?M. \<forall>t\<in>{0..2}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    by (rule P.brownian_picard_rep_equation[OF Y U]) blast
  let ?c = "\<lambda>(r::real) (_::'a). if r = 1 then 0 else -2::real"
  let ?G = "ito_grid_sum ?X 0 [1,2] ?c"
  have grid: "H.energy.ito_energy_grid [1,2] ?c"
    by (rule H.energy.ito_energy_grid_bounded[where K="\<lambda>_. 2"]) auto
  note Jd = H.energy.ito_sde_integral_witnessD[OF J]
  have e: "AE z in H.energy.bracket_energy. case_prod Q z = H.energy.ito_grid_input [1,2] ?c z"
  proof (rule H.energy.bracket_energy_AE_from_samples)
    have "case_prod Q \<in> borel_measurable H.energy.bracket_energy" "H.energy.ito_grid_input [1,2] ?c \<in> borel_measurable H.energy.bracket_energy"
      using Jd(2) H.energy.ito_energy_grid_L2(1)[OF grid] by (simp_all add: ito_L2_space_iff)
    then show "Measurable.pred H.energy.bracket_energy (\<lambda>z. case_prod Q z = H.energy.ito_grid_input [1,2] ?c z)" by measurable
    show "AE w in ?M. \<forall>t\<in>{0<..2}. case_prod Q (t,w) = H.energy.ito_grid_input [1,2] ?c (t,w)"
      using Jd(1) by eventually_elim (auto simp: \<sigma>_def Y_def \<xi>_def)
  qed
  have jc: "AE w in ?M. continuous_on {0..2} (\<lambda>t. J t w)"
    using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
  have gc: "AE w in ?M. continuous_on {0..2} (\<lambda>t. ?G t w)"
    using H.energy.ito_grid_sum_process(5)[OF grid] by eventually_elim (auto intro: continuous_on_subset)
  have jg: "AE w in ?M. \<forall>t\<in>{0..2}. J t w = ?G t w"
  proof (rule H.energy.ito_integral_process_cong_energy_AE[OF Jd(2) H.energy.ito_energy_grid_L2(1)[OF grid] e Jd(7) _ jc gc])
    fix t :: real assume "t \<in> {0..2}"
    then show "?G t \<in> H.energy.ito_integral_at (H.energy.ito_grid_input [1,2] ?c) t"
      by (intro H.energy.ito_grid_sum_fixed_time_class[OF _ _ grid]) auto
  qed
  have drift: "(LINT s:{0<..t}|lborel. b s (Y s w)) = 2 * min t 1" if t: "0 \<le> t" for t w
  proof -
    let ?v = "min t 1"
    have "(\<lambda>s. indicat_real {0<..t} s *\<^sub>R b s (Y s w)) = (\<lambda>s. indicat_real {0<..?v} s *\<^sub>R (2::real))"
      unfolding b_def Y_def \<xi>_def by (intro ext) (auto simp: indicator_def min_def)
    then have "(LINT s:{0<..t}|lborel. b s (Y s w)) = (LINT s:{0<..?v}|lborel. 2::real)"
      unfolding set_lebesgue_integral_def by simp
    also have "\<dots> = 2 * ?v" by (rule H.energy.ito_sde_constant_drift(2)) (use t in simp)
    finally show ?thesis .
  qed
  have eq: "AE w in ?M. \<forall>t\<in>{0..2}. U t w = V t w"
    using Ueq jg by eventually_elim (auto simp: drift \<xi>_def V_def)
  note u2 = P.brownian_picard_rep_S2[OF Y U]
  have v2: "V \<in> P.picard_S2_space"
  proof (rule H.ito_S2_spaceI_bound[OF _ _ _ H.ito_S2_spaceD(3)[OF u2]])
    show "(0::real) \<le> 2" by simp
    show "adapted_on {0..2} F V borel" unfolding V_def adapted_on_def
    proof (intro ballI)
      fix t :: real assume t: "t \<in> {0..2}"
      have "?X (min t 2) \<in> borel_measurable (F t)" "?X (min t 1) \<in> borel_measurable (F t)"
        by (rule H.measurable_F_mono[OF min.cobounded1 adaptedD[OF H.adapted_W]]; use t in simp)+
      then show "(\<lambda>w. 2 + 2 * min t 1 - 2 * (?X (min t 2) w - ?X (min t 1) w)) \<in> borel_measurable (F t)" by measurable
    qed
    show "AE w in ?M. continuous_on {0..2} (\<lambda>t. V t w)"
      using eq H.ito_S2_spaceD(2)[OF u2] by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. U t _"], auto)
    show "AE w in ?M. \<forall>t\<in>{0..2}. \<bar>V t w\<bar> \<le> ito_S2_sup 2 U w"
      using eq H.ito_S2_spaceD(2)[OF u2]
    proof eventually_elim
      fix w assume eq: "\<forall>t\<in>{0..2}. U t w = V t w" and c: "continuous_on {0..2} (\<lambda>t. U t w)"
      show "\<forall>t\<in>{0..2}. \<bar>V t w\<bar> \<le> ito_S2_sup 2 U w"
      proof
        fix t :: real assume t: "t \<in> {0..2}"
        have "\<bar>U t w\<bar> \<le> ito_S2_sup 2 U w"
          by (rule ito_S2_value_le[where Y=U and w=w, OF _ c t]) simp
        then show "\<bar>V t w\<bar> \<le> ito_S2_sup 2 U w" using bspec[OF eq t] by simp
      qed
    qed
  qed
  show lhs: "P.brownian_picard_class (P.picard_S2_class Y) = P.picard_S2_class V"
    unfolding P.brownian_picard_class_eq[OF Y U] H.ito_S2_class_eq_iff[OF u2 v2] H.ito_S2_indistinguishable_def by (rule eq)
  show "V 1 w = 4" by (simp add: V_def)
  let ?Z = "\<lambda>(t::real) (_::'a). 2 + t"
  let ?A = "P.picard_S2_class Y"
  let ?B = "P.picard_S2_class ?Z"
  let ?e = "H.ito_S2_class_error 2"
  have z2: "?Z \<in> P.picard_S2_space"
  proof (rule H.ito_S2_spaceI_bound[where g="\<lambda>_. 4"])
    show "adapted_on {0..2} F ?Z borel" by (simp add: adapted_on_def)
    show "AE w in ?M. continuous_on {0..2} (\<lambda>t. ?Z t w)" by (intro AE_I2 continuous_intros)
    show "(\<lambda>(_::'a). 4) \<in> ito_L2_space ?M"
      by (simp add: ito_L2_space_iff finite_measure.integrable_const[OF finite])
  qed auto
  have two: "0 \<le> (2::real)" by simp
  have a: "?A \<in> P.picard_initial_space"
    unfolding H.ito_S2_initial_class_iff[OF two Y P.initial_L2] unfolding Y_def by simp
  have b: "?B \<in> P.picard_initial_space"
    unfolding H.ito_S2_initial_class_iff[OF two z2 P.initial_L2] unfolding \<xi>_def by simp
  let ?D = "\<lambda>t w. Y t w - ?Z t w"
  have profile: "?e ?A ?B s = s^2" if s: "s \<in> {0..1}" for s
  proof -
    have s0: "0 \<le> s" and s2: "s \<in> {0..2}" using s by auto
    have sup: "ito_S2_sup s ?D w = s" for w
    proof (rule antisym)
      show "ito_S2_sup s ?D w \<le> s" by (rule ito_S2_sup_le[OF s0 s0]) (simp add: Y_def \<xi>_def)
      have c: "continuous_on {0..s} (\<lambda>t. ?D t w)" unfolding Y_def \<xi>_def by (intro continuous_intros)
      have "\<bar>?D s w\<bar> \<le> ito_S2_sup s ?D w"
        by (rule ito_S2_value_le[where Y="?D" and w=w, OF s0 c]) (use s0 in simp)
      then show "s \<le> ito_S2_sup s ?D w" using s0 by (simp add: Y_def \<xi>_def)
    qed
    show ?thesis unfolding H.ito_S2_class_error_eq[OF s2 Y z2] ito_S2_moment_def sup
      by (simp add: prob_space.prob_space[OF filtered_probability_space.axioms(1)[OF S]])
  qed
  have i: "(LINT s:{0..1}|lborel. ?e ?A ?B s) = (1/3 :: real)"
  proof -
    have "(LINT s:{0..1}|lborel. ?e ?A ?B s) = (LINT s:{0..1}|lborel. s^2)"
      by (rule set_lebesgue_integral_cong) (auto intro: profile)
    also have "\<dots> = 1/3" using integral_power[of 0 1 2]
      by (simp add: set_lebesgue_integral_def ac_simps)
    finally show ?thesis .
  qed
  have one: "(1::real) \<in> {0..2}" by simp
  show "?e (P.picard_S2_class V) (P.brownian_picard_class ?B) 1 \<le> 10/3"
    using P.brownian_picard_class_volterra[OF a b one] unfolding lhs i by simp
  obtain R where R: "P.brownian_picard_rep ?Z R" by (rule P.brownian_picard_rep_exists[OF z2]) blast
  have r2: "R \<in> P.picard_S2_space" by (rule P.brownian_picard_rep_S2[OF z2 R])
  have zero: "(0::real) \<in> {0..2}" by simp
  show "?e (P.picard_S2_class V) (P.brownian_picard_class ?B) 0 = 0"
    unfolding lhs[symmetric] P.brownian_picard_class_eq[OF Y U] P.brownian_picard_class_eq[OF z2 R]
    unfolding H.ito_S2_class_error_eq[OF zero u2 r2] ito_S2_moment_def
    by (simp add: P.brownian_picard_rep_initial[OF U] P.brownian_picard_rep_initial[OF R])
qed

lemma (in brownian_picard) brownian_picard_volterra_zero_horizon:
  assumes T0: "T = 0" and Y: "Y \<in> picard_S2_space" and Z: "Z \<in> picard_S2_space"
    and U: "brownian_picard_rep Y U" and V: "brownian_picard_rep Z V"
  shows "ito_S2_moment M T (\<lambda>t w. U t w - V t w) = 0"
    and "(LINT s:{0..T}|lborel. ito_S2_moment M s (\<lambda>t w. Y t w - Z t w)) = 0"
proof -
  show "ito_S2_moment M T (\<lambda>t w. U t w - V t w) = 0"
    by (simp add: T0 ito_S2_moment_def brownian_picard_rep_initial[OF U] brownian_picard_rep_initial[OF V])
  have t: "T \<in> {0..T}" using horizon_nonnegative by simp
  show "(LINT s:{0..T}|lborel. ito_S2_moment M s (\<lambda>t w. Y t w - Z t w)) = 0"
    unfolding T0
    by (subst ito_S2_moment_closed_prefix[OF ito_S2_diff[OF horizon_nonnegative Y Z] t, symmetric, unfolded T0])
      (simp add: set_lebesgue_integral_def greaterThanAtMost_empty)
qed

lemma (in brownian_picard) brownian_picard_fixed_zero_horizon:
  assumes T: "T = 0"
  shows "brownian_picard_class (picard_S2_class (\<lambda>_. \<xi>)) = picard_S2_class (\<lambda>_. \<xi>)"
proof -
  have const: "(\<lambda>_. \<xi>) \<in> picard_S2_space" by (rule ito_S2_const[OF initial_measurable initial_L2])
  obtain A where A: "A \<in> picard_initial_space" and fixed: "brownian_picard_class A = A"
    using brownian_picard_class_fixed by blast
  then obtain Y where Y: "Y \<in> picard_S2_space" and cls: "A = picard_S2_class Y"
    by (auto simp: ito_S2_initial_space_def ito_S2_quotient_def)
  have init: "AE w in M. Y 0 w = \<xi> w"
    using A unfolding cls ito_S2_initial_class_iff[OF horizon_nonnegative Y initial_L2] .
  have "A = picard_S2_class (\<lambda>_. \<xi>)"
    unfolding cls ito_S2_class_eq_iff[OF Y const] ito_S2_indistinguishable_def
    using init by (simp add: T)
  with fixed show ?thesis by simp
qed

lemma (in ito_horizon) ito_product_rule_diagonal_square:
  assumes H: "predictable_process M F 0 H" "case_prod H \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and B: "ito_driver M F J B"
  obtains P R where "predictable_process M F 0 P"
    "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w"
    "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. P s w * H s w)) R"
    "AE w in M. \<forall>t\<in>{0..T}. (J t w)^2 = 2 * R t w + B t w"

proof -
  have Jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using ito_driver.X_continuous[OF B] by eventually_elim (auto intro: continuous_on_subset)
  obtain P where P: "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w"
    by (rule ito_integral_at_predictable_version[OF H(2) J(3) Jc]) blast
  have Pc: "AE w in M. continuous_on {0..T} (\<lambda>t. P t w)"
    using P(2) Jc by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. J t w"], auto)
  obtain R where R: "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. P s w * H s w)) R"
    using ito_weighted_horizon_cut_local_integral(3)[OF P(1) Pc H] by blast
  have versions: "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w \<and> P t w = J t w"
    using P(2) by simp
  have product: "AE w in M. \<forall>t\<in>{0..T}. J t w * J t w = R t w + R t w + ito_cross_prefix H H t w"
    by (rule ito_integral_product_rule[OF H H J(3) Jc J(3) Jc P(1) P(1) versions R R];
        (assumption | intro AE_I2 ballI refl))
  have diagonal: "AE w in M. \<forall>t\<ge>0. ito_cross_prefix H H t w = B t w"
    by (rule ito_cross_bracket_diagonal[OF H J B]; (assumption | intro AE_I2 allI impI refl))
  show thesis
  proof (rule that[OF P R])
    show "AE w in M. \<forall>t\<in>{0..T}. (J t w)^2 = 2 * R t w + B t w"
      using product diagonal
    proof eventually_elim
      fix w assume p: "\<forall>t\<in>{0..T}. J t w * J t w = R t w + R t w + ito_cross_prefix H H t w"
        and d: "\<forall>t\<ge>0. ito_cross_prefix H H t w = B t w"
      show "\<forall>t\<in>{0..T}. (J t w)^2 = 2 * R t w + B t w"
      proof
        fix t :: real assume t: "t \<in> {0..T}"
        have t0: "0 \<le> t" using t by simp
        show "(J t w)^2 = 2 * R t w + B t w"
          using bspec[OF p t] d[rule_format, OF t0] by (simp only: power2_eq_square mult_2)
      qed
    qed
  qed
qed

lemma (in ito_horizon) ito_product_rule_zero_horizon:
  assumes zero: "T = 0"
    and H: "predictable_process M F 0 H" "case_prod H \<in> ito_L2_space bracket_energy"
    and G: "predictable_process M F 0 G" "case_prod G \<in> ito_L2_space bracket_energy"
    and reps: "j \<in> ito_integral_at (case_prod H) 0" "k \<in> ito_integral_at (case_prod G) 0"
  obtains R S where "\<And>t::real. 0 \<le> t \<Longrightarrow> R t = 0 \<and> S t = 0"
    "R 0 \<in> ito_integral_at 0 0" "S 0 \<in> ito_integral_at 0 0"
    "\<And>t w. ito_cross_prefix H G t w = 0"
    "AE w in M. j w * k w = R 0 w + S 0 w + ito_cross_prefix H G 0 w"

proof -
  let ?Z = "\<lambda>(t::real) (w::'a). 0::real"
  have pred: "predictable_process M F 0 ?Z" by (rule afp.predictable_process_const') simp
  have cross: "ito_cross_prefix H G t w = 0" for t w
    by (subst ito_cross_prefix_def) (simp add: zero set_lebesgue_integral_def greaterThanAtMost_empty)
  have j: "j \<in> ito_integral_at (case_prod H) t" and k: "k \<in> ito_integral_at (case_prod G) t"
    if "t \<in> {0..T}" for t using that reps by (simp_all add: zero)
  have vanish: "AE w in M. j w = 0" "AE w in M. k w = 0"
    using reps unfolding ito_integral_at_zero[OF H(2)] ito_integral_at_zero[OF G(2)]
    by (simp_all add: ito_L2_class_def zero_fun_def)
  have versions: "AE w in M. \<forall>t\<in>{0..T}. ?Z t w = j w \<and> ?Z t w = k w"
    using vanish by eventually_elim simp
  have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. j w)"
    and kc: "AE w in M. continuous_on {0..T} (\<lambda>t. k w)" by simp_all
  have L2: "case_prod (\<lambda>s w. ?Z s w * G s w) \<in> ito_L2_space bracket_energy"
    "case_prod (\<lambda>s w. ?Z s w * H s w) \<in> ito_L2_space bracket_energy"
    by (simp_all add: case_prod_unfold ito_L2_space_iff)
  obtain R S where R: "R 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> R t = R T"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> R t \<in> ito_integral_at (case_prod (\<lambda>s w. ?Z s w * G s w)) t"
    and S: "S 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> S t = S T"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> S t \<in> ito_integral_at (case_prod (\<lambda>s w. ?Z s w * H s w)) t"
    and product: "AE w in M. \<forall>t\<in>{0..T}. j w * k w = R t w + S t w + ito_cross_prefix H G t w"
    by (rule ito_integral_product_rule_finite[OF H G j jc k kc pred pred versions L2,
          where C="ito_cross_prefix H G"], assumption, assumption, intro AE_I2 ballI refl)
      (rule that; assumption)
  have t0: "0 \<in> {0..T}" using horizon_nonnegative by simp
  show thesis
  proof (rule that[of R S, OF _ _ _ cross])
    show "R t = 0 \<and> S t = 0" if t: "0 \<le> t" for t
    proof -
      have tT: "T \<le> t" unfolding zero by (rule t)
      have rt: "R t = R 0" using R(2)[OF tT] unfolding zero .
      have st: "S t = S 0" using S(2)[OF tT] unfolding zero .
      show ?thesis using rt st R(1) S(1) by simp
    qed
    show "R 0 \<in> ito_integral_at 0 0" "S 0 \<in> ito_integral_at 0 0"
      using R(3)[OF t0] S(3)[OF t0] by (simp_all add: case_prod_unfold zero_fun_def)
    show "AE w in M. j w * k w = R 0 w + S 0 w + ito_cross_prefix H G 0 w"
      using product by eventually_elim (erule bspec[OF _ t0])
  qed
qed

end
