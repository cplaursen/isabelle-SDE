theory Ito_Brownian
  imports Ito_Energy "Brownian_Motion.Brownian_Motion"
begin

section \<open>Brownian drivers\<close>

lemma centered_normal_second_moment:
  assumes "0 \<le> v"
  shows "(\<integral>x. x^2 \<partial>centered_normal v) = v"
proof (cases "v = 0")
  case True then show ?thesis by (simp add: integral_return)
next
  case False
  with assms have pos: "0 < v" by simp
  then have "0 < sqrt v" by simp
  from integral_normal_moment_even[OF this, of 0 1] pos show ?thesis
    by (simp add: centered_normal_def integral_density normal_density_nonneg fact_numeral)
qed

locale borel_brownian_motion = brownian_motion W
  for W :: "(real, 'a, real) stochastic_process" +
  assumes target: "sets (proc_target W) = sets borel"
begin

abbreviation "X \<equiv> process W"
abbreviation "M \<equiv> proc_source W"
abbreviation "increment s t \<equiv> \<lambda>w. X t w - X s w"

lemma coordinate_measurable [measurable]: "X t \<in> borel_measurable M"
  using stochastic_process_measurable[of W t] by (simp only: measurable_cong_sets[OF refl target])

lemma increment_moment_integrable:
  assumes "0 \<le> s" "s \<le> t"
  shows "integrable M (\<lambda>w. (increment s t w)^k)"
proof -
  have d: "increment s t \<in> borel_measurable M" by measurable
  show ?thesis using integrable_distr_eq[OF d, of "\<lambda>x. x^k"]
    integrable_centered_normal_moment[of "t-s" k] assms
    by (simp add: normal_increments)
qed

lemma increment_moments:
  assumes st: "0 \<le> s" "s \<le> t"
  shows "(\<integral>w. increment s t w \<partial>M) = 0"
    and "(\<integral>w. (increment s t w)^2 \<partial>M) = t-s"
proof -
  have d: "increment s t \<in> borel_measurable M" by measurable
  show "(\<integral>w. increment s t w \<partial>M) = 0"
    using integral_distr[OF d, of "\<lambda>x. x"] st by (simp add: normal_increments centered_normal_mean)
  show "(\<integral>w. (increment s t w)^2 \<partial>M) = t-s"
    using integral_distr[OF d, of "\<lambda>x. x^2"] st by (simp add: normal_increments centered_normal_second_moment)
qed

lemma coordinate_moment_integrable:
  assumes "0 \<le> t"
  shows "integrable M (\<lambda>w. (X t w)^k)"
proof (rule integrable_cong_AE_imp[where g="\<lambda>w. (increment 0 t w)^k"])
  show "integrable M (\<lambda>w. (increment 0 t w)^k)" by (rule increment_moment_integrable) (simp_all add: assms)
  show "AE w in M. (increment 0 t w)^k = (X t w)^k" using init_0 by eventually_elim simp
qed measurable

abbreviation "past \<equiv> real_natural_filtration M X"

sublocale coordinates: Stochastic_Process.stochastic_process M 0 X
  by unfold_locales measurable

sublocale natural: filtered_probability_space M past
proof unfold_locales
  show "sets (past s) \<subseteq> sets (past t)" if "s \<le> t" for s t
    unfolding sets_natural_filtration by (intro sigma_sets_subseteq) (use that in \<open>fastforce intro: order_trans\<close>)
  show "subalgebra M (past t)" for t by (rule coordinates.subalgebra_natural_filtration)
qed simp_all

end

interpretation canonical: borel_brownian_motion brownian_process
proof
  show "sets (proc_target brownian_process) = sets borel"
    using compatible_target[OF modificationD(1)[OF brownian_process_modification]]
    by (simp add: gaussian_process_target)
qed

subsection \<open>Compatibility with a supplied filtration\<close>

text \<open>Adaptedness alone says nothing about information on future increments
  already in the past. Independence here is between sigma-algebras in the
  source probability space, not between values of the process.\<close>

locale relative_brownian_motion = borel_brownian_motion W +
  filtered_probability_space "proc_source W" F
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure" +
  assumes adapted_W: "adapted F (process W) borel"
    and independent_future: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      prob_space.indep_set (proc_source W) (sets (F s)) (sets (vimage_algebra (space (proc_source W))
        (\<lambda>w. process W t w - process W s w) borel))"
begin

lemma conditional_increment_moments:
  assumes st: "0 \<le> s" "s \<le> t"
  shows "AE w in M. cond_exp M (F s) (increment s t) w = 0"
    and "AE w in M. cond_exp M (F s) (\<lambda>v. (increment s t v)^2) w = t-s"
proof -
  have d: "integrable M (increment s t)" using increment_moment_integrable[OF st, of 1] by simp
  show "AE w in M. cond_exp M (F s) (increment s t) w = 0"
    using natural.cond_exp_indep[OF subalgebra_F independent_future[OF st] d] increment_moments[OF st] by simp
  have sq: "sets (vimage_algebra (space M) (\<lambda>v. (increment s t v)^2) borel) \<subseteq>
    sets (vimage_algebra (space M) (increment s t) borel)"
  proof -
    have [measurable]: "increment s t \<in> measurable (vimage_algebra (space M) (increment s t) borel) borel"
      by (rule measurable_vimage_algebra1) simp
    have m: "(\<lambda>v. (increment s t v)^2) \<in> borel_measurable (vimage_algebra (space M) (increment s t) borel)" by measurable
    show ?thesis using measurable_sets[OF m] by (subst (asm) space_vimage_algebra, subst sets_vimage_algebra2) auto
  qed
  have ind: "natural.indep_set (sets (F s)) (sets (vimage_algebra (space M) (\<lambda>v. (increment s t v)^2) borel))"
    using independent_future[OF st] unfolding natural.indep_set_def
    by (rule natural.indep_sets_mono_sets) (auto split: bool.split intro: subsetD[OF sq])
  show "AE w in M. cond_exp M (F s) (\<lambda>v. (increment s t v)^2) w = t-s"
    using natural.cond_exp_indep[OF subalgebra_F ind increment_moment_integrable[OF st]] increment_moments[OF st] by simp
qed

lemma brownian_martingale: "martingale M F 0 X"
proof (rule afp.martingale_of_cond_exp_diff_eq_zero)
  show "adapted_process M F 0 X" using adapted_W adapted_iff_afp_adapted_process by blast
  show "integrable M (X t)" if "0 \<le> t" for t
    using coordinate_moment_integrable[OF that, of 1] by simp
qed (rule conditional_increment_moments)

lemma brownian_compensated_martingale: "martingale M F 0 (\<lambda>t w. (X t w)^2 - t)"
proof (rule afp.martingale_of_cond_exp_diff_eq_zero)
  show "adapted_process M F 0 (\<lambda>t w. (X t w)^2 - t)"
    unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
    using adaptedD[OF adapted_W] by (intro ballI) (auto intro!: borel_measurable_diff borel_measurable_power)
  show ci: "integrable M (\<lambda>w. (X t w)^2 - t)" if "0 \<le> t" for t
    by (intro Bochner_Integration.integrable_diff coordinate_moment_integrable that) simp
  fix s t :: real assume s: "0 \<le> s" and st: "s \<le> t"
  have t: "0 \<le> t" using s st by simp
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF s])
  let ?d = "increment s t"
  let ?k = "\<lambda>w. 2 * X s w * ?d w"
  let ?q = "\<lambda>w. (?d w)^2"
  let ?c = "\<lambda>w. ((X t w)^2 - t) - ((X s w)^2 - s)"
  have eq: "?k w = ?c w + (t-s) - ?q w" for w by (simp add: power2_eq_square algebra_simps)
  have c: "integrable M ?c" using ci[OF t] ci[OF s] by simp
  have q: "integrable M ?q" by (rule increment_moment_integrable[OF s st])
  have ca: "integrable M (\<lambda>w. ?c w + (t-s))" by (rule Bochner_Integration.integrable_add[OF c]) simp
  have k: "integrable M ?k" unfolding eq by (rule Bochner_Integration.integrable_diff[OF ca q])
  have d: "integrable M ?d" using increment_moment_integrable[OF s st, of 1] by simp
  have mult: "(\<lambda>w. 2 * X s w) \<in> borel_measurable (F s)" using adaptedD[OF adapted_W s] by measurable
  have zero: "AE w in M. cond_exp M (F s) ?k w = 0"
    using C.cond_exp_measurable_mult(2)[OF k d mult] conditional_increment_moments(1)[OF s st]
    by eventually_elim simp
  have a: "integrable M (\<lambda>_. t-s)" by simp
  have fixed: "AE w in M. cond_exp M (F s) (\<lambda>_. t-s) w = t-s" by (rule C.cond_exp_F_meas[OF a]) simp
  show "AE w in M. cond_exp M (F s) ?c w = 0"
    using zero[unfolded eq] C.cond_exp_diff[OF ca q] C.cond_exp_add[OF c a] fixed
      conditional_increment_moments(2)[OF s st] by eventually_elim linarith
qed

sublocale driver: ito_driver M F X "\<lambda>t _. t"
proof (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro)
  show "martingale M F 0 X" by (rule brownian_martingale)
  show "integrable M (\<lambda>w. (X t w)^2)" if "0 \<le> t" for t by (rule coordinate_moment_integrable[OF that])
  show "AE w in M. continuous_on {0..} (\<lambda>t. X t w)" by (rule AE_continuous)
  show "predictable_process M F 0 (\<lambda>t _. t)" by (rule afp.predictable_process_const') simp
  show "martingale M F 0 (\<lambda>t w. (X t w)^2 - t)" by (rule brownian_compensated_martingale)
qed simp_all

end

subsection \<open>Predictable energy for the identity clock\<close>

locale brownian_horizon = relative_brownian_motion W F
  for W :: "(real, 'a, real) stochastic_process" and F +
  fixes T :: real assumes horizon_nonnegative: "0 \<le> T"
begin

sublocale energy: ito_horizon M F X "\<lambda>t _. t" T
  by (intro ito_horizon.intro driver.ito_driver_axioms ito_horizon_axioms.intro horizon_nonnegative)

text \<open>The good set used in the generic energy construction is chosen only
  up to an M-null set, even when the clock is deterministic. Thus identify
  the path measure on good samples before integrating over M.\<close>

lemma brownian_path_kernel:
  assumes good: "w \<in> driver.bracket_good"
  shows "energy.bracket_kernel w = density lborel (indicator {0<..T})"
proof (rule measure_eqI_lessThan)
  interpret K: finite_measure "energy.bracket_kernel w" by (rule energy.finite_bracket_kernel)
  fix x :: real
  let ?J = "{max 0 x<..T}"
  have cut: "{0<..T} \<inter> {x<..} = ?J" by auto
  have "emeasure (energy.bracket_kernel w) {x<..} = emeasure (energy.bracket_kernel w) ?J"
    unfolding energy.bracket_kernel_def by (simp add: emeasure_restricted cut Int_greaterThanAtMost)
  also have "... = ennreal (T - max 0 x)"
    using good horizon_nonnegative by (auto simp: energy.bracket_kernel_Ioc energy.bracket_clock_def ennreal_eq_0_iff)
  also have "... = emeasure (density lborel (indicator {0<..T})) {x<..}"
    by (cases "max 0 x \<le> T") (auto simp: emeasure_restricted cut ennreal_eq_0_iff)
  finally show "emeasure (energy.bracket_kernel w) {x<..} = emeasure (density lborel (indicator {0<..T})) {x<..}" .
  show "emeasure (energy.bracket_kernel w) {x<..} < \<infinity>" by (metis K.emeasure_finite less_top infinity_ennreal_def)
qed simp_all

lemma brownian_energy_event:
  assumes q: "Q \<in> sets energy.predictable_trace"
  shows "emeasure energy.bracket_energy Q = emeasure (lborel \<Otimes>\<^sub>M M) Q"
proof -
  interpret P: pair_sigma_finite "lborel :: real measure" M by unfold_locales
  have prod: "Q \<in> sets (lborel \<Otimes>\<^sub>M M)" using energy.trace_in_product[OF q] by simp
  have sub: "Q \<subseteq> energy.energy_carrier" using sets.sets_into_space[OF q] by (simp add: energy.energy_carrier_predictable)
  have ae: "AE w in M. w \<in> driver.bracket_good" using driver.bracket_good_properties by blast
  have sec: "(\<lambda>t. (t,w)) -` Q \<subseteq> {0<..T}" for w using sub by auto
  have m: "(\<lambda>t. (t,w)) -` Q \<in> sets lborel" for w using sets_Pair2[OF prod] .
  show ?thesis unfolding energy.emeasure_bracket_energy[OF q[folded energy.sets_bracket_energy]] P.emeasure_pair_measure_alt2[OF prod]
    by (intro nn_integral_cong_AE) (use ae in \<open>eventually_elim, simp add: brownian_path_kernel emeasure_restricted[OF _ m] Int_absorb1 Int_absorb2 sec\<close>)
qed

abbreviation "product_on_horizon \<equiv> restrict_space (lborel \<Otimes>\<^sub>M M) energy.energy_carrier"

lemma brownian_energy_eq_product_trace:
  "energy.bracket_energy = restr_to_subalg product_on_horizon energy.predictable_trace"
proof -
  have carrier: "energy.energy_carrier \<inter> space (lborel \<Otimes>\<^sub>M M) \<in> sets (lborel \<Otimes>\<^sub>M M)"
    by (simp add: space_pair_measure pair_measureI)
  have sub: "Q \<subseteq> energy.energy_carrier" if "Q \<in> sets energy.predictable_trace" for Q
    using sets.sets_into_space[OF that] by (simp add: energy.energy_carrier_predictable)
  have alg: "subalgebra product_on_horizon energy.predictable_trace"
    unfolding subalgebra_def using energy.trace_in_product sub
    by (auto simp: space_restrict_space space_pair_measure sets_restrict_space_iff[OF carrier]
      energy.energy_carrier_predictable)
  show ?thesis by (rule measure_eqI) (simp_all add: sets_restr_to_subalg[OF alg] emeasure_restr_to_subalg[OF alg]
    emeasure_restrict_space[OF carrier sub] brownian_energy_event)
qed

end

subsection \<open>Future increments and the raw natural filtration\<close>

context borel_brownian_motion
begin

abbreviation "past_cylinder C \<equiv> {w \<in> space M. \<forall>p\<in>C. X (fst p) w \<in> snd p}"

lemma past_cylinder_measurable:
  assumes "finite C" "C \<subseteq> {0..s} \<times> sets borel"
  shows "past_cylinder C \<in> sets M"
  by (rule sets.sets_Collect_finite_All[OF _ assms(1)], rule measurable_sets_Collect[OF coordinate_measurable]) (use assms(2) in force)

text \<open>Insert all cylinder times between zero and s on one grid, followed
  by t. Repeated endpoints are harmless: their increments are zero. The
  past block determines each past value minus the initial value by a
  telescoping sum. Only the final transfer uses the AE zero initial value.\<close>

lemma past_cylinder_increment:
  assumes st: "0 \<le> s" "s \<le> t" and fin: "finite C" and C: "C \<subseteq> {0..s} \<times> sets borel"
    and B: "B \<in> sets (vimage_algebra (space M) (increment s t) borel)"
  shows "natural.prob (past_cylinder C \<inter> B) = natural.prob (past_cylinder C) * natural.prob B"
proof -
  define us where "us = sorted_list_of_set (fst ` C)"
  have us: "set us = fst ` C" "sorted us" using fin by (simp_all add: us_def)
  let ?l = "0 # (us @ [s,t])"
  let ?n = "Suc (length us)"
  let ?I = "{1..<?n + 2}"
  let ?J = "{1..?n}"
  let ?D = "\<lambda>i w. X (?l!i) w - X (?l!(i-1)) w"
  let ?R = "\<lambda>w. restrict (\<lambda>i. ?D i w) ?J"
  let ?P = "PiM ?J (\<lambda>_. borel :: real measure)"
  let ?V = "vimage_algebra (space M) ?R ?P"
  have times: "set us \<subseteq> {0..s}" using us C by force
  have grid: "set ?l \<subseteq> proc_index W \<and> sorted ?l \<and> 2 \<le> length ?l"
    using times us st by (auto simp: index sorted_append)
  have inc: "natural.indep_vars (\<lambda>_. borel) ?D ?I"
    using indep_incrementsE[OF indep_increments grid] target
    unfolding natural.indep_vars_def2 by (simp add: measurable_cong_sets[OF refl target])
  have grouped: "natural.indep_var ?P ?R (PiM {Suc ?n} (\<lambda>_. borel))
    (\<lambda>w. restrict (\<lambda>i. ?D i w) {Suc ?n})"
    by (rule natural.indep_var_restrict[OF inc]) auto
  have eval: "(\<lambda>h. h (Suc ?n)) \<in> measurable (PiM {Suc ?n} (\<lambda>_. borel :: real measure)) borel"
    by (rule measurable_component_singleton) simp
  let ?S = "\<lambda>w. restrict (\<lambda>i. ?D i w) {Suc ?n}"
  let ?U = "vimage_algebra (space M) ?S (PiM {Suc ?n} (\<lambda>_. borel :: real measure))"
  have independent: "natural.indep_set (sets ?V) (sets ?U)"
    using grouped unfolding natural.indep_var_eq sets_vimage_algebra by blast
  have R: "?R \<in> measurable M ?P" and S: "?S \<in> measurable M (PiM {Suc ?n} (\<lambda>_. borel))"
    using grouped unfolding natural.indep_var_eq by blast+
  have Sv: "?S \<in> measurable ?U (PiM {Suc ?n} (\<lambda>_. borel))"
    by (rule measurable_vimage_algebra1) (use measurable_space[OF S] in auto)
  have dv: "increment s t \<in> borel_measurable ?U"
    using measurable_compose[OF Sv eval] by (simp add: restrict_def nth_append)
  have Bu: "B \<in> sets ?U"
    using B measurable_sets[OF dv] by (subst (asm) sets_vimage_algebra2) (auto simp: space_vimage_algebra)
  have Rv: "?R \<in> measurable ?V ?P" by (rule measurable_vimage_algebra1) (use measurable_space[OF R] in auto)
  have d: "?D i \<in> borel_measurable ?V" if i: "i \<in> ?J" for i
    using measurable_compose[OF Rv measurable_component_singleton[OF i, where M="\<lambda>_. borel :: real measure"]]
    by (simp only: restrict_apply i if_True)
  have recover: "(\<lambda>w. X u w - X 0 w) \<in> borel_measurable ?V" if u: "u \<in> set us" for u
  proof -
    obtain j where j: "j < length us" "us ! j = u" using u by (auto simp: in_set_conv_nth)
    have tel: "(\<Sum>i\<in>{1..Suc j}. ?D i w) = X u w - X 0 w" for w
      using sum_telescope''[of 0 "Suc j" "\<lambda>i. X (?l!i) w"] by (simp add: j nth_append)
    show ?thesis unfolding tel[symmetric] by (intro borel_measurable_sum d) (use j in auto)
  qed
  let ?A = "{w \<in> space M. \<forall>p\<in>C. X (fst p) w - X 0 w \<in> snd p}"
  have "{w \<in> space ?V. \<forall>p\<in>C. X (fst p) w - X 0 w \<in> snd p} \<in> sets ?V"
    by (intro sets.sets_Collect_finite_All fin measurable_sets_Collect[OF recover]) (use C us in auto)
  hence Av: "?A \<in> sets ?V" by (simp only: space_vimage_algebra)
  have facts: "?A \<in> sets M" "B \<in> sets M"
    "natural.prob (?A \<inter> B) = natural.prob ?A * natural.prob B"
    using independent Av Bu unfolding natural.indep_sets2_eq by blast+
  have sets: "past_cylinder C \<in> sets M" by (rule past_cylinder_measurable[OF fin C])
  have ae: "AE w in M. (w \<in> past_cylinder C) = (w \<in> ?A)" using init_0 by eventually_elim simp
  have eq: "natural.prob (past_cylinder C \<inter> B) = natural.prob (?A \<inter> B)"
    by (rule measure_eq_AE) (use ae facts sets in \<open>auto elim!: eventually_mono\<close>)
  show ?thesis using eq measure_eq_AE[OF ae sets facts(1)] facts(3) by simp
qed

lemma natural_filtration_increment_independent:
  assumes st: "0 \<le> s" "s \<le> t"
  shows "natural.indep_set (sets (past s)) (sets (vimage_algebra (space M) (increment s t) borel))"
proof -
  let ?G = "vimage_algebra (space M) (increment s t) borel"
  let ?C = "{past_cylinder C |C. finite C \<and> C \<subseteq> {0..s} \<times> sets borel}"
  have stable: "Int_stable ?C"
  proof (rule Int_stableI)
    fix a b assume "a \<in> ?C" "b \<in> ?C"
    then obtain A B where ab: "a = past_cylinder A" "b = past_cylinder B"
      "finite A" "finite B" "A \<subseteq> {0..s} \<times> sets borel" "B \<subseteq> {0..s} \<times> sets borel" by blast
    show "a \<inter> b \<in> ?C" using ab by (intro CollectI exI[where x="A \<union> B"]) auto
  qed
  have generated: "sets (past s) \<subseteq> sigma_sets (space M) ?C"
  proof (unfold sets_natural_filtration, rule sigma_sets_subseteq, clarify)
    fix u :: real and A :: "real set" assume "u \<in> {0..s}" "A \<in> sets borel"
    thus "\<exists>C. X u -` A \<inter> space M = past_cylinder C \<and> finite C \<and> C \<subseteq> {0..s} \<times> sets borel"
      by (intro exI[where x="{(u,A)}"]) auto
  qed
  have d: "increment s t \<in> borel_measurable M" by measurable
  have gm: "sets ?G \<subseteq> sets M" using measurable_sets[OF d]
    by (subst sets_vimage_algebra2) auto
  have cylinder_indep: "natural.indep_set ?C (sets ?G)"
    unfolding natural.indep_sets2_eq using gm past_cylinder_increment[OF st] past_cylinder_measurable by blast
  have closed: "natural.indep_set (sigma_sets (space M) ?C) (sigma_sets (space M) (sets ?G))"
    by (rule natural.indep_set_sigma_sets[OF cylinder_indep stable]) (rule Int_stableI, rule sets.Int)
  show ?thesis using closed unfolding natural.indep_set_def
    by (rule natural.indep_sets_mono_sets) (auto split: bool.split intro: subsetD[OF generated])
qed

sublocale natural_driver: relative_brownian_motion W past
proof (intro relative_brownian_motion.intro borel_brownian_motion_axioms natural.filtered_probability_space_axioms
    relative_brownian_motion_axioms.intro)
  show "adapted past X borel" using coordinates.adapted_process_natural_filtration
    natural.adapted_iff_afp_adapted_process by blast
qed (rule natural_filtration_increment_independent)

end

corollary brownian_process_driver:
  "ito_driver (proc_source brownian_process)
    (real_natural_filtration (proc_source brownian_process) (process brownian_process))
    (process brownian_process) (\<lambda>t _. t)"
  by (rule canonical.natural_driver.driver.ito_driver_axioms)

corollary brownian_process_horizon:
  "0 \<le> T \<Longrightarrow> brownian_horizon brownian_process
    (real_natural_filtration (proc_source brownian_process) (process brownian_process)) T"
  by (intro brownian_horizon.intro canonical.natural_driver.relative_brownian_motion_axioms brownian_horizon_axioms.intro)

lemmas brownian_process_energy_eq_product_trace =
  brownian_horizon.brownian_energy_eq_product_trace[OF brownian_process_horizon]

end
