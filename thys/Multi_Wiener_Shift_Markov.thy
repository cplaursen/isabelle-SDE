theory Multi_Wiener_Shift_Markov
  imports Brownian_Motion.Multi_Wiener_Shift Ito_Integral.Wiener_Shift_Markov
    Ito_Integral.Shift_Strong_Markov Ito_Integral.Ito_Param_Ville_Random
begin

section \<open>The Markov properties of the Wiener shift with several drivers\<close>

text \<open>Brownian components with jointly independent increments generate a joint natural
  filtration for which they are relatively Brownian. On the canonical product Wiener space this
  gives the simple Markov property of the coordinatewise shift, a fresh model with several
  drivers, and the joint strong Markov property and restart law at optional times.\<close>

section \<open>Several Brownian components with jointly independent increments\<close>

lemma (in prob_space) indep_vars_reindex:
  assumes ind: "indep_vars M' X (f ` I)" and inj: "inj_on f I"
  shows "indep_vars (\<lambda>i. M' (f i)) (\<lambda>i. X (f i)) I"
proof -
  have *: "\<forall>i\<in>f ` I. random_variable (M' i) (X i)"
    "indep_sets (\<lambda>i. {X i -` A \<inter> space M |A. A \<in> sets (M' i)}) (f ` I)"
    using ind unfolding indep_vars_def2 by auto
  show ?thesis unfolding indep_vars_def2
  proof (intro conjI ballI indep_setsI)
    show "random_variable (M' (f i)) (X (f i))" if "i \<in> I" for i using *(1) that by blast
    show "{X (f i) -` A \<inter> space M |A. A \<in> sets (M' (f i))} \<subseteq> events" if "i \<in> I" for i
      using *(1) that by (auto intro: measurable_sets)
    fix A J assume J: "J \<noteq> {}" "J \<subseteq> I" "finite J"
      and A: "\<forall>j\<in>J. A j \<in> {X (f j) -` B \<inter> space M |B. B \<in> sets (M' (f j))}"
    have injJ: "inj_on f J" using inj J(2) by (rule inj_on_subset)
    let ?A = "\<lambda>k. A (the_inv_into J f k)"
    have inv: "the_inv_into J f (f j) = j" if "j \<in> J" for j using the_inv_into_f_f[OF injJ that] .
    have "prob (\<Inter>k\<in>f ` J. ?A k) = (\<Prod>k\<in>f ` J. prob (?A k))"
      by (rule indep_setsD[OF *(2)]) (use J A inv in auto)
    then show "prob (\<Inter>j\<in>J. A j) = (\<Prod>j\<in>J. prob (A j))"
      by (simp add: prod.reindex[OF injJ] inv cong: INF_cong)
  qed
qed

locale multi_borel_brownian_motion = prob_space M
  for M :: "'a measure" +
  fixes W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
  assumes source: "\<And>i. proc_source (W i) = M"
    and component: "\<And>i. borel_brownian_motion (W i)"
    and joint_indep_increments: "\<And>l. set l \<subseteq> {0..} \<Longrightarrow> sorted l \<Longrightarrow> 2 \<le> length l \<Longrightarrow>
      indep_vars (\<lambda>_. borel) (\<lambda>(i, k) w. process (W i) (l ! k) w - process (W i) (l ! (k - 1)) w)
        (UNIV \<times> {1..<length l})"
begin

lemma process_measurable [measurable]: "process (W i) t \<in> borel_measurable M"
  using borel_brownian_motion.coordinate_measurable[OF component[of i]] by (simp add: source)

lemma init_0_all: "AE w in M. \<forall>i. process (W i) 0 w = 0"
proof -
  have "AE w in M. process (W i) 0 w = 0" for i
    using brownian_motion.init_0[OF borel_brownian_motion.axioms(1)[OF component[of i]]]
    unfolding source .
  then show ?thesis unfolding AE_all_countable by blast
qed

lemma multi_natural_sets_subset: "sets (multi_natural_filtration M W t) \<subseteq> sets M"
  unfolding sets_multi_natural_filtration
  by (rule sets.sigma_sets_subset') (auto intro: measurable_sets)

lemma multi_natural_filtered:
  "filtered_probability_space M (multi_natural_filtration M W)"
proof (intro filtered_probability_space.intro filtered_probability_space_axioms.intro
    filtration.intro prob_space_axioms)
  show "space (multi_natural_filtration M W t) = space M" for t by simp
  show "sets (multi_natural_filtration M W s) \<subseteq> sets (multi_natural_filtration M W t)" if st: "s \<le> t" for s t
    unfolding sets_multi_natural_filtration
    by (intro sigma_sets_subseteq) (use st in \<open>fastforce intro: order_trans\<close>)
  show "subalgebra M (multi_natural_filtration M W t)" for t
    using multi_natural_sets_subset[of t] by (auto simp: subalgebra_def)
qed

subsection \<open>Past cylinders are independent of future increments\<close>

abbreviation "multi_past_cylinder C \<equiv>
  {w \<in> space M. \<forall>d\<in>C. process (W (fst d)) (fst (snd d)) w \<in> snd (snd d)}"

lemma multi_past_cylinder_measurable:
  assumes fin: "finite C" and C: "C \<subseteq> UNIV \<times> {0..s} \<times> sets borel"
  shows "multi_past_cylinder C \<in> sets M"
  by (rule sets.sets_Collect_finite_All[OF _ fin], rule measurable_sets_Collect[OF process_measurable])
    (use C in force)

text \<open>The scalar argument @{thm [source] borel_brownian_motion.past_cylinder_increment} with
  every grid increment taken in all components at once: the past block is the
  family of increments of all components up to time @{term s}, the future block
  the vector of increments over @{text "[s, t]"}.\<close>

lemma multi_past_cylinder_increment:
  assumes st: "0 \<le> s" "s \<le> t" and fin: "finite C" and C: "C \<subseteq> UNIV \<times> {0..s} \<times> sets borel"
    and B: "B \<in> sets (vimage_algebra (space M) (\<lambda>w i. process (W i) t w - process (W i) s w)
      (PiM UNIV (\<lambda>_. borel)))"
  shows "prob (multi_past_cylinder C \<inter> B) = prob (multi_past_cylinder C) * prob B"
proof -
  define us where "us = sorted_list_of_set ((\<lambda>d. fst (snd d)) ` C)"
  have us: "set us = (\<lambda>d. fst (snd d)) ` C" "sorted us" using fin by (simp_all add: us_def)
  let ?l = "0 # (us @ [s,t])"
  let ?n = "Suc (length us)"
  let ?I = "UNIV \<times> {1..<?n + 2}"
  let ?J = "UNIV \<times> {1..?n}"
  let ?K = "UNIV \<times> {Suc ?n}"
  let ?D = "\<lambda>(i, k) w. process (W i) (?l ! k) w - process (W i) (?l ! (k - 1)) w"
  let ?R = "\<lambda>w. restrict (\<lambda>p. ?D p w) ?J"
  let ?S = "\<lambda>w. restrict (\<lambda>p. ?D p w) ?K"
  let ?P = "PiM ?J (\<lambda>_. borel :: real measure)"
  let ?Q = "PiM ?K (\<lambda>_. borel :: real measure)"
  let ?V = "vimage_algebra (space M) ?R ?P"
  let ?U = "vimage_algebra (space M) ?S ?Q"
  have times: "set us \<subseteq> {0..s}" using us C by force
  have grid: "set ?l \<subseteq> {0..}" "sorted ?l" "2 \<le> length ?l"
    using times us st by (auto simp: sorted_append)
  have inc: "indep_vars (\<lambda>_. borel) ?D ?I"
    using joint_indep_increments[OF grid] by simp
  have grouped: "indep_var ?P ?R ?Q ?S"
    by (rule indep_var_restrict[OF inc]) auto
  have independent: "indep_set (sets ?V) (sets ?U)"
    using grouped unfolding indep_var_eq sets_vimage_algebra by blast
  have R: "?R \<in> measurable M ?P" and S: "?S \<in> measurable M ?Q"
    using grouped unfolding indep_var_eq by blast+
  have Sv: "?S \<in> measurable ?U ?Q"
    by (rule measurable_vimage_algebra1) (use measurable_space[OF S] in auto)
  have ev: "(\<lambda>h i. h (i, Suc ?n)) \<in> measurable ?Q (PiM UNIV (\<lambda>_. borel :: real measure))"
    by (rule measurable_PiM_single') (auto intro: measurable_component_singleton)
  have dv: "(\<lambda>w i. process (W i) t w - process (W i) s w) \<in> measurable ?U (PiM UNIV (\<lambda>_. borel))"
    using measurable_compose[OF Sv ev] by (simp add: restrict_def nth_append)
  have Bu: "B \<in> sets ?U"
    using B measurable_sets[OF dv]
    by (subst (asm) sets_vimage_algebra2) (auto simp: space_vimage_algebra space_PiM)
  have Rv: "?R \<in> measurable ?V ?P"
    by (rule measurable_vimage_algebra1) (use measurable_space[OF R] in auto)
  have d: "?D p \<in> borel_measurable ?V" if p: "p \<in> ?J" for p
    using measurable_compose[OF Rv measurable_component_singleton[OF p, where M="\<lambda>_. borel :: real measure"]]
    by (simp only: restrict_apply p if_True)
  have recover: "(\<lambda>w. process (W i) u w - process (W i) 0 w) \<in> borel_measurable ?V"
    if u: "u \<in> set us" for i u
  proof -
    obtain j where j: "j < length us" "us ! j = u" using u by (auto simp: in_set_conv_nth)
    have tel: "(\<Sum>k\<in>{1..Suc j}. ?D (i, k) w) = process (W i) u w - process (W i) 0 w" for w
      using sum_telescope''[of 0 "Suc j" "\<lambda>k. process (W i) (?l!k) w"] by (simp add: j nth_append)
    show ?thesis unfolding tel[symmetric] by (intro borel_measurable_sum d) (use j in auto)
  qed
  let ?A = "{w \<in> space M. \<forall>d\<in>C.
    process (W (fst d)) (fst (snd d)) w - process (W (fst d)) 0 w \<in> snd (snd d)}"
  have "{w \<in> space ?V. \<forall>d\<in>C.
      process (W (fst d)) (fst (snd d)) w - process (W (fst d)) 0 w \<in> snd (snd d)} \<in> sets ?V"
    by (intro sets.sets_Collect_finite_All fin measurable_sets_Collect[OF recover]) (use C us in auto)
  hence Av: "?A \<in> sets ?V" by (simp only: space_vimage_algebra)
  have facts: "?A \<in> events" "B \<in> events" "prob (?A \<inter> B) = prob ?A * prob B"
    using independent Av Bu unfolding indep_sets2_eq by blast+
  have sets: "multi_past_cylinder C \<in> events" by (rule multi_past_cylinder_measurable[OF fin C])
  have ae: "AE w in M. (w \<in> multi_past_cylinder C) = (w \<in> ?A)"
    using init_0_all by eventually_elim simp
  have eq: "prob (multi_past_cylinder C \<inter> B) = prob (?A \<inter> B)"
    by (rule measure_eq_AE) (use ae facts sets in \<open>auto elim!: eventually_mono\<close>)
  show ?thesis using eq measure_eq_AE[OF ae sets facts(1)] facts(3) by simp
qed

subsection \<open>The joint natural filtration\<close>

lemma multi_natural_coordinate_measurable:
  assumes u: "u \<in> {0..t}"
  shows "process (W i) u \<in> borel_measurable (multi_natural_filtration M W t)"
proof (rule measurableI)
  fix A assume A: "A \<in> sets (borel :: real measure)"
  show "process (W i) u -` A \<inter> space (multi_natural_filtration M W t) \<in> sets (multi_natural_filtration M W t)"
    unfolding space_multi_natural_filtration sets_multi_natural_filtration
    by (rule sigma_sets.Basic) (use u A in blast)
qed simp

lemma multi_natural_joint_future:
  assumes st: "0 \<le> s" "s \<le> t"
  shows "indep_set (sets (multi_natural_filtration M W s))
    (sets (vimage_algebra (space M) (\<lambda>w i. process (W i) t w - process (W i) s w) (PiM UNIV (\<lambda>_. borel))))"
proof -
  let ?G = "vimage_algebra (space M) (\<lambda>w i. process (W i) t w - process (W i) s w) (PiM UNIV (\<lambda>_. borel))"
  let ?C = "{multi_past_cylinder C |C. finite C \<and> C \<subseteq> UNIV \<times> {0..s} \<times> sets borel}"
  have stable: "Int_stable ?C"
  proof (rule Int_stableI)
    fix a b assume "a \<in> ?C" "b \<in> ?C"
    then obtain A B where ab: "a = multi_past_cylinder A" "b = multi_past_cylinder B"
      "finite A" "finite B" "A \<subseteq> UNIV \<times> {0..s} \<times> sets borel" "B \<subseteq> UNIV \<times> {0..s} \<times> sets borel" by blast
    show "a \<inter> b \<in> ?C" using ab by (intro CollectI exI[where x="A \<union> B"]) auto
  qed
  have generated: "sets (multi_natural_filtration M W s) \<subseteq> sigma_sets (space M) ?C"
  proof (unfold sets_multi_natural_filtration, rule sigma_sets_subseteq, clarify)
    fix i u and A :: "real set" assume "u \<in> {0..s}" "A \<in> sets borel"
    thus "\<exists>C. process (W i) u -` A \<inter> space M = multi_past_cylinder C \<and> finite C \<and>
        C \<subseteq> UNIV \<times> {0..s} \<times> sets borel"
      by (intro exI[where x="{(i, u, A)}"]) auto
  qed
  have d: "(\<lambda>w i. process (W i) t w - process (W i) s w) \<in> measurable M (PiM UNIV (\<lambda>_. borel))"
    by (rule measurable_PiM_single') auto
  have gm: "sets ?G \<subseteq> sets M" using measurable_sets[OF d]
    by (subst sets_vimage_algebra2) (auto simp: space_PiM)
  have cylinder_indep: "indep_set ?C (sets ?G)"
    unfolding indep_sets2_eq using gm multi_past_cylinder_increment[OF st] multi_past_cylinder_measurable
    by blast
  have closed: "indep_set (sigma_sets (space M) ?C) (sigma_sets (space M) (sets ?G))"
    by (rule indep_set_sigma_sets[OF cylinder_indep stable]) (rule Int_stableI, rule sets.Int)
  show ?thesis using closed unfolding indep_set_def
    by (rule indep_sets_mono_sets) (auto split: bool.split intro: subsetD[OF generated])
qed

lemma multi_natural_component:
  "relative_brownian_motion (W i) (multi_natural_filtration M W)"
proof (intro relative_brownian_motion.intro component relative_brownian_motion_axioms.intro)
  show "filtered_probability_space (proc_source (W i)) (multi_natural_filtration M W)"
    unfolding source by (rule multi_natural_filtered)
  show "adapted (multi_natural_filtration M W) (process (W i)) borel"
    unfolding adapted_def adapted_on_def by (auto intro: multi_natural_coordinate_measurable)
  fix s t :: real assume st: "0 \<le> s" "s \<le> t"
  let ?D = "\<lambda>w. process (W i) t w - process (W i) s w"
  let ?V = "vimage_algebra (space M) (\<lambda>w k. process (W k) t w - process (W k) s w) (PiM UNIV (\<lambda>_::'i. borel))"
  have vsub: "sets (vimage_algebra (space M) ?D borel) \<subseteq> sets ?V"
  proof -
    have [measurable]: "(\<lambda>w k. process (W k) t w - process (W k) s w) \<in> measurable ?V (PiM UNIV (\<lambda>_::'i. borel))"
      by (rule measurable_vimage_algebra1) (simp add: space_PiM)
    have m: "?D \<in> borel_measurable ?V"
    proof -
      have "(\<lambda>w. (\<lambda>v. v i) ((\<lambda>w k. process (W k) t w - process (W k) s w) w)) \<in> borel_measurable ?V"
        by measurable
      then show ?thesis by simp
    qed
    show ?thesis using measurable_sets[OF m]
      by (subst (asm) space_vimage_algebra, subst sets_vimage_algebra2) auto
  qed
  have "indep_set (sets (multi_natural_filtration M W s)) (sets (vimage_algebra (space M) ?D borel))"
    using multi_natural_joint_future[OF st] unfolding indep_set_def
    by (rule indep_sets_mono_sets) (auto split: bool.split intro: subsetD[OF vsub])
  then show "prob_space.indep_set (proc_source (W i)) (sets (multi_natural_filtration M W s))
      (sets (vimage_algebra (space (proc_source (W i))) ?D borel))"
    by (simp only: source)
qed

lemma multi_natural_indep_components:
  assumes st: "0 \<le> s" "s \<le> t"
  shows "indep_vars (\<lambda>_. borel) (\<lambda>i w. process (W i) t w - process (W i) s w) UNIV"
proof -
  have e: "UNIV \<times> {1..<length [s, t]} = (\<lambda>i. (i, 1::nat)) ` UNIV" by auto
  have "indep_vars (\<lambda>_. borel)
      (\<lambda>(i, k) w. process (W i) ([s, t] ! k) w - process (W i) ([s, t] ! (k - 1)) w) ((\<lambda>i. (i, 1::nat)) ` UNIV)"
    using joint_indep_increments[of "[s, t]", unfolded e] st by simp
  from indep_vars_reindex[OF this] show ?thesis by (simp add: inj_on_def)
qed

end

sublocale multi_borel_brownian_motion \<subseteq> multi_natural:
  relative_multi_brownian M "multi_natural_filtration M W" W
  by (intro relative_multi_brownian.intro multi_natural_filtered relative_multi_brownian_axioms.intro
      source multi_natural_component multi_natural_joint_future multi_natural_indep_components)

section \<open>The simple Markov property of the multidimensional Wiener shift\<close>

interpretation multi_wiener_mbm: multi_borel_brownian_motion multi_wiener
  "multi_wiener_process :: 'i::finite \<Rightarrow> (real, 'i \<Rightarrow> real \<Rightarrow> real, real) stochastic_process"
proof (intro multi_borel_brownian_motion.intro multi_borel_brownian_motion_axioms.intro prob_space_multi_wiener)
  show "proc_source (multi_wiener_process i) = multi_wiener" for i :: 'i
    by (rule multi_wiener_process_source)
  show "borel_brownian_motion (multi_wiener_process i)" for i :: 'i
    by (intro borel_brownian_motion.intro multi_wiener_brownian_motion borel_brownian_motion_axioms.intro)
      (simp add: multi_wiener_process_target)
  fix l :: "real list"
  assume l: "set l \<subseteq> {0..}" "sorted l" "2 \<le> length l"
  have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by auto
  show "prob_space.indep_vars multi_wiener (\<lambda>_. borel)
      (\<lambda>(i :: 'i, k) w. process (multi_wiener_process i) (l ! k) w - process (multi_wiener_process i) (l ! (k - 1)) w)
      (UNIV \<times> {1..<length l})"
    using multi_wiener_indep_increments[OF l]
    by (rule prob_space.indep_vars_cong[OF prob_space_multi_wiener, THEN iffD1, OF refl _ refl, rotated])
      (auto simp: multi_wiener_process_apply l0)
qed

abbreviation multi_wiener_past :: "real \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener_past \<equiv> multi_natural_filtration multi_wiener multi_wiener_process"

abbreviation multi_wiener_future :: "real \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> real) measure" where
  "multi_wiener_future s \<equiv> sigma multi_wiener_paths (multi_wiener_mbm.multi_natural.multi_future_cylinders s)"

lemma multi_future_cylinders_paths:
  "multi_wiener_mbm.multi_natural.multi_future_cylinders s \<subseteq> Pow (multi_wiener_paths :: ('i::finite \<Rightarrow> real \<Rightarrow> real) set)"
  by (auto simp: multi_wiener_mbm.multi_natural.multi_future_cylinders_def
      multi_wiener_mbm.multi_natural.multi_future_cylinder_def space_multi_wiener)

lemma space_multi_wiener_future:
  "space (multi_wiener_future s :: ('i::finite \<Rightarrow> real \<Rightarrow> real) measure) = multi_wiener_paths"
  using multi_future_cylinders_paths by (simp add: space_measure_of_conv)

lemma sets_multi_wiener_future:
  "sets (multi_wiener_future s :: ('i::finite \<Rightarrow> real \<Rightarrow> real) measure) =
    sigma_sets multi_wiener_paths (multi_wiener_mbm.multi_natural.multi_future_cylinders s)"
  by (rule sets_measure_of[OF multi_future_cylinders_paths])

lemma multi_wiener_shift_future_measurable:
  assumes s: "0 \<le> s"
  shows "multi_wiener_shift s \<in> (multi_wiener_future s :: ('i::finite \<Rightarrow> real \<Rightarrow> real) measure) \<rightarrow>\<^sub>M multi_wiener_space"
proof (rule measurable_multi_wiener_spaceI)
  fix i :: 'i
  show "(\<lambda>w. multi_wiener_shift s w i) \<in> multi_wiener_future s \<rightarrow>\<^sub>M wiener_space"
  proof (rule measurable_wiener_spaceI)
    fix t :: real assume t: "0 \<le> t"
    show "(\<lambda>w. multi_wiener_shift s w i t) \<in> borel_measurable (multi_wiener_future s)"
    proof (rule measurableI)
      fix B :: "real set" assume B: "B \<in> sets borel"
      have "(\<lambda>w. multi_wiener_shift s w i t) -` B \<inter> space (multi_wiener_future s) =
          multi_wiener_mbm.multi_natural.multi_future_cylinder s {(i, s + t, B)}"
        using s t by (auto simp: space_multi_wiener_future multi_wiener_mbm.multi_natural.multi_future_cylinder_def
            space_multi_wiener multi_wiener_process_apply multi_wiener_shift_apply)
      also have "\<dots> \<in> sets (multi_wiener_future s)"
        unfolding sets_multi_wiener_future
        by (rule sigma_sets.Basic)
          (use t B in \<open>auto simp: multi_wiener_mbm.multi_natural.multi_future_cylinders_def\<close>)
      finally show "(\<lambda>w. multi_wiener_shift s w i t) -` B \<inter> space (multi_wiener_future s)
          \<in> sets (multi_wiener_future s)" .
    qed simp
  next
    fix w assume "w \<in> space (multi_wiener_future s :: ('i \<Rightarrow> real \<Rightarrow> real) measure)"
    then have "multi_wiener_shift s w \<in> multi_wiener_paths"
      by (simp only: space_multi_wiener_future multi_wiener_shift_paths)
    then show "multi_wiener_shift s w i \<in> wiener_paths" by (simp add: multi_wiener_paths_def)
  qed
qed

theorem multi_wiener_future_indep_past:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set multi_wiener (sets (multi_wiener_past s))
    (sets (multi_wiener_future s :: ('i::finite \<Rightarrow> real \<Rightarrow> real) measure))"
  using multi_wiener_mbm.multi_natural.multi_future_indep_past[OF s]
  by (simp add: sets_multi_wiener_future space_multi_wiener)

theorem multi_wiener_shift_indep_past:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set multi_wiener (sets (multi_wiener_past s))
    (sets (vimage_algebra multi_wiener_paths (multi_wiener_shift s)
      (multi_wiener_space :: ('i::finite \<Rightarrow> real \<Rightarrow> real) measure)))"
proof -
  have sub: "sets (vimage_algebra multi_wiener_paths (multi_wiener_shift s) multi_wiener_space)
      \<subseteq> sets (multi_wiener_future s :: ('i \<Rightarrow> real \<Rightarrow> real) measure)"
  proof -
    have "{multi_wiener_shift s -` A \<inter> multi_wiener_paths |A. A \<in> sets multi_wiener_space}
        \<subseteq> sets (multi_wiener_future s :: ('i \<Rightarrow> real \<Rightarrow> real) measure)"
      using measurable_sets[OF multi_wiener_shift_future_measurable[OF s]]
      by (auto simp: space_multi_wiener_future)
    then show ?thesis unfolding sets_vimage_algebra
      using sigma_sets_le_sets_iff[of "multi_wiener_future s :: ('i \<Rightarrow> real \<Rightarrow> real) measure"]
      by (simp add: space_multi_wiener_future)
  qed
  show ?thesis unfolding prob_space.indep_set_def[OF prob_space_multi_wiener]
    by (rule prob_space.indep_sets_mono_sets[OF prob_space_multi_wiener
          multi_wiener_future_indep_past[OF s, unfolded prob_space.indep_set_def[OF prob_space_multi_wiener]]])
      (use sub in \<open>auto split: bool.split\<close>)
qed

type_synonym 'i multi_fresh = "('i \<Rightarrow> real \<Rightarrow> real) \<times> (nat \<Rightarrow> real)"

section \<open>The multidimensional fresh model\<close>

definition multi_fresh_model :: "'i::finite multi_fresh measure" where
  "multi_fresh_model = multi_wiener \<Otimes>\<^sub>M unif_stream"

lemma prob_space_multi_fresh_model: "prob_space multi_fresh_model"
proof -
  interpret P1: prob_space multi_wiener by (rule prob_space_multi_wiener)
  interpret P2: prob_space unif_stream by (rule prob_space_unif_stream)
  interpret P: pair_prob_space multi_wiener unif_stream by unfold_locales
  show ?thesis unfolding multi_fresh_model_def by (rule P.prob_space_axioms)
qed

lemma space_multi_fresh_model: "space multi_fresh_model = multi_wiener_paths \<times> UNIV"
  by (simp add: multi_fresh_model_def space_pair_measure space_multi_wiener)

lemma sets_multi_fresh_model [measurable_cong]: "sets multi_fresh_model = sets (multi_wiener_space \<Otimes>\<^sub>M unif_stream)"
  unfolding multi_fresh_model_def by (rule sets_pair_measure_cong) simp_all

lemma fst_multi_fresh_measurable [measurable]: "fst \<in> multi_fresh_model \<rightarrow>\<^sub>M multi_wiener_space"
  by (simp add: measurable_cong_sets[OF sets_multi_fresh_model refl])

lemma snd_multi_fresh_measurable [measurable]: "snd \<in> multi_fresh_model \<rightarrow>\<^sub>M unif_stream"
  by (simp add: measurable_cong_sets[OF sets_multi_fresh_model refl])

lemma distr_multi_fresh_fst: "distr multi_fresh_model multi_wiener_space fst = multi_wiener"
proof -
  have "distr multi_fresh_model multi_wiener_space fst = distr (multi_wiener \<Otimes>\<^sub>M unif_stream) multi_wiener fst"
    by (rule distr_cong) (simp_all add: multi_fresh_model_def)
  also have "\<dots> = multi_wiener" by (rule prob_space.distr_pair_fst[OF prob_space_unif_stream])
  finally show ?thesis .
qed

definition multi_fresh_shift :: "real \<Rightarrow> 'i::finite multi_fresh \<Rightarrow> 'i multi_fresh" where
  "multi_fresh_shift s \<omega> = (multi_wiener_shift s (fst \<omega>), snd \<omega>)"

definition multi_fresh_drop :: "'i::finite multi_fresh \<Rightarrow> 'i multi_fresh" where
  "multi_fresh_drop \<omega> = (fst \<omega>, \<lambda>n. snd \<omega> (Suc n))"

definition multi_fresh_draw :: "'i::finite multi_fresh \<Rightarrow> real" where
  "multi_fresh_draw \<omega> = snd \<omega> 0"

definition multi_fresh_W :: "'i::finite \<Rightarrow> (real, 'i multi_fresh, real) stochastic_process" where
  "multi_fresh_W i = prob_space.process_of multi_fresh_model borel {0..} (\<lambda>t \<omega>. fst \<omega> i t) 0"

lemma
  shows multi_fresh_W_source: "proc_source (multi_fresh_W i) = multi_fresh_model"
    and multi_fresh_W_target: "proc_target (multi_fresh_W i) = borel"
    and multi_fresh_W_index: "proc_index (multi_fresh_W i) = {0..}"
    and multi_fresh_W_process: "process (multi_fresh_W i) t = (if 0 \<le> t then (\<lambda>\<omega>. fst \<omega> i t) else (\<lambda>_. 0))"
proof -
  have m: "\<forall>t\<in>{0..}. (\<lambda>\<omega>. fst \<omega> i t) \<in> multi_fresh_model \<rightarrow>\<^sub>M borel"
  proof
    fix t :: real assume "t \<in> {0..}"
    then have "(\<lambda>w. w i t) \<in> borel_measurable multi_wiener_space" by simp
    from measurable_compose[OF fst_multi_fresh_measurable this] show "(\<lambda>\<omega>. fst \<omega> i t) \<in> multi_fresh_model \<rightarrow>\<^sub>M borel"
      by simp
  qed
  show "proc_source (multi_fresh_W i) = multi_fresh_model" "proc_target (multi_fresh_W i) = borel"
    unfolding multi_fresh_W_def
    by (simp_all add: prob_space.source_process_of[OF prob_space_multi_fresh_model m]
        prob_space.target_process_of[OF prob_space_multi_fresh_model m])
  show "proc_index (multi_fresh_W i) = {0..}"
    unfolding multi_fresh_W_def by (simp add: prob_space.index_process_of[OF prob_space_multi_fresh_model])
  show "process (multi_fresh_W i) t = (if 0 \<le> t then (\<lambda>\<omega>. fst \<omega> i t) else (\<lambda>_. 0))"
    unfolding multi_fresh_W_def by (simp add: prob_space.process_process_of[OF prob_space_multi_fresh_model m])
qed

lemma multi_fresh_W_apply: "0 \<le> t \<Longrightarrow> process (multi_fresh_W i) t \<omega> = fst \<omega> i t"
  by (simp add: multi_fresh_W_process)


lemma multi_fresh_shift_0 [simp]: "multi_fresh_shift 0 \<omega> = \<omega>"
  by (simp add: multi_fresh_shift_def)

lemma multi_fresh_shift_add: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> multi_fresh_shift t (multi_fresh_shift s \<omega>) = multi_fresh_shift (s + t) \<omega>"
  by (simp add: multi_fresh_shift_def multi_wiener_shift_add)

lemma multi_fresh_shift_drop: "multi_fresh_shift t (multi_fresh_drop \<omega>) = multi_fresh_drop (multi_fresh_shift t \<omega>)"
  by (simp add: multi_fresh_shift_def multi_fresh_drop_def)

lemma multi_fresh_draw_shift: "multi_fresh_draw (multi_fresh_shift t \<omega>) = multi_fresh_draw \<omega>"
  by (simp add: multi_fresh_shift_def multi_fresh_draw_def)

lemma multi_fresh_W_drop: "process (multi_fresh_W i) t (multi_fresh_drop \<omega>) = process (multi_fresh_W i) t \<omega>"
  by (simp add: multi_fresh_W_process multi_fresh_drop_def)

lemma multi_fresh_W_shift:
  "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space multi_fresh_model \<Longrightarrow>
    process (multi_fresh_W i) t (multi_fresh_shift s \<omega>) = process (multi_fresh_W i) (s + t) \<omega> - process (multi_fresh_W i) s \<omega>"
  by (auto simp: multi_fresh_W_apply multi_fresh_shift_def space_multi_fresh_model multi_wiener_shift_apply)

lemma multi_fresh_shift_joint_measurable:
  "(\<lambda>p. multi_fresh_shift (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_fresh_model \<rightarrow>\<^sub>M multi_fresh_model"
proof -
  have j: "(\<lambda>p. (fst p, fst (snd p))) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M multi_wiener_space"
    by measurable
  have a: "(\<lambda>p. multi_wiener_shift (fst p) (fst (snd p))) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_fresh_model \<rightarrow>\<^sub>M multi_wiener_space"
    using measurable_comp[OF j measurable_multi_wiener_shift_joint] by (simp add: comp_def)
  have b: "(\<lambda>p. snd (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M multi_fresh_model \<rightarrow>\<^sub>M unif_stream" by measurable
  show ?thesis unfolding multi_fresh_shift_def
    using measurable_Pair[OF a b] by (simp add: measurable_cong_sets[OF refl sets_multi_fresh_model])
qed

lemma multi_fresh_shift_measurable [measurable]: "multi_fresh_shift t \<in> multi_fresh_model \<rightarrow>\<^sub>M multi_fresh_model"
  using measurable_Pair_compose_split[OF multi_fresh_shift_joint_measurable[unfolded split_beta'[symmetric]],
      of "\<lambda>_. t" multi_fresh_model "\<lambda>w. w"]
  by simp

theorem multi_fresh_shift_preserving:
  assumes t: "0 \<le> t"
  shows "distr multi_fresh_model multi_fresh_model (multi_fresh_shift t) = multi_fresh_model"
proof -
  have "multi_wiener \<Otimes>\<^sub>M unif_stream = distr multi_wiener multi_wiener_space (multi_wiener_shift t) \<Otimes>\<^sub>M distr unif_stream unif_stream (\<lambda>u. u)"
    by (simp add: multi_wiener_shift_preserving[OF t])
  also have "\<dots> = distr (multi_wiener \<Otimes>\<^sub>M unif_stream) (multi_wiener_space \<Otimes>\<^sub>M unif_stream) (\<lambda>(x, y). (multi_wiener_shift t x, y))"
    by (rule pair_measure_distr) (simp_all add: prob_space_imp_sigma_finite prob_space_unif_stream)
  also have "\<dots> = distr multi_fresh_model multi_fresh_model (multi_fresh_shift t)"
    by (rule distr_cong) (auto simp: multi_fresh_model_def multi_fresh_shift_def)
  finally show ?thesis unfolding multi_fresh_model_def by (rule sym)
qed

section \<open>The Brownian structure of the multidimensional fresh model\<close>

lemma multi_fresh_component_measurable [measurable]:
  "(\<lambda>\<omega>. fst \<omega> i) \<in> (multi_fresh_model :: 'i::finite multi_fresh measure) \<rightarrow>\<^sub>M wiener_space"
  by (rule measurable_compose[OF fst_multi_fresh_measurable multi_wiener_space_component])

lemma distr_multi_fresh_component:
  "distr (multi_fresh_model :: 'i::finite multi_fresh measure) wiener_space (\<lambda>\<omega>. fst \<omega> i) = wiener"
proof -
  have "distr multi_fresh_model wiener_space (\<lambda>\<omega>. fst \<omega> i) =
      distr (distr multi_fresh_model multi_wiener_space fst) wiener_space (\<lambda>w. w i)"
    by (subst distr_distr) (simp_all add: comp_def)
  also have "\<dots> = wiener" by (simp add: distr_multi_fresh_fst multi_wiener_component_law)
  finally show ?thesis .
qed

theorem multi_fresh_W_component: "borel_brownian_motion (multi_fresh_W (i :: 'i::finite))"
proof (intro borel_brownian_motion.intro brownian_motion.intro borel_brownian_motion_axioms.intro)
  show "proc_index (multi_fresh_W i) = {0..}" by (rule multi_fresh_W_index)
  show "sets (proc_target (multi_fresh_W i)) = sets borel" by (simp add: multi_fresh_W_target)
  show "AE w in proc_source (multi_fresh_W i). process (multi_fresh_W i) 0 w = 0"
    by (rule AE_I2) (auto simp: multi_fresh_W_source multi_fresh_W_apply space_multi_fresh_model
        multi_wiener_paths_def wiener_paths_def)
  show "indep_increments (multi_fresh_W i)"
  proof (rule indep_incrementsI)
    fix l :: "real list"
    assume l: "set l \<subseteq> proc_index (multi_fresh_W i)" "sorted l" "2 \<le> length l"
    have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by (auto simp: multi_fresh_W_index)
    have ne: "{1..<length l} \<noteq> {}" using l(3) by auto
    have ind: "prob_space.indep_vars wiener (\<lambda>_. borel)
        (\<lambda>k v. v (l ! k) - v (l ! (k - 1))) {1..<length l}"
    proof -
      have "prob_space.indep_vars (proc_source wiener_process) (\<lambda>_. proc_target wiener_process)
          (\<lambda>k v. process wiener_process (l ! k) v - process wiener_process (l ! (k - 1)) v) {1..<length l}"
        by (rule indep_incrementsE[OF wiener_bm.indep_increments]) (use l in \<open>auto simp: multi_fresh_W_index wiener_process_index\<close>)
      then show ?thesis unfolding wiener_process_source wiener_process_target
        by (rule prob_space.indep_vars_cong[OF prob_space_wiener, THEN iffD1, OF refl _ refl, rotated])
          (auto simp: wiener_process_apply l0)
    qed
    have "prob_space.indep_vars multi_fresh_model (\<lambda>_. borel) (\<lambda>k x. fst x i (l ! k) - fst x i (l ! (k - 1))) {1..<length l}"
      using ind unfolding distr_multi_fresh_component[of i, symmetric]
      by (subst (asm) indep_vars_distr_iff[OF prob_space_multi_fresh_model multi_fresh_component_measurable _ ne]) simp_all
    then show "prob_space.indep_vars (proc_source (multi_fresh_W i)) (\<lambda>_. proc_target (multi_fresh_W i))
        (\<lambda>k v. process (multi_fresh_W i) (l ! k) v - process (multi_fresh_W i) (l ! (k - 1)) v) {1..<length l}"
      unfolding multi_fresh_W_source multi_fresh_W_target
      by (rule prob_space.indep_vars_cong[OF prob_space_multi_fresh_model, THEN iffD1, OF refl _ refl, rotated])
        (auto simp: multi_fresh_W_apply l0)
  qed
  show "distr (proc_source (multi_fresh_W i)) borel (\<lambda>w. process (multi_fresh_W i) t w - process (multi_fresh_W i) s w) =
      centered_normal (t - s)" if "0 \<le> s" "s \<le> t" for s t
  proof -
    have d: "(\<lambda>w. w t - w s) \<in> wiener_space \<rightarrow>\<^sub>M borel" by measurable
    have "distr multi_fresh_model borel (\<lambda>\<omega>. fst \<omega> i t - fst \<omega> i s) =
        distr (distr multi_fresh_model wiener_space (\<lambda>\<omega>. fst \<omega> i)) borel (\<lambda>w. w t - w s)"
      by (subst distr_distr[OF d multi_fresh_component_measurable]) (simp add: comp_def)
    also have "\<dots> = distr wiener borel (\<lambda>w. w t - w s)" by (simp add: distr_multi_fresh_component)
    also have "\<dots> = distr (proc_source wiener_process) borel
        (\<lambda>w. process wiener_process t w - process wiener_process s w)"
      using that by (simp add: wiener_process_source wiener_process_apply)
    also have "\<dots> = centered_normal (t - s)" by (rule wiener_bm.normal_increments[OF that])
    finally show ?thesis using that by (simp add: multi_fresh_W_source multi_fresh_W_apply)
  qed
  show "AE w in proc_source (multi_fresh_W i). continuous_on {0..} (\<lambda>t. process (multi_fresh_W i) t w)"
  proof (rule AE_I2)
    fix w assume "w \<in> space (proc_source (multi_fresh_W i))"
    then have "continuous_on {0..} (fst w i)"
      by (auto simp: multi_fresh_W_source space_multi_fresh_model multi_wiener_paths_def wiener_paths_def)
    then show "continuous_on {0..} (\<lambda>t. process (multi_fresh_W i) t w)"
      by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: multi_fresh_W_apply)
  qed
qed

theorem multi_fresh_W_multi_borel_brownian_motion:
  "multi_borel_brownian_motion (multi_fresh_model :: 'i::finite multi_fresh measure) multi_fresh_W"
proof (intro multi_borel_brownian_motion.intro multi_borel_brownian_motion_axioms.intro
    prob_space_multi_fresh_model multi_fresh_W_source multi_fresh_W_component)
  fix l :: "real list"
  assume l: "set l \<subseteq> {0..}" "sorted l" "2 \<le> length l"
  have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by auto
  have ind: "prob_space.indep_vars (multi_wiener :: ('i \<Rightarrow> real \<Rightarrow> real) measure) (\<lambda>_. borel)
      (\<lambda>(i, k) w. w i (l ! k) - w i (l ! (k - 1))) (UNIV \<times> {1..<length l})"
  proof -
    have "prob_space.indep_vars multi_wiener (\<lambda>_. borel)
      (\<lambda>(i :: 'i, k) w. process (multi_wiener_process i) (l ! k) w - process (multi_wiener_process i) (l ! (k - 1)) w)
      (UNIV \<times> {1..<length l})"
      using multi_wiener_mbm.joint_indep_increments[OF l] .
    then show ?thesis
      by (rule prob_space.indep_vars_cong[OF prob_space_multi_wiener, THEN iffD1, OF refl _ refl, rotated])
        (auto simp: multi_wiener_process_apply l0)
  qed
  have ne: "UNIV \<times> {1..<length l} \<noteq> ({} :: ('i \<times> nat) set)" using l(3) by auto
  have meas: "\<And>p. p \<in> UNIV \<times> {1..<length l} \<Longrightarrow>
      (case p of (i :: 'i, k) \<Rightarrow> \<lambda>w. w i (l ! k) - w i (l ! (k - 1))) \<in> borel_measurable multi_wiener_space"
    by (auto simp: split_beta') measurable
  have key: "prob_space.indep_vars multi_fresh_model (\<lambda>_. borel)
      (\<lambda>p x. (case p of (i :: 'i, k) \<Rightarrow> \<lambda>w. w i (l ! k) - w i (l ! (k - 1))) (fst x)) (UNIV \<times> {1..<length l})"
    using ind unfolding distr_multi_fresh_fst[symmetric]
    by (subst (asm) indep_vars_distr_iff[OF prob_space_multi_fresh_model fst_multi_fresh_measurable _ ne])
      (use meas in \<open>simp_all add: split_def\<close>)
  have "prob_space.indep_vars multi_fresh_model (\<lambda>_. borel)
      (\<lambda>(i :: 'i, k) \<omega>. fst \<omega> i (l ! k) - fst \<omega> i (l ! (k - 1))) (UNIV \<times> {1..<length l})"
    using key by (simp add: split_def)
  then show "prob_space.indep_vars multi_fresh_model (\<lambda>_. borel)
      (\<lambda>(i :: 'i, k) w. process (multi_fresh_W i) (l ! k) w - process (multi_fresh_W i) (l ! (k - 1)) w)
      (UNIV \<times> {1..<length l})"
    by (rule prob_space.indep_vars_cong[OF prob_space_multi_fresh_model, THEN iffD1, OF refl _ refl, rotated])
      (auto simp: multi_fresh_W_apply l0)
qed

definition multi_fresh_F :: "real \<Rightarrow> 'i::finite multi_fresh measure" where
  "multi_fresh_F = multi_natural_filtration multi_fresh_model multi_fresh_W"

interpretation multi_fresh_mbm: multi_borel_brownian_motion multi_fresh_model
  "multi_fresh_W :: 'i::finite \<Rightarrow> (real, 'i multi_fresh, real) stochastic_process"
  by (rule multi_fresh_W_multi_borel_brownian_motion)

theorem multi_fresh_relative_multi_brownian:
  "relative_multi_brownian (multi_fresh_model :: 'i::finite multi_fresh measure) multi_fresh_F multi_fresh_W"
  unfolding multi_fresh_F_def by (rule multi_fresh_mbm.multi_natural.relative_multi_brownian_axioms)

subsection \<open>The time shift is independent of the past\<close>

theorem multi_fresh_shift_indep_past:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set (multi_fresh_model :: 'i::finite multi_fresh measure) (sets (multi_fresh_F s))
    (sets (vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model))"
proof -
  let ?\<Omega> = "space (multi_fresh_model :: 'i multi_fresh measure)"
  let ?A = "sets (multi_wiener_past s :: ('i \<Rightarrow> real \<Rightarrow> real) measure)"
  let ?Fu = "multi_wiener_future s :: ('i \<Rightarrow> real \<Rightarrow> real) measure"
  let ?B = "sets ?Fu"
  let ?GA = "{a \<times> space unif_stream |a. a \<in> ?A}"
  let ?GB = "{b \<times> e |b e. b \<in> ?B \<and> e \<in> sets unif_stream}"
  have sp: "space (multi_wiener \<Otimes>\<^sub>M unif_stream) = ?\<Omega>" by (simp add: multi_fresh_model_def)
  have stA: "Int_stable ?A" by (auto intro!: Int_stableI sets.Int)
  have stB: "Int_stable ?B" by (auto intro!: Int_stableI sets.Int)
  have ind: "prob_space.indep_set multi_fresh_model (sigma_sets ?\<Omega> ?GA) (sigma_sets ?\<Omega> ?GB)"
    using indep_set_pair_rectangles[OF prob_space_multi_wiener prob_space_unif_stream
        multi_wiener_future_indep_past[OF s] stA stB]
    by (simp add: multi_fresh_model_def)
  text \<open>The natural filtration of the path is generated by rectangles of the past.\<close>
  have past: "sets (multi_fresh_F s) \<subseteq> sigma_sets ?\<Omega> ?GA"
  proof -
    have "sets (multi_fresh_F s) = sigma_sets ?\<Omega> {process (multi_fresh_W i) u -` B \<inter> ?\<Omega> | i u B.
        u \<in> {0..s} \<and> B \<in> sets borel}"
      by (simp add: multi_fresh_F_def sets_multi_natural_filtration multi_fresh_model_def)
    also have "\<dots> \<subseteq> sigma_sets ?\<Omega> ?GA"
    proof -
      have gen: "process (multi_fresh_W i) u -` B \<inter> ?\<Omega> \<in> ?GA"
        if u: "u \<in> {0..s}" and B: "B \<in> sets borel" for i :: 'i and u and B :: "real set"
      proof -
        have h2: "process (multi_fresh_W i) u -` B \<inter> ?\<Omega> =
            (process (multi_wiener_process i) u -` B \<inter> space multi_wiener) \<times> space unif_stream"
          using u by (auto simp: multi_fresh_W_apply multi_wiener_process_apply space_multi_wiener space_multi_fresh_model)
        have h1: "process (multi_wiener_process i) u -` B \<inter> space multi_wiener \<in> ?A"
          using u B unfolding sets_multi_natural_filtration by (intro sigma_sets.Basic) blast
        show ?thesis unfolding h2 using h1 by blast
      qed
      show ?thesis by (rule sigma_sets_mono') (use gen in blast)
    qed
    finally show ?thesis .
  qed
  text \<open>The shift is measurable with respect to the future of the path and the stream.\<close>
  have GB: "?GB \<subseteq> Pow ?\<Omega>"
    using sets.sets_into_space[of _ "?Fu"] by (auto simp: space_multi_wiener_future space_multi_fresh_model)
  let ?N = "sigma ?\<Omega> ?GB"
  have spN: "space ?N = ?\<Omega>" using GB by (simp add: space_measure_of_conv)
  have setsN: "sets ?N = sigma_sets ?\<Omega> ?GB" using GB by (simp add: sets_measure_of_conv)
  have fstN: "fst \<in> ?N \<rightarrow>\<^sub>M ?Fu"
  proof (rule measurableI)
    show "x \<in> space ?N \<Longrightarrow> fst x \<in> space (?Fu)" for x
      unfolding spN by (auto simp: space_multi_wiener_future space_multi_fresh_model)
    fix b assume b: "b \<in> sets (?Fu)"
    have "fst -` b \<inter> space ?N = b \<times> space unif_stream"
      using sets.sets_into_space[OF b] unfolding spN by (auto simp: space_multi_fresh_model space_multi_wiener_future)
    also have "\<dots> \<in> sets ?N" unfolding setsN using b sets.top[of unif_stream] by (intro sigma_sets.Basic) auto
    finally show "fst -` b \<inter> space ?N \<in> sets ?N" .
  qed
  have sndN: "snd \<in> ?N \<rightarrow>\<^sub>M unif_stream"
  proof (rule measurableI)
    fix e assume e: "e \<in> sets unif_stream"
    have top: "multi_wiener_paths \<in> ?B" using sets.top[of "?Fu"] by (simp add: space_multi_wiener_future)
    have "snd -` e \<inter> space ?N = multi_wiener_paths \<times> e" unfolding spN by (auto simp: space_multi_fresh_model)
    also have "\<dots> \<in> sets ?N" unfolding setsN using e top by (intro sigma_sets.Basic) blast
    finally show "snd -` e \<inter> space ?N \<in> sets ?N" .
  qed simp
  have shN: "multi_fresh_shift s \<in> ?N \<rightarrow>\<^sub>M multi_fresh_model"
  proof -
    have a: "(\<lambda>\<omega>. multi_wiener_shift s (fst \<omega>)) \<in> ?N \<rightarrow>\<^sub>M multi_wiener_space"
      using measurable_comp[OF fstN multi_wiener_shift_future_measurable[OF s]] by (simp add: comp_def)
    show ?thesis unfolding multi_fresh_shift_def
      using measurable_Pair[OF a sndN] by (simp add: measurable_cong_sets[OF refl sets_multi_fresh_model])
  qed
  have fut: "sets (vimage_algebra ?\<Omega> (multi_fresh_shift s) multi_fresh_model) \<subseteq> sigma_sets ?\<Omega> ?GB"
  proof -
    have "{multi_fresh_shift s -` A \<inter> ?\<Omega> |A. A \<in> sets multi_fresh_model} \<subseteq> sets ?N"
      using measurable_sets[OF shN] by (auto simp: spN)
    then show ?thesis unfolding sets_vimage_algebra
      using sigma_sets_le_sets_iff[of ?N] by (simp add: spN setsN)
  qed
  show ?thesis unfolding prob_space.indep_set_def[OF prob_space_multi_fresh_model]
    by (rule prob_space.indep_sets_mono_sets[OF prob_space_multi_fresh_model
          ind[unfolded prob_space.indep_set_def[OF prob_space_multi_fresh_model]]])
      (use past fut in \<open>auto split: bool.split\<close>)
qed

subsection \<open>The draws\<close>

lemma multi_fresh_draw_measurable [measurable]: "multi_fresh_draw \<in> borel_measurable multi_fresh_model"
proof -
  have c: "(\<lambda>u. u 0) \<in> unif_stream \<rightarrow>\<^sub>M borel"
    unfolding unif_stream_def
    using measurable_component_singleton[of 0 UNIV "\<lambda>_. unif01"]
    by (simp add: measurable_cong_sets[OF refl sets_uniform_measure])
  show ?thesis unfolding multi_fresh_draw_def using measurable_comp[OF snd_multi_fresh_measurable c] by (simp add: comp_def)
qed

lemma multi_fresh_drop_measurable [measurable]: "multi_fresh_drop \<in> multi_fresh_model \<rightarrow>\<^sub>M multi_fresh_model"
proof -
  have b: "(\<lambda>\<omega>. \<lambda>n. snd \<omega> (Suc n)) \<in> multi_fresh_model \<rightarrow>\<^sub>M unif_stream"
    using measurable_comp[OF snd_multi_fresh_measurable unif_stream_tl_measurable] by (simp add: comp_def)
  show ?thesis unfolding multi_fresh_drop_def
    using measurable_Pair[OF fst_multi_fresh_measurable b] by (simp add: measurable_cong_sets[OF refl sets_multi_fresh_model])
qed

text \<open>The current draw and the remaining outcome are independent; the draw is
  uniform and the remaining outcome has the law of the whole.\<close>

theorem multi_fresh_draw_drop_law:
  "distr multi_fresh_model (borel \<Otimes>\<^sub>M multi_fresh_model) (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) = unif01 \<Otimes>\<^sub>M multi_fresh_model"
proof (rule pair_measure_eqI[symmetric])
  have sfU: "sigma_finite_measure unif_stream" by (rule prob_space_imp_sigma_finite[OF prob_space_unif_stream])
  show "sigma_finite_measure unif01" by (rule prob_space_imp_sigma_finite[OF prob_space_unif01])
  show "sigma_finite_measure multi_fresh_model" by (rule prob_space_imp_sigma_finite[OF prob_space_multi_fresh_model])
  show "sets (unif01 \<Otimes>\<^sub>M multi_fresh_model) = sets (distr multi_fresh_model (borel \<Otimes>\<^sub>M multi_fresh_model) (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)))"
    by (simp add: sets_pair_measure_cong[OF sets_uniform_measure refl])
  fix A C assume A: "A \<in> sets unif01" and C: "C \<in> sets multi_fresh_model"
  have Ab: "A \<in> sets borel" using A by simp
  have Cp: "C \<in> sets (multi_wiener \<Otimes>\<^sub>M unif_stream)" using C by (simp only: multi_fresh_model_def)
  have m: "(\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) \<in> multi_fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M multi_fresh_model" by measurable
  have AC: "A \<times> C \<in> sets (borel \<Otimes>\<^sub>M multi_fresh_model)" using Ab C by (rule pair_measureI)
  let ?R = "(\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) -` (A \<times> C) \<inter> space multi_fresh_model"
  have R: "?R \<in> sets (multi_wiener \<Otimes>\<^sub>M unif_stream)"
    using measurable_sets[OF m AC] by (simp only: multi_fresh_model_def)
  have it: "(\<lambda>(x, v). case_nat x v) \<in> unif01 \<Otimes>\<^sub>M unif_stream \<rightarrow>\<^sub>M unif_stream"
  proof -
    have "(\<lambda>p. case_nat (fst p) (snd p)) \<in> unif01 \<Otimes>\<^sub>M unif_stream \<rightarrow>\<^sub>M unif_stream"
      unfolding unif_stream_def by (rule measurable_case_nat') simp_all
    then show ?thesis unfolding split_beta' .
  qed
  have Cw: "Pair w -` C \<in> sets unif_stream" for w by (rule sets_Pair1[OF Cp])
  have sec: "emeasure unif_stream (Pair w -` ?R) = emeasure unif01 A * emeasure unif_stream (Pair w -` C)"
    if w: "w \<in> space multi_wiener" for w
  proof -
    have Rw: "Pair w -` ?R \<in> sets unif_stream" by (rule sets_Pair1[OF R])
    have "emeasure unif_stream (Pair w -` ?R) =
        emeasure (distr (unif01 \<Otimes>\<^sub>M unif_stream) unif_stream (\<lambda>(x, v). case_nat x v)) (Pair w -` ?R)"
      by (simp add: unif_stream_iter)
    also have "\<dots> = emeasure (unif01 \<Otimes>\<^sub>M unif_stream) ((\<lambda>(x, v). case_nat x v) -` Pair w -` ?R \<inter> space (unif01 \<Otimes>\<^sub>M unif_stream))"
      by (rule emeasure_distr[OF it Rw])
    also have "(\<lambda>(x, v). case_nat x v) -` Pair w -` ?R \<inter> space (unif01 \<Otimes>\<^sub>M unif_stream) = A \<times> Pair w -` C"
      using w by (auto simp: space_pair_measure space_multi_fresh_model space_multi_wiener multi_fresh_draw_def multi_fresh_drop_def)
    also have "emeasure (unif01 \<Otimes>\<^sub>M unif_stream) (A \<times> Pair w -` C) = emeasure unif01 A * emeasure unif_stream (Pair w -` C)"
      by (rule sigma_finite_measure.emeasure_pair_measure_Times[OF sfU A Cw])
    finally show ?thesis .
  qed
  have "emeasure (distr multi_fresh_model (borel \<Otimes>\<^sub>M multi_fresh_model) (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>))) (A \<times> C) =
      emeasure (multi_wiener \<Otimes>\<^sub>M unif_stream) ?R"
    using emeasure_distr[OF m AC] by (simp add: multi_fresh_model_def)
  also have "\<dots> = (\<integral>\<^sup>+ w. emeasure unif_stream (Pair w -` ?R) \<partial>multi_wiener)"
    by (rule sigma_finite_measure.emeasure_pair_measure_alt[OF sfU R])
  also have "\<dots> = (\<integral>\<^sup>+ w. emeasure unif01 A * emeasure unif_stream (Pair w -` C) \<partial>multi_wiener)"
    by (rule nn_integral_cong, rule sec)
  also have "\<dots> = emeasure unif01 A * (\<integral>\<^sup>+ w. emeasure unif_stream (Pair w -` C) \<partial>multi_wiener)"
    by (rule nn_integral_cmult[OF sigma_finite_measure.measurable_emeasure_Pair[OF sfU Cp]])
  also have "\<dots> = emeasure unif01 A * emeasure multi_fresh_model C"
    by (simp add: sigma_finite_measure.emeasure_pair_measure_alt[OF sfU Cp] multi_fresh_model_def)
  finally show "emeasure unif01 A * emeasure multi_fresh_model C =
      emeasure (distr multi_fresh_model (borel \<Otimes>\<^sub>M multi_fresh_model) (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>))) (A \<times> C)" ..
qed

corollary multi_fresh_draw_uniform: "distr (multi_fresh_model :: 'i::finite multi_fresh measure) borel multi_fresh_draw = unif01"
proof -
  have m: "(\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) \<in> (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)" by measurable
  have "distr (multi_fresh_model :: 'i multi_fresh measure) borel multi_fresh_draw =
      distr (distr (multi_fresh_model :: 'i multi_fresh measure) (borel \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)) (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>))) borel fst"
    by (subst distr_distr[OF _ m]) (simp_all add: comp_def)
  also have "\<dots> = distr (unif01 \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)) unif01 fst"
    unfolding multi_fresh_draw_drop_law by (rule distr_cong) simp_all
  also have "\<dots> = unif01" by (rule prob_space.distr_pair_fst[OF prob_space_multi_fresh_model])
  finally show ?thesis .
qed

corollary multi_fresh_drop_preserving: "distr (multi_fresh_model :: 'i::finite multi_fresh measure) (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_drop = (multi_fresh_model :: 'i multi_fresh measure)"
proof -
  have m: "(\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) \<in> (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)" by measurable
  have "distr (multi_fresh_model :: 'i multi_fresh measure) (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_drop =
      distr (distr (multi_fresh_model :: 'i multi_fresh measure) (borel \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)) (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>))) (multi_fresh_model :: 'i multi_fresh measure) snd"
    by (subst distr_distr[OF _ m]) (simp_all add: comp_def)
  also have "\<dots> = distr (unif01 \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)) (multi_fresh_model :: 'i multi_fresh measure) snd"
    unfolding multi_fresh_draw_drop_law ..
  also have "\<dots> = (multi_fresh_model :: 'i multi_fresh measure)"
    by (rule distr_pair_snd_prob[OF prob_space_unif01 prob_space_imp_sigma_finite[OF prob_space_multi_fresh_model]])
  finally show ?thesis .
qed

corollary multi_fresh_draw_indep_drop:
  "prob_space.indep_set (multi_fresh_model :: 'i::finite multi_fresh measure) (sets (vimage_algebra (space (multi_fresh_model :: 'i multi_fresh measure)) multi_fresh_draw borel))
     (sets (vimage_algebra (space (multi_fresh_model :: 'i multi_fresh measure)) multi_fresh_drop (multi_fresh_model :: 'i multi_fresh measure)))"
proof -
  have m: "(\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) \<in> (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)" by measurable
  have dm: "multi_fresh_draw \<in> space (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow> space borel" and pm: "multi_fresh_drop \<in> space (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow> space (multi_fresh_model :: 'i multi_fresh measure)"
    using measurable_space[OF multi_fresh_drop_measurable] by auto
  have sfF: "sigma_finite_measure (multi_fresh_model :: 'i multi_fresh measure)" by (rule prob_space_imp_sigma_finite[OF prob_space_multi_fresh_model])
  show ?thesis unfolding multi_fresh_mbm.indep_sets2_eq sets_vimage_algebra2[OF dm] sets_vimage_algebra2[OF pm]
  proof (intro conjI ballI)
    show "{multi_fresh_draw -` A \<inter> space (multi_fresh_model :: 'i multi_fresh measure) |A. A \<in> sets borel} \<subseteq> multi_fresh_mbm.events"
      using measurable_sets[OF multi_fresh_draw_measurable] by auto
    show "{multi_fresh_drop -` A \<inter> space (multi_fresh_model :: 'i multi_fresh measure) |A. A \<in> sets (multi_fresh_model :: 'i multi_fresh measure)} \<subseteq> multi_fresh_mbm.events"
      using measurable_sets[OF multi_fresh_drop_measurable] by auto
    fix a b assume a: "a \<in> {multi_fresh_draw -` A \<inter> space (multi_fresh_model :: 'i multi_fresh measure) |A. A \<in> sets borel}"
      and b: "b \<in> {multi_fresh_drop -` A \<inter> space (multi_fresh_model :: 'i multi_fresh measure) |A. A \<in> sets (multi_fresh_model :: 'i multi_fresh measure)}"
    then obtain A C where ab: "a = multi_fresh_draw -` A \<inter> space (multi_fresh_model :: 'i multi_fresh measure)" "b = multi_fresh_drop -` C \<inter> space (multi_fresh_model :: 'i multi_fresh measure)"
      and A: "A \<in> sets borel" and C: "C \<in> sets (multi_fresh_model :: 'i multi_fresh measure)" by auto
    have AC: "A \<times> C \<in> sets (borel \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure))" using A C by (rule pair_measureI)
    have "a \<inter> b = (\<lambda>\<omega>. (multi_fresh_draw \<omega>, multi_fresh_drop \<omega>)) -` (A \<times> C) \<inter> space (multi_fresh_model :: 'i multi_fresh measure)" using ab by auto
    then have "multi_fresh_mbm.prob (a \<inter> b) = measure (unif01 \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)) (A \<times> C)"
      using measure_distr[OF m AC] by (simp add: multi_fresh_draw_drop_law)
    also have "\<dots> = measure unif01 A * measure (multi_fresh_model :: 'i multi_fresh measure) C"
      using sigma_finite_measure.emeasure_pair_measure_Times[OF sfF, of A unif01 C] A C
      by (simp add: measure_def enn2real_mult)
    also have "measure unif01 A = multi_fresh_mbm.prob a"
      using measure_distr[OF multi_fresh_draw_measurable A] ab by (simp add: multi_fresh_draw_uniform)
    also have "measure (multi_fresh_model :: 'i multi_fresh measure) C = multi_fresh_mbm.prob b"
      using measure_distr[OF multi_fresh_drop_measurable C] ab by (simp add: multi_fresh_drop_preserving)
    finally show "multi_fresh_mbm.prob (a \<inter> b) = multi_fresh_mbm.prob a * multi_fresh_mbm.prob b" .
  qed
qed

subsection \<open>The events of the model are generated by evaluations and draws\<close>

lemma multi_fresh_model_generated:
  "\<exists>\<F> :: ('i::finite multi_fresh \<Rightarrow> real) set. (\<forall>f\<in>\<F>. f \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)) \<and>
     sets (multi_fresh_model :: 'i multi_fresh measure) \<subseteq> sigma_sets (space (multi_fresh_model :: 'i multi_fresh measure))
       {f -` V \<inter> space (multi_fresh_model :: 'i multi_fresh measure) | f V. f \<in> \<F> \<and> V \<in> sets borel} \<and>
     (\<forall>f\<in>\<F>. \<forall>\<omega>\<in>space (multi_fresh_model :: 'i multi_fresh measure). \<forall>t\<ge>0.
       continuous (at_right t) (\<lambda>s. f (multi_fresh_shift s \<omega>)))"
proof -
  define \<F> :: "('i multi_fresh \<Rightarrow> real) set"
    where "\<F> = (\<lambda>(i, t) \<omega>. fst \<omega> i t) ` (UNIV \<times> {0..}) \<union> range (\<lambda>n \<omega>. snd \<omega> n)"
  let ?\<Omega> = "space (multi_fresh_model :: 'i multi_fresh measure)"
  let ?G = "{f -` V \<inter> ?\<Omega> | f V. f \<in> \<F> \<and> V \<in> sets (borel :: real measure)}"
  have sets_unif01: "sets unif01 = sets (borel :: real measure)" by simp
  have fstc: "(\<lambda>\<omega>. fst \<omega> i t) \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)" if "0 \<le> t" for i t
    using measurable_compose[OF fst_multi_fresh_measurable multi_wiener_space_coordinate[of i t]] by blast
  have sndc: "(\<lambda>\<omega>. snd \<omega> n) \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)" for n
  proof -
    have "(\<lambda>u. u n) \<in> unif_stream \<rightarrow>\<^sub>M unif01"
      unfolding unif_stream_def by (rule measurable_component_singleton) simp
    then have "(\<lambda>u. u n) \<in> borel_measurable unif_stream"
      by (simp add: measurable_cong_sets[OF refl sets_unif01])
    then show ?thesis using measurable_compose[OF snd_multi_fresh_measurable] by blast
  qed
  have meas: "f \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)" if "f \<in> \<F>" for f
    using that fstc sndc unfolding \<F>_def by auto
  have gen: "sets (multi_fresh_model :: 'i multi_fresh measure) \<subseteq> sigma_sets ?\<Omega> ?G"
  proof -
    let ?N = "sigma ?\<Omega> ?G"
    have Gsp: "?G \<subseteq> Pow ?\<Omega>" by auto
    have spN: "space ?N = ?\<Omega>" using Gsp by (simp add: space_measure_of_conv)
    have setsN: "sets ?N = sigma_sets ?\<Omega> ?G" using Gsp by (simp add: sets_measure_of_conv)
    have genm: "f \<in> borel_measurable ?N" if f: "f \<in> \<F>" for f
    proof (rule measurableI)
      fix V :: "real set" assume V: "V \<in> sets borel"
      have "f -` V \<inter> ?\<Omega> \<in> ?G" using f V by blast
      then show "f -` V \<inter> space ?N \<in> sets ?N" unfolding spN setsN by blast
    qed simp
    have fstN: "fst \<in> ?N \<rightarrow>\<^sub>M multi_wiener_space"
    proof (rule measurable_multi_wiener_spaceI)
      fix i :: 'i
      show "(\<lambda>x. fst x i) \<in> ?N \<rightarrow>\<^sub>M wiener_space"
      proof (rule measurable_wiener_spaceI)
        fix t :: real assume "0 \<le> t"
        then show "(\<lambda>x. fst x i t) \<in> borel_measurable ?N" by (intro genm) (auto simp: \<F>_def)
      next
        fix x assume x: "x \<in> space ?N"
        have "x \<in> ?\<Omega>" using x unfolding spN .
        then show "fst x i \<in> wiener_paths" by (auto simp: space_multi_fresh_model multi_wiener_paths_def)
      qed
    qed
    have sndN: "snd \<in> ?N \<rightarrow>\<^sub>M unif_stream"
      unfolding unif_stream_def
    proof (rule measurable_PiM_single')
      fix n :: nat assume "n \<in> UNIV"
      have "(\<lambda>x. snd x n) \<in> borel_measurable ?N" by (intro genm) (auto simp: \<F>_def)
      then show "(\<lambda>x. snd x n) \<in> ?N \<rightarrow>\<^sub>M unif01"
        by (simp add: measurable_cong_sets[OF refl sets_unif01])
    qed (auto simp: PiE_def)
    have "(\<lambda>x. (fst x, snd x)) \<in> ?N \<rightarrow>\<^sub>M multi_wiener_space \<Otimes>\<^sub>M unif_stream"
      by (rule measurable_Pair[OF fstN sndN])
    then have idm: "(\<lambda>x. x) \<in> ?N \<rightarrow>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure)"
      by (simp add: measurable_cong_sets[OF refl sets_multi_fresh_model])
    show ?thesis
    proof
      fix X assume X: "X \<in> sets (multi_fresh_model :: 'i multi_fresh measure)"
      have "X \<subseteq> ?\<Omega>" using sets.sets_into_space[OF X] .
      then have "X = (\<lambda>x. x) -` X \<inter> space ?N" unfolding spN by auto
      also have "\<dots> \<in> sets ?N" by (rule measurable_sets[OF idm X])
      finally show "X \<in> sigma_sets ?\<Omega> ?G" unfolding setsN .
    qed
  qed
  have rc: "continuous (at_right t) (\<lambda>s. f (multi_fresh_shift s \<omega>))"
    if f: "f \<in> \<F>" and w: "\<omega> \<in> ?\<Omega>" and t: "0 \<le> t" for f \<omega> t
  proof -
    { fix t0 :: real and i :: 'i assume t0: "0 \<le> t0"
      have wp: "fst \<omega> i \<in> wiener_paths" using w by (auto simp: space_multi_fresh_model multi_wiener_paths_def)
      then have wc: "continuous_on {0..} (fst \<omega> i)" by (simp add: wiener_paths_def)
      have c1: "continuous_on UNIV (\<lambda>s. fst \<omega> i (max 0 s + t0))"
        by (rule continuous_on_compose2[OF wc]) (use t0 in \<open>auto intro!: continuous_intros\<close>)
      have c2: "continuous_on UNIV (\<lambda>s. fst \<omega> i (max 0 s))"
        by (rule continuous_on_compose2[OF wc]) (auto intro!: continuous_intros)
      have "continuous_on UNIV (\<lambda>s. fst \<omega> i 0 + (fst \<omega> i (max 0 s + t0) - fst \<omega> i (max 0 s)))"
        using c1 c2 by (intro continuous_intros)
      then have "continuous (at_right t) (\<lambda>s. fst \<omega> i 0 + (fst \<omega> i (max 0 s + t0) - fst \<omega> i (max 0 s)))"
        by (simp add: continuous_on_eq_continuous_within continuous_at_imp_continuous_at_within)
      moreover have "fst (multi_fresh_shift s \<omega>) i t0 = fst \<omega> i 0 + (fst \<omega> i (max 0 s + t0) - fst \<omega> i (max 0 s))" for s
        using t0 by (simp add: multi_fresh_shift_def multi_wiener_shift_def wiener_shift_def)
      ultimately have "continuous (at_right t) (\<lambda>s. fst (multi_fresh_shift s \<omega>) i t0)" by simp }
    moreover have "continuous (at_right t) (\<lambda>s. snd (multi_fresh_shift s \<omega>) n)" for n
      by (simp add: multi_fresh_shift_def)
    ultimately show ?thesis using f unfolding \<F>_def by auto
  qed
  show ?thesis
    using meas gen rc by (intro exI[of _ \<F>]) blast
qed

section \<open>The strong Markov property for several drivers\<close>

context relative_multi_brownian
begin

theorem multi_shift_strong_markov:
  fixes \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<tau> :: "'a \<Rightarrow> ennreal" and \<F> :: "('a \<Rightarrow> real) set"
  assumes opt: "ito_optional_time M F \<tau>"
    and \<theta>_measurable: "(\<lambda>p. \<theta> (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M"
    and \<theta>_preserving: "\<And>t. 0 \<le> t \<Longrightarrow> distr M M (\<theta> t) = M"
    and \<theta>_indep: "\<And>s. 0 \<le> s \<Longrightarrow> indep_set (sets (F s)) (sets (vimage_algebra (space M) (\<theta> s) M))"
    and Fm: "\<And>f. f \<in> \<F> \<Longrightarrow> f \<in> borel_measurable M"
    and gen: "sets M \<subseteq> sigma_sets (space M) {f -` V \<inter> space M | f V. f \<in> \<F> \<and> V \<in> sets borel}"
    and rc: "\<And>f w t. f \<in> \<F> \<Longrightarrow> w \<in> space M \<Longrightarrow> 0 \<le> t \<Longrightarrow> continuous (at_right t) (\<lambda>s. f (\<theta> s w))"
    and A: "A \<in> sets (ito_pre_sigma_plus M F \<tau>)" and Afin: "A \<subseteq> {w \<in> space M. \<tau> w < top}"
    and B: "B \<in> sets M"
  shows "measure M (A \<inter> {w \<in> space M. \<theta> (enn2real (\<tau> w)) w \<in> B}) = measure M A * measure M B"
proof -
  interpret SM: ito_strong_markov "W (undefined :: 'i)" F \<tau>
    by (intro ito_strong_markov.intro component ito_strong_markov_axioms.intro) (simp add: source opt)
  have R: "measure (proc_source (W (undefined :: 'i)))
      (A \<inter> {w \<in> space (proc_source (W (undefined :: 'i))). \<theta> (enn2real (\<tau> w)) w \<in> B}) =
      measure (proc_source (W (undefined :: 'i))) A * measure (proc_source (W (undefined :: 'i))) B"
    by (rule SM.shift_strong_markov[of \<theta> \<F> A B])
      (simp_all add: source \<theta>_measurable \<theta>_preserving \<theta>_indep Fm gen rc A Afin B)
  show ?thesis using R by (simp add: source)
qed

end

section \<open>The canonical strong Markov property of the multidimensional fresh model\<close>

lemma multi_fresh_shift_indep_augment:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set (multi_fresh_model :: 'i::finite multi_fresh measure)
     (sets (ito_augment multi_fresh_model multi_fresh_F s))
     (sets (vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model))"
proof -
  have FM: "sets (multi_fresh_F s) \<subseteq> sets (multi_fresh_model :: 'i multi_fresh measure)"
    using multi_fresh_mbm.multi_natural.subalgebra_F[of s] by (simp add: subalgebra_def multi_fresh_F_def)
  have st: "Int_stable (sets (multi_fresh_F s))" by (rule sets.Int_stable)
  have V: "sigma_algebra (space (multi_fresh_model :: 'i multi_fresh measure))
      (sets (vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model))"
    using sets.sigma_algebra_axioms[of "vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model"]
    by simp
  have aug: "sets (ito_augment (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_F s) =
      sigma_sets (space multi_fresh_model) (sets (multi_fresh_F s) \<union> null_sets multi_fresh_model)"
    using multi_fresh_mbm.multi_natural.sets_ito_augment[of s] by (simp add: multi_fresh_F_def)
  show ?thesis unfolding aug
    by (rule prob_space.indep_set_null_augment[OF prob_space_multi_fresh_model multi_fresh_shift_indep_past[OF s] FM st V])
qed

theorem multi_fresh_shift_strong_markov:
  assumes "ito_optional_time (multi_fresh_model :: 'i::finite multi_fresh measure)
      (ito_augment multi_fresh_model multi_fresh_F) \<tau>"
    and "A \<in> sets (ito_pre_sigma_plus multi_fresh_model (ito_augment multi_fresh_model multi_fresh_F) \<tau>)"
    and "A \<subseteq> {\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top}" and "B \<in> sets multi_fresh_model"
  shows "measure multi_fresh_model (A \<inter> {\<omega> \<in> space multi_fresh_model. multi_fresh_shift (enn2real (\<tau> \<omega>)) \<omega> \<in> B}) =
    measure multi_fresh_model A * measure multi_fresh_model B"
proof -
  interpret A: relative_multi_brownian "(multi_fresh_model :: 'i multi_fresh measure)"
      "ito_augment multi_fresh_model multi_fresh_F" multi_fresh_W
    by (rule relative_multi_brownian_ito_augment[OF multi_fresh_relative_multi_brownian])
  obtain \<F> :: "('i multi_fresh \<Rightarrow> real) set" where Fm': "\<forall>f\<in>\<F>. f \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)"
    and gen: "sets (multi_fresh_model :: 'i multi_fresh measure) \<subseteq> sigma_sets (space multi_fresh_model)
      {f -` V \<inter> space multi_fresh_model | f V. f \<in> \<F> \<and> V \<in> sets borel}"
    and rc': "\<forall>f\<in>\<F>. \<forall>\<omega>\<in>space (multi_fresh_model :: 'i multi_fresh measure). \<forall>t\<ge>0.
      continuous (at_right t) (\<lambda>s. f (multi_fresh_shift s \<omega>))"
    using multi_fresh_model_generated by (elim exE conjE) blast
  have Fm: "\<And>f. f \<in> \<F> \<Longrightarrow> f \<in> borel_measurable multi_fresh_model" using Fm' by blast
  have rc: "\<And>f \<omega> t. f \<in> \<F> \<Longrightarrow> \<omega> \<in> space multi_fresh_model \<Longrightarrow> 0 \<le> t \<Longrightarrow>
      continuous (at_right t) (\<lambda>s. f (multi_fresh_shift s \<omega>))" using rc' by blast
  show ?thesis
    by (rule A.multi_shift_strong_markov[of \<tau> multi_fresh_shift \<F> A B])
      (use assms multi_fresh_shift_joint_measurable multi_fresh_shift_preserving multi_fresh_shift_indep_augment
        Fm gen rc in auto)
qed

corollary multi_fresh_shift_strong_markov_stopping:
  assumes st: "ito_stopping_time (multi_fresh_model :: 'i::finite multi_fresh measure)
      (ito_augment multi_fresh_model multi_fresh_F) \<tau>"
    and A: "A \<in> sets (ito_pre_sigma multi_fresh_model (ito_augment multi_fresh_model multi_fresh_F) \<tau>)"
    and Afin: "A \<subseteq> {\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top}" and B: "B \<in> sets multi_fresh_model"
  shows "measure multi_fresh_model (A \<inter> {\<omega> \<in> space multi_fresh_model. multi_fresh_shift (enn2real (\<tau> \<omega>)) \<omega> \<in> B}) =
    measure multi_fresh_model A * measure multi_fresh_model B"
proof -
  interpret A: relative_multi_brownian "(multi_fresh_model :: 'i multi_fresh measure)"
      "ito_augment multi_fresh_model multi_fresh_F" multi_fresh_W
    by (rule relative_multi_brownian_ito_augment[OF multi_fresh_relative_multi_brownian])
  show ?thesis
    by (rule multi_fresh_shift_strong_markov[OF A.ito_stopping_time_optional[OF st]
          subsetD[OF A.sets_ito_pre_sigma_subset_plus[OF st] A] Afin B])
qed

section \<open>The restart law at a finite optional time\<close>

text \<open>For an optional time @{term \<tau>} of the augmented filtration, restarting the whole
  multidimensional path at @{term \<tau>}, on the event @{text "{\<tau> < \<infinity>}"} of positive probability,
  gives a multidimensional Wiener path (with an independent stream of draws) which is
  independent of @{text "F_{\<tau>+}"}.\<close>

lemma multi_fresh_fin_in_pre_sigma_plus:
  assumes opt: "ito_optional_time (multi_fresh_model :: 'i::finite multi_fresh measure)
      (ito_augment multi_fresh_model multi_fresh_F) \<tau>"
  shows "{\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top} \<in>
    sets (ito_pre_sigma_plus multi_fresh_model (ito_augment multi_fresh_model multi_fresh_F) \<tau>)"
proof -
  interpret A: relative_multi_brownian "(multi_fresh_model :: 'i multi_fresh measure)"
      "ito_augment multi_fresh_model multi_fresh_F" multi_fresh_W
    by (rule relative_multi_brownian_ito_augment[OF multi_fresh_relative_multi_brownian])
  interpret SM: ito_strong_markov "multi_fresh_W (undefined :: 'i)" "ito_augment multi_fresh_model multi_fresh_F" \<tau>
    by (intro ito_strong_markov.intro A.component ito_strong_markov_axioms.intro) (simp add: multi_fresh_W_source opt)
  have "SM.fin \<in> sets (SM.G 0)" by (rule SM.fin_in_G[OF order_refl])
  then show ?thesis by (simp add: multi_fresh_W_source)
qed

theorem multi_fresh_restart_law:
  assumes opt: "ito_optional_time (multi_fresh_model :: 'i::finite multi_fresh measure)
      (ito_augment multi_fresh_model multi_fresh_F) \<tau>"
    and pos: "emeasure multi_fresh_model {\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top} \<noteq> 0"
  shows "distr (uniform_measure multi_fresh_model {\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top}) multi_fresh_model
      (\<lambda>\<omega>. multi_fresh_shift (enn2real (\<tau> \<omega>)) \<omega>) = multi_fresh_model"
    (is "distr ?Mf _ ?\<Theta> = _")
  and multi_fresh_restart_indep:
    "prob_space.indep_set (uniform_measure multi_fresh_model {\<omega> \<in> space multi_fresh_model. \<tau> \<omega> < top})
      (sets (ito_pre_sigma_plus multi_fresh_model (ito_augment multi_fresh_model multi_fresh_F) \<tau>))
      (sets (vimage_algebra (space multi_fresh_model) (\<lambda>\<omega>. multi_fresh_shift (enn2real (\<tau> \<omega>)) \<omega>) multi_fresh_model))"
proof -
  let ?M = "multi_fresh_model :: 'i multi_fresh measure"
  let ?F = "ito_augment ?M multi_fresh_F"
  let ?fin = "{\<omega> \<in> space ?M. \<tau> \<omega> < top}"
  let ?\<Theta> = "\<lambda>\<omega>. multi_fresh_shift (enn2real (\<tau> \<omega>)) \<omega>"
  interpret A: relative_multi_brownian ?M ?F multi_fresh_W
    by (rule relative_multi_brownian_ito_augment[OF multi_fresh_relative_multi_brownian])
  have taum: "\<tau> \<in> borel_measurable ?M" by (rule A.ito_optional_time_measurable[OF opt])
  have finM: "?fin \<in> sets ?M" using taum by measurable
  have fin_plus: "?fin \<in> sets (ito_pre_sigma_plus ?M ?F \<tau>)" by (rule multi_fresh_fin_in_pre_sigma_plus[OF opt])
  have plusM: "sets (ito_pre_sigma_plus ?M ?F \<tau>) \<subseteq> sets ?M"
    using A.subalgebra_ito_pre_sigma_plus[OF opt] by (simp add: subalgebra_def)
  have fin_finite: "emeasure ?M ?fin \<noteq> \<infinity>" by simp
  have pMf: "prob_space ?Mf" by (rule prob_space_uniform_measure[OF pos fin_finite])
  have Mf_sets: "sets ?Mf = sets ?M" by simp
  have Mf_space: "space ?Mf = space ?M" by simp
  have mfin_pos: "measure ?M ?fin \<noteq> 0" using pos by (simp add: multi_fresh_mbm.emeasure_eq_measure)
  have measure_Mf: "B \<in> sets ?M \<Longrightarrow> measure ?Mf B = measure ?M (?fin \<inter> B) / measure ?M ?fin" for B
    by (rule measure_uniform_measure[OF pos fin_finite])
  have \<Theta>m: "?\<Theta> \<in> ?M \<rightarrow>\<^sub>M ?M"
  proof -
    have "(\<lambda>\<omega>. (enn2real (\<tau> \<omega>), \<omega>)) \<in> ?M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M ?M" using taum by measurable
    from measurable_compose[OF this multi_fresh_shift_joint_measurable] show ?thesis by simp
  qed
  have key: "measure ?M (A \<inter> {\<omega> \<in> space ?M. ?\<Theta> \<omega> \<in> B}) = measure ?M A * measure ?M B"
    if A: "A \<in> sets (ito_pre_sigma_plus ?M ?F \<tau>)" "A \<subseteq> ?fin" and B: "B \<in> sets ?M" for A B
    by (rule multi_fresh_shift_strong_markov[OF opt A B])
  have preim: "?\<Theta> -` B \<inter> space ?M = {\<omega> \<in> space ?M. ?\<Theta> \<omega> \<in> B}" for B by auto
  have law: "measure ?Mf (?\<Theta> -` B \<inter> space ?M) = measure ?M B" if B: "B \<in> sets ?M" for B
  proof -
    have Bm: "{\<omega> \<in> space ?M. ?\<Theta> \<omega> \<in> B} \<in> sets ?M" using measurable_sets[OF \<Theta>m B] by (simp add: preim)
    have "measure ?Mf (?\<Theta> -` B \<inter> space ?M) = measure ?M (?fin \<inter> {\<omega> \<in> space ?M. ?\<Theta> \<omega> \<in> B}) / measure ?M ?fin"
      using Bm by (simp add: preim measure_Mf)
    also have "\<dots> = measure ?M ?fin * measure ?M B / measure ?M ?fin"
      using key[OF fin_plus _ B] by simp
    also have "\<dots> = measure ?M B" using mfin_pos by simp
    finally show ?thesis .
  qed
  show "distr ?Mf ?M ?\<Theta> = ?M"
  proof (rule measure_eqI)
    show "sets (distr ?Mf ?M ?\<Theta>) = sets ?M" by simp
    fix B assume B: "B \<in> sets (distr ?Mf ?M ?\<Theta>)"
    then have B': "B \<in> sets ?M" by simp
    have \<Theta>m': "?\<Theta> \<in> ?Mf \<rightarrow>\<^sub>M ?M" using \<Theta>m by (simp add: measurable_cong_sets[OF Mf_sets refl])
    interpret D: prob_space "distr ?Mf ?M ?\<Theta>" by (rule prob_space.prob_space_distr[OF pMf \<Theta>m'])
    have "measure (distr ?Mf ?M ?\<Theta>) B = measure ?Mf (?\<Theta> -` B \<inter> space ?Mf)"
      by (rule measure_distr[OF \<Theta>m' B'])
    also have "\<dots> = measure ?M B" using law[OF B'] by simp
    finally have "measure (distr ?Mf ?M ?\<Theta>) B = measure ?M B" .
    then show "emeasure (distr ?Mf ?M ?\<Theta>) B = emeasure ?M B"
      by (simp add: D.emeasure_eq_measure multi_fresh_mbm.emeasure_eq_measure)
  qed
  show "prob_space.indep_set ?Mf (sets (ito_pre_sigma_plus ?M ?F \<tau>))
      (sets (vimage_algebra (space ?M) ?\<Theta> ?M))"
  proof (rule prob_space.indep_setI[OF pMf])
    have vim: "sets (vimage_algebra (space ?M) ?\<Theta> ?M) = {?\<Theta> -` V \<inter> space ?M | V. V \<in> sets ?M}"
      by (rule sets_vimage_algebra2) (use measurable_space[OF \<Theta>m] in auto)
    show "sets (ito_pre_sigma_plus ?M ?F \<tau>) \<subseteq> sets ?Mf" using plusM by simp
    show "sets (vimage_algebra (space ?M) ?\<Theta> ?M) \<subseteq> sets ?Mf"
      unfolding vim using measurable_sets[OF \<Theta>m] by auto
    fix a b assume a: "a \<in> sets (ito_pre_sigma_plus ?M ?F \<tau>)" and b: "b \<in> sets (vimage_algebra (space ?M) ?\<Theta> ?M)"
    then obtain V where V: "V \<in> sets ?M" and bV: "b = ?\<Theta> -` V \<inter> space ?M" unfolding vim by auto
    have aM: "a \<in> sets ?M" using a plusM by blast
    have bM: "b \<in> sets ?M" using measurable_sets[OF \<Theta>m V] bV by simp
    have afin: "a \<inter> ?fin \<in> sets (ito_pre_sigma_plus ?M ?F \<tau>)"
      using a fin_plus by (rule sets.Int)
    have bset: "b = {\<omega> \<in> space ?M. ?\<Theta> \<omega> \<in> V}" using bV by auto
    have "measure ?Mf (a \<inter> b) = measure ?M (?fin \<inter> (a \<inter> b)) / measure ?M ?fin"
      using aM bM by (intro measure_Mf) auto
    also have "?fin \<inter> (a \<inter> b) = (a \<inter> ?fin) \<inter> {\<omega> \<in> space ?M. ?\<Theta> \<omega> \<in> V}" using bset by auto
    also have "measure ?M \<dots> = measure ?M (a \<inter> ?fin) * measure ?M V"
      by (rule key[OF afin _ V]) auto
    also have "measure ?M V = measure ?Mf b" using law[OF V] bV by simp
    also have "measure ?M (a \<inter> ?fin) * measure ?Mf b / measure ?M ?fin = measure ?Mf a * measure ?Mf b"
      using aM by (simp add: measure_Mf Int_commute)
    finally show "measure ?Mf (a \<inter> b) = measure ?Mf a * measure ?Mf b" .
  qed
qed

end
