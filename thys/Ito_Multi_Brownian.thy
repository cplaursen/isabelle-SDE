theory Ito_Multi_Brownian
  imports Ito_Local_SDE_Comparison "Brownian_Motion.Euclidean_Brownian_Motion"
begin

section \<open>Brownian motion in several dimensions relative to a filtration\<close>

text \<open>A Brownian motion in several dimensions is represented by its scalar
  components, indexed by a finite type.  Each component is a scalar
  @{locale relative_brownian_motion} on the common probability space, so the
  whole scalar library (integrals, formula, SDEs, strong Markov property)
  applies to it unchanged.  Two further assumptions couple the components:
  the vector of increments over @{text "[s, t]"} is independent of
  @{term "F s"}, and its coordinates are independent of each other.  Together
  with the scalar laws this is exactly a Brownian motion in Euclidean space
  relative to @{term F}: the vector increment is independent of the past and
  has independent centred normal coordinates.\<close>

locale relative_multi_brownian = filtered_probability_space M F
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure" +
  fixes W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
  assumes source: "\<And>i. proc_source (W i) = M"
    and component: "\<And>i. relative_brownian_motion (W i) F"
    and joint_future: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> indep_set (sets (F s))
      (sets (vimage_algebra (space M) (\<lambda>w i. process (W i) t w - process (W i) s w)
        (PiM UNIV (\<lambda>_. borel))))"
    and indep_components: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      indep_vars (\<lambda>_. borel) (\<lambda>i w. process (W i) t w - process (W i) s w) UNIV"
begin

abbreviation X :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where "X i \<equiv> process (W i)"

lemma X_measurable [measurable]: "X i t \<in> borel_measurable M"
  using borel_brownian_motion.coordinate_measurable[OF relative_brownian_motion.axioms(1)[OF component]]
  by (simp add: source)

lemma X_adapted: "adapted F (X i) borel"
  by (rule relative_brownian_motion.adapted_W[OF component])

lemma X_adapted_at: "0 \<le> t \<Longrightarrow> X i t \<in> borel_measurable (F t)"
  using adaptedD[OF X_adapted] by blast

lemma component_driver: "ito_driver M F (X i) (\<lambda>t _. t)"
proof -
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  show ?thesis using Wi.driver.ito_driver_axioms by (simp add: source)
qed

lemma X_moment_integrable: "0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (X i t w)^k)"
  using borel_brownian_motion.coordinate_moment_integrable[OF relative_brownian_motion.axioms(1)[OF component]]
  by (simp add: source)

lemma increment_moment_integrable:
  "0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> integrable M (\<lambda>w. (X i t w - X i s w)^k)"
  using borel_brownian_motion.increment_moment_integrable[OF relative_brownian_motion.axioms(1)[OF component]]
  by (simp add: source)

lemma increment_mean:
  "0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> (\<integral>w. X i t w - X i s w \<partial>M) = 0"
  using borel_brownian_motion.increment_moments(1)[OF relative_brownian_motion.axioms(1)[OF component]]
  by (simp add: source)

lemma conditional_increment_zero:
  assumes "0 \<le> s" "s \<le> t"
  shows "AE w in M. cond_exp M (F s) (\<lambda>w. X i t w - X i s w) w = 0"
proof -
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  show ?thesis using Wi.conditional_increment_moments(1)[OF assms] unfolding source .
qed

lemma X_continuous: "AE w in M. continuous_on {0..} (\<lambda>t. X i t w)"
proof -
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  show ?thesis using Wi.AE_continuous unfolding source .
qed

lemma X_product_integrable:
  "0 \<le> t \<Longrightarrow> 0 \<le> u \<Longrightarrow> integrable M (\<lambda>w. X i t w * X j u w)"
  by (rule integrable_real_product_of_squares) (simp_all add: X_moment_integrable)

subsection \<open>Cross variation of distinct components\<close>

text \<open>The product of two distinct components is a martingale, so their
  cross variation vanishes.\<close>

lemma increment_product_mean:
  assumes ij: "i \<noteq> j" and st: "0 \<le> s" "s \<le> t"
  shows "(\<integral>w. (X i t w - X i s w) * (X j t w - X j s w) \<partial>M) = 0"
proof -
  let ?D = "\<lambda>k w. X k t w - X k s w"
  have ind: "indep_vars (\<lambda>_. borel) ?D {i, j}"
    by (rule indep_vars_subset[OF indep_components[OF st]]) simp
  have "(\<integral>w. (\<Prod>k\<in>{i, j}. ?D k w) \<partial>M) = (\<Prod>k\<in>{i, j}. \<integral>w. ?D k w \<partial>M)"
    by (rule indep_vars_lebesgue_integral[OF _ ind])
      (auto intro: increment_moment_integrable[OF st, where k=1, simplified])
  then show ?thesis using ij increment_mean[OF st] by simp
qed

lemma cross_martingale:
  assumes ij: "i \<noteq> j"
  shows "martingale M F 0 (\<lambda>t w. X i t w * X j t w)"
proof (rule afp.martingale_of_cond_exp_diff_eq_zero)
  show "adapted_process M F 0 (\<lambda>t w. X i t w * X j t w)"
    unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
    using X_adapted_at by (auto intro!: borel_measurable_times)
  show "integrable M (\<lambda>w. X i t w * X j t w)" if "0 \<le> t" for t
    using X_product_integrable[OF that that] .
  fix s t :: real assume s: "0 \<le> s" and st: "s \<le> t"
  have t: "0 \<le> t" using s st by simp
  interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF s])
  let ?Di = "\<lambda>w. X i t w - X i s w" and ?Dj = "\<lambda>w. X j t w - X j s w"
  let ?a = "\<lambda>w. X i s w * ?Dj w" and ?b = "\<lambda>w. X j s w * ?Di w" and ?c = "\<lambda>w. ?Di w * ?Dj w"
  have split: "X i t w * X j t w - X i s w * X j s w = ?a w + ?b w + ?c w" for w
    by (simp add: algebra_simps)
  have Di: "integrable M ?Di" and Dj: "integrable M ?Dj"
    using increment_moment_integrable[OF s st, where k=1] by simp_all
  have sq: "integrable M (\<lambda>w. (?Di w)^2)" "integrable M (\<lambda>w. (?Dj w)^2)"
    using increment_moment_integrable[OF s st, where k=2] by simp_all
  have a: "integrable M ?a"
    by (rule integrable_real_product_of_squares) (simp_all add: X_moment_integrable s sq)
  have b: "integrable M ?b"
    by (rule integrable_real_product_of_squares) (simp_all add: X_moment_integrable s sq)
  have c: "integrable M ?c"
    by (rule integrable_real_product_of_squares) (simp_all add: sq)
  have ma: "AE w in M. cond_exp M (F s) ?a w = 0"
    using C.cond_exp_measurable_mult(2)[OF a Dj X_adapted_at[OF s]]
      conditional_increment_zero[OF s st, of j] by eventually_elim simp
  have mb: "AE w in M. cond_exp M (F s) ?b w = 0"
    using C.cond_exp_measurable_mult(2)[OF b Di X_adapted_at[OF s]]
      conditional_increment_zero[OF s st, of i] by eventually_elim simp
  let ?V = "vimage_algebra (space M) (\<lambda>w k. X k t w - X k s w) (PiM UNIV (\<lambda>_::'i. borel))"
  have vsub: "sets (vimage_algebra (space M) ?c borel) \<subseteq> sets ?V"
  proof -
    have [measurable]: "(\<lambda>w k. X k t w - X k s w) \<in> measurable ?V (PiM UNIV (\<lambda>_::'i. borel))"
      by (rule measurable_vimage_algebra1) (simp add: space_PiM)
    have m: "?c \<in> borel_measurable ?V"
    proof -
      have "(\<lambda>w. (\<lambda>v. v i * v j) ((\<lambda>w k. X k t w - X k s w) w)) \<in> borel_measurable ?V"
        by measurable
      then show ?thesis by simp
    qed
    show ?thesis using measurable_sets[OF m]
      by (subst (asm) space_vimage_algebra, subst sets_vimage_algebra2) auto
  qed
  have indc: "indep_set (sets (F s)) (sets (vimage_algebra (space M) ?c borel))"
    using joint_future[OF s st] unfolding indep_set_def
    by (rule indep_sets_mono_sets) (auto split: bool.split intro: subsetD[OF vsub])
  have mc: "AE w in M. cond_exp M (F s) ?c w = 0"
    using cond_exp_indep[OF subalgebra_F indc c] increment_product_mean[OF ij s st] by simp
  have "AE w in M. cond_exp M (F s) (\<lambda>w. ?a w + ?b w + ?c w) w = 0"
    using C.cond_exp_add[OF Bochner_Integration.integrable_add[OF a b] c] C.cond_exp_add[OF a b] ma mb mc
    by eventually_elim simp
  then show "AE w in M. cond_exp M (F s) (\<lambda>w. X i t w * X j t w - X i s w * X j s w) w = 0"
    by (simp only: split)
qed

lemma compensated_product_martingale:
  "martingale M F 0 (\<lambda>t w. X i t w * X j t w - (if i = j then t else 0))"
proof (cases "i = j")
  case True
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  have "martingale M F 0 (\<lambda>t w. (X i t w)^2 - t)"
    using Wi.brownian_compensated_martingale unfolding source .
  then show ?thesis using True by (simp add: power2_eq_square)
next
  case False
  then show ?thesis using cross_martingale[OF False] by simp
qed

subsection \<open>Linear combinations of the components\<close>

lemma (in filtered_probability_space) martingale_sum:
  assumes "finite S" "\<And>k. k \<in> S \<Longrightarrow> martingale M F 0 (Y k)"
  shows "martingale M F 0 (\<lambda>t w. \<Sum>k\<in>S. Y k t w)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  then show ?case using afp.martingale_zero by simp
next
  case (insert x S)
  then show ?case using martingale.add[of M F 0 "Y x" "\<lambda>t w. \<Sum>k\<in>S. Y k t w"] by simp
qed

lemma (in filtered_probability_space) martingale_scale:
  fixes c :: real
  shows "martingale M F 0 Y \<Longrightarrow> martingale M F 0 (\<lambda>t w. c * Y t w)"
  using martingale.scaleR_const[of M F 0 Y c] by simp

text \<open>Every linear combination of the components is a scalar driver, with
  deterministic bracket: the sum of the squared coefficients times the time.  In particular the
  integration theory of the scalar library applies to it.\<close>

lemma linear_combination_driver:
  fixes c :: "'i \<Rightarrow> real"
  shows "ito_driver M F (\<lambda>t w. \<Sum>i\<in>UNIV. c i * X i t w) (\<lambda>t _. (\<Sum>i\<in>UNIV. (c i)^2) * t)"
proof (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro)
  let ?Y = "\<lambda>t w. \<Sum>i\<in>UNIV. c i * X i t w"
  let ?k = "\<Sum>i\<in>UNIV. (c i)^2"
  have expand: "(?Y t w)^2 = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. c i * c j * (X i t w * X j t w))" for t w
    by (simp add: power2_eq_square sum_product algebra_simps)
  have d: "(\<Sum>j\<in>UNIV. c i * c j * (if i = j then t else 0)) = (c i)^2 * t" for i t
  proof -
    have "(\<Sum>j\<in>UNIV. c i * c j * (if i = j then t else 0)) =
        (\<Sum>j\<in>UNIV. if i = j then c i * c j * t else 0)"
      by (rule sum.cong) auto
    then show ?thesis by (simp add: power2_eq_square)
  qed
  have comp: "(?Y t w)^2 - ?k * t =
      (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. c i * c j * (X i t w * X j t w - (if i = j then t else 0)))" for t w
    unfolding expand right_diff_distrib sum_subtractf d sum_distrib_right ..
  show "martingale M F 0 ?Y"
    by (intro martingale_sum martingale_scale finite) (rule relative_brownian_motion.brownian_martingale[OF component, unfolded source])
  show "integrable M (\<lambda>w. (?Y t w)^2)" if "0 \<le> t" for t
    unfolding expand by (intro Bochner_Integration.integrable_sum integrable_mult_right X_product_integrable that)
  have "AE w in M. \<forall>i. continuous_on {0..} (\<lambda>t. X i t w)"
    unfolding AE_all_countable using X_continuous by blast
  then show "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)"
    by eventually_elim (intro continuous_on_sum continuous_on_mult continuous_on_const; simp)
  show "predictable_process M F 0 (\<lambda>t _. ?k * t)" by (rule afp.predictable_process_const') simp
  show "AE w in M. ?k * 0 = 0 \<and> continuous_on {0..} (\<lambda>t. ?k * t) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?k * s \<le> ?k * t)"
    by (intro AE_I2) (auto intro!: continuous_intros mult_left_mono sum_nonneg)
  show "integrable M (\<lambda>_. ?k * t)" for t by simp
  show "martingale M F 0 (\<lambda>t w. (?Y t w)^2 - ?k * t)"
    unfolding comp by (intro martingale_sum martingale_scale finite compensated_product_martingale)
qed

end

subsection \<open>One-dimensional instance\<close>

text \<open>A scalar relative Brownian motion is a multidimensional one with a
  one-point index type, so results for @{locale relative_multi_brownian}
  specialise to the scalar case.\<close>

lemma relative_multi_brownian_single:
  assumes R: "relative_brownian_motion W F"
  shows "relative_multi_brownian (proc_source W) F (\<lambda>_::unit. W)"
proof -
  interpret R: relative_brownian_motion W F by (rule R)
  have P: "prob_space (proc_source W)" using R.filtered_probability_space_axioms by (rule filtered_probability_space.axioms(1))
  have joint: "prob_space.indep_set (proc_source W) (sets (F s)) (sets (vimage_algebra (space (proc_source W))
      (\<lambda>w (_::unit). process W t w - process W s w) (PiM UNIV (\<lambda>_. borel))))"
    and comp: "prob_space.indep_vars (proc_source W) (\<lambda>_. borel) (\<lambda>(_::unit) w. process W t w - process W s w) UNIV"
    if st: "0 \<le> s" "s \<le> t" for s t
  proof -
    let ?V = "vimage_algebra (space (proc_source W)) ((\<lambda>w. process W t w - process W s w)) borel"
    have sub: "sets (vimage_algebra (space (proc_source W)) (\<lambda>w (_::unit). (\<lambda>w. process W t w - process W s w) w) (PiM UNIV (\<lambda>_. borel)))
        \<subseteq> sets ?V"
    proof -
      have [measurable]: "(\<lambda>w. process W t w - process W s w) \<in> measurable ?V borel"
        by (rule measurable_vimage_algebra1) simp
      have m: "(\<lambda>w (_::unit). (\<lambda>w. process W t w - process W s w) w) \<in> measurable ?V (PiM UNIV (\<lambda>_. borel))"
      proof -
        have "(\<lambda>w. \<lambda>i\<in>UNIV. (\<lambda>w. process W t w - process W s w) w) \<in> measurable ?V (PiM UNIV (\<lambda>_::unit. borel))"
          by (rule measurable_restrict) simp
        then show ?thesis by (simp add: restrict_def)
      qed
      show ?thesis using measurable_sets[OF m]
        by (subst (asm) space_vimage_algebra, subst sets_vimage_algebra2) (auto simp: space_PiM)
    qed
    show "prob_space.indep_set (proc_source W) (sets (F s)) (sets (vimage_algebra (space (proc_source W))
        (\<lambda>w (_::unit). process W t w - process W s w) (PiM UNIV (\<lambda>_. borel))))"
      using R.independent_future[OF st] unfolding prob_space.indep_set_def[OF P]
      by (rule prob_space.indep_sets_mono_sets[OF P]) (auto split: bool.split intro: subsetD[OF sub])
    have rv: "(\<lambda>w. process W t w - process W s w) \<in> borel_measurable (proc_source W)" by measurable
    show "prob_space.indep_vars (proc_source W) (\<lambda>_. borel) (\<lambda>(_::unit) w. process W t w - process W s w) UNIV"
      unfolding prob_space.indep_vars_def2[OF P] prob_space.indep_sets_def[OF P]
    proof (intro conjI ballI allI impI)
      show "(\<lambda>w. process W t w - process W s w) \<in> borel_measurable (proc_source W)" by (rule rv)
    next
      show "{(\<lambda>w. process W t w - process W s w) -` A \<inter> space (proc_source W) |A. A \<in> sets borel} \<subseteq> sets (proc_source W)"
        using rv by (auto simp: measurable_def)
    next
      fix A and J :: "unit set"
      assume "J \<noteq> {}"
      then have "J = {()}" by auto
      then show "measure (proc_source W) (\<Inter> (A ` J)) = (\<Prod>j\<in>J. measure (proc_source W) (A j))" by simp
    qed
  qed
  show ?thesis
    by (intro relative_multi_brownian.intro R.filtered_probability_space_axioms
        relative_multi_brownian_axioms.intro R joint comp) simp_all
qed

subsection \<open>Orthogonal driver families\<close>

text \<open>The interface for multidimensional calculus: scalar drivers on one
  filtration whose pairwise products are martingales, so distinct drivers have
  zero cross bracket.  With a one-point index type this is a single scalar
  driver; independent Brownian components are the main instance.\<close>

locale ito_orthogonal_drivers = filtered_probability_space M F
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure" +
  fixes X A :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes driver: "\<And>i. ito_driver M F (X i) (A i)"
    and orthogonal: "\<And>i j. i \<noteq> j \<Longrightarrow> martingale M F 0 (\<lambda>t w. X i t w * X j t w)"

lemma ito_orthogonal_drivers_single:
  assumes "ito_driver M F X A"
  shows "ito_orthogonal_drivers M F (\<lambda>_::unit. X) (\<lambda>_. A)"
  using assms by (simp add: ito_orthogonal_drivers_def ito_orthogonal_drivers_axioms_def
      ito_driver_def)

sublocale relative_multi_brownian \<subseteq> orthogonal: ito_orthogonal_drivers M F X "\<lambda>_ t _. t"
  by (intro ito_orthogonal_drivers.intro filtered_probability_space_axioms
      ito_orthogonal_drivers_axioms.intro component_driver cross_martingale)

subsection \<open>The joint raw natural filtration\<close>

definition multi_natural_filtration ::
  "'a measure \<Rightarrow> ('i \<Rightarrow> (real, 'a, real) stochastic_process)
    \<Rightarrow> real \<Rightarrow> 'a measure"
where
  "multi_natural_filtration M W t =
    sigma (space M) {process (W i) u -` A \<inter> space M | i u A.
      u \<in> {0..t} \<and> A \<in> sets borel}"

lemma space_multi_natural_filtration [simp]:
  "space (multi_natural_filtration M W t) = space M"
  by (simp add: multi_natural_filtration_def space_measure_of_conv)

lemma sets_multi_natural_filtration:
  "sets (multi_natural_filtration M W t) =
    sigma_sets (space M) {process (W i) u -` A \<inter> space M | i u A.
      u \<in> {0..t} \<and> A \<in> sets borel}"
  unfolding multi_natural_filtration_def by (rule sets_measure_of) auto

context relative_multi_brownian
begin

abbreviation "multi_past \<equiv> multi_natural_filtration M W"

lemma multi_past_coordinate_measurable:
  assumes u: "u \<in> {0..t}"
  shows "X i u \<in> borel_measurable (multi_past t)"
proof (rule measurableI)
  fix A assume A: "A \<in> sets (borel :: real measure)"
  show "X i u -` A \<inter> space (multi_past t) \<in> sets (multi_past t)"
    unfolding space_multi_natural_filtration sets_multi_natural_filtration
    by (rule sigma_sets.Basic) (use u A in blast)
qed simp

lemma multi_past_sets_subset:
  "sets (multi_past t) \<subseteq> sets (F t)"
  unfolding sets_multi_natural_filtration
proof (rule sets.sigma_sets_subset')
  show "{X i u -` A \<inter> space M | i u A.
      u \<in> {0..t} \<and> A \<in> sets borel} \<subseteq> sets (F t)"
  proof safe
    fix i u A
    assume u: "u \<in> {0..t}" and A: "A \<in> sets (borel :: real measure)"
    have u0: "0 \<le> u" and ut: "u \<le> t" using u by simp_all
    have "X i u -` A \<inter> space (F u) \<in> sets (F u)"
      by (rule measurable_sets[OF X_adapted_at[OF u0] A])
    thus "X i u -` A \<inter> space M \<in> sets (F t)"
      using sets_F_mono[OF ut] by (auto simp: space_F)
  qed
qed (metis sets.top space_F)

lemma multi_past_subalgebra:
  "subalgebra (F t) (multi_past t)"
  using multi_past_sets_subset by (simp add: subalgebra_def space_F)

lemma multi_past_filtered_probability_space:
  "filtered_probability_space M multi_past"
proof (intro filtered_probability_space.intro filtered_probability_space_axioms.intro
    filtration.intro prob_space_axioms)
  show "space (multi_past t) = space M" for t by simp
  show "sets (multi_past s) \<subseteq> sets (multi_past t)" if st: "s \<le> t" for s t
    unfolding sets_multi_natural_filtration
    by (intro sigma_sets_subseteq) (use st in \<open>fastforce intro: order_trans\<close>)
  show "subalgebra M (multi_past t)" for t
    using multi_past_sets_subset[of t] subalgebra_F[of t]
    by (auto simp: subalgebra_def)
qed

lemma multi_past_component:
  "relative_brownian_motion (W i) multi_past"
proof -
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  have filt: "filtered_probability_space (proc_source (W i)) multi_past"
    using multi_past_filtered_probability_space by (simp only: source)
  show ?thesis
  proof (intro relative_brownian_motion.intro Wi.borel_brownian_motion_axioms
      filt relative_brownian_motion_axioms.intro)
    show "adapted multi_past (X i) borel"
      unfolding adapted_def adapted_on_def
      by (auto intro: multi_past_coordinate_measurable)
    fix s t :: real
    assume st: "0 \<le> s" "s \<le> t"
    let ?D = "\<lambda>w. X i t w - X i s w"
    let ?V = "vimage_algebra (space M) ?D borel"
    have ind: "indep_set (sets (F s)) (sets ?V)"
      using Wi.independent_future[OF st] by (simp only: source)
    have "indep_set (sets (multi_past s)) (sets ?V)"
      using ind unfolding indep_set_def
      by (rule indep_sets_mono_sets)
         (auto split: bool.split intro: subsetD[OF multi_past_sets_subset])
    thus "prob_space.indep_set (proc_source (W i)) (sets (multi_past s))
      (sets (vimage_algebra (space (proc_source (W i))) ?D borel))"
      by (simp only: source)
  qed
qed

lemma relative_multi_brownian_multi_past:
  "relative_multi_brownian M multi_past W"
proof (rule relative_multi_brownian.intro[OF multi_past_filtered_probability_space],
    rule relative_multi_brownian_axioms.intro)
  show "\<And>i. proc_source (W i) = M" by (rule source)
  show "\<And>i. relative_brownian_motion (W i) multi_past" by (rule multi_past_component)
  fix s t :: real
  assume st: "0 \<le> s" "s \<le> t"
  show "indep_set (sets (multi_past s))
      (sets (vimage_algebra (space M) (\<lambda>w i. X i t w - X i s w)
        (PiM UNIV (\<lambda>_. borel))))"
    using joint_future[OF st] unfolding indep_set_def
    by (rule indep_sets_mono_sets)
       (auto split: bool.split intro: subsetD[OF multi_past_sets_subset])
  show "indep_vars (\<lambda>_. borel) (\<lambda>i w. X i t w - X i s w) UNIV"
    by (rule indep_components[OF st])
qed

end

end
