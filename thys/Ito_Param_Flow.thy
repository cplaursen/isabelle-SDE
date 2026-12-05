theory Ito_Param_Flow
  imports Ito_Integral.Ito_Param_Integral Ito_Integral.Indep_Freeze
begin

section \<open>Flows depending measurably on a parameter\<close>

text \<open>Coefficients, domain and initial value may depend on a parameter @{term p} from an
  arbitrary measurable space @{term P}. The solutions are chosen jointly measurably in the
  parameter, the initial value, time and outcome. The route: Itô integrals of continuous
  integrands depending measurably on @{term p} have jointly measurable versions (left
  Riemann sums along dyadic grids, with an a.s. convergent subsequence chosen measurably
  in @{term p}); Picard iteration then gives parametric solutions of globally Lipschitz
  SDEs; the parameter @{term "(p, x)"} with a continuous modification in @{term x} gives
  a parametric Lipschitz flow; cutting off and gluing as in @{theory Ito_Integral.Ito_Local_Flow}
  gives the parametric local flow.\<close>

subsection \<open>Auxiliary facts\<close>

lemma ito_S2_sup_cong:
  assumes "0 \<le> u" "\<And>t. t \<in> {0..u} \<Longrightarrow> Y t w = Z t w"
  shows "ito_S2_sup u Y w = ito_S2_sup u Z w"
  unfolding ito_S2_sup_def ito_S2_esup_def
  using assms by (intro arg_cong[where f=enn2real] SUP_cong refl) (auto simp: ito_S2_grid_def)

lemma volterra_iterate_bound:
  fixes m :: "nat \<Rightarrow> real \<Rightarrow> real"
  assumes C: "0 \<le> C" and m0: "\<And>u. u \<in> {0..T} \<Longrightarrow> m 0 u \<le> a"
    and int: "\<And>n u. u \<in> {0..T} \<Longrightarrow> set_integrable lborel {0..u} (m n)"
    and step: "\<And>n u. u \<in> {0..T} \<Longrightarrow> m (Suc n) u \<le> C * (LINT s:{0..u}|lborel. m n s)"
    and u: "u \<in> {0..T}"
  shows "m n u \<le> (C * u) ^ n / fact n * a"
  using u
proof (induction n arbitrary: u)
  case 0
  then show ?case using m0 by simp
next
  case (Suc n)
  have u0: "0 \<le> u" and uT: "u \<le> T" using Suc.prems by auto
  let ?a = "C ^ n / fact n * a"
  have "(LINT s:{0..u}|lborel. m n s) \<le> (LINT s:{0..u}|lborel. ?a * s ^ n)"
  proof (rule set_integral_mono[OF int[OF Suc.prems]])
    show "set_integrable lborel {0..u} (\<lambda>s. ?a * s ^ n)"
      unfolding set_integrable_def
      by (simp only: real_scaleR_def mult.commute[of "indicator {0..u} _"];
          rule borel_integrable_atLeastAtMost; intro continuous_intros)
    fix s assume "s \<in> {0..u}"
    then have "s \<in> {0..T}" using uT by auto
    from Suc.IH[OF this] show "m n s \<le> ?a * s ^ n"
      by (simp add: power_mult_distrib divide_simps mult_ac)
  qed
  also have "(LINT s:{0..u}|lborel. ?a * s ^ n) = ?a * (u ^ Suc n / Suc n)"
  proof -
    have "(LINT s:{0..u}|lborel. s ^ n) = u ^ Suc n / Suc n"
      using integral_power[OF u0, of n] by (simp add: set_lebesgue_integral_def mult.commute)
    then show ?thesis by simp
  qed
  finally have "C * (LINT s:{0..u}|lborel. m n s) \<le> C * (?a * (u ^ Suc n / Suc n))"
    by (rule mult_left_mono[OF _ C])
  also have "\<dots> = (C * u) ^ Suc n / fact (Suc n) * a"
    by (simp add: power_mult_distrib field_simps)
  finally show ?case using step[OF Suc.prems, of n] by linarith
qed

lemma power_div_fact_tendsto_zero: "(\<lambda>n. x ^ n / fact n) \<longlonglongrightarrow> (0::real)"
proof -
  have "(\<lambda>n. inverse (fact n) * x ^ n) \<longlonglongrightarrow> 0" by (rule summable_LIMSEQ_zero[OF summable_exp])
  then show ?thesis by (simp add: field_simps)
qed

text \<open>Drift integrals of jointly progressive processes are jointly progressive.\<close>

lemma param_drift_measurable:
  fixes Y :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and b :: "'p \<Rightarrow> real \<Rightarrow> real"
  assumes Y: "(\<lambda>(p, s, w). Y p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N)"
    and b: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)" and t: "0 \<le> t"
  shows "(\<lambda>(p, s, w). LINT r:{0<..s}|lborel. b p (Y p r w)) \<in>
    borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N)"
proof -
  let ?Q = "P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N"
  let ?c = "\<lambda>r::real. min t (max 0 r)"
  let ?g = "\<lambda>z r. indicator {0<..fst (snd z)} r *\<^sub>R b (fst z) (Y (fst z) (?c r) (snd (snd z)))"
  have cm: "?c \<in> borel \<rightarrow>\<^sub>M restrict_space borel {0..t}"
    by (rule measurable_restrict_space2) (use t in auto)
  have Ym: "(\<lambda>(z, r). Y (fst z) (?c r) (snd (snd z))) \<in> borel_measurable (?Q \<Otimes>\<^sub>M borel)"
  proof -
    have cm2: "(\<lambda>x. ?c (snd x)) \<in> ?Q \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M restrict_space borel {0..t}"
      by (rule measurable_compose[OF measurable_snd cm])
    have "(\<lambda>(z, r). (fst z, ?c r, snd (snd z))) \<in> ?Q \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M ?Q"
      unfolding case_prod_unfold
      by (intro measurable_Pair cm2; measurable)
    from measurable_compose[OF this Y] show ?thesis by (simp add: case_prod_unfold)
  qed
  have gm: "(\<lambda>(z, r). ?g z r) \<in> borel_measurable (?Q \<Otimes>\<^sub>M borel)"
  proof -
    have pz: "(\<lambda>(z, r). (fst z, Y (fst z) (?c r) (snd (snd z)))) \<in> ?Q \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M borel"
      using Ym unfolding case_prod_unfold by measurable
    have bm: "(\<lambda>(z, r). b (fst z) (Y (fst z) (?c r) (snd (snd z)))) \<in> borel_measurable (?Q \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pz b] by (simp add: case_prod_unfold)
    have sm: "(\<lambda>z. fst (snd z)) \<in> ?Q \<rightarrow>\<^sub>M (borel :: real measure)"
      by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
    have im: "(\<lambda>(z, r). indicator {0<..fst (snd z)} r :: real) \<in> borel_measurable (?Q \<Otimes>\<^sub>M borel)"
    proof -
      have "Measurable.pred (?Q \<Otimes>\<^sub>M borel) (\<lambda>zr. 0 < snd zr \<and> snd zr \<le> fst (snd (fst zr)))"
        using sm by measurable
      then show ?thesis by (simp add: indicator_def case_prod_unfold pred_def)
    qed
    show ?thesis using im bm unfolding case_prod_unfold by measurable
  qed
  have gm': "(\<lambda>(z, r). ?g z r) \<in> borel_measurable (?Q \<Otimes>\<^sub>M lborel)"
    by (subst measurable_cong_sets[OF sets_pair_measure_cong[OF refl sets_lborel] refl]) (rule gm)
  have "(\<lambda>z. \<integral>r. ?g z r \<partial>lborel) \<in> borel_measurable ?Q"
    by (rule lborel.borel_measurable_lebesgue_integral) (use gm' in \<open>simp add: case_prod_unfold\<close>)
  then show ?thesis
  proof (rule measurable_cong[THEN iffD1, rotated])
    fix z assume z: "z \<in> space ?Q"
    then have "fst (snd z) \<le> t" by (auto simp: space_pair_measure space_restrict_space)
    then have "?g z = (\<lambda>r. indicator {0<..fst (snd z)} r *\<^sub>R b (fst z) (Y (fst z) r (snd (snd z))))"
      by (intro ext, case_tac "r \<in> {0<..fst (snd z)}") auto
    then show "(\<integral>r. ?g z r \<partial>lborel) = (\<lambda>(p, s, w). LINT r:{0<..s}|lborel. b p (Y p r w)) z"
      by (simp only: set_lebesgue_integral_def case_prod_unfold)
  qed
qed

context relative_brownian_motion
begin

text \<open>Parametric Itô integrals (@{thm [source] ito_integral_param}) and the notion
  @{const ito_param_progressive} are in @{theory Ito_Integral.Ito_Param_Integral}.\<close>

subsection \<open>Parametric solutions of globally Lipschitz SDEs\<close>

lemma ito_eq_on_rat:
  fixes f g :: "real \<Rightarrow> real"
  assumes "continuous_on {0..T} f" "continuous_on {0..T} g" "\<And>q. q \<in> {0..T} \<inter> \<rat> \<Longrightarrow> f q = g q"
    and t: "t \<in> {0..T}"
  shows "f t = g t"
proof -
  have "\<bar>(\<lambda>s. f s - g s) t\<bar> \<le> 0"
    by (rule continuous_on_rat_bound[OF _ t]) (use assms(1-3) in \<open>auto intro!: continuous_intros\<close>)
  then show ?thesis by simp
qed

lemma ito_param_const_progressive:
  assumes \<xi>m: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
  shows "ito_param_progressive P (\<lambda>p t w. \<xi> p w)"
  unfolding ito_param_progressive_def
proof (intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  interpret AB: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have id: "(\<lambda>w. w) \<in> ito_augment M F t \<rightarrow>\<^sub>M ito_augment M F 0"
    by (rule AB.measurable_F_mono[OF t measurable_ident_sets[OF refl]])
  have "(\<lambda>(p, s, w). (p, w)) \<in> P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M
      P \<Otimes>\<^sub>M ito_augment M F 0"
    unfolding case_prod_unfold
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd measurable_compose[OF measurable_snd id]])
  from measurable_compose[OF this \<xi>m] show "(\<lambda>(p, s, w). \<xi> p w) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
    by (simp add: case_prod_unfold)
qed

lemma ito_param_compose_progressive:
  assumes Y: "ito_param_progressive P Y" and c: "(\<lambda>(p, x). c p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
  shows "ito_param_progressive P (\<lambda>p s w. c p (Y p s w))"
  unfolding ito_param_progressive_def
proof (intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  let ?Q = "P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t"
  have Ym: "(\<lambda>(p, s, w). Y p s w) \<in> borel_measurable ?Q"
    using Y t unfolding ito_param_progressive_def by blast
  have "(\<lambda>z. (fst z, (\<lambda>(p, s, w). Y p s w) z)) \<in> ?Q \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M borel"
    by (intro measurable_Pair measurable_fst Ym)
  from measurable_compose[OF this c] show "(\<lambda>(p, s, w). c p (Y p s w)) \<in> borel_measurable ?Q"
    by (simp add: case_prod_unfold)
qed

lemma ito_param_add_progressive:
  assumes "ito_param_progressive P Y" "ito_param_progressive P Z"
  shows "ito_param_progressive P (\<lambda>p s w. Y p s w + Z p s w)"
  using assms unfolding ito_param_progressive_def case_prod_unfold by (auto intro: borel_measurable_add)

lemma ito_param_S2_continuous:
  assumes "\<And>T. 0 \<le> T \<Longrightarrow> Y \<in> filtered_probability_space.ito_S2_space M (ito_augment M F) T"
  shows "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
proof -
  interpret AB: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have "AE w in M. \<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
    unfolding AE_all_countable using AB.ito_S2_spaceD(2)[OF assms] by simp
  then show ?thesis
  proof eventually_elim
    fix w assume c: "\<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
    show "continuous_on {0..} (\<lambda>t. Y t w)"
    proof (rule continuous_on_halfline_from_bounded)
      fix T :: real assume "0 \<le> T"
      obtain n :: nat where "T \<le> real n" using real_arch_simple by blast
      then show "continuous_on {0..T} (\<lambda>t. Y t w)"
        using c by (meson atLeastAtMost_iff continuous_on_subset order_trans subsetI)
    qed
  qed
qed

text \<open>One parametric Picard step: Itô integrals by @{thm [source] ito_integral_param}, compared
  for each parameter with a representative of the Picard map of @{theory Ito_Integral.Ito_Brownian_Picard}.\<close>

lemma ito_param_picard_step:
  fixes P :: "'p measure" and b \<sigma> :: "'p \<Rightarrow> real \<Rightarrow> real" and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> real"
  assumes coeffs: "\<And>p. p \<in> space P \<Longrightarrow> ito_lipschitz_coeffs (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (L p) (K p)"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<xi>m: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and \<xi>2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (\<xi> p w)\<^sup>2)"
    and Y: "ito_param_progressive P Y"
    and YS: "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y p \<in> filtered_probability_space.ito_S2_space M (ito_augment M F) T"
  obtains Y' where "ito_param_progressive P Y'"
    "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> filtered_probability_space.ito_S2_space M (ito_augment M F) T"
    "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> \<exists>U. brownian_picard.brownian_picard_rep W (ito_augment M F) T (\<xi> p)
       (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and> (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
proof -
  let ?A = "ito_augment M F"
  interpret AB: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  have \<xi>A: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF \<xi>m that] by simp
  have \<xi>L: "\<xi> p \<in> ito_L2_space M" if "p \<in> space P" for p
    unfolding ito_L2_space_iff using measurable_from_subalg[OF AB.subalgebra_F \<xi>A[OF that]] \<xi>2[OF that] by simp
  have pic: "brownian_picard W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (L p) (K p)" if "p \<in> space P" "0 \<le> T" for p T
    by (rule AB.ito_lipschitz_coeffs_picard[OF coeffs[OF that(1)] that(2) \<xi>A[OF that(1)] \<xi>L[OF that(1)]])
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)" if "p \<in> space P" for p
    by (rule ito_param_S2_continuous[OF YS[OF that]])
  let ?H = "\<lambda>p s w. \<sigma> p (Y p s w)"
  have Hp: "ito_param_progressive P ?H" by (rule ito_param_compose_progressive[OF Y \<sigma>m])
  have \<sigma>c: "continuous_on UNIV (\<sigma> p)" if p: "p \<in> space P" for p
  proof -
    have "\<forall>x y. \<bar>\<sigma> p x - \<sigma> p y\<bar> \<le> L p * \<bar>x - y\<bar>" "0 \<le> L p"
      using coeffs[OF p] unfolding ito_lipschitz_coeffs_def by auto
    then have "(L p)-lipschitz_on UNIV (\<sigma> p)" by (intro lipschitz_onI) (auto simp: dist_real_def)
    then show ?thesis by (rule lipschitz_on_continuous_on)
  qed
  have Hc: "AE w in M. continuous_on {0..} (\<lambda>s. ?H p s w)" if p: "p \<in> space P" for p
    using Yc[OF p] by eventually_elim (rule continuous_on_compose2[OF \<sigma>c[OF p]], auto)
  have Hb: "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((?H p s w)\<^sup>2) \<partial>M) \<partial>restrict_space lborel {0<..T}) < \<infinity>"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_picard W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "K p" by (rule pic[OF p T])
    let ?g = "\<lambda>w. K p * (1 + ito_S2_sup T (Y p) w)"
    have g: "?g \<in> ito_L2_space M" by (rule pc.brownian_picard_growth_dominator[OF YS[OF p T]])
    have gi: "integrable M (\<lambda>w. (?g w)\<^sup>2)" using g by (simp add: ito_L2_space_iff)
    have bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?H p s w\<bar> \<le> ?g w"
      by (rule pc.brownian_picard_input_bound[where c="\<lambda>_. \<sigma> p", OF YS[OF p T]]) (auto intro: pc.state_growth(2))
    let ?c = "\<integral>\<^sup>+w. ennreal ((?g w)\<^sup>2) \<partial>M"
    have c: "?c < \<infinity>" using nn_integral_eq_integral[OF gi] by simp
    have "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((?H p s w)\<^sup>2) \<partial>M) \<partial>restrict_space lborel {0<..T}) \<le>
        (\<integral>\<^sup>+s. ?c \<partial>restrict_space lborel {0<..T})"
    proof (rule nn_integral_mono)
      fix s assume "s \<in> space (restrict_space lborel {0<..T})"
      then have s: "s \<in> {0..T}" by (auto simp: space_restrict_space)
      show "(\<integral>\<^sup>+w. ennreal ((?H p s w)\<^sup>2) \<partial>M) \<le> ?c"
      proof (rule nn_integral_mono_AE)
        show "AE w in M. ennreal ((?H p s w)\<^sup>2) \<le> ennreal ((?g w)\<^sup>2)"
          using bd
        proof eventually_elim
          fix w assume "\<forall>s\<in>{0..T}. \<bar>?H p s w\<bar> \<le> ?g w"
          then have "\<bar>?H p s w\<bar> \<le> ?g w" using s by blast
          then have "(?H p s w)\<^sup>2 \<le> (?g w)\<^sup>2" by (metis abs_ge_zero abs_le_square_iff abs_of_nonneg order_trans)
          then show "ennreal ((?H p s w)\<^sup>2) \<le> ennreal ((?g w)\<^sup>2)" by (rule ennreal_leI)
        qed
      qed
    qed
    also have "\<dots> = ?c * ennreal T"
      using T by (simp add: nn_integral_const emeasure_restrict_space space_restrict_space)
    also have "\<dots> < \<infinity>" using c by (simp add: ennreal_mult_less_top)
    finally show ?thesis .
  qed
  obtain J where Jp: "ito_param_progressive P J"
    and Jc: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
    and Ji: "\<And>p Q T t. p \<in> space P \<Longrightarrow> predictable_process M ?A 0 Q \<Longrightarrow>
      (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H p s w) \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      J p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t"
    by (rule ito_integral_param[OF Hp Hc Hb]) blast+
  define Y' where "Y' p t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) + J p t w" for p t w
  have Dp: "ito_param_progressive P (\<lambda>p t w. LINT s:{0<..t}|lborel. b p (Y p s w))"
    unfolding ito_param_progressive_def
    using Y by (auto simp: ito_param_progressive_def intro!: param_drift_measurable[OF _ bm])
  have Y'p: "ito_param_progressive P Y'"
    unfolding Y'_def
    by (intro ito_param_add_progressive ito_param_const_progressive[OF \<xi>m] Dp Jp)
  have main: "\<exists>U. brownian_picard.brownian_picard_rep W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w) \<and> Y' p \<in> AB.ito_S2_space T"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_picard W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "K p" by (rule pic[OF p T])
    obtain U where U: "pc.brownian_picard_rep (Y p) U" by (rule pc.brownian_picard_rep_exists[OF YS[OF p T]])
    then obtain B Q JU where B: "predictable_process M ?A 0 B" "AE w in M. \<forall>t\<in>{0..T}. B t w = b p (Y p t w)"
      and JU: "ito_sde_integral_witness M ?A X (\<lambda>t _. t) T (\<lambda>_. \<sigma> p) (Y p) Q JU"
      and Ueq: "U = (\<lambda>t w. \<xi> p w + ito_drift_prefix T B t w + JU t w)"
      unfolding pc.brownian_picard_rep_def by blast
    have Q: "predictable_process M ?A 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> p (Y p s w)"
      "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M ?A (\<lambda>t _. t) T)"
      "AE w in M. continuous_on {0..} (\<lambda>t. JU t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> JU t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t"
      using JU unfolding ito_sde_integral_witness_def by blast+
    have Jt: "J p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t" if "t \<in> {0..T}" for t
      by (rule Ji[OF p Q(1) Q(2) that])
    have JJ: "AE w in M. J p t w = JU t w" if t: "t \<in> {0..T}" for t
    proof -
      from t have "0 \<le> t" "t \<le> T" by auto
      from pc.energy.ito_integral_at_class[OF this Q(3)] obtain Z where
        "Z \<in> ito_L2_space M" "ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t = ito_L2_class M Z"
        by blast
      then have "AE w in M. J p t w = Z w" "AE w in M. JU t w = Z w"
        using Jt[OF t] Q(5)[OF t] by (auto simp: ito_L2_class_def)
      then show ?thesis by eventually_elim simp
    qed
    have "AE w in M. \<forall>q\<in>{0..T} \<inter> \<rat>. J p q w = JU q w"
      by (rule AE_ball_countable[THEN iffD2]) (auto intro: JJ simp: countable_rat)
    then have JJ': "AE w in M. \<forall>t\<in>{0..T}. J p t w = JU t w"
      using Jc[OF p] Q(4)
    proof eventually_elim
      fix w assume e: "\<forall>q\<in>{0..T} \<inter> \<rat>. J p q w = JU q w" and c1: "continuous_on {0..} (\<lambda>t. J p t w)"
        and c2: "continuous_on {0..} (\<lambda>t. JU t w)"
      show "\<forall>t\<in>{0..T}. J p t w = JU t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        show "J p t w = JU t w"
          by (rule ito_eq_on_rat[where T=T, OF continuous_on_subset[OF c1] continuous_on_subset[OF c2] _ t])
            (use e in auto)
      qed
    qed
    have eq: "AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w"
      using JJ' B(2)
    proof eventually_elim
      fix w assume j: "\<forall>t\<in>{0..T}. J p t w = JU t w" and e: "\<forall>t\<in>{0..T}. B t w = b p (Y p t w)"
      show "\<forall>t\<in>{0..T}. Y' p t w = U t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(LINT s:{0<..t}|lborel. B s w) = (LINT s:{0<..t}|lborel. b p (Y p s w))"
          by (rule set_lebesgue_integral_cong) (use e t in auto)
        then show "Y' p t w = U t w"
          using t j by (simp add: Y'_def Ueq ito_drift_prefix_def min.absorb1)
      qed
    qed
    have US: "U \<in> AB.ito_S2_space T" by (rule pc.brownian_picard_rep_S2[OF YS[OF p T] U])
    have ad: "adapted_on {0..T} ?A (Y' p) borel"
      using ito_param_progressive_section(2)[OF Y'p p] unfolding adapted_def adapted_on_def by auto
    have S2: "Y' p \<in> AB.ito_S2_space T"
    proof (rule AB.ito_S2_spaceI_bound[OF T ad _ AB.ito_S2_spaceD(3)[OF US]])
      show "AE w in M. continuous_on {0..T} (\<lambda>t. Y' p t w)"
        using eq AB.ito_S2_spaceD(2)[OF US] by eventually_elim (metis (no_types, lifting) continuous_on_cong)
      show "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y' p t w\<bar> \<le> ito_S2_sup T U w"
        using eq AB.ito_S2_spaceD(2)[OF US] by eventually_elim (use ito_S2_value_le[OF T, where Y=U] in auto)
    qed
    show ?thesis using U eq S2 by blast
  qed
  show thesis
    by (rule that[OF Y'p]) (use main in blast)+
qed

text \<open>Parametric solutions by Picard iteration. The coefficients are time-homogeneous:
  @{thm [source] ito_integral_param} needs integrands with continuous paths, which holds for
  a Lipschitz coefficient applied to a continuous iterate. This is all the local flow needs.\<close>

theorem ito_lipschitz_solution_param:
  fixes P :: "'p measure" and b \<sigma> :: "'p \<Rightarrow> real \<Rightarrow> real" and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> real"
  assumes coeffs: "\<And>p. p \<in> space P \<Longrightarrow> ito_lipschitz_coeffs (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (L p) (K p)"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<xi>m: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and \<xi>2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (\<xi> p w)\<^sup>2)"
  obtains Y where "ito_param_progressive P Y"
    and "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)"
    and "\<And>p. p \<in> space P \<Longrightarrow>
      ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p)"
proof -
  let ?A = "ito_augment M F"
  interpret AB: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  have \<xi>A: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF \<xi>m that] by simp
  have \<xi>L: "\<xi> p \<in> ito_L2_space M" if "p \<in> space P" for p
    unfolding ito_L2_space_iff using measurable_from_subalg[OF AB.subalgebra_F \<xi>A[OF that]] \<xi>2[OF that] by simp
  have pic: "brownian_picard W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (L p) (K p)" if "p \<in> space P" "0 \<le> T" for p T
    by (rule AB.ito_lipschitz_coeffs_picard[OF coeffs[OF that(1)] that(2) \<xi>A[OF that(1)] \<xi>L[OF that(1)]])
  \<comment> \<open>The solutions for each parameter.\<close>
  have "\<forall>p\<in>space P. \<exists>Z. ito_strong_solution M ?A X (\<lambda>t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) Z"
    using ito_lipschitz_solution_continuous[OF coeffs \<xi>A \<xi>L] by metis
  then obtain Z where Zsol: "\<And>p. p \<in> space P \<Longrightarrow> ito_strong_solution M ?A X (\<lambda>t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Z p)"
    by metis
  have ZS: "Z p \<in> AB.ito_S2_space T" if "p \<in> space P" "0 \<le> T" for p T
    by (rule ito_flow_solution_S2[OF coeffs[OF that(1)] that(2) \<xi>A[OF that(1)] \<xi>L[OF that(1)] Zsol[OF that(1)]])
  \<comment> \<open>The Picard iterates.\<close>
  define inv where "inv Y \<longleftrightarrow> ito_param_progressive P Y \<and> (\<forall>p\<in>space P. \<forall>T\<ge>0. Y p \<in> AB.ito_S2_space T)"
    for Y :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  define rel where "rel Y Y' \<longleftrightarrow> inv Y' \<and> (\<forall>p\<in>space P. \<forall>T\<ge>0. \<exists>U.
    brownian_picard.brownian_picard_rep W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and>
    (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w))" for Y Y' :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  have step: "\<exists>Y'. rel Y Y'" if invY: "inv Y" for Y
  proof -
    obtain Y' where "ito_param_progressive P Y'"
      "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> AB.ito_S2_space T"
      "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> \<exists>U. brownian_picard.brownian_picard_rep W ?A T (\<xi> p)
         (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and> (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
      by (rule ito_param_picard_step[OF coeffs bm \<sigma>m \<xi>m \<xi>2, where Y=Y]) (use invY in \<open>auto simp: inv_def\<close>)
    then show ?thesis unfolding rel_def inv_def by blast
  qed
  define it where "it = rec_nat (\<lambda>p t w. \<xi> p w) (\<lambda>_ Y. SOME Y'. rel Y Y')"
  have it0: "it 0 = (\<lambda>p t w. \<xi> p w)" and itS: "it (Suc n) = (SOME Y'. rel (it n) Y')" for n
    by (simp_all add: it_def)
  have inv0: "inv (it 0)"
    unfolding inv_def it0
  proof (intro conjI ito_param_const_progressive[OF \<xi>m] ballI allI impI)
    fix p T assume p: "p \<in> space P" and T: "(0::real) \<le> T"
    show "(\<lambda>t w. \<xi> p w) \<in> AB.ito_S2_space T"
    proof (rule AB.ito_S2_spaceI_bound[OF T _ _ _, where g="\<lambda>w. \<bar>\<xi> p w\<bar>"])
      show "adapted_on {0..T} ?A (\<lambda>t w. \<xi> p w) borel"
        unfolding adapted_on_def by (auto intro: AB.measurable_F_mono[OF _ \<xi>A[OF p]])
      show "(\<lambda>w. \<bar>\<xi> p w\<bar>) \<in> ito_L2_space M" using \<xi>L[OF p] by (auto simp: ito_L2_space_iff)
    qed simp_all
  qed
  have invrel: "inv (it n) \<and> rel (it n) (it (Suc n))" for n
  proof (induction n)
    case 0
    then show ?case using inv0 step[OF inv0] by (simp add: itS[of 0] someI_ex)
  next
    case (Suc n)
    then have "inv (it (Suc n))" by (simp add: rel_def)
    then show ?case using step by (simp add: itS[of "Suc n"] someI_ex)
  qed
  have itP: "ito_param_progressive P (it n)" for n using invrel[of n] by (simp add: inv_def)
  have itS2: "it n p \<in> AB.ito_S2_space T" if "p \<in> space P" "0 \<le> T" for n p T
    using invrel[of n] that by (simp add: inv_def)
  \<comment> \<open>Convergence of the iterates for each parameter.\<close>
  let ?d = "\<lambda>n p t w. it n p t w - Z p t w"
  have conv: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal. (\<forall>k. D k \<in> borel_measurable M) \<and>
      (\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>it k p t w - Z p t w\<bar> \<le> D k w) \<and>
      (\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0" if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_picard W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "K p" by (rule pic[OF p T])
    have dS: "?d n p \<in> AB.ito_S2_space T" for n
      by (rule AB.ito_S2_diff[OF T itS2[OF p T] ZS[OF p T]])
    obtain V where V: "pc.brownian_picard_rep (Z p) V" by (rule pc.brownian_picard_rep_exists[OF ZS[OF p T]])
    have VZ: "AE w in M. \<forall>t\<in>{0..T}. V t w = Z p t w"
    proof -
      obtain P1 J1 where P1: "ito_sde_integral_witness M ?A X (\<lambda>t _. t) T (\<lambda>_. \<sigma> p) (Z p) P1 J1"
        and V1: "AE w in M. \<forall>t\<in>{0..T}. V t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Z p s w)) + J1 t w"
        by (rule pc.brownian_picard_rep_equation[OF ZS[OF p T] V]) blast
      obtain P2 J2 where P2: "ito_sde_integral_witness M ?A X (\<lambda>t _. t) T (\<lambda>_. \<sigma> p) (Z p) P2 J2"
        and Z2: "AE w in M. \<forall>t\<in>{0..T}. Z p t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Z p s w)) + J2 t w"
        using ito_strong_solutionD[OF Zsol[OF p] T] unfolding ito_strong_solution_on_def by blast
      show ?thesis by (rule pc.brownian_picard_rep_compare[OF P1 P2 _ V1 Z2]) simp
    qed
    define C where "C = 2 * (L p)\<^sup>2 * (T + 4)"
    have C: "0 \<le> C" unfolding C_def using T by simp
    let ?m = "\<lambda>n u. ito_S2_moment M u (?d n p)"
    have mstep: "?m (Suc n) u \<le> C * (LINT s:{0..u}|lborel. ?m n s)" if u: "u \<in> {0..T}" for n u
    proof -
      obtain U where U: "pc.brownian_picard_rep (it n p) U"
        and eqU: "AE w in M. \<forall>t\<in>{0..T}. it (Suc n) p t w = U t w"
        using invrel[of n] p T unfolding rel_def by blast
      have US: "U \<in> AB.ito_S2_space T" by (rule pc.brownian_picard_rep_S2[OF itS2[OF p T] U])
      have VS: "V \<in> AB.ito_S2_space T" by (rule pc.brownian_picard_rep_S2[OF ZS[OF p T] V])
      have uv: "(\<lambda>t w. U t w - V t w) \<in> AB.ito_S2_space u"
        by (rule AB.ito_S2_space_prefix[OF u AB.ito_S2_diff[OF T US VS]])
      have du: "?d (Suc n) p \<in> AB.ito_S2_space u" by (rule AB.ito_S2_space_prefix[OF u dS])
      have "?m (Suc n) u = ito_S2_moment M u (\<lambda>t w. U t w - V t w)"
        unfolding ito_S2_moment_def
      proof (rule integral_cong_AE)
        show "(\<lambda>w. (ito_S2_sup u (?d (Suc n) p) w)\<^sup>2) \<in> borel_measurable M"
          using AB.ito_S2_spaceD(3)[OF du] unfolding ito_L2_space_iff by (auto intro!: borel_measurable_power)
        show "(\<lambda>w. (ito_S2_sup u (\<lambda>t w. U t w - V t w) w)\<^sup>2) \<in> borel_measurable M"
          using AB.ito_S2_spaceD(3)[OF uv] unfolding ito_L2_space_iff by (auto intro!: borel_measurable_power)
        show "AE w in M. (ito_S2_sup u (?d (Suc n) p) w)\<^sup>2 = (ito_S2_sup u (\<lambda>t w. U t w - V t w) w)\<^sup>2"
          using eqU VZ
        proof eventually_elim
          fix w assume "\<forall>t\<in>{0..T}. it (Suc n) p t w = U t w" "\<forall>t\<in>{0..T}. V t w = Z p t w"
          then have "ito_S2_sup u (?d (Suc n) p) w = ito_S2_sup u (\<lambda>t w. U t w - V t w) w"
            using u by (intro ito_S2_sup_cong) auto
          then show "(ito_S2_sup u (?d (Suc n) p) w)\<^sup>2 = (ito_S2_sup u (\<lambda>t w. U t w - V t w) w)\<^sup>2" by simp
        qed
      qed
      also have "\<dots> \<le> 2 * (L p)\<^sup>2 * (u + 4) * (LINT s:{0..u}|lborel. ?m n s)"
        by (rule pc.brownian_picard_diff_prefix_volterra[OF itS2[OF p T] ZS[OF p T] U V u])
      also have "\<dots> \<le> C * (LINT s:{0..u}|lborel. ?m n s)"
      proof (rule mult_right_mono)
        show "2 * (L p)\<^sup>2 * (u + 4) \<le> C" unfolding C_def using u by (intro mult_left_mono) auto
        show "0 \<le> (LINT s:{0..u}|lborel. ?m n s)"
          unfolding set_lebesgue_integral_def
          by (rule Bochner_Integration.integral_nonneg) (simp add: ito_S2_moment_nonneg)
      qed
      finally show ?thesis .
    qed
    have mb: "?m n T \<le> (C * T) ^ n / fact n * ?m 0 T" for n
    proof (rule volterra_iterate_bound[where m="?m" and T=T, OF C _ _ mstep])
      show "?m 0 u \<le> ?m 0 T" if "u \<in> {0..T}" for u
        by (rule AB.ito_S2_moment_mono[OF dS that]) (use that T in auto)
      show "set_integrable lborel {0..u} (?m n)" if "u \<in> {0..T}" for n u
        by (rule AB.ito_S2_moment_integrable(1)[OF dS that])
    qed (use T in auto)
    define D where "D k w = ennreal (ito_S2_sup T (?d k p) w)" for k w
    have supL: "ito_S2_sup T (?d k p) \<in> ito_L2_space M" for k by (rule AB.ito_S2_spaceD(3)[OF dS])
    show ?thesis
    proof (intro exI[of _ D] conjI allI)
      show "D k \<in> borel_measurable M" for k
        using supL[of k] unfolding D_def ito_L2_space_iff by simp
      show "AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>it k p t w - Z p t w\<bar> \<le> D k w" for k
        using AB.ito_S2_spaceD(2)[OF dS[of k]]
        by eventually_elim (auto simp: D_def intro!: ennreal_leI ito_S2_value_le[OF T, where Y="?d k p"])
      let ?e = "\<lambda>k. \<integral>w. ito_S2_sup T (?d k p) w \<partial>M"
      have ie: "(\<integral>\<^sup>+w. D k w \<partial>M) = ennreal (?e k)" for k
        unfolding D_def
        by (rule nn_integral_eq_integral) (use supL[of k] in \<open>auto simp: ito_L2_space_iff ito_S2_sup_nonneg intro: natural.square_integrable_imp_integrable\<close>)
      have ie2: "?e k \<le> sqrt ((C * T) ^ k / fact k * ?m 0 T)" for k
      proof -
        have "(?e k)\<^sup>2 \<le> ?m k T"
          using AB.expectation_abs_square_le[OF supL[of k]]
          by (simp add: ito_S2_moment_def ito_S2_sup_nonneg)
        also have "\<dots> \<le> (C * T) ^ k / fact k * ?m 0 T" by (rule mb)
        finally show ?thesis by (rule real_le_rsqrt)
      qed
      have e0: "0 \<le> ?e k" for k by (simp add: ito_S2_sup_nonneg)
      have "(\<lambda>k. sqrt ((C * T) ^ k / fact k * ?m 0 T)) \<longlonglongrightarrow> sqrt (0 * ?m 0 T)"
        by (intro tendsto_real_sqrt tendsto_mult power_div_fact_tendsto_zero tendsto_const)
      then have l: "(\<lambda>k. sqrt ((C * T) ^ k / fact k * ?m 0 T)) \<longlonglongrightarrow> 0" by simp
      have "?e \<longlonglongrightarrow> 0"
      proof (rule tendsto_sandwich[OF _ _ tendsto_const l])
        show "\<forall>\<^sub>F k in sequentially. 0 \<le> ?e k" using e0 by (intro always_eventually) blast
        show "\<forall>\<^sub>F k in sequentially. ?e k \<le> sqrt ((C * T) ^ k / fact k * ?m 0 T)"
          using ie2 by (intro always_eventually) blast
      qed
      then show "(\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0"
        unfolding ie using tendsto_ennrealI[of ?e 0] by simp
    qed
  qed
  have itc: "AE w in M. continuous_on {0..} (\<lambda>t. it k p t w)" if "p \<in> space P" for k p
    by (rule ito_param_S2_continuous[OF itS2[OF that]])
  have itZm: "\<And>k t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). it k p s w) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    using itP unfolding ito_param_progressive_def by blast
  obtain Y where Ym: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). Y p s w) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    and Yc: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)"
    and YZ: "\<And>p T t. p \<in> space P \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> AE w in M. Y p t w = Z p t w"
    by (rule natural.param_limit_version[where G="?A" and Z=it and I="\<lambda>p T. Z p", OF AB.subalgebra_F itZm itc conv])
      blast+
  have Yp: "ito_param_progressive P Y" unfolding ito_param_progressive_def using Ym by blast
  show thesis
  proof (rule that[OF Yp Yc])
    fix p assume p: "p \<in> space P"
    have Zc: "AE w in M. continuous_on {0..} (\<lambda>t. Z p t w)"
      by (rule ito_param_S2_continuous[OF ZS[OF p]])
    have "AE w in M. \<forall>q\<in>{0..} \<inter> \<rat>. Y p q w = Z p q w"
      by (rule AE_ball_countable[THEN iffD2]) (auto intro: YZ[OF p] simp: countable_rat)
    then have eq: "AE w in M. \<forall>t\<ge>0. Z p t w = Y p t w"
      using Yc[OF p] Zc
    proof eventually_elim
      fix w assume e: "\<forall>q\<in>{0..} \<inter> \<rat>. Y p q w = Z p q w" and c1: "continuous_on {0..} (\<lambda>t. Y p t w)"
        and c2: "continuous_on {0..} (\<lambda>t. Z p t w)"
      show "\<forall>t\<ge>0. Z p t w = Y p t w"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        have "Y p t w = Z p t w"
          by (rule ito_eq_on_rat[where T=t, OF continuous_on_subset[OF c1] continuous_on_subset[OF c2]])
            (use e t in auto)
        then show "Z p t w = Y p t w" by simp
      qed
    qed
    show "ito_strong_solution M ?A X (\<lambda>t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p)"
      by (rule ito_strong_solution_AE_cong[OF Zsol[OF p] ito_param_progressive_section(2)[OF Yp p] eq])
  qed
qed

subsection \<open>The parametric local flow\<close>

text \<open>A parametric flow is jointly measurable in the parameter, and for each parameter
  value it is indistinguishable from a flow in the sense of @{const ito_lsde_flow}. Asking
  for every member to be itself a flow (continuous for every outcome) is too strong: the
  outcomes where a limit construction fails form a set with null sections in the
  parameter, and such a set need not belong to the product of the parameter algebra with
  the augmented algebra (the diagonal of the unit square is an example), so it cannot be
  removed while keeping joint progressive measurability.\<close>

text \<open>The domain of the parameter-dependent equation, and the measurability required of
  its coefficients. The distance to the complement of the section is assumed measurable:
  it makes the compact exhaustion of the sections measurable in the parameter.\<close>

definition ito_lsde_param_coeffs ::
  "'p measure \<Rightarrow> ('p \<Rightarrow> real set) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> bool" where
  "ito_lsde_param_coeffs P G b \<sigma> \<longleftrightarrow>
    (\<forall>p\<in>space P. open (G p) \<and> ito_lsde_coeffs (G p) (b p) (\<sigma> p)) \<and>
    {(p, x). p \<in> space P \<and> x \<in> G p} \<in> sets (P \<Otimes>\<^sub>M borel) \<and>
    (\<lambda>(p, x). infdist x (- G p)) \<in> borel_measurable (P \<Otimes>\<^sub>M borel) \<and>
    (\<lambda>(p, x). b p x) \<in> borel_measurable (restrict_space (P \<Otimes>\<^sub>M borel) {(p, x). p \<in> space P \<and> x \<in> G p}) \<and>
    (\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (restrict_space (P \<Otimes>\<^sub>M borel) {(p, x). p \<in> space P \<and> x \<in> G p})"

definition ito_lsde_param_flow ::
  "'p measure \<Rightarrow> ('p \<Rightarrow> real set) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> real) \<Rightarrow>
    ('p \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta> \<longleftrightarrow>
    (\<forall>p\<in>space P. \<exists>\<Phi>' \<zeta>'. ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>' \<and>
       (AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w))) \<and>
    (\<forall>t\<ge>0. (\<lambda>((p, x), s, w). \<Phi> p x s w) \<in> borel_measurable
       (restrict_space (P \<Otimes>\<^sub>M borel) {(p, x). p \<in> space P \<and> x \<in> G p}
          \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)) \<and>
    (\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
       sets (restrict_space (P \<Otimes>\<^sub>M borel) {(p, x). p \<in> space P \<and> x \<in> G p} \<Otimes>\<^sub>M ito_augment M F t))"

theorem ito_lsde_param_flow_exists:
  assumes "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
  \<comment> \<open>Sketch. (1) Parametric Lipschitz flow: apply ito_lipschitz_solution_param with
    parameter space P \<Otimes> borel (initial value x) to the cut-off coefficients; per p
    take the continuous modification in x along dyadic x (as in ito_flow_exists /
    kolmogorov_dyadic_holder), defined as a limit, hence jointly measurable; off the
    (jointly measurable, per-p null) convergence set use \<Phi> p x t w = x.
    (2) Cut-offs: the exhaustion ito_lsde_exhaust (G p) n is measurable in (p, x) by the
    infdist assumption; the cut-off coefficients (ito_lsde_cutoff) are then jointly
    measurable and globally Lipschitz for each p.
    (3) Glue as in ito_lsde_flow_exists (ito_lsde_glue, ito_lsde_tau); every step is a
    countable operation, so joint measurability in p carries through; the per-p
    properties are ito_lsde_flow_exists's proof applied at each p (factor that proof
    into a lemma taking the cut-off flows as input, in this theory).
    Step (1) is available: ito_lipschitz_solution_param (time-homogeneous coefficients) with
    parameter space P \<Otimes> borel and initial value x.
    Obstacle (found 2026-12-05). The conjunct on the sets where the lifetime is at most t
    needs, at each t, a set in the product of the parameter algebra with ito_augment M F t.
    The hitting-time formula over rational times (ito_hitting_time_le_iff_rat) is exact only
    for paths continuous on [0, t]; the jointly measurable flows obtained from limits are
    continuous only almost surely for each p, and the failure set cannot be removed jointly
    (see the remark above). Detecting failure in a past-measurable way and stopping the
    lifetime there runs into the lack of right-continuity of ito_augment M F: an infimum of
    times is a stopping time only if its sublevel sets are determined by the past. Possible
    routes: (a) construct the cut-off flows with every path continuous on [0, S(p, w)] for
    a failure time S whose sublevel sets are past-measurable (closed modulus conditions on a
    dyadic space-time grid); (b) weaken the two progressive conjuncts of
    ito_lsde_param_flow to joint measurability on the product with M, which is what
    the skew-product semantics needs and follows from countable formulas directly.\<close>
  sorry

text \<open>The flow can be built in the augmented natural filtration of the Brownian motion, so
  that it is independent of the initial algebra. A random parameter chosen at time 0 is then
  handled by freezing (@{text indep_freeze} in @{theory Ito_Integral.Indep_Freeze}) instead of random coefficients.\<close>

theorem ito_lsde_param_flow_exists_natural:
  assumes "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and "\<And>p x t. p \<in> space P \<Longrightarrow> x \<in> G p \<Longrightarrow>
      (\<lambda>w. \<Phi> p x t w) \<in> borel_measurable (ito_augment M (real_natural_filtration M W) (max 0 t))"
    and "\<And>p x. p \<in> space P \<Longrightarrow> x \<in> G p \<Longrightarrow>
      ito_stopping_time M (ito_augment M (real_natural_filtration M W)) (\<zeta> p x)"
  \<comment> \<open>Sketch:
    W is a relative Brownian motion for its own natural filtration (find the lemma; cf.
    canonical.natural_driver in Ito_Brownian); apply ito_lsde_param_flow_exists in that
    locale instance. The resulting flow is also a flow for F: augmented natural \<subseteq>
    ito_augment M F, and strong solutions transfer to the larger filtration (prove a
    transfer lemma for ito_strong_solution if none exists: the stochastic integral of a
    process adapted to a smaller filtration for which W is still Brownian agrees).\<close>
  sorry

end

end
