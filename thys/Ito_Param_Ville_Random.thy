theory Ito_Param_Ville_Random
  imports Ito_Integral.Ito_Param_Flow_Vector Ito_Integral.Ito_Natural_Freeze
    Ito_Integral.Ito_Dynkin_Vector Ito_Integral.Indep_Freeze
begin

section \<open>Ville's inequality from a random initial value, for a natural parametric kernel\<close>

text \<open>For a fixed parameter, a parametric vector flow gives, for every initial value, a
  solution of the equation. A threshold event for the flow is jointly measurable in the
  initial value and the outcome (in the natural future algebra). Ville's inequality holds for
  each fixed initial value; freezing an initial value that is measurable for the ambient
  initial algebra, which is independent of the natural future algebra, then gives the bound
  for the random start. The initial value stays outside the almost-sure quantifier, no common
  null set over initial values is used, and there is no continuity in the initial value.\<close>

subsection \<open>A \<open>C\<^sup>2\<close> function may be changed away from the open set\<close>

lemma ito_c2_on_md_cong_open:
  assumes S: "open S" and e: "\<And>x. x \<in> S \<Longrightarrow> f x = g x"
  shows "ito_c2_on_md S f Df D2f \<longleftrightarrow> ito_c2_on_md S g Df D2f"
proof -
  have "(f has_derivative blinfun_apply (Df x)) (at x) \<longleftrightarrow> (g has_derivative blinfun_apply (Df x)) (at x)"
    if x: "x \<in> S" for x
  proof -
    show ?thesis
      by (intro iffI; erule has_derivative_transform_within_open[OF _ S x]; simp add: e)
  qed
  then show ?thesis unfolding ito_c2_on_md_def by blast
qed

subsection \<open>The crossing event\<close>

definition pflow_cross :: "('p \<Rightarrow> 'v::euclidean_space set) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> 'p \<Rightarrow> ('v \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> bool" where
  "pflow_cross G \<Phi> \<zeta> p f c x w \<longleftrightarrow> x \<in> G p \<and> pflow_good G \<Phi> \<zeta> p x w \<and>
     (\<exists>q\<in>\<rat>. 0 < q \<and> ennreal q < \<zeta> p x w \<and> c < f (pflow_reg \<Phi> p x q w))"

context relative_brownian_motion
begin

abbreviation (input) natural_kernel_md where
  "natural_kernel_md P G b \<sigma> \<Phi> \<zeta> \<equiv> ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta> \<and>
     natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z)) \<and>
     (\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}
        \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t))"

lemma natural_kernel_md_data:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>"
    and prog: "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t)"
  shows "(\<lambda>((p, v), w). \<zeta> p v w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)
      (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)
      (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w \<and> pflow_has_left \<Phi> \<zeta> p v w)"
    and "(\<lambda>((p, v), t, w). pflow_reg \<Phi> p v (max 0 t) w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ito_natural_future)"
    and "(\<lambda>((p, v), w). pflow_left \<Phi> \<zeta> p v w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)"
proof -
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)" and ?A = ito_natural_future
  let ?B = "?PB \<Otimes>\<^sub>M ?A"
  have progt: "(\<lambda>((p, v), s, w). \<Phi> p v s w) \<in>
      borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A)" if t: "0 \<le> t" for t
  proof -
    let ?R = "restrict_space borel {0..t}"
    have id: "(\<lambda>z. (fst z, snd z)) \<in> ?PB \<Otimes>\<^sub>M ?R \<Otimes>\<^sub>M ?A \<rightarrow>\<^sub>M
        ?PB \<Otimes>\<^sub>M ?R \<Otimes>\<^sub>M ito_augment M past t"
      by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd natural_augment_future_pair_ident])
    have "(\<lambda>(z, s, w). \<Phi> (fst z) (snd z) s w) \<in>
        borel_measurable (?PB \<Otimes>\<^sub>M ?R \<Otimes>\<^sub>M ito_augment M past t)"
      using prog t unfolding natural_driver.ito_param_progressive_def by blast
    from measurable_compose[OF id this] show ?thesis by (simp add: case_prod_unfold)
  qed
  have sp: "space ?A = space M" using subalgebra_ito_natural_future by (simp add: subalgebra_def)
  show z: "(\<lambda>((p, v), w). \<zeta> p v w) \<in> borel_measurable ?B"
  proof (rule borel_measurableI_le)
    fix y :: ennreal
    show "{z \<in> space ?B. (\<lambda>((p, v), w). \<zeta> p v w) z \<le> y} \<in> sets ?B"
    proof (cases y rule: ennreal_cases)
      case (real r)
      let ?E = "{((p, v), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p v w \<le> ennreal r}"
      have "(\<lambda>z. z) -` ?E \<inter> space ?B \<in> sets ?B"
        by (rule measurable_sets[OF natural_augment_future_pair_ident st[OF real(1)]])
      moreover have "(\<lambda>z. z) -` ?E \<inter> space ?B = {z \<in> space ?B. (\<lambda>((p, v), w). \<zeta> p v w) z \<le> y}"
        using real by (auto simp: space_pair_measure sp)
      ultimately show ?thesis by simp
    qed simp
  qed
  note U = ito_lsde_param_exhaust_measurable[OF co]
  show "Measurable.pred ?B (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w)"
    by (rule pflow_good_measurable[OF progt z U])
  show "Measurable.pred ?B (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w \<and> pflow_has_left \<Phi> \<zeta> p v w)"
    by (rule pflow_good_left_measurable[OF progt z U])
  show "(\<lambda>((p, v), t, w). pflow_reg \<Phi> p v (max 0 t) w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A)"
    by (rule pflow_reg_measurable[OF progt])
  show "(\<lambda>((p, v), w). pflow_left \<Phi> \<zeta> p v w) \<in> borel_measurable ?B"
    by (rule pflow_left_measurable[OF progt z U])
qed

lemma pflow_cross_natural_measurable:
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>" and K: "natural_kernel_md P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P" and f: "f \<in> borel_measurable borel"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M ito_natural_future) (\<lambda>(x, w). pflow_cross G \<Phi> \<zeta> p f c x w)"
proof -
  let ?A = ito_natural_future
  let ?B = "(borel :: 'v measure) \<Otimes>\<^sub>M ?A"
  have prog: "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t)"
    using K by blast+
  note N = natural_kernel_md_data[OF co prog st]
  have lift: "(\<lambda>z. ((p, fst z), snd z)) \<in> ?B \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ?A"
    using p by measurable
  have lift_t: "(\<lambda>z. ((p, fst z), (q::real), snd z)) \<in> ?B \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A" for q
    using p by measurable
  have zm[measurable]: "(\<lambda>z. \<zeta> p (fst z) (snd z)) \<in> borel_measurable ?B"
    using measurable_compose[OF lift N(1)] by simp
  have gm[measurable]: "Measurable.pred ?B (\<lambda>z. pflow_good G \<Phi> \<zeta> p (fst z) (snd z))"
    using measurable_compose[OF lift N(2)] by simp
  have Gm[measurable]: "Measurable.pred ?B (\<lambda>z. fst z \<in> G p)"
  proof -
    have "open (G p)" using co p unfolding ito_lsde_param_coeffs_def by blast
    then have "Measurable.pred (borel :: 'v measure) (\<lambda>x. x \<in> G p)"
      by (simp add: pred_def borel_open)
    then show ?thesis by (rule measurable_compose[OF measurable_fst])
  qed
  have tm: "Measurable.pred ?B (\<lambda>z. 0 < q \<and> ennreal q < \<zeta> p (fst z) (snd z) \<and>
      c < f (pflow_reg \<Phi> p (fst z) q (snd z)))" for q
  proof (cases "0 < q")
    case True
    have "(\<lambda>z. pflow_reg \<Phi> p (fst z) q (snd z)) \<in> borel_measurable ?B"
      using measurable_compose[OF lift_t N(4), of q] True by simp
    from measurable_compose[OF this f] show ?thesis by measurable
  qed simp
  have ex: "Measurable.pred ?B (\<lambda>z. \<exists>r::rat. 0 < real_of_rat r \<and> ennreal (real_of_rat r) < \<zeta> p (fst z) (snd z) \<and>
      c < f (pflow_reg \<Phi> p (fst z) (real_of_rat r) (snd z)))"
    by (intro pred_intros_countable(2)) (rule tm)
  show ?thesis unfolding pflow_cross_def case_prod_unfold
    using ex by (simp add: Rats_def) measurable
qed

subsection \<open>Random-start Ville inequality\<close>

theorem ville_natural_kernel_md_random:
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>" and K: "natural_kernel_md P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P"
    and f2: "ito_c2_on_md (G p) f Df D2f" and fm: "f \<in> borel_measurable borel"
    and nn: "\<And>x. x \<in> G p \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G p \<Longrightarrow> ito_generator_md (b p) (\<lambda>_::unit. \<sigma> p) Df D2f x \<le> 0"
    and c: "0 < c"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
  defines "E \<equiv> {w\<in>space M. w \<in> A \<and> (c \<le> f (R w) \<or>
                 (\<forall>n::nat. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) (R w) w))}"
  shows "E \<in> sets M"
    and "ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (max 0 (f (R w))) \<partial>M)"
proof -
  let ?A = ito_natural_future
  define Hit where "Hit x w \<longleftrightarrow> c \<le> f x \<or> (\<forall>n::nat. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) x w)"
    for x w
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have opn: "open (G p)" and lc: "ito_lsde_coeffs (G p) (b p) (\<sigma> p)"
    using co p unfolding ito_lsde_param_coeffs_def by blast+
  have Hm: "Measurable.pred (borel \<Otimes>\<^sub>M ?A) (\<lambda>(x, w). Hit x w)"
  proof -
    have 1: "Measurable.pred (borel \<Otimes>\<^sub>M ?A) (\<lambda>z. c \<le> f (fst z))"
      using fm by measurable
    have 2: "Measurable.pred (borel \<Otimes>\<^sub>M ?A) (\<lambda>z. \<forall>n::nat. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) (fst z) (snd z))"
      by (intro pred_intros_countable(1) allI)
        (use pflow_cross_natural_measurable[OF co K p fm] in \<open>simp add: case_prod_unfold\<close>)
    show ?thesis unfolding Hit_def case_prod_unfold using 1 2 by measurable
  qed
  have bnd: "ennreal c * emeasure M {w\<in>space M. Hit x w} \<le> ennreal (max 0 (f x))" for x
  proof (cases "c \<le> f x")
    case True
    have "ennreal c * emeasure M {w\<in>space M. Hit x w} \<le> ennreal c * 1"
      by (intro mult_left_mono natural.emeasure_le_1) simp
    also have "\<dots> \<le> ennreal (max 0 (f x))" using True c by (simp add: ennreal_leI)
    finally show ?thesis .
  next
    case False
    show ?thesis
    proof (cases "x \<in> G p")
      case xG: True
      obtain Y Z where props: "ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
        and ae: "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
          pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
        using ito_lsde_param_flow_md_good_AE[OF co conjunct1[OF K] p xG] by blast
      interpret V: ito_lsde_process_md W F "G p" "b p" "\<sigma> p" "\<lambda>_. x" Y Z
        by (rule ito_lsde_props_md_process[OF props opn lc xG])
      let ?T = "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < Z w \<and> c' < f (Y t w)}"
      note ville = V.ville_lsde_md[OF opn order_refl f2 nn gen natural.integrable_const c]
      have vl: "c * measure M ?T \<le> f x"
        using ville(4) by (simp add: lebesgue_integral_const natural.prob_space)
      have Tm: "?T \<in> sets M" by (rule ville(3))
      have sub: "AE w in M. w \<in> {w\<in>space M. Hit x w} \<longrightarrow> w \<in> ?T"
        using ae
      proof eventually_elim
        case (elim w)
        show ?case
        proof (intro impI CollectI conjI)
          assume h: "w \<in> {w\<in>space M. Hit x w}"
          then show "w \<in> space M" by simp
          from h False have cr: "\<And>n. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) x w"
            by (simp add: Hit_def)
          show "\<forall>c'<c. \<exists>t\<ge>0. ennreal t < Z w \<and> c' < f (Y t w)"
          proof (intro allI impI)
            fix c' assume c': "c' < c"
            obtain n where n: "1 / real (Suc n) < c - c'"
              using reals_Archimedean[of "c - c'"] c' by (auto simp: inverse_eq_divide)
            from cr[of n] obtain q where q: "0 < q" "ennreal q < \<zeta> p x w"
              and lt: "c - 1 / real (Suc n) < f (pflow_reg \<Phi> p x q w)"
              unfolding pflow_cross_def by blast
            have "ennreal q < Z w" using q(2) elim by simp
            moreover have "pflow_reg \<Phi> p x q w = Y q w" using elim q(1) \<open>ennreal q < Z w\<close> by simp
            ultimately show "\<exists>t\<ge>0. ennreal t < Z w \<and> c' < f (Y t w)"
              using lt n q(1) by (intro exI[of _ q]) auto
          qed
        qed
      qed
      have "emeasure M {w\<in>space M. Hit x w} \<le> emeasure M ?T"
        by (rule emeasure_mono_AE[OF sub Tm])
      then have "ennreal c * emeasure M {w\<in>space M. Hit x w} \<le> ennreal c * emeasure M ?T"
        by (intro mult_left_mono) simp_all
      also have "\<dots> = ennreal (c * measure M ?T)"
        by (simp only: natural.emeasure_eq_measure ennreal_mult'[OF less_imp_le[OF c]])
      also have "\<dots> \<le> ennreal (max 0 (f x))"
        using vl by (intro ennreal_leI) simp
      finally show ?thesis .
    next
      case xG: False
      have "{w\<in>space M. Hit x w} = {}"
        using False xG by (auto simp: Hit_def pflow_cross_def)
      then show ?thesis by (simp only: emeasure_empty mult_zero_right zero_le)
    qed
  qed
  have Esame: "E = {w\<in>space M. w \<in> A \<and> Hit (R w) w}" by (simp add: E_def Hit_def)
  have sub0: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
  have Rm: "R \<in> M \<rightarrow>\<^sub>M borel" by (rule measurable_from_subalg[OF sub0 R])
  have AM: "A \<in> sets M" using sub0 A unfolding subalgebra_def by blast
  have idN: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M ?A"
    using subalgebra_ito_natural_future by (auto simp: subalgebra_def measurable_def)
  have jm: "(\<lambda>w. (R w, w)) \<in> M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M ?A" by (intro measurable_Pair Rm idN)
  from measurable_compose[OF jm Hm] have "Measurable.pred M (\<lambda>w. Hit (R w) w)"
    by simp
  then show "E \<in> sets M" using AM by (auto simp: Esame pred_def intro!: sets.Int)
  have um: "(\<lambda>x. ennreal (max 0 (f x))) \<in> borel_measurable borel" using fm by measurable
  have "ennreal c * emeasure M {w\<in>space M. w \<in> A \<and> Hit (R w) w}
      \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (max 0 (f (R w))) \<partial>M)"
    by (rule natural.indep_freeze_event_le[OF subalgebra_ito_natural_future sub0
        ito_natural_future_indep_initial Hm R A um bnd])
  then show "ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (max 0 (f (R w))) \<partial>M)"
    by (simp add: Esame)
qed

end

end
