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

subsection \<open>The joint future increments are independent of the past\<close>

context relative_multi_brownian
begin

definition multi_future_cylinder :: "real \<Rightarrow> ('i \<times> real \<times> real set) set \<Rightarrow> 'a set" where
  "multi_future_cylinder s D =
    {w \<in> space M. \<forall>d\<in>D. X (fst d) (fst (snd d)) w - X (fst d) s w \<in> snd (snd d)}"

definition multi_future_cylinders :: "real \<Rightarrow> 'a set set" where
  "multi_future_cylinders s =
    {multi_future_cylinder s D |D. finite D \<and> D \<subseteq> UNIV \<times> {s..} \<times> sets borel}"

lemma Int_stable_multi_future_cylinders: "Int_stable (multi_future_cylinders s)"
proof (rule Int_stableI)
  fix a b assume "a \<in> multi_future_cylinders s" "b \<in> multi_future_cylinders s"
  then obtain A B where ab: "a = multi_future_cylinder s A" "b = multi_future_cylinder s B"
    "finite A" "finite B" "A \<subseteq> UNIV \<times> {s..} \<times> sets borel" "B \<subseteq> UNIV \<times> {s..} \<times> sets borel"
    by (auto simp: multi_future_cylinders_def)
  show "a \<inter> b \<in> multi_future_cylinders s"
    unfolding multi_future_cylinders_def using ab
    by (intro CollectI exI[where x="A \<union> B"]) (auto simp: multi_future_cylinder_def)
qed

lemma X_measurable_F_le: "0 \<le> u \<Longrightarrow> u \<le> v \<Longrightarrow> X i u \<in> borel_measurable (F v)"
proof -
  assume uv: "0 \<le> u" "u \<le> v"
  have "subalgebra (F v) (F u)" using sets_F_mono[OF uv(2)] by (simp add: subalgebra_def space_F)
  then show ?thesis by (rule measurable_from_subalg[OF _ X_adapted_at[OF uv(1)]])
qed

lemma multi_future_cylinder_indep_past:
  assumes s: "0 \<le> s" and a: "a \<in> sets (F s)" and D: "finite D" "D \<subseteq> UNIV \<times> {s..} \<times> sets borel"
  shows "prob (a \<inter> multi_future_cylinder s D) = prob a * prob (multi_future_cylinder s D)"
proof -
  define ts where "ts = sorted_list_of_set ((\<lambda>d. fst (snd d)) ` D)"
  have ts: "set ts = (\<lambda>d. fst (snd d)) ` D" "sorted ts" "distinct ts" using D(1) by (simp_all add: ts_def)
  let ?l = "s # ts"
  let ?PB = "PiM (UNIV :: 'i set) (\<lambda>_. borel :: real measure)"
  have tss: "t \<in> set ts \<Longrightarrow> s \<le> t" for t using ts(1) D(2) by auto
  have l: "set ?l \<subseteq> {0..}" "sorted ?l"
    using s tss ts(2) by (auto intro: order_trans)
  define Dk where "Dk k w = (\<lambda>i. X i (?l ! k) w - X i (?l ! (k - 1)) w)" for k w
  let ?E = "\<lambda>k. if k = 0 then sets (F (?l ! 0)) else sets (vimage_algebra (space M) (Dk k) ?PB)"
  have l0: "0 \<le> ?l ! k" if "k < length ?l" for k
    using subsetD[OF l(1) nth_mem[OF that]] by simp
  have lmono: "?l ! i \<le> ?l ! j" if "i \<le> j" "j < length ?l" for i j
    using l(2) that by (simp add: sorted_nth_mono)
  have DkF: "Dk k \<in> F (?l ! j) \<rightarrow>\<^sub>M ?PB" if k: "1 \<le> k" "k \<le> j" "j < length ?l" for k j
    unfolding Dk_def
  proof (rule measurable_PiM_single')
    fix i :: 'i
    have lk: "k < length ?l" "k - 1 < length ?l" "k - 1 \<le> j" using k by auto
    have h1: "X i (?l ! k) \<in> borel_measurable (F (?l ! j))"
      by (rule X_measurable_F_le[OF l0[OF lk(1)] lmono[OF k(2) k(3)]])
    have h2: "X i (?l ! (k - 1)) \<in> borel_measurable (F (?l ! j))"
      by (rule X_measurable_F_le[OF l0[OF lk(2)] lmono[OF lk(3) k(3)]])
    then have "X i (?l ! k) \<in> borel_measurable (F (?l ! j))" "X i (?l ! (k - 1)) \<in> borel_measurable (F (?l ! j))"
      using h1 by simp_all
    then show "(\<lambda>w. X i (?l ! k) w - X i (?l ! (k - 1)) w) \<in> borel_measurable (F (?l ! j))"
      by (rule borel_measurable_diff)
  qed simp
  have ind: "indep_sets ?E {0..<length ?l}"
  proof (rule indep_sets_increments_filtration_gen[OF l DkF])
    fix k assume k: "1 \<le> k" "k < length ?l"
    have k1: "k - 1 < length ?l" using k by linarith
    have kk: "?l ! (k - 1) \<le> ?l ! k" "0 \<le> ?l ! (k - 1)"
      by (rule lmono[OF diff_le_self k(2)], rule l0[OF k1])
    show "indep_set (sets (F (?l ! (k - 1)))) (sets (vimage_algebra (space M) (Dk k) ?PB))"
      unfolding Dk_def by (rule joint_future[OF kk(2) kk(1)])
  qed
  let ?I = "\<lambda>j::bool. if j then {0::nat} else {1..<length ?l}"
  have un: "\<Union> (?I ` UNIV) = {0..<length ?l}" by (auto simp: UNIV_bool)
  have st: "Int_stable (?E k)" for k
    by (cases "k = 0") (auto intro!: Int_stableI sets.Int)
  have col: "indep_sets (\<lambda>j. sigma_sets (space M) (\<Union> (?E ` ?I j))) UNIV"
    by (rule indep_sets_collect_sigma) (use ind un st in \<open>auto simp: disjoint_family_on_def\<close>)
  let ?Fut = "sigma_sets (space M) (\<Union> (?E ` {1..<length ?l}))"
  have ind2: "indep_set (sigma_sets (space M) (sets (F s))) ?Fut"
    unfolding indep_set_def
  proof (rule indep_sets_cong[THEN iffD1, OF refl _ col])
    have e: "{Suc 0..<Suc (length ts)} \<inter> Collect ((<) 0) = {Suc 0..<Suc (length ts)}" by auto
    show "sigma_sets (space M) (\<Union> (?E ` ?I i)) = (case i of True \<Rightarrow> sigma_sets (space M) (sets (F s)) | False \<Rightarrow> ?Fut)"
      for i by (cases i) (simp_all add: e)
  qed
  let ?N = "sigma (space M) (\<Union> (?E ` {1..<length ?l}))"
  have gens: "\<Union> (?E ` {1..<length ?l}) \<subseteq> Pow (space M)"
    by (auto simp: sets_vimage_algebra dest: sigma_sets_into_sp[rotated])
  have spN: "space ?N = space M" using gens by (simp add: space_measure_of_conv)
  have setsN: "sets ?N = ?Fut" using gens by (simp add: sets_measure_of_conv)
  have incm: "Dk k \<in> ?N \<rightarrow>\<^sub>M ?PB" if k: "k \<in> {1..<length ?l}" for k
  proof (rule measurableI)
    fix B assume B: "B \<in> sets ?PB"
    have "Dk k -` B \<inter> space M \<in> ?E k"
      using k B by (auto simp: sets_vimage_algebra intro: sigma_sets.Basic)
    then have "Dk k -` B \<inter> space M \<in> \<Union> (?E ` {1..<length ?l})"
      by (rule UN_I[OF k])
    then show "Dk k -` B \<inter> space ?N \<in> sets ?N"
      unfolding spN setsN by (rule sigma_sets.Basic)
  qed (simp add: space_PiM)
  have comp: "(\<lambda>w. X i (?l ! k) w - X i (?l ! (k - 1)) w) \<in> borel_measurable ?N"
    if k: "k \<in> {1..<length ?l}" for k i
  proof -
    have "(\<lambda>w. Dk k w i) \<in> borel_measurable ?N"
      by (rule measurable_compose[OF incm[OF k] measurable_component_singleton]) simp
    then show ?thesis by (simp add: Dk_def)
  qed
  have recover: "(\<lambda>w. X i t w - X i s w) \<in> borel_measurable ?N"
    if t: "t \<in> (\<lambda>d. fst (snd d)) ` D" for i t
  proof -
    have "t \<in> set ts" using t ts(1) by simp
    then obtain j where j: "j < length ts" "ts ! j = t" by (auto simp: in_set_conv_nth)
    have tel: "(\<Sum>k\<in>{Suc 0..Suc j}. X i (?l ! k) w - X i (?l ! (k - 1)) w) = X i t w - X i s w" for w
      using sum_telescope''[of 0 "Suc j" "\<lambda>k. X i (?l ! k) w"] by (simp add: j)
    show ?thesis unfolding tel[symmetric]
      by (intro borel_measurable_sum comp) (use j in auto)
  qed
  have "{w \<in> space ?N. \<forall>d\<in>D. X (fst d) (fst (snd d)) w - X (fst d) s w \<in> snd (snd d)} \<in> sets ?N"
    by (intro sets.sets_Collect_finite_All D(1) measurable_sets_Collect[OF recover]) (use D(2) in auto)
  then have c: "multi_future_cylinder s D \<in> ?Fut" unfolding spN setsN by (simp add: multi_future_cylinder_def)
  have "a \<in> sigma_sets (space M) (sets (F s))" using a by (rule sigma_sets.Basic)
  then show ?thesis by (rule indep_setD[OF ind2 _ c])
qed

theorem multi_future_indep_past:
  assumes s: "0 \<le> s"
  shows "indep_set (sets (F s)) (sigma_sets (space M) (multi_future_cylinders s))"
proof -
  have F: "sets (F s) \<subseteq> events" using subalgebra_F[of s] by (auto simp: subalgebra_def)
  have C: "multi_future_cylinders s \<subseteq> events"
  proof
    fix c assume "c \<in> multi_future_cylinders s"
    then obtain D where D: "c = multi_future_cylinder s D" "finite D" "D \<subseteq> UNIV \<times> {s..} \<times> sets borel"
      by (auto simp: multi_future_cylinders_def)
    show "c \<in> events" unfolding D(1) multi_future_cylinder_def
    proof (rule sets.sets_Collect_finite_All[OF _ D(2)])
      fix d assume "d \<in> D"
      then have B: "snd (snd d) \<in> sets borel" using D(3) by auto
      have t: "s \<le> fst (snd d)" using \<open>d \<in> D\<close> D(3) by auto
      have Xm: "X i u \<in> borel_measurable M" if "0 \<le> u" for i u
        by (rule measurable_from_subalg[OF subalgebra_F X_adapted_at[OF that]])
      have m: "(\<lambda>w. X (fst d) (fst (snd d)) w - X (fst d) s w) \<in> borel_measurable M"
        using Xm s t by (intro borel_measurable_diff) auto
      show "{w \<in> space M. X (fst d) (fst (snd d)) w - X (fst d) s w \<in> snd (snd d)} \<in> sets M"
        using measurable_sets[OF m B] by (simp add: vimage_def Int_def conj_commute)
    qed
  qed
  have gen: "indep_set (sets (F s)) (multi_future_cylinders s)"
    unfolding indep_sets2_eq using F C
    by (auto simp: multi_future_cylinders_def intro: multi_future_cylinder_indep_past[OF s])
  have stF: "Int_stable (sets (F s))" by (auto intro!: Int_stableI sets.Int)
  have "indep_set (sigma_sets (space M) (sets (F s))) (sigma_sets (space M) (multi_future_cylinders s))"
    by (rule indep_set_sigma_sets[OF gen stF Int_stable_multi_future_cylinders])
  then show ?thesis unfolding indep_set_def
    by (rule indep_sets_mono_sets) (auto split: bool.split intro: sigma_sets.Basic)
qed

subsection \<open>An independent outcome algebra for freezing, with several drivers\<close>

definition multi_natural_future :: "'a measure" where
  "multi_natural_future = sigma (space M) (multi_future_cylinders 0 \<union> null_sets M)"

lemma multi_future_cylinders_zero_subset: "multi_future_cylinders 0 \<subseteq> sets M"
proof -
  have "sigma_sets (space M) (multi_future_cylinders 0) \<subseteq> sets M"
    using multi_future_indep_past[OF order_refl] unfolding indep_sets2_eq by blast
  then show ?thesis by (auto intro: sigma_sets.Basic)
qed

lemma sets_multi_natural_future:
  "sets multi_natural_future = sigma_sets (space M) (multi_future_cylinders 0 \<union> null_sets M)"
  using multi_future_cylinders_zero_subset unfolding multi_natural_future_def
  by (auto simp: sets_measure_of_conv dest: sets.sets_into_space)

lemma subalgebra_multi_natural_future: "subalgebra M multi_natural_future"
proof -
  have gen: "multi_future_cylinders 0 \<union> null_sets M \<subseteq> sets M"
    using multi_future_cylinders_zero_subset by auto
  have "space multi_natural_future = space M"
    by (simp add: multi_natural_future_def space_measure_of_conv)
  moreover have "sets multi_natural_future \<subseteq> sets M"
    unfolding sets_multi_natural_future by (rule sets.sigma_sets_subset[OF gen])
  ultimately show ?thesis by (simp add: subalgebra_def)
qed

lemma multi_past_augment_sets_subset_multi_natural_future:
  "sets (ito_augment M multi_past t) \<subseteq> sets multi_natural_future"
proof -
  interpret N: relative_multi_brownian M multi_past W by (rule relative_multi_brownian_multi_past)
  have sp: "space multi_natural_future = space M"
    using subalgebra_multi_natural_future by (simp add: subalgebra_def)
  have top: "space M \<in> sets multi_natural_future" using sets.top[of multi_natural_future] by (simp only: sp)
  have null: "null_sets M \<subseteq> sets multi_natural_future"
    unfolding sets_multi_natural_future by (auto intro: sigma_sets.Basic)
  have Xm: "X i s \<in> borel_measurable multi_natural_future" if s: "0 \<le> s" for i s
  proof -
    interpret Wi: relative_brownian_motion "W i" F by (rule component)
    obtain N where N: "N \<in> null_sets M" "{w \<in> space M. X i 0 w \<noteq> 0} \<subseteq> N"
      using Wi.init_0 unfolding source by (rule AE_E) blast
    have inc: "(\<lambda>w. X i s w - X i 0 w) \<in> borel_measurable multi_natural_future"
    proof (rule measurableI)
      fix B :: "real set" assume B: "B \<in> sets borel"
      have "multi_future_cylinder 0 {(i, s, B)} \<in> multi_future_cylinders 0"
        unfolding multi_future_cylinders_def using B s by blast
      then have "multi_future_cylinder 0 {(i, s, B)} \<in> sets multi_natural_future"
        unfolding sets_multi_natural_future by (auto intro: sigma_sets.Basic)
      then show "(\<lambda>w. X i s w - X i 0 w) -` B \<inter> space multi_natural_future \<in> sets multi_natural_future"
        by (simp add: sp multi_future_cylinder_def vimage_def Int_def conj_commute)
    qed simp
    have Xi: "X i s \<in> borel_measurable M"
      using Wi.coordinate_measurable by (simp only: source)
    show ?thesis
      by (rule measurable_null_transfer[OF subalgebra_multi_natural_future null inc Xi N(1)])
        (use N(2) in auto)
  qed
  have pastN: "sets (multi_past t) \<subseteq> sets multi_natural_future"
    unfolding sets_multi_natural_filtration
  proof (rule sets.sigma_sets_subset')
    show "{X i u -` A \<inter> space M | i u A. u \<in> {0..t} \<and> A \<in> sets borel} \<subseteq> sets multi_natural_future"
      using measurable_sets[OF Xm] by (auto simp: sp)
  qed (rule top)
  show ?thesis unfolding N.sets_ito_augment
    by (rule sets.sigma_sets_subset') (use pastN null top in auto)
qed

lemma multi_natural_future_indep_initial:
  "indep_set (sets multi_natural_future) (sets (ito_augment M F 0))"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_multi_brownian M ?A W
    by (rule relative_multi_brownian_ito_augment) unfold_locales
  have ind: "indep_set (sets (?A 0)) (sigma_sets (space M) (multi_future_cylinders 0))"
    using A.multi_future_indep_past[OF order_refl] .
  have gen: "indep_set (multi_future_cylinders 0) (sets (?A 0))"
    unfolding indep_sets2_eq
  proof (intro conjI ballI)
    show "multi_future_cylinders 0 \<subseteq> events" by (rule multi_future_cylinders_zero_subset)
    show "sets (?A 0) \<subseteq> events" using ind unfolding indep_sets2_eq by blast
    fix a b assume a: "a \<in> multi_future_cylinders 0" and b: "b \<in> sets (?A 0)"
    have "prob (b \<inter> a) = prob b * prob a"
      by (rule indep_setD[OF ind b sigma_sets.Basic[OF a]])
    then show "prob (a \<inter> b) = prob a * prob b" by (simp only: Int_commute mult.commute)
  qed
  have "sigma_algebra (space M) (sets (?A 0))"
    using sets.sigma_algebra_axioms[of "?A 0"] by simp
  then show ?thesis unfolding sets_multi_natural_future
    by (rule indep_set_null_augment[OF gen multi_future_cylinders_zero_subset Int_stable_multi_future_cylinders])
qed

lemma multi_past_augment_future_pair_ident:
  "(\<lambda>z. z) \<in> Q \<Otimes>\<^sub>M multi_natural_future \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M multi_past t"
proof -
  have "subalgebra multi_natural_future (ito_augment M multi_past t)"
    using multi_past_augment_sets_subset_multi_natural_future subalgebra_multi_natural_future
    by (simp add: subalgebra_def)
  then have id: "(\<lambda>w. w) \<in> multi_natural_future \<rightarrow>\<^sub>M ito_augment M multi_past t"
    by (rule measurable_from_subalg) simp
  have "(\<lambda>z. (fst z, snd z)) \<in> Q \<Otimes>\<^sub>M multi_natural_future \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M multi_past t"
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd id])
  then show ?thesis by simp
qed

end


subsection \<open>The regularised consumer and random-start Ville, with several drivers\<close>

context relative_multi_brownian
begin

theorem ito_lsde_param_flow_multi_md_good_AE:
  assumes coeffs: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
    and flow: "ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P" and x: "x \<in> G p"
  obtains Y Z where "ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
    and "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
      pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
proof -
  interpret B0: relative_brownian_motion "W (undefined::'i)" F by (rule component)
  have op: "open (G p)"
    using coeffs[of undefined] p unfolding B0.ito_lsde_param_coeffs_def by blast
  obtain Y Z where props: "ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
    and eq: "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
    using flow p x unfolding ito_lsde_param_flow_multi_md_def by blast
  show thesis
  proof (rule that[OF props])
    from eq show "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
      pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
    proof eventually_elim
      fix w assume w: "\<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
      have initial: "Y 0 w = x" and pos: "0 < Z w"
        and c: "continuous_on {t. 0 \<le> t \<and> ennreal t < Z w} (\<lambda>t. Y t w)"
        and YG: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < Z w \<Longrightarrow> Y t w \<in> G p"
        using props unfolding ito_lsde_props_multi_md_def by blast+
      note good = pflow_good_of_regular[of G p "\<lambda>t. Y t w" x \<zeta> w \<Phi>, OF op initial]
      show "\<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
        pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
        using good(1,2) w pos c YG by simp
    qed
  qed
qed

lemma pflow_reg_multi_past_progressive:
  assumes "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) multi_past
      (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
  shows "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) multi_past
      (P \<Otimes>\<^sub>M borel) (\<lambda>z. pflow_reg \<Phi> (fst z) (snd z))"
proof -
  interpret N: relative_multi_brownian M multi_past W by (rule relative_multi_brownian_multi_past)
  interpret NB: relative_brownian_motion "W (undefined::'i)" multi_past by (rule N.component)
  show ?thesis
    unfolding NB.ito_param_progressive_def
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    have m: "(\<lambda>(z, s, w). \<Phi> (fst z) (snd z) s w) \<in>
        borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment NB.M multi_past t)"
      using assms t unfolding NB.ito_param_progressive_def by blast
    show "(\<lambda>(z, s, w). pflow_reg \<Phi> (fst z) (snd z) s w) \<in>
        borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment NB.M multi_past t)"
      unfolding pflow_reg_def using time_ext_param_measurable[OF m] .
  qed
qed

abbreviation (input) natural_kernel_multi_md where
  "natural_kernel_multi_md P G b \<sigma> \<Phi> \<zeta> \<equiv> ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta> \<and>
     relative_brownian_motion.ito_param_progressive (W (undefined::'i)) multi_past
       (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z)) \<and>
     (\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}
        \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M multi_past t))"

lemma natural_kernel_multi_md_data:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
    and prog: "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) multi_past
      (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M multi_past t)"
  shows "(\<lambda>((p, v), w). \<zeta> p v w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M multi_natural_future)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M multi_natural_future)
      (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M multi_natural_future)
      (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w \<and> pflow_has_left \<Phi> \<zeta> p v w)"
    and "(\<lambda>((p, v), t, w). pflow_reg \<Phi> p v (max 0 t) w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M multi_natural_future)"
    and "(\<lambda>((p, v), w). pflow_left \<Phi> \<zeta> p v w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M multi_natural_future)"
proof -
  let ?i = "undefined::'i"
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)" and ?A = multi_natural_future
  let ?B = "?PB \<Otimes>\<^sub>M ?A"
  interpret N: relative_multi_brownian M multi_past W by (rule relative_multi_brownian_multi_past)
  interpret NB: relative_brownian_motion "W ?i" multi_past by (rule N.component)
  interpret B: relative_brownian_motion "W ?i" F by (rule component)
  have progt: "(\<lambda>((p, v), s, w). \<Phi> p v s w) \<in>
      borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A)" if t: "0 \<le> t" for t
  proof -
    let ?R = "restrict_space borel {0..t}"
    have id: "(\<lambda>z. (fst z, snd z)) \<in> ?PB \<Otimes>\<^sub>M ?R \<Otimes>\<^sub>M ?A \<rightarrow>\<^sub>M
        ?PB \<Otimes>\<^sub>M ?R \<Otimes>\<^sub>M ito_augment M multi_past t"
      by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd multi_past_augment_future_pair_ident])
    have "(\<lambda>(z, s, w). \<Phi> (fst z) (snd z) s w) \<in>
        borel_measurable (?PB \<Otimes>\<^sub>M ?R \<Otimes>\<^sub>M ito_augment M multi_past t)"
      using prog t unfolding NB.ito_param_progressive_def source by blast
    from measurable_compose[OF id this] show ?thesis by (simp add: case_prod_unfold)
  qed
  have sp: "space ?A = space M" using subalgebra_multi_natural_future by (simp add: subalgebra_def)
  show z: "(\<lambda>((p, v), w). \<zeta> p v w) \<in> borel_measurable ?B"
  proof (rule borel_measurableI_le)
    fix y :: ennreal
    show "{z \<in> space ?B. (\<lambda>((p, v), w). \<zeta> p v w) z \<le> y} \<in> sets ?B"
    proof (cases y rule: ennreal_cases)
      case (real r)
      let ?E = "{((p, v), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p v w \<le> ennreal r}"
      have "(\<lambda>z. z) -` ?E \<inter> space ?B \<in> sets ?B"
        by (rule measurable_sets[OF multi_past_augment_future_pair_ident st[OF real(1)]])
      moreover have "(\<lambda>z. z) -` ?E \<inter> space ?B = {z \<in> space ?B. (\<lambda>((p, v), w). \<zeta> p v w) z \<le> y}"
        using real by (auto simp: space_pair_measure sp)
      ultimately show ?thesis by simp
    qed simp
  qed
  note U = B.ito_lsde_param_exhaust_measurable[OF co[of undefined]]
  show "Measurable.pred ?B (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w)"
    by (rule pflow_good_measurable[OF progt z U])
  show "Measurable.pred ?B (\<lambda>((p, v), w). pflow_good G \<Phi> \<zeta> p v w \<and> pflow_has_left \<Phi> \<zeta> p v w)"
    by (rule pflow_good_left_measurable[OF progt z U])
  show "(\<lambda>((p, v), t, w). pflow_reg \<Phi> p v (max 0 t) w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A)"
    by (rule pflow_reg_measurable[OF progt])
  show "(\<lambda>((p, v), w). pflow_left \<Phi> \<zeta> p v w) \<in> borel_measurable ?B"
    by (rule pflow_left_measurable[OF progt z U])
qed

lemma pflow_cross_multi_natural_measurable:
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
    and K: "natural_kernel_multi_md P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P" and f: "f \<in> borel_measurable borel"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M multi_natural_future) (\<lambda>(x, w). pflow_cross G \<Phi> \<zeta> p f c x w)"
proof -
  let ?A = multi_natural_future
  let ?B = "(borel :: 'v measure) \<Otimes>\<^sub>M ?A"
  have prog: "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) multi_past
      (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M multi_past t)"
    using K by blast+
  note N = natural_kernel_multi_md_data[OF co prog st]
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
    interpret B0: relative_brownian_motion "W (undefined::'i)" F by (rule component)
    have "open (G p)"
      using co[of undefined] p unfolding B0.ito_lsde_param_coeffs_def by blast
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

theorem ville_natural_kernel_multi_md_random:
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
    and K: "natural_kernel_multi_md P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P"
    and f2: "ito_c2_on_md (G p) f Df D2f" and fm: "f \<in> borel_measurable borel"
    and nn: "\<And>x. x \<in> G p \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G p \<Longrightarrow> ito_generator_md (b p) (\<sigma> p) Df D2f x \<le> 0"
    and c: "0 < c"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
  defines "E \<equiv> {w\<in>space M. w \<in> A \<and> (c \<le> f (R w) \<or>
                 (\<forall>n::nat. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) (R w) w))}"
  shows "E \<in> sets M"
    and "ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (max 0 (f (R w))) \<partial>M)"
proof -
  let ?A = multi_natural_future
  define Hit where "Hit x w \<longleftrightarrow> c \<le> f x \<or> (\<forall>n::nat. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) x w)"
    for x w
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have opn: "open (G p)" and lc: "\<And>i. ito_lsde_coeffs (G p) (b p) (\<sigma> p i)"
  proof -
    interpret B0: relative_brownian_motion "W (undefined::'i)" F by (rule component)
    have "open (G p)" using co[of undefined] p unfolding B0.ito_lsde_param_coeffs_def by blast
    moreover have "ito_lsde_coeffs (G p) (b p) (\<sigma> p i)" for i
    proof -
      interpret Bi: relative_brownian_motion "W i" F by (rule component)
      show ?thesis using co[of i] p unfolding Bi.ito_lsde_param_coeffs_def by blast
    qed
    ultimately show "open (G p)" "\<And>i. ito_lsde_coeffs (G p) (b p) (\<sigma> p i)" by blast+
  qed
  have Hm: "Measurable.pred (borel \<Otimes>\<^sub>M ?A) (\<lambda>(x, w). Hit x w)"
  proof -
    have 1: "Measurable.pred (borel \<Otimes>\<^sub>M ?A) (\<lambda>z. c \<le> f (fst z))"
      using fm by measurable
    have 2: "Measurable.pred (borel \<Otimes>\<^sub>M ?A) (\<lambda>z. \<forall>n::nat. pflow_cross G \<Phi> \<zeta> p f (c - 1 / real (Suc n)) (fst z) (snd z))"
      by (intro pred_intros_countable(1) allI)
        (use pflow_cross_multi_natural_measurable[OF co K p fm] in \<open>simp add: case_prod_unfold\<close>)
    show ?thesis unfolding Hit_def case_prod_unfold using 1 2 by measurable
  qed
  have bnd: "ennreal c * emeasure M {w\<in>space M. Hit x w} \<le> ennreal (max 0 (f x))" for x
  proof (cases "c \<le> f x")
    case True
    have "ennreal c * emeasure M {w\<in>space M. Hit x w} \<le> ennreal c * 1"
      by (intro mult_left_mono emeasure_le_1) simp
    also have "\<dots> \<le> ennreal (max 0 (f x))" using True c by (simp add: ennreal_leI)
    finally show ?thesis .
  next
    case False
    show ?thesis
    proof (cases "x \<in> G p")
      case xG: True
      obtain Y Z where props: "ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
        and ae: "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
          pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
        using ito_lsde_param_flow_multi_md_good_AE[OF co conjunct1[OF K] p xG] by blast
      interpret V: ito_lsde_process_multi_md M F W "G p" "b p" "\<sigma> p" "\<lambda>_. x" Y Z
        by (rule ito_lsde_props_multi_md_process[OF props opn lc]) (simp add: xG)
      let ?T = "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < Z w \<and> c' < f (Y t w)}"
      note ville = V.ville_lsde_multi_md[OF opn order_refl f2 nn gen integrable_const c]
      have vl: "c * measure M ?T \<le> f x"
        using ville(4) by (simp add: lebesgue_integral_const prob_space)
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
        by (simp only: emeasure_eq_measure ennreal_mult'[OF less_imp_le[OF c]])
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
    using subalgebra_multi_natural_future by (auto simp: subalgebra_def measurable_def)
  have jm: "(\<lambda>w. (R w, w)) \<in> M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M ?A" by (intro measurable_Pair Rm idN)
  from measurable_compose[OF jm Hm] have "Measurable.pred M (\<lambda>w. Hit (R w) w)"
    by simp
  then show "E \<in> sets M" using AM by (auto simp: Esame pred_def intro!: sets.Int)
  have um: "(\<lambda>x. ennreal (max 0 (f x))) \<in> borel_measurable borel" using fm by measurable
  have "ennreal c * emeasure M {w\<in>space M. w \<in> A \<and> Hit (R w) w}
      \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (max 0 (f (R w))) \<partial>M)"
    by (rule indep_freeze_event_le[OF subalgebra_multi_natural_future sub0
        multi_natural_future_indep_initial Hm R A um bnd])
  then show "ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (max 0 (f (R w))) \<partial>M)"
    by (simp add: Esame)
qed

end

end
