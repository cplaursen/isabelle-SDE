theory Ito_Param_Flow
  imports Ito_Integral.Ito_Param_Integral Ito_Integral.Indep_Freeze Ito_Integral.Ito_Regular_Hitting
    Ito_Integral.Ito_Filtration_Transfer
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
  fixes Y :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'b::topological_space"
    and b :: "'p \<Rightarrow> 'b \<Rightarrow> 'c::{banach,second_countable_topology}"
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

text \<open>Cut-off coefficients chosen measurably in a parameter. The Lipschitz constant is the
  supremum of the difference quotients at rational points of the set, and the cut-off is the
  McShane extension (@{const ito_lsde_extend}) from those points. Unlike
  @{const ito_lsde_cutoff_const}, which is chosen by @{text SOME}, both are measurable in the
  parameter.\<close>

lemma continuous_on_eq_rat_open:
  fixes f g :: "real \<Rightarrow> real"
  assumes U: "open U" and f: "continuous_on U f" and g: "continuous_on U g"
    and eq: "\<And>q. q \<in> \<rat> \<Longrightarrow> q \<in> U \<Longrightarrow> f q = g q" and x: "x \<in> U"
  shows "f x = g x"
proof -
  have "x \<in> closure (U \<inter> \<rat>)" using open_Int_closure_subset[OF U, of \<rat>] Rats_closure_real x by auto
  then obtain s where s: "\<And>n. s n \<in> U \<inter> \<rat>" "s \<longlonglongrightarrow> x" by (auto simp: closure_sequential)
  have "isCont f x" "isCont g x" using f g U x continuous_on_eq_continuous_at by blast+
  then have "(\<lambda>n. f (s n)) \<longlonglongrightarrow> f x" "(\<lambda>n. g (s n)) \<longlonglongrightarrow> g x" using s(2) isCont_tendsto_compose by blast+
  moreover have "(\<lambda>n. f (s n)) = (\<lambda>n. g (s n))" using s(1) eq by auto
  ultimately show ?thesis using LIMSEQ_unique by metis
qed

definition ito_lsde_param_const :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real" where
  "ito_lsde_param_const U b \<sigma> = real_of_ereal (\<Squnion>z\<in>\<rat> \<times> \<rat>. ereal
     (if fst z \<in> U \<and> snd z \<in> U \<and> fst z \<noteq> snd z
      then max (\<bar>b (fst z) - b (snd z)\<bar> / \<bar>fst z - snd z\<bar>) (\<bar>\<sigma> (fst z) - \<sigma> (snd z)\<bar> / \<bar>fst z - snd z\<bar>)
      else 0))"

definition ito_lsde_param_cut :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "ito_lsde_param_cut U b \<sigma> f = ito_lsde_extend (\<rat> \<inter> U) (ito_lsde_param_const U b \<sigma>) f"

lemma ito_lsde_param_cut_cong:
  assumes "\<And>x. x \<in> U \<Longrightarrow> b x = b' x \<and> \<sigma> x = \<sigma>' x \<and> f x = f' x"
  shows "ito_lsde_param_cut U b \<sigma> f = ito_lsde_param_cut U b' \<sigma>' f'"
proof -
  have "ito_lsde_param_const U b \<sigma> = ito_lsde_param_const U b' \<sigma>'"
    unfolding ito_lsde_param_const_def using assms by (intro arg_cong[where f = real_of_ereal] SUP_cong) auto
  then show ?thesis unfolding ito_lsde_param_cut_def ito_lsde_extend_def fun_eq_iff using assms
    by (auto intro!: INF_cong)
qed

lemma ito_lsde_param_cut:
  assumes U: "open U" and lb: "L0-lipschitz_on U b" and ls: "L0-lipschitz_on U \<sigma>"
  shows "(ito_lsde_param_const U b \<sigma>)-lipschitz_on (\<rat> \<inter> U) b"
    and "(ito_lsde_param_const U b \<sigma>)-lipschitz_on (\<rat> \<inter> U) \<sigma>"
    and "(ito_lsde_param_const U b \<sigma>)-lipschitz_on UNIV (ito_lsde_param_cut U b \<sigma> b)"
    and "(ito_lsde_param_const U b \<sigma>)-lipschitz_on UNIV (ito_lsde_param_cut U b \<sigma> \<sigma>)"
    and "\<And>x. x \<in> U \<Longrightarrow> ito_lsde_param_cut U b \<sigma> b x = b x"
    and "\<And>x. x \<in> U \<Longrightarrow> ito_lsde_param_cut U b \<sigma> \<sigma> x = \<sigma> x"
proof -
  let ?S = "\<lambda>z. if fst z \<in> U \<and> snd z \<in> U \<and> fst z \<noteq> snd z
      then max (\<bar>b (fst z) - b (snd z)\<bar> / \<bar>fst z - snd z\<bar>) (\<bar>\<sigma> (fst z) - \<sigma> (snd z)\<bar> / \<bar>fst z - snd z\<bar>)
      else 0"
  let ?L = "ito_lsde_param_const U b \<sigma>"
  let ?E = "\<Squnion>z\<in>\<rat> \<times> \<rat>. ereal (?S z)"
  have L0: "0 \<le> L0" by (rule lipschitz_on_nonneg[OF lb])
  have Sle: "?S z \<le> L0" for z
  proof (cases "fst z \<in> U \<and> snd z \<in> U \<and> fst z \<noteq> snd z")
    case True
    then have d: "0 < \<bar>fst z - snd z\<bar>" by simp
    have "\<bar>b (fst z) - b (snd z)\<bar> \<le> L0 * \<bar>fst z - snd z\<bar>" "\<bar>\<sigma> (fst z) - \<sigma> (snd z)\<bar> \<le> L0 * \<bar>fst z - snd z\<bar>"
      using lipschitz_onD[OF lb, of "fst z" "snd z"] lipschitz_onD[OF ls, of "fst z" "snd z"] True
      by (auto simp: dist_real_def)
    then show ?thesis using True d by (simp add: divide_le_eq)
  next
    case False
    then show ?thesis using L0 by (simp only: if_not_P[OF False] if_False)
  qed
  have Eu: "?E \<le> ereal L0" by (rule SUP_least) (simp add: Sle)
  have El: "ereal 0 \<le> ?E" by (rule SUP_upper2[of "(0, 0)"]) auto
  have LE: "ereal ?L = ?E" unfolding ito_lsde_param_const_def using Eu El by (cases ?E) auto
  have SL: "?S z \<le> ?L" if "z \<in> \<rat> \<times> \<rat>" for z
  proof -
    have "ereal (?S z) \<le> ?E" by (rule SUP_upper[OF that])
    then show ?thesis unfolding LE[symmetric] by simp
  qed
  have Lnn: "0 \<le> ?L" using El unfolding LE[symmetric] by simp
  have sl: "\<bar>h x - h y\<bar> \<le> ?L * \<bar>x - y\<bar>" if h: "h = b \<or> h = \<sigma>" and x: "x \<in> \<rat> \<inter> U" and y: "y \<in> \<rat> \<inter> U" for h x y
  proof (cases "x = y")
    case False
    then have d: "0 < \<bar>x - y\<bar>" by simp
    have "\<bar>h x - h y\<bar> / \<bar>x - y\<bar> \<le> ?S (x, y)" using h x y False by auto
    also have "\<dots> \<le> ?L" using SL[of "(x, y)"] x y by auto
    finally show ?thesis using d by (simp add: divide_le_eq mult.commute)
  qed simp
  show lb': "?L-lipschitz_on (\<rat> \<inter> U) b" and ls': "?L-lipschitz_on (\<rat> \<inter> U) \<sigma>"
    using sl Lnn by (auto intro!: lipschitz_onI simp: dist_real_def)
  show cb: "?L-lipschitz_on UNIV (ito_lsde_param_cut U b \<sigma> b)"
    and cs: "?L-lipschitz_on UNIV (ito_lsde_param_cut U b \<sigma> \<sigma>)"
    unfolding ito_lsde_param_cut_def by (intro ito_lsde_extend_lipschitz lb' ls')+
  show "ito_lsde_param_cut U b \<sigma> b x = b x" if x: "x \<in> U" for x
  proof (rule continuous_on_eq_rat_open[OF U _ _ _ x])
    show "continuous_on U (ito_lsde_param_cut U b \<sigma> b)"
      using lipschitz_on_continuous_on[OF cb] continuous_on_subset by blast
    show "continuous_on U b" by (rule lipschitz_on_continuous_on[OF lb])
    show "ito_lsde_param_cut U b \<sigma> b q = b q" if "q \<in> \<rat>" "q \<in> U" for q
      unfolding ito_lsde_param_cut_def by (rule ito_lsde_extend_eq[OF lb']) (use that in blast)
  qed
  show "ito_lsde_param_cut U b \<sigma> \<sigma> x = \<sigma> x" if x: "x \<in> U" for x
  proof (rule continuous_on_eq_rat_open[OF U _ _ _ x])
    show "continuous_on U (ito_lsde_param_cut U b \<sigma> \<sigma>)"
      using lipschitz_on_continuous_on[OF cs] continuous_on_subset by blast
    show "continuous_on U \<sigma>" by (rule lipschitz_on_continuous_on[OF ls])
    show "ito_lsde_param_cut U b \<sigma> \<sigma> q = \<sigma> q" if "q \<in> \<rat>" "q \<in> U" for q
      unfolding ito_lsde_param_cut_def by (rule ito_lsde_extend_eq[OF ls']) (use that in blast)
  qed
qed

lemma ito_lsde_param_cut_measurable:
  fixes U :: "'p \<Rightarrow> real set" and b \<sigma> f :: "'p \<Rightarrow> real \<Rightarrow> real"
  assumes Um: "{(p, x). p \<in> space P \<and> x \<in> U p} \<in> sets (P \<Otimes>\<^sub>M borel)"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and fm: "(\<lambda>(p, x). f p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and lip: "\<And>p. p \<in> space P \<Longrightarrow> (ito_lsde_param_const (U p) (b p) (\<sigma> p))-lipschitz_on (\<rat> \<inter> U p) (f p)"
  shows "(\<lambda>(p, x). ito_lsde_param_cut (U p) (b p) (\<sigma> p) (f p) x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
proof -
  let ?L = "\<lambda>p. ito_lsde_param_const (U p) (b p) (\<sigma> p)"
  have sec: "(\<lambda>p. (p, q)) \<in> P \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M (borel :: real measure)" for q :: real by measurable
  have Up: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>(p, x). x \<in> U p)"
  proof -
    have "{z \<in> space (P \<Otimes>\<^sub>M borel). (\<lambda>(p, x). x \<in> U p) z} = {(p, x). p \<in> space P \<and> x \<in> U p}"
      by (auto simp: space_pair_measure)
    then show ?thesis using Um by (simp add: pred_def)
  qed
  have Uq: "Measurable.pred P (\<lambda>p. q \<in> U p)" for q
    using measurable_compose[OF sec Up] by simp
  have hq: "(\<lambda>p. h p q) \<in> borel_measurable P"
    if "(\<lambda>(p, x). h p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)" for h :: "'p \<Rightarrow> real \<Rightarrow> real" and q
    using measurable_compose[OF sec that] by simp
  have Lm: "?L \<in> borel_measurable P"
    unfolding ito_lsde_param_const_def
  proof (intro borel_measurable_real_of_ereal borel_measurable_SUP)
    show "countable (\<rat> \<times> \<rat> :: (real \<times> real) set)" by (simp add: countable_rat)
    fix z :: "real \<times> real"
    note [measurable] = Uq[of "fst z"] Uq[of "snd z"] hq[OF bm, of "fst z"] hq[OF bm, of "snd z"]
      hq[OF \<sigma>m, of "fst z"] hq[OF \<sigma>m, of "snd z"]
    show "(\<lambda>p. ereal (if fst z \<in> U p \<and> snd z \<in> U p \<and> fst z \<noteq> snd z
      then max (\<bar>b p (fst z) - b p (snd z)\<bar> / \<bar>fst z - snd z\<bar>) (\<bar>\<sigma> p (fst z) - \<sigma> p (snd z)\<bar> / \<bar>fst z - snd z\<bar>)
      else 0)) \<in> borel_measurable P" by measurable
  qed
  define E where "E = (\<lambda>(p, x). \<Sqinter>y\<in>\<rat>. if y \<in> U p then ereal (f p y + ?L p * \<bar>x - y\<bar>) else \<infinity>)"
  have Em: "E \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    unfolding E_def case_prod_unfold
  proof (rule borel_measurable_INF[OF countable_rat])
    fix y :: real
    have [measurable]: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>z. y \<in> U (fst z))"
      using Uq[of y] by measurable
    have [measurable]: "(\<lambda>z. f (fst z) y) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
      using hq[OF fm, of y] by measurable
    have [measurable]: "(\<lambda>z. ?L (fst z)) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
      using Lm by measurable
    show "(\<lambda>z. if y \<in> U (fst z) then ereal (f (fst z) y + ?L (fst z) * \<bar>snd z - y\<bar>) else \<infinity>)
      \<in> borel_measurable (P \<Otimes>\<^sub>M borel)" by measurable
  qed
  have eq: "ito_lsde_param_cut (U p) (b p) (\<sigma> p) (f p) x =
      (if \<exists>q\<in>\<rat>. q \<in> U p then real_of_ereal (E (p, x)) else Inf {})" if p: "p \<in> space P" for p x
  proof (cases "\<exists>q\<in>\<rat>. q \<in> U p")
    case True
    then obtain q where q: "q \<in> \<rat> \<inter> U p" by blast
    have bdd: "bdd_below ((\<lambda>y. f p y + ?L p * \<bar>x - y\<bar>) ` (\<rat> \<inter> U p))"
      by (rule ito_lsde_extend_bdd[OF lip[OF p] q, unfolded dist_real_def])
    have ne: "(\<lambda>y. f p y + ?L p * \<bar>x - y\<bar>) ` (\<rat> \<inter> U p) \<noteq> {}" using q by blast
    have "ereal (ito_lsde_param_cut (U p) (b p) (\<sigma> p) (f p) x) = (\<Sqinter>y\<in>\<rat> \<inter> U p. ereal (f p y + ?L p * \<bar>x - y\<bar>))"
      unfolding ito_lsde_param_cut_def ito_lsde_extend_def dist_real_def using ereal_Inf'[OF bdd ne] by (simp add: image_image)
    also have "\<dots> = E (p, x)" unfolding E_def case_prod_conv
    proof (rule antisym)
      show "(\<Sqinter>y\<in>\<rat> \<inter> U p. ereal (f p y + ?L p * \<bar>x - y\<bar>)) \<le>
          (\<Sqinter>y\<in>\<rat>. if y \<in> U p then ereal (f p y + ?L p * \<bar>x - y\<bar>) else \<infinity>)"
      proof (rule INF_greatest)
        fix y :: real assume y: "y \<in> \<rat>"
        show "(\<Sqinter>y\<in>\<rat> \<inter> U p. ereal (f p y + ?L p * \<bar>x - y\<bar>)) \<le>
            (if y \<in> U p then ereal (f p y + ?L p * \<bar>x - y\<bar>) else \<infinity>)"
          using y by (cases "y \<in> U p") (auto intro!: INF_lower)
      qed
      show "(\<Sqinter>y\<in>\<rat>. if y \<in> U p then ereal (f p y + ?L p * \<bar>x - y\<bar>) else \<infinity>) \<le>
          (\<Sqinter>y\<in>\<rat> \<inter> U p. ereal (f p y + ?L p * \<bar>x - y\<bar>))"
      proof (rule INF_greatest)
        fix y :: real assume y: "y \<in> \<rat> \<inter> U p"
        show "(\<Sqinter>y\<in>\<rat>. if y \<in> U p then ereal (f p y + ?L p * \<bar>x - y\<bar>) else \<infinity>) \<le>
            ereal (f p y + ?L p * \<bar>x - y\<bar>)"
          by (rule INF_lower2[of y]) (use y in auto)
      qed
    qed
    finally have "E (p, x) = ereal (ito_lsde_param_cut (U p) (b p) (\<sigma> p) (f p) x)" by simp
    then show ?thesis using True by simp
  next
    case False
    then have "\<rat> \<inter> U p = {}" by blast
    then show ?thesis using False by (simp add: ito_lsde_param_cut_def ito_lsde_extend_def)
  qed
  have Qm: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<exists>q\<in>\<rat>. q \<in> U (fst z))"
  proof (rule measurable_pred_countable[OF countable_rat])
    fix q show "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>z. q \<in> U (fst z))"
      using Uq[of q] by measurable
  qed
  have "(\<lambda>z. if \<exists>q\<in>\<rat>. q \<in> U (fst z) then real_of_ereal (E z) else Inf {}) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    using Qm Em by measurable
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: space_pair_measure eq)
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
  fixes Y Z :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology,real_normed_vector}"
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
  "'p measure \<Rightarrow> ('p \<Rightarrow> 'v::euclidean_space set) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> bool" where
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
    (\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t} \<in>
       sets (restrict_space (P \<Otimes>\<^sub>M borel) {(p, x). p \<in> space P \<and> x \<in> G p} \<Otimes>\<^sub>M ito_augment M F t))"

text \<open>The lifetime is required to be a joint optional time: the sets where it is below
  t lie in the product of the parameter algebra with the algebra at time t. The stronger joint
  stopping-time form (the sets where the lifetime is at most t lie in that product) does not
  follow from it by the usual argument: the augmented filtration ito_augment M F is not assumed
  right-continuous, and the optional-time form only places the sets where the lifetime is at
  most t in the intersection over positive e of the products with the algebras at t + e, which
  in general is larger than the product with the algebra at t (the product with a fixed
  parameter algebra does not commute with the decreasing intersection). The stronger form is
  nevertheless attained by the flow constructed below (@{text ito_lsde_param_flow_stopping}):
  its lifetime is the supremum of regular hitting times
  (@{thm [source] regular_hitting_time_stopping}), each a joint stopping time, so the set where
  it is at most t is a countable intersection of sets of the product at time t.\<close>

text \<open>Whether a section is the whole line is decided by countably many measurable
  conditions, so the canonical exhaustion is jointly measurable.\<close>

lemma open_UNIV_iff_infdist:
  assumes "open G"
  shows "G = UNIV \<longleftrightarrow> (\<exists>q\<in>\<rat>. q \<in> G \<and> infdist q (- G) = 0)"
proof
  assume "G = UNIV" then show "\<exists>q\<in>\<rat>. q \<in> G \<and> infdist q (- G) = 0"
    by (intro bexI[of _ 0]) (simp_all add: infdist_def)
next
  assume "\<exists>q\<in>\<rat>. q \<in> G \<and> infdist q (- G) = 0"
  then obtain q where q: "q \<in> G" "infdist q (- G) = 0" by blast
  show "G = UNIV"
  proof (rule ccontr)
    assume "G \<noteq> UNIV"
    then have "- G \<noteq> {}" by auto
    moreover have "closed (- G)" using assms by (simp add: closed_Compl)
    ultimately have "q \<in> - G" using q(2) in_closed_iff_infdist_zero by blast
    then show False using q(1) by simp
  qed
qed

lemma open_UNIV_iff_infdist_zero:
  fixes G :: "'v::real_normed_vector set"
  assumes "open G"
  shows "G = UNIV \<longleftrightarrow> 0 \<in> G \<and> infdist 0 (- G) = 0"
proof
  assume "G = UNIV" then show "0 \<in> G \<and> infdist 0 (- G) = 0" by (simp add: infdist_def)
next
  assume q: "0 \<in> G \<and> infdist 0 (- G) = 0"
  show "G = UNIV"
  proof (rule ccontr)
    assume "G \<noteq> UNIV"
    then have "- G \<noteq> {}" by auto
    moreover have "closed (- G)" using assms by (simp add: closed_Compl)
    ultimately have "0 \<in> - G" using q in_closed_iff_infdist_zero by blast
    then show False using q by simp
  qed
qed

text \<open>The exhaustion is jointly measurable, for a state space of any dimension.\<close>

lemma ito_lsde_param_exhaust_measurable:
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes "ito_lsde_param_coeffs P G b \<sigma>"
  shows "{(p, x). p \<in> space P \<and> x \<in> ito_lsde_exhaust (G p) n} \<in> sets (P \<Otimes>\<^sub>M borel)"
proof -
  have op: "\<And>p. p \<in> space P \<Longrightarrow> open (G p)"
    and Gm: "{(p, x). p \<in> space P \<and> x \<in> G p} \<in> sets (P \<Otimes>\<^sub>M borel)"
    and dm: "(\<lambda>(p, x). infdist x (- G p)) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    using assms unfolding ito_lsde_param_coeffs_def by blast+
  have Gp: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>(p, x). x \<in> G p)"
  proof -
    have "{z \<in> space (P \<Otimes>\<^sub>M borel). (\<lambda>(p, x). x \<in> G p) z} = {(p, x). p \<in> space P \<and> x \<in> G p}"
      by (auto simp: space_pair_measure)
    then show ?thesis using Gm by (simp add: pred_def)
  qed
  have sec: "(\<lambda>p. (p, 0)) \<in> P \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M (borel :: 'v measure)"
    by measurable
  have U: "Measurable.pred P (\<lambda>p. 0 \<in> G p \<and> infdist 0 (- G p) = 0)"
  proof -
    have "Measurable.pred P (\<lambda>p. (\<lambda>(p, x). x \<in> G p) (p, 0))"
      by (rule measurable_compose[OF sec Gp])
    moreover have "(\<lambda>p. (\<lambda>(p, x). infdist x (- G p)) (p, 0)) \<in> borel_measurable P"
      by (rule measurable_compose[OF sec dm])
    ultimately show ?thesis by simp
  qed
  have U2: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>(p, x::'v). 0 \<in> G p \<and> infdist 0 (- G p) = 0)"
    using measurable_compose[OF measurable_fst U] by (simp add: case_prod_unfold)
  have "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>(p, x::'v). norm x < real n \<and>
      ((0 \<in> G p \<and> infdist 0 (- G p) = 0) \<or> inverse (real (Suc n)) < infdist x (- G p)))"
    using U2 dm unfolding case_prod_unfold by measurable
  moreover have "{z \<in> space (P \<Otimes>\<^sub>M borel). (\<lambda>(p, x::'v). norm x < real n \<and>
      ((0 \<in> G p \<and> infdist 0 (- G p) = 0) \<or> inverse (real (Suc n)) < infdist x (- G p))) z} =
      {(p, x). p \<in> space P \<and> x \<in> ito_lsde_exhaust (G p) n}"
    using op open_UNIV_iff_infdist_zero by (auto simp: space_pair_measure ito_lsde_exhaust_def)
  ultimately show ?thesis by (simp add: pred_def)
qed

text \<open>The construction of @{thm [source] ito_lsde_flow_exists}, with the cut-off flows as
  input and the resulting flow and lifetime given explicitly up to a null set. The proof is
  that of @{thm [source] ito_lsde_flow_exists} after the cut-off flows are chosen.\<close>

lemma ito_lsde_flow_of_cutoff_flows:
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and \<Psi>: "\<And>n. ito_flow (\<lambda>_. ito_lsde_bn G b \<sigma> n) (\<lambda>_. ito_lsde_sn G b \<sigma> n) (\<Psi> n)"
  obtains N where "N \<in> null_sets M"
    and "ito_lsde_flow G b \<sigma>
      (\<lambda>x t w. if w \<in> space M - N then ito_lsde_glue (\<lambda>n. \<Psi> n x) (ito_lsde_tau G (\<lambda>n. \<Psi> n x)) (\<lambda>_. x) t w else x)
      (\<lambda>x w. if w \<in> space M - N then (\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w) else \<infinity>)"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?U = "ito_lsde_exhaust G"
  let ?b = "ito_lsde_bn G b \<sigma>" and ?s = "ito_lsde_sn G b \<sigma>"
  have sol: "\<And>n x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. ?b n) (\<lambda>_. ?s n) (\<Psi> n x)"
    and init: "\<And>n x w. \<Psi> n x 0 w = x"
    and cxt: "\<And>n w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Psi> n x t w)"
    using \<Psi> unfolding ito_flow_def by blast+
  have cpath: "continuous_on {0..} (\<lambda>t. \<Psi> n x t w)" for n x w
  proof -
    have "continuous_on {0..} (\<lambda>t. (\<lambda>(x, t). \<Psi> n x t w) (x, t))"
      by (rule continuous_on_compose2[OF cxt[of n w]]) (auto intro!: continuous_intros)
    then show ?thesis by simp
  qed
  have ad: "adapted ?A (\<Psi> n x) borel" for n x by (rule ito_strong_solution_adapted[OF sol])
  have meas: "\<Psi> n x s \<in> borel_measurable (?A t)" if "0 \<le> s" "s \<le> t" for n x s t
    by (rule A.measurable_F_mono[OF that(2) adaptedD[OF ad that(1)]])
  have L2: "(\<lambda>_::'a. x) \<in> ito_L2_space M" for x by (simp add: ito_L2_space_iff)
  have consx: "AE w in M. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w \<longrightarrow>
      \<Psi> m x t w = \<Psi> n x t w" for x
    by (rule ito_lsde_seq_consistent[where Yn = "\<lambda>n. \<Psi> n x", OF G coeffs L2 sol cpath])
  have "AE w in M. \<forall>x\<in>\<rat>. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w \<longrightarrow>
      \<Psi> m x t w = \<Psi> n x t w"
    unfolding AE_ball_countable[OF countable_rat] using consx by blast
  then obtain N where N: "N \<in> null_sets M"
    "{w \<in> space M. \<not> (\<forall>x\<in>\<rat>. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w \<longrightarrow>
      \<Psi> m x t w = \<Psi> n x t w)} \<subseteq> N"
    by (rule AE_E) blast
  let ?B = "space M - N"
  have D0: "openin (top_of_set (UNIV \<times> {0::real..})) (UNIV \<times> {0..})" by simp
  have cons: "\<Psi> m x t w = \<Psi> n x t w"
    if w: "w \<in> ?B" and nm: "n \<le> m" and t: "0 \<le> t" "ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w" for x w n m t
  proof -
    have "\<Psi> n x t w = \<Psi> m x t w"
    proof (rule ito_flow_agree_extend[OF D0 cxt cxt open_ito_lsde_exhaust open_UNIV UNIV_I])
      show "ennreal t \<le> ito_exit_time (\<Psi> n x) (?U n) w" using t(2) by (simp add: ito_lsde_tau_def)
      fix q t' assume q: "q \<in> \<rat>" and t': "0 \<le> t'" "ennreal t' \<le> ito_exit_time (\<Psi> n q) (?U n) w"
      have "w \<in> space M" "w \<notin> N" using w by auto
      then show "\<Psi> n q t' w = \<Psi> m q t' w" using N(2) q t' nm by (fastforce simp: ito_lsde_tau_def)
    qed (simp_all add: init t(1))
    then show ?thesis by simp
  qed
  have path: "ito_lsde_path G (\<lambda>_. x) {x} (\<lambda>n. \<Psi> n x) w" if x: "x \<in> G" and w: "w \<in> ?B" for x w
    by (unfold_locales) (use G x cpath init cons[OF w] in auto)
  define \<Phi> where "\<Phi> x = (\<lambda>t w. if w \<in> ?B then ito_lsde_glue (\<lambda>n. \<Psi> n x) (ito_lsde_tau G (\<lambda>n. \<Psi> n x)) (\<lambda>_. x) t w
    else (\<lambda>_::'a. x) w)" for x
  define \<zeta> where "\<zeta> x = (\<lambda>w. if w \<in> ?B then (\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w) else \<infinity>)" for x
  have props: "ito_lsde_props G b \<sigma> (\<lambda>_. x) (\<Phi> x) (\<zeta> x)" if x: "x \<in> G" for x
  proof -
    have K: "compact {x}" "{x} \<subseteq> G" "\<And>w. (\<lambda>_::'a. x) w \<in> {x}" using x by auto
    have pathB: "\<forall>w\<in>?B. ito_lsde_path G (\<lambda>_. x) {x} (\<lambda>n. \<Psi> n x) w" using path[OF x] by blast
    have \<xi>: "(\<lambda>_::'a. x) \<in> borel_measurable (?A 0)" by simp
    note pr = ito_lsde_glued_props[where B = ?B, OF G K pathB \<Phi>_def \<zeta>_def]
    note ms = ito_lsde_glued_measurable[where Yn = "\<lambda>n. \<Psi> n x", OF G ad cpath \<xi> N(1)]
    show ?thesis unfolding ito_lsde_props_def
    proof (intro conjI)
      show "ito_lsde_solution M ?A X G (\<lambda>_. x) b \<sigma> (\<Phi> x) (\<zeta> x)"
        unfolding ito_lsde_solution_def
      proof (intro conjI ballI allI impI)
        fix U b' \<sigma>' L assume U: "U \<in> ito_lsde_inner G" and lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
          and agree: "\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x"
        show "\<exists>Z. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
          (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi> x) U w \<longrightarrow> \<Phi> x t w = Z t w)"
          by (rule ito_lsde_local_agree[OF G coeffs \<xi> K(1,3) sol cpath N(1) K(2) pathB \<Phi>_def U lip])
            (use agree in blast)+
      next
        fix w assume "w \<in> space M"
        show "\<zeta> x w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w)" by (rule pr(9))
      next
        show "AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>t. \<Phi> x t w)"
          by (rule AE_I2) (rule pr(3))
      next
        show "AE w in M. \<zeta> x w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w < \<zeta> x w)"
          by (rule AE_I2) (use pr(8) in blast)
      qed
      show "ito_stopping_time M ?A (\<zeta> x)" unfolding \<zeta>_def by (rule ms(1))
      show "progressive_process M ?A 0 (\<Phi> x)" unfolding \<Phi>_def by (rule ms(2))
      show "\<forall>w. \<Phi> x 0 w = x" using pr(1) by blast
      show "\<forall>w. 0 < \<zeta> x w" using pr(2) by blast
      show "\<forall>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>t. \<Phi> x t w)" using pr(3) by blast
      show "\<forall>w t. 0 \<le> t \<longrightarrow> ennreal t < \<zeta> x w \<longrightarrow> \<Phi> x t w \<in> G" using pr(4) by blast
      show "\<forall>w t. 0 \<le> t \<longrightarrow> \<Phi> x t w \<in> closure G" using pr(5) by blast
      show "\<forall>w t. \<zeta> x w \<le> ennreal t \<longrightarrow> \<Phi> x t w = \<Phi> x (enn2real (\<zeta> x w)) w" using pr(6) by blast
      show "\<forall>w l. \<zeta> x w < \<infinity> \<longrightarrow> ((\<lambda>t. \<Phi> x t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> x w))) \<longrightarrow>
        \<Phi> x (enn2real (\<zeta> x w)) w = l \<and> l \<in> frontier G" using pr(7) by blast
      show "\<forall>w U. \<zeta> x w < \<infinity> \<longrightarrow> U \<in> ito_lsde_inner G \<longrightarrow> ito_exit_time (\<Phi> x) U w < \<zeta> x w"
        using pr(8) by blast
      show "\<forall>w. \<zeta> x w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w)" using pr(9) by blast
    qed
  qed
  have geq: "\<Phi> x t w = \<Psi> n x t w"
    if "x \<in> G" "w \<in> ?B" "0 \<le> t" "ennreal t \<le> ito_exit_time (\<Psi> n x) (?U n) w" for x w t n
    using ito_lsde_path.glue_eq[OF path[OF that(1,2)] that(3), of n] that by (simp add: \<Phi>_def ito_lsde_tau_def)
  have zB: "\<zeta> x w = (\<Squnion>n. ito_exit_time (\<Psi> n x) (?U n) w)" if "w \<in> ?B" for x w
    using that by (simp add: \<zeta>_def ito_lsde_tau_def)
  have nB: "\<Phi> x t w = x" "\<zeta> x w = \<infinity>" if "w \<notin> ?B" for x t w
    using that unfolding \<Phi>_def \<zeta>_def by auto
  have Bs: "?B \<in> sets (?A t)" for t
  proof -
    have "N \<in> sets (?A t)" using N(1) null_sets_subset_ito_augment by blast
    then have "space (?A t) - N \<in> sets (?A t)" by (rule sets.compl_sets)
    then show ?thesis by simp
  qed
  have idG: "(\<lambda>p. p) \<in> restrict_space borel G \<Otimes>\<^sub>M Q \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M Q" for Q :: "'q measure"
  proof -
    have "(\<lambda>x. x) \<in> restrict_space borel G \<rightarrow>\<^sub>M (borel :: real measure)"
      by (rule measurable_restrict_space1[OF measurable_ident_sets[OF refl]])
    from measurable_compose[OF measurable_fst this, of Q] show ?thesis
      unfolding measurable_pair_iff by (simp add: comp_def)
  qed
  have tau_eq: "ito_lsde_tau G (\<lambda>n. \<Psi> n x) = (\<lambda>n. ito_exit_time (\<Psi> n x) (?U n))" for x
    by (simp add: fun_eq_iff ito_lsde_tau_def)
  have jm: "(\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable
      (restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)" if t: "0 \<le> t" for t
  proof -
    have "(\<lambda>(x, s, w). if w \<in> ?B then ito_lsde_glue (\<lambda>n. \<Psi> n x) (\<lambda>n. ito_exit_time (\<Psi> n x) (?U n)) (\<lambda>_. x) s w
        else x) \<in> borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      by (rule ito_lsde_glue_joint_measurable[OF cxt _ open_ito_lsde_exhaust t Bs]) (rule meas)
    then have "(\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      unfolding \<Phi>_def tau_eq by simp
    from measurable_compose[OF idG this] show ?thesis by simp
  qed
  have js: "{(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t} \<in> sets (restrict_space borel G \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    have "Measurable.pred ((borel :: real measure) \<Otimes>\<^sub>M ?A t)
        (\<lambda>p. snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t))"
    proof (rule pred_intros_logic(3))
      show "Measurable.pred (borel \<Otimes>\<^sub>M ?A t) (\<lambda>p. snd p \<in> ?B)" using Bs[of t] by measurable
      show "Measurable.pred (borel \<Otimes>\<^sub>M ?A t) (\<lambda>p. \<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)"
      proof (rule pred_intros_countable(1))
        fix n
        show "Measurable.pred (borel \<Otimes>\<^sub>M ?A t) (\<lambda>p. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)"
          by (rule jointly_measurable_exit_le[OF cxt _ open_ito_lsde_exhaust t order_refl]) (rule meas)
      qed
    qed
    then have "Measurable.pred (restrict_space borel G \<Otimes>\<^sub>M ?A t)
        (\<lambda>p. snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t))"
      by (rule measurable_compose[OF idG])
    then have "{p \<in> space (restrict_space borel G \<Otimes>\<^sub>M ?A t).
        snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)} \<in> sets (restrict_space borel G \<Otimes>\<^sub>M ?A t)"
      by (simp add: pred_def)
    moreover have "{p \<in> space (restrict_space borel G \<Otimes>\<^sub>M ?A t).
        snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)} =
        {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t}"
    proof (intro set_eqI iffI)
      fix p assume "p \<in> {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t}"
      then show "p \<in> {p \<in> space (restrict_space borel G \<Otimes>\<^sub>M ?A t).
        snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)}"
        using nB(2)[of "snd p" "fst p"] zB[of "snd p" "fst p"]
        by (cases "snd p \<in> ?B") (auto simp: space_pair_measure space_restrict_space SUP_le_iff top_unique)
    qed (auto simp: space_pair_measure space_restrict_space zB SUP_le_iff)
    ultimately show ?thesis by simp
  qed
  have opn: "open {x \<in> G. ennreal t < \<zeta> x w}" for w t
  proof (cases "w \<in> ?B")
    case False
    then show ?thesis using G by (simp add: nB)
  next
    case True
    show ?thesis
    proof (rule open_subopen[THEN iffD2], intro ballI)
      fix x0 assume x0: "x0 \<in> {x \<in> G. ennreal t < \<zeta> x w}"
      then obtain n where n: "ennreal t < ito_exit_time (\<Psi> n x0) (?U n) w"
        using zB[OF True] by (auto simp: less_SUP_iff)
      obtain V where V: "open V" "x0 \<in> V" "\<And>x. x \<in> V \<Longrightarrow> ennreal t < ito_exit_time (\<Psi> n x) (?U n) w"
        by (rule ito_exit_time_lsc[OF cxt open_ito_lsde_exhaust n]) auto
      have "V \<inter> G \<subseteq> {x \<in> G. ennreal t < \<zeta> x w}"
      proof
        fix x assume x: "x \<in> V \<inter> G"
        have "ito_exit_time (\<Psi> n x) (?U n) w \<le> \<zeta> x w" unfolding zB[OF True] by (rule SUP_upper) simp
        then show "x \<in> {x \<in> G. ennreal t < \<zeta> x w}" using V(3)[of x] x by auto
      qed
      then show "\<exists>T. open T \<and> x0 \<in> T \<and> T \<subseteq> {x \<in> G. ennreal t < \<zeta> x w}"
        using V(1,2) x0 G by (intro exI[of _ "V \<inter> G"]) auto
    qed
  qed
  have cnt: "continuous_on {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>(x, t). \<Phi> x t w)" for w
  proof (cases "w \<in> ?B")
    case False
    have "continuous_on {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>p. fst p)"
      by (intro continuous_intros)
    then show ?thesis by (rule continuous_on_eq) (auto simp: nB[OF False])
  next
    case True
    let ?D = "{(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}"
    show ?thesis unfolding continuous_on_eq_continuous_within
    proof
      fix p assume p: "p \<in> ?D"
      obtain x0 t0 where p': "p = (x0, t0)" "x0 \<in> G" "0 \<le> t0" "ennreal t0 < \<zeta> x0 w" using p by auto
      then obtain n where n: "ennreal t0 < ito_exit_time (\<Psi> n x0) (?U n) w"
        using zB[OF True] by (auto simp: less_SUP_iff)
      obtain t' where t': "t0 < t'" "ennreal t' < ito_exit_time (\<Psi> n x0) (?U n) w"
        by (rule ennreal_less_between[OF n p'(3)])
      obtain V where V: "open V" "x0 \<in> V" "\<And>x. x \<in> V \<Longrightarrow> ennreal t' < ito_exit_time (\<Psi> n x) (?U n) w"
        by (rule ito_exit_time_lsc[OF cxt open_ito_lsde_exhaust t'(2)]) auto
      let ?O = "(V \<inter> G) \<times> {..<t'}"
      have O: "open ?O" using V(1) G by (intro open_Times open_Int) auto
      have pO: "p \<in> ?O" using p' V(2) t'(1) by auto
      have cP: "continuous (at p within ?D) (\<lambda>(x, t). \<Psi> n x t w)"
      proof -
        have "continuous_on ?D (\<lambda>(x, t). \<Psi> n x t w)" by (rule continuous_on_subset[OF cxt[of n w]]) auto
        then show ?thesis using p unfolding continuous_on_eq_continuous_within by blast
      qed
      show "continuous (at p within ?D) (\<lambda>(x, t). \<Phi> x t w)"
      proof (rule continuous_transform_within_openin[OF cP openin_open_Int[OF O]])
        show "p \<in> ?D \<inter> ?O" using p pO by blast
        fix q assume q: "q \<in> ?D \<inter> ?O"
        then obtain x s where q': "q = (x, s)" "x \<in> G" "x \<in> V" "0 \<le> s" "s < t'" by auto
        have "ennreal s \<le> ito_exit_time (\<Psi> n x) (?U n) w"
          using V(3)[OF q'(3)] q'(5) by (meson ennreal_leI less_imp_le order_trans)
        then show "(\<lambda>(x, t). \<Psi> n x t w) q = (\<lambda>(x, t). \<Phi> x t w) q"
          using geq[OF q'(2) True q'(4)] q'(1) by simp
      qed
    qed
  qed
  have "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
    unfolding ito_lsde_flow_def using props jm js cnt opn by blast
  moreover have "\<Phi> = (\<lambda>x t w. if w \<in> ?B then ito_lsde_glue (\<lambda>n. \<Psi> n x) (ito_lsde_tau G (\<lambda>n. \<Psi> n x)) (\<lambda>_. x) t w else x)"
    by (simp add: fun_eq_iff \<Phi>_def)
  moreover have "\<zeta> = (\<lambda>x w. if w \<in> ?B then (\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w) else \<infinity>)"
    by (simp add: fun_eq_iff \<zeta>_def)
  ultimately show thesis using that N(1) by simp
qed

text \<open>A flow from cut-off solutions given through their certified dyadic extensions. For each
  n there are solutions from every initial value of an equation with Lipschitz coefficients that
  agree with the given ones on the n-th exhaustion set; off a null set every time is certified,
  and the glue of the certified extensions at their exit times is a flow. The comparison is with
  the cut-off flows of @{thm [source] ito_lsde_flow_of_cutoff_flows}, through
  @{thm [source] brownian_lipschitz_agree_until_exit} at rational initial values and
  @{thm [source] ito_flow_agree_extend}.\<close>

lemma ito_lsde_flow_of_certified:
  fixes Y \<Psi> :: "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and \<tau> :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and lip: "\<And>n. \<exists>L. L-lipschitz_on UNIV (bh n) \<and> L-lipschitz_on UNIV (sh n)"
    and agree: "\<And>n x. x \<in> ito_lsde_exhaust G n \<Longrightarrow> bh n x = b x \<and> sh n x = \<sigma> x"
    and sol: "\<And>n x. ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. bh n) (\<lambda>_. sh n) (Y n x)"
    and \<Psi>: "\<And>n x s w. (\<And>u. 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y n q r w) u) \<Longrightarrow> 0 \<le> s \<Longrightarrow>
      \<Psi> n x s w = dyadic_ext (\<lambda>q r. Y n q r w) x s"
    and \<tau>: "\<And>n x w. (\<And>u. 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y n q r w) u) \<Longrightarrow>
      \<tau> n x w = ito_exit_time (\<lambda>s w. dyadic_ext (\<lambda>q r. Y n q r w) x s) (ito_lsde_exhaust G n) w"
  obtains \<Phi> \<zeta> where "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
    and "AE w in M. \<forall>x\<in>G. \<zeta> x w = (\<Squnion>n. \<tau> n x w) \<and>
      (\<forall>t\<ge>0. \<Phi> x t w = ito_lsde_glue (\<lambda>n. \<Psi> n x) (\<lambda>n. \<tau> n x) (\<lambda>_. x) t w)"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?U = "ito_lsde_exhaust G"
  let ?b = "ito_lsde_bn G b \<sigma>" and ?s = "ito_lsde_sn G b \<sigma>"
  \<comment> \<open>Certified flows of the given cut-off equations.\<close>
  have "\<exists>\<Phi>' N. ito_flow (\<lambda>_. bh n) (\<lambda>_. sh n) \<Phi>' \<and> N \<in> null_sets M \<and>
      (\<forall>w\<in>space M - N. \<forall>u\<ge>0. dyadic_certified (\<lambda>q r. Y n q r w) u) \<and>
      (\<forall>w\<in>space M - N. \<forall>x s. 0 \<le> s \<longrightarrow> dyadic_ext (\<lambda>q r. Y n q r w) x s = \<Phi>' x s w)" for n
  proof -
    obtain L where L: "L-lipschitz_on UNIV (bh n)" "L-lipschitz_on UNIV (sh n)" using lip by blast
    obtain L' K where c: "ito_lipschitz_coeffs (\<lambda>_. bh n) (\<lambda>_. sh n) L' K"
      using ito_lipschitz_coeffs_of_lipschitz[OF L] by blast
    obtain \<Phi>' N where "ito_flow (\<lambda>_. bh n) (\<lambda>_. sh n) \<Phi>'" "N \<in> null_sets M"
      "\<And>w u. w \<in> space M - N \<Longrightarrow> 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y n q r w) u"
      "\<And>w x s. w \<in> space M - N \<Longrightarrow> 0 \<le> s \<Longrightarrow> dyadic_ext (\<lambda>q r. Y n q r w) x s = \<Phi>' x s w"
      by (rule ito_flow_certified[OF c sol]) blast
    then show ?thesis by blast
  qed
  then obtain \<Phi>' N1 where fl': "\<And>n. ito_flow (\<lambda>_. bh n) (\<lambda>_. sh n) (\<Phi>' n)"
    and N1: "\<And>n. N1 n \<in> null_sets M"
    and cert: "\<And>n w u. w \<in> space M - N1 n \<Longrightarrow> 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y n q r w) u"
    and ext: "\<And>n w x s. w \<in> space M - N1 n \<Longrightarrow> 0 \<le> s \<Longrightarrow> dyadic_ext (\<lambda>q r. Y n q r w) x s = \<Phi>' n x s w"
    by metis
  \<comment> \<open>Flows of the canonical cut-off equations.\<close>
  have "\<exists>\<Psi>'. ito_flow (\<lambda>_. ?b n) (\<lambda>_. ?s n) \<Psi>'" for n
  proof -
    obtain L where L: "L-lipschitz_on UNIV (?b n)" "L-lipschitz_on UNIV (?s n)"
      by (rule ito_lsde_bn_lipschitz[OF G coeffs])
    obtain L' K where c: "ito_lipschitz_coeffs (\<lambda>_. ?b n) (\<lambda>_. ?s n) L' K"
      using ito_lipschitz_coeffs_of_lipschitz[OF L] by blast
    show ?thesis by (rule ito_flow_exists[OF c]) blast
  qed
  then obtain \<Psi>' where fl: "\<And>n. ito_flow (\<lambda>_. ?b n) (\<lambda>_. ?s n) (\<Psi>' n)" by metis
  have cxt': "\<And>n w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi>' n x t w)"
    and init': "\<And>n x w. \<Phi>' n x 0 w = x"
    and sol': "\<And>n x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. bh n) (\<lambda>_. sh n) (\<Phi>' n x)"
    using fl' unfolding ito_flow_def by blast+
  have cxt: "\<And>n w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Psi>' n x t w)"
    and init: "\<And>n x w. \<Psi>' n x 0 w = x"
    and solb: "\<And>n x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. ?b n) (\<lambda>_. ?s n) (\<Psi>' n x)"
    using fl unfolding ito_flow_def by blast+
  have cpath: "continuous_on {0..} (\<lambda>t. \<Phi>' n x t w)" for n x w
  proof -
    have "continuous_on {0..} (\<lambda>t. (\<lambda>(x, t). \<Phi>' n x t w) (x, t))"
      by (rule continuous_on_compose2[OF cxt'[of n w]]) (auto intro!: continuous_intros)
    then show ?thesis by simp
  qed
  \<comment> \<open>Agreement up to the exit from the exhaustion set, first at rational initial values.\<close>
  have agq: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi>' n x) (?U n) w \<longrightarrow> \<Psi>' n x t w = \<Phi>' n x t w"
    for n x
  proof -
    obtain L where L: "L-lipschitz_on UNIV (?b n)" "L-lipschitz_on UNIV (?s n)"
      by (rule ito_lsde_bn_lipschitz[OF G coeffs])
    have L2: "(\<lambda>_::'a. x) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
    show ?thesis
    proof (rule A.brownian_lipschitz_agree_until_exit[OF L2 L solb sol' _ open_ito_lsde_exhaust])
      show "continuous_on {0..} (\<lambda>t. \<Phi>' n x t w)" for w by (rule cpath)
      fix y assume y: "y \<in> ?U n"
      then have "y \<in> closure (?U n)" using closure_subset by blast
      then show "bh n y = ?b n y \<and> sh n y = ?s n y"
        using agree[OF y] ito_lsde_bn_eq[OF G coeffs] by simp
    qed
  qed
  have "AE w in M. \<forall>n. \<forall>x\<in>\<rat>. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi>' n x) (?U n) w \<longrightarrow> \<Psi>' n x t w = \<Phi>' n x t w"
    unfolding AE_all_countable AE_ball_countable[OF countable_rat] using agq by blast
  then obtain N2 where N2: "N2 \<in> null_sets M"
    and N2': "{w \<in> space M. \<not> (\<forall>n. \<forall>x\<in>\<rat>. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi>' n x) (?U n) w \<longrightarrow>
      \<Psi>' n x t w = \<Phi>' n x t w)} \<subseteq> N2"
    by (rule AE_E) blast
  have D0: "openin (top_of_set (UNIV \<times> {0::real..})) (UNIV \<times> {0..})" by simp
  have ag: "\<Phi>' n x t w = \<Psi>' n x t w"
    if w: "w \<in> space M - N2" and t: "0 \<le> t" "ennreal t \<le> ito_exit_time (\<Phi>' n x) (?U n) w" for n x t w
  proof (rule ito_flow_agree_extend[OF D0 cxt' cxt open_ito_lsde_exhaust open_UNIV UNIV_I _ _ _ _ t])
    fix q t' assume q: "q \<in> \<rat>" and t': "0 \<le> t'" "ennreal t' \<le> ito_exit_time (\<Phi>' n q) (?U n) w"
    have "w \<in> space M" "w \<notin> N2" using w by auto
    then show "\<Phi>' n q t' w = \<Psi>' n q t' w" using N2' q t' by fastforce
  qed (simp_all add: init init')
  have exq: "ito_exit_time (\<Psi>' n x) (?U n) w = ito_exit_time (\<Phi>' n x) (?U n) w" if w: "w \<in> space M - N2" for n x w
    by (rule ito_exit_time_agree[OF cpath open_ito_lsde_exhaust _ order_refl]) (use ag[OF w] in auto)
  \<comment> \<open>The flow glued from the canonical cut-off flows.\<close>
  obtain N3 where N3: "N3 \<in> null_sets M"
    and flow: "ito_lsde_flow G b \<sigma>
      (\<lambda>x t w. if w \<in> space M - N3 then ito_lsde_glue (\<lambda>n. \<Psi>' n x) (ito_lsde_tau G (\<lambda>n. \<Psi>' n x)) (\<lambda>_. x) t w else x)
      (\<lambda>x w. if w \<in> space M - N3 then (\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n w) else \<infinity>)"
    by (rule ito_lsde_flow_of_cutoff_flows[OF G coeffs fl])
  let ?N = "(\<Union>n. N1 n) \<union> N2 \<union> N3"
  have Nn: "?N \<in> null_sets M" using N1 N2 N3 by (intro null_sets.Un null_sets_UN) auto
  have good: "(\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n w) = (\<Squnion>n. \<tau> n x w) \<and>
      (\<forall>t\<ge>0. ito_lsde_glue (\<lambda>n. \<Psi>' n x) (ito_lsde_tau G (\<lambda>n. \<Psi>' n x)) (\<lambda>_. x) t w =
        ito_lsde_glue (\<lambda>n. \<Psi> n x) (\<lambda>n. \<tau> n x) (\<lambda>_. x) t w)"
    if w: "w \<in> space M - ?N" for x w
  proof -
    have w1: "w \<in> space M - N1 n" for n using w by auto
    have w2: "w \<in> space M - N2" using w by auto
    have tau: "\<tau> n x w = ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n w" for n
    proof -
      have "\<tau> n x w = ito_exit_time (\<lambda>s w. dyadic_ext (\<lambda>q r. Y n q r w) x s) (?U n) w"
        by (rule \<tau>) (rule cert[OF w1])
      also have "\<dots> = ito_exit_time (\<Phi>' n x) (?U n) w"
        by (rule ito_exit_time_cong) (rule ext[OF w1])
      also have "\<dots> = ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n w"
        unfolding ito_lsde_tau_def by (rule exq[OF w2, symmetric])
      finally show ?thesis .
    qed
    have seq: "\<Psi>' n x (ito_stop (ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n) t w) w = \<Psi> n x (ito_stop (\<tau> n x) t w) w"
      if t: "0 \<le> t" for n t
    proof -
      let ?r = "ito_stop (\<tau> n x) t w"
      have r: "0 \<le> ?r" "ennreal ?r \<le> ito_exit_time (\<Phi>' n x) (?U n) w"
        using tau[of n] exq[OF w2, of n x] by (simp_all add: ito_lsde_tau_def)
      have "ito_stop (ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n) t w = ?r"
        unfolding ito_stop_def using tau[of n] by simp
      moreover have "\<Psi> n x ?r w = \<Phi>' n x ?r w"
        using \<Psi>[OF cert[OF w1] r(1)] ext[OF w1 r(1)] by simp
      ultimately show ?thesis using ag[OF w2 r] by simp
    qed
    show ?thesis using tau seq unfolding ito_lsde_glue_def by simp
  qed
  show thesis
  proof (rule that[OF flow])
    show "AE w in M. \<forall>x\<in>G. (if w \<in> space M - N3 then (\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi>' n x) n w) else \<infinity>) = (\<Squnion>n. \<tau> n x w) \<and>
      (\<forall>t\<ge>0. (if w \<in> space M - N3 then ito_lsde_glue (\<lambda>n. \<Psi>' n x) (ito_lsde_tau G (\<lambda>n. \<Psi>' n x)) (\<lambda>_. x) t w else x) =
        ito_lsde_glue (\<lambda>n. \<Psi> n x) (\<lambda>n. \<tau> n x) (\<lambda>_. x) t w)"
      using AE_not_in[OF Nn] AE_space
    proof eventually_elim
      case (elim w)
      then have wg: "w \<in> space M - ?N" by blast
      then have "w \<in> space M - N3" by blast
      then show ?case using good[OF wg] by simp
    qed
  qed
qed

lemma ito_augment_pair_mono:
  assumes "0 \<le> r" "r \<le> t" "f \<in> Q \<Otimes>\<^sub>M ito_augment M F r \<rightarrow>\<^sub>M N"
  shows "f \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M N"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have "subalgebra (ito_augment M F t) (ito_augment M F r)"
    unfolding subalgebra_def using A.sets_F_mono[OF assms(2)] by (simp add: A.space_F)
  then have "(\<lambda>w. w) \<in> ito_augment M F t \<rightarrow>\<^sub>M ito_augment M F r"
    by (rule measurable_from_subalg) simp
  then have "(\<lambda>z. (fst z, snd z)) \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M F r"
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd])
  then have "(\<lambda>z. z) \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M F r" by simp
  from measurable_compose[OF this assms(3)] show ?thesis .
qed

text \<open>The parametric local flow, with a lifetime that is a joint stopping time. Construction:
  measurable cut-offs (@{const ito_lsde_param_cut}); parametric solutions of the cut-off
  equations with the initial value as part of the parameter
  (@{thm [source] ito_lipschitz_solution_param}); their certified dyadic extensions; the
  regular hitting times of the complements of the exhaustion sets
  (@{thm [source] regular_hitting_time_stopping}), which are joint stopping times; the glue
  at those times (@{thm [source] ito_lsde_glue_param_measurable}). The lifetime is the
  supremum of the hitting times, so the set where it is at most t is a countable intersection
  of joint sets. For each parameter, @{thm [source] ito_lsde_flow_of_certified} identifies the
  glue almost surely with a flow.\<close>

theorem ito_lsde_param_flow_stopping:
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets (restrict_space (P \<Otimes>\<^sub>M borel) {(p, x). p \<in> space P \<and> x \<in> G p} \<Otimes>\<^sub>M ito_augment M F t)"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?PB = "P \<Otimes>\<^sub>M (borel :: real measure)"
  let ?Gs = "{(p, x). p \<in> space P \<and> x \<in> G p}"
  let ?Q = "restrict_space ?PB ?Gs"
  let ?U = "\<lambda>n p. ito_lsde_exhaust (G p) n"
  have op: "\<And>p. p \<in> space P \<Longrightarrow> open (G p)"
    and lc: "\<And>p. p \<in> space P \<Longrightarrow> ito_lsde_coeffs (G p) (b p) (\<sigma> p)"
    and Gm: "?Gs \<in> sets ?PB" and dm: "(\<lambda>(p, x). infdist x (- G p)) \<in> borel_measurable ?PB"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable ?Q" and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable ?Q"
    using coeffs unfolding ito_lsde_param_coeffs_def by blast+
  \<comment> \<open>Step 1: cut-off coefficients, measurable in the parameter.\<close>
  define b0 where "b0 p x = (if x \<in> G p then b p x else 0)" for p x
  define \<sigma>0 where "\<sigma>0 p x = (if x \<in> G p then \<sigma> p x else 0)" for p x
  have b0m: "(\<lambda>(p, x). b0 p x) \<in> borel_measurable ?PB" and \<sigma>0m: "(\<lambda>(p, x). \<sigma>0 p x) \<in> borel_measurable ?PB"
  proof -
    have GPB: "?Gs \<inter> space ?PB \<in> sets ?PB" using Gm by (simp add: Int_absorb2 sets.sets_into_space)
    have bi: "(\<lambda>z. indicator ?Gs z *\<^sub>R (\<lambda>(p, x). b p x) z) \<in> borel_measurable ?PB"
      and si: "(\<lambda>z. indicator ?Gs z *\<^sub>R (\<lambda>(p, x). \<sigma> p x) z) \<in> borel_measurable ?PB"
      using bm \<sigma>m borel_measurable_restrict_space_iff[OF GPB] by blast+
    show "(\<lambda>(p, x). b0 p x) \<in> borel_measurable ?PB"
      by (rule measurable_cong[THEN iffD1, rotated, OF bi]) (auto simp: space_pair_measure b0_def indicator_def split: if_split_asm)
    show "(\<lambda>(p, x). \<sigma>0 p x) \<in> borel_measurable ?PB"
      by (rule measurable_cong[THEN iffD1, rotated, OF si]) (auto simp: space_pair_measure \<sigma>0_def indicator_def split: if_split_asm)
  qed
  define bh where "bh n p = ito_lsde_param_cut (?U n p) (b0 p) (\<sigma>0 p) (b0 p)" for n p
  define sh where "sh n p = ito_lsde_param_cut (?U n p) (b0 p) (\<sigma>0 p) (\<sigma>0 p)" for n p
  have cut: "(ito_lsde_param_const (?U n p) (b0 p) (\<sigma>0 p))-lipschitz_on (\<rat> \<inter> ?U n p) (b0 p) \<and>
      (ito_lsde_param_const (?U n p) (b0 p) (\<sigma>0 p))-lipschitz_on (\<rat> \<inter> ?U n p) (\<sigma>0 p) \<and>
      (ito_lsde_param_const (?U n p) (b0 p) (\<sigma>0 p))-lipschitz_on UNIV (bh n p) \<and>
      (ito_lsde_param_const (?U n p) (b0 p) (\<sigma>0 p))-lipschitz_on UNIV (sh n p) \<and>
      (\<forall>x\<in>?U n p. bh n p x = b p x \<and> sh n p x = \<sigma> p x)" if p: "p \<in> space P" for n p
  proof -
    have cc: "compact (closure (?U n p))" "closure (?U n p) \<subseteq> G p"
      using ito_lsde_exhaust_closure_subset[OF op[OF p]] by blast+
    obtain L0 where L0: "L0-lipschitz_on (closure (?U n p)) (b p)" "L0-lipschitz_on (closure (?U n p)) (\<sigma> p)"
      using lc[OF p] cc unfolding ito_lsde_coeffs_def by blast
    have UG: "?U n p \<subseteq> G p" using cc closure_subset by blast
    have "L0-lipschitz_on (?U n p) (b p)" "L0-lipschitz_on (?U n p) (\<sigma> p)"
      by (rule lipschitz_on_subset[OF L0(1) closure_subset], rule lipschitz_on_subset[OF L0(2) closure_subset])
    moreover have "L0-lipschitz_on (?U n p) (b p) = L0-lipschitz_on (?U n p) (b0 p)"
      "L0-lipschitz_on (?U n p) (\<sigma> p) = L0-lipschitz_on (?U n p) (\<sigma>0 p)"
      using UG by (intro lipschitz_on_cong; force simp: b0_def \<sigma>0_def)+
    ultimately have l: "L0-lipschitz_on (?U n p) (b0 p)" "L0-lipschitz_on (?U n p) (\<sigma>0 p)" by simp_all
    note c = ito_lsde_param_cut[OF open_ito_lsde_exhaust l]
    show ?thesis using c UG unfolding bh_def sh_def by (auto simp: b0_def \<sigma>0_def)
  qed
  have bhm: "(\<lambda>(p, x). bh n p x) \<in> borel_measurable ?PB" and shm: "(\<lambda>(p, x). sh n p x) \<in> borel_measurable ?PB" for n
    unfolding bh_def sh_def
    by (rule ito_lsde_param_cut_measurable[OF ito_lsde_param_exhaust_measurable[OF coeffs] b0m \<sigma>0m b0m],
        use cut in blast, rule ito_lsde_param_cut_measurable[OF ito_lsde_param_exhaust_measurable[OF coeffs] b0m \<sigma>0m \<sigma>0m],
        use cut in blast)
  have lipc: "\<exists>L K. ito_lipschitz_coeffs (\<lambda>_. bh n p) (\<lambda>_. sh n p) L K" if "p \<in> space P" for n p
    using cut[OF that, of n] ito_lipschitz_coeffs_of_lipschitz by blast
  then have "\<forall>n z. \<exists>L K. z \<in> space ?PB \<longrightarrow> ito_lipschitz_coeffs (\<lambda>_. bh n (fst z)) (\<lambda>_. sh n (fst z)) L K"
    by (auto simp: space_pair_measure)
  then obtain Lc Kc where Lc: "\<And>n z. z \<in> space ?PB \<Longrightarrow> ito_lipschitz_coeffs (\<lambda>_. bh n (fst z)) (\<lambda>_. sh n (fst z)) (Lc n z) (Kc n z)"
    by metis
  \<comment> \<open>Step 2: parametric solutions, the initial value being part of the parameter.\<close>
  have "\<exists>Y. ito_param_progressive ?PB Y \<and>
      (\<forall>z\<in>space ?PB. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. snd z) (\<lambda>_. bh n (fst z)) (\<lambda>_. sh n (fst z)) (Y z))" for n
  proof -
    have pr: "(\<lambda>zy. (fst (fst zy), snd zy)) \<in> ?PB \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M ?PB" by measurable
    have bm': "(\<lambda>(z, y). bh n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr bhm[of n]] by (simp add: case_prod_unfold)
    have sm': "(\<lambda>(z, y). sh n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr shm[of n]] by (simp add: case_prod_unfold)
    have \<xi>m: "(\<lambda>(z, w). (\<lambda>z (_::'a). snd z) z w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M ?A 0)" by measurable
    have \<xi>2: "integrable M (\<lambda>w. ((\<lambda>z (_::'a). snd z) z w)\<^sup>2)" for z :: "'b \<times> real" by simp
    show ?thesis
      by (rule ito_lipschitz_solution_param[where P = ?PB and b = "\<lambda>z. bh n (fst z)" and \<sigma> = "\<lambda>z. sh n (fst z)",
            OF Lc bm' sm' \<xi>m \<xi>2]) (simp, blast)
  qed
  then obtain Y where Yp: "\<And>n. ito_param_progressive ?PB (Y n)"
    and Ysol: "\<And>n z. z \<in> space ?PB \<Longrightarrow>
      ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. snd z) (\<lambda>_. bh n (fst z)) (\<lambda>_. sh n (fst z)) (Y n z)"
    by metis
  \<comment> \<open>Step 3: certified extensions and their regular hitting times of the complements of the
    exhaustion sets, which are joint stopping times.\<close>
  define cert where "cert n p s w \<longleftrightarrow> dyadic_certified (\<lambda>q r. Y n (p, q) r w) s" for n p s w
  define Z where "Z n z s w = dyadic_ext (\<lambda>q r. Y n (fst z, q) r w) (snd z) s" for n z s w
  define \<Psi>h where "\<Psi>h n z s w = (if cert n (fst z) s w then Z n z s w else snd z)" for n z s w
  define isU where "isU p \<longleftrightarrow> (\<exists>q\<in>\<rat>. q \<in> G p \<and> infdist q (- G p) = 0)" for p
  define g where "g n p = (\<lambda>y. min (real n - \<bar>y\<bar>)
    (if isU p then 1 else infdist y (- G p) - inverse (real (Suc n))))" for n p
  define \<tau>h where "\<tau>h n z w = regular_hitting_time (\<lambda>s. cert n (fst z) s w) (\<lambda>s. g n (fst z) (Z n z s w))" for n z w
  have gU: "g n p y \<le> 0 \<longleftrightarrow> y \<notin> ?U n p" if "p \<in> space P" for n p y
    using open_UNIV_iff_infdist[OF op[OF that]]
    by (auto simp: g_def isU_def ito_lsde_exhaust_def min_le_iff_disj not_less)
  have gc: "continuous_on UNIV (g n p)" for n p
    unfolding g_def by (cases "isU p") (auto intro!: continuous_intros continuous_on_infdist)
  have isUm: "Measurable.pred P isU"
  proof -
    have Gp: "Measurable.pred ?PB (\<lambda>(p, x). x \<in> G p)"
    proof -
      have "{z \<in> space ?PB. (\<lambda>(p, x). x \<in> G p) z} = ?Gs" by (auto simp: space_pair_measure)
      then show ?thesis using Gm by (simp add: pred_def)
    qed
    have sec: "(\<lambda>p. (p, q)) \<in> P \<rightarrow>\<^sub>M ?PB" for q :: real by measurable
    show ?thesis unfolding isU_def
    proof (rule measurable_pred_countable[OF countable_rat])
      fix q :: real
      have "Measurable.pred P (\<lambda>p. (\<lambda>(p, x). x \<in> G p) (p, q))" by (rule measurable_compose[OF sec Gp])
      moreover have "(\<lambda>p. (\<lambda>(p, x). infdist x (- G p)) (p, q)) \<in> borel_measurable P"
        by (rule measurable_compose[OF sec dm])
      ultimately show "Measurable.pred P (\<lambda>p. q \<in> G p \<and> infdist q (- G p) = 0)" by simp
    qed
  qed
  have gm: "(\<lambda>(z, y). g n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)" for n
  proof -
    have pr: "(\<lambda>zy. (fst (fst zy), snd zy)) \<in> ?PB \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M ?PB" by measurable
    have [measurable]: "(\<lambda>zy. infdist (snd zy) (- G (fst (fst zy)))) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr dm] by (simp add: case_prod_unfold)
    have [measurable]: "Measurable.pred (?PB \<Otimes>\<^sub>M borel) (\<lambda>zy. isU (fst (fst zy)))"
      using isUm by measurable
    show ?thesis unfolding g_def case_prod_unfold by measurable
  qed
  have Ym: "(\<lambda>(z, s, w). Y n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for n t
    using Yp[of n] that unfolding ito_param_progressive_def by blast
  have Zm: "(\<lambda>(z, s, w). Z n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for n t
    unfolding Z_def by (rule dyadic_ext_param_measurable[OF Ym[OF that]])
  have Cm: "Measurable.pred (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t) (\<lambda>(z, s, w). cert n (fst z) s w)"
    if t: "0 \<le> t" for n t
  proof -
    have c: "Measurable.pred (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t) (\<lambda>(p, s, w). cert n p s w)"
      unfolding cert_def by (rule dyadic_certified_param_measurable[OF Ym[OF t] t])
    have "(\<lambda>v. (fst (fst v), snd v)) \<in> ?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t \<rightarrow>\<^sub>M
        P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t" by measurable
    from measurable_compose[OF this c] show ?thesis by (simp add: case_prod_unfold)
  qed
  have cdown: "cert n p s w" if "cert n p u w" "0 \<le> s" "s \<le> u" for n p u s w
    using dyadic_certified_down that unfolding cert_def by blast
  have ccont: "continuous_on {0..u} (\<lambda>s. g n p (Z n z s w))" if "cert n (fst z) u w" for n p z u w
  proof -
    have "continuous_on {0..u} (\<lambda>s. Z n z s w)"
      using dyadic_ext_continuous_time that unfolding cert_def Z_def by blast
    then show ?thesis by (rule continuous_on_compose2[OF gc]) simp
  qed
  have \<tau>m: "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau>h n z w \<le> ennreal t)" if t: "0 \<le> t" for n t
    unfolding \<tau>h_def
    by (rule A.regular_hitting_time_stopping[where V = "Z n" and N = "\<lambda>z s w. cert n (fst z) s w"
          and g = "\<lambda>z. g n (fst z)", OF Zm[OF t] Cm[OF t] gm cdown ccont t])
  \<comment> \<open>Step 4: the glued flow and its lifetime are jointly measurable.\<close>
  define \<Phi> where "\<Phi> p x t w = ito_lsde_glue (\<lambda>n. \<Psi>h n (p, x)) (\<lambda>n. \<tau>h n (p, x)) (\<lambda>_. x) t w" for p x t w
  define \<zeta> where "\<zeta> p x w = (\<Squnion>n. \<tau>h n (p, x) w)" for p x w
  have idQ: "(\<lambda>z. z) \<in> ?Q \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M ?PB \<Otimes>\<^sub>M N" for N :: "'c measure"
  proof -
    have "(\<lambda>z. z) \<in> ?Q \<rightarrow>\<^sub>M ?PB" by (rule measurable_restrict_space1[OF measurable_ident_sets[OF refl]])
    then have "(\<lambda>z. (fst z, snd z)) \<in> ?Q \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M ?PB \<Otimes>\<^sub>M N"
      by (intro measurable_Pair measurable_compose[OF measurable_fst] measurable_snd)
    then show ?thesis by simp
  qed
  have \<Psi>m: "(\<lambda>(z, s, w). \<Psi>h n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for n t
  proof -
    note [measurable] = Zm[OF t, of n, unfolded case_prod_unfold] Cm[OF t, of n, unfolded case_prod_unfold]
    show ?thesis unfolding \<Psi>h_def case_prod_unfold by measurable
  qed
  have \<Phi>m: "(\<lambda>((p, x), s, w). \<Phi> p x s w) \<in> borel_measurable (?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    have "(\<lambda>(z, s, w). ito_lsde_glue (\<lambda>n. \<Psi>h n z) (\<lambda>n. \<tau>h n z) ((\<lambda>z _. snd z) z) s w) \<in>
        borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    proof (rule ito_lsde_glue_param_measurable[OF \<Psi>m[OF t] _ _ t])
      fix n r assume r: "0 \<le> r" "r \<le> t"
      show "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau>h n z w \<le> ennreal r)"
        by (rule ito_augment_pair_mono[OF r \<tau>m[OF r(1)]])
    next
      show "(\<lambda>(z, w). (\<lambda>z _. snd z) z w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M ?A t)" by measurable
    qed
    from measurable_compose[OF idQ this] show ?thesis by (simp add: \<Phi>_def case_prod_unfold)
  qed
  have \<zeta>p: "Measurable.pred (?Q \<Otimes>\<^sub>M ?A t) (\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t)"
    if t: "0 \<le> t" for t
  proof -
    have "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>v. \<forall>n. \<tau>h n (fst v) (snd v) \<le> ennreal t)"
      by (rule pred_intros_countable(1)) (use \<tau>m[OF t] in \<open>simp add: case_prod_unfold\<close>)
    then have "Measurable.pred (?Q \<Otimes>\<^sub>M ?A t) (\<lambda>v. \<forall>n. \<tau>h n (fst v) (snd v) \<le> ennreal t)"
      by (rule measurable_compose[OF idQ])
    then show ?thesis by (simp add: \<zeta>_def SUP_le_iff)
  qed
  have sp: "space (?Q \<Otimes>\<^sub>M ?A t) = ?Gs \<times> space M" for t
    by (auto simp: space_pair_measure space_restrict_space A.space_F)
  have \<zeta>le: "{((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in> sets (?Q \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    have "{v \<in> space (?Q \<Otimes>\<^sub>M ?A t). \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t} \<in> sets (?Q \<Otimes>\<^sub>M ?A t)"
      using \<zeta>p[OF t] by (simp add: pred_def)
    moreover have "{v \<in> space (?Q \<Otimes>\<^sub>M ?A t). \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t} =
        {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}"
      unfolding sp by auto
    ultimately show ?thesis by simp
  qed
  have lt_iff: "e < ennreal t \<longleftrightarrow> (\<exists>r\<in>\<rat> \<inter> {0..<t}. e \<le> ennreal r)" if t: "0 \<le> t" for e :: ennreal and t :: real
  proof
    assume e: "e < ennreal t"
    then obtain z0 where z0: "e = ennreal z0" "0 \<le> z0" "z0 < t"
      by (cases e rule: ennreal_cases) (auto simp: ennreal_less_iff)
    obtain r where "r \<in> \<rat>" "z0 < r" "r < t" using Rats_dense_in_real[OF z0(3)] by blast
    then show "\<exists>r\<in>\<rat> \<inter> {0..<t}. e \<le> ennreal r" using z0 by (intro bexI[of _ r]) (auto intro: ennreal_leI)
  next
    assume "\<exists>r\<in>\<rat> \<inter> {0..<t}. e \<le> ennreal r"
    then obtain r where r: "0 \<le> r" "r < t" "e \<le> ennreal r" by auto
    then have "ennreal r < ennreal t" by (simp add: ennreal_lessI)
    then show "e < ennreal t" using r(3) by (rule le_less_trans[rotated])
  qed
  have \<zeta>lt: "{((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t} \<in> sets (?Q \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    have "Measurable.pred (?Q \<Otimes>\<^sub>M ?A t) (\<lambda>v. \<exists>r\<in>\<rat> \<inter> {0..<t}. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal r)"
    proof (rule measurable_pred_countable)
      show "countable (\<rat> \<inter> {0..<t})" by (simp add: countable_rat)
      fix r assume "r \<in> \<rat> \<inter> {0..<t}"
      then have r: "0 \<le> r" "r \<le> t" by auto
      show "Measurable.pred (?Q \<Otimes>\<^sub>M ?A t) (\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal r)"
        by (rule ito_augment_pair_mono[OF r \<zeta>p[OF r(1)]])
    qed
    then have "{v \<in> space (?Q \<Otimes>\<^sub>M ?A t). \<exists>r\<in>\<rat> \<inter> {0..<t}. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal r}
        \<in> sets (?Q \<Otimes>\<^sub>M ?A t)" by (simp add: pred_def)
    moreover have "{v \<in> space (?Q \<Otimes>\<^sub>M ?A t). \<exists>r\<in>\<rat> \<inter> {0..<t}. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal r} =
        {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t}"
      unfolding sp lt_iff[OF t] by auto
    ultimately show ?thesis by simp
  qed
  \<comment> \<open>Step 5: for each parameter the glue agrees almost surely with a flow.\<close>
  have perp: "\<exists>\<Phi>' \<zeta>'. ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>' \<and>
      (AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w))" if p: "p \<in> space P" for p
  proof -
    have zsp: "(p, x) \<in> space ?PB" for x by (simp add: space_pair_measure p)
    obtain \<Phi>' \<zeta>' where fl: "ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>'"
      and ae: "AE w in M. \<forall>x\<in>G p. \<zeta>' x w = (\<Squnion>n. \<tau>h n (p, x) w) \<and>
        (\<forall>t\<ge>0. \<Phi>' x t w = ito_lsde_glue (\<lambda>n. \<Psi>h n (p, x)) (\<lambda>n. \<tau>h n (p, x)) (\<lambda>_. x) t w)"
    proof (rule ito_lsde_flow_of_certified[where bh = "\<lambda>n. bh n p" and sh = "\<lambda>n. sh n p" and Y = "\<lambda>n x. Y n (p, x)"
          and \<Psi> = "\<lambda>n x. \<Psi>h n (p, x)" and \<tau> = "\<lambda>n x. \<tau>h n (p, x)", OF op[OF p] lc[OF p]])
      show "\<exists>L. L-lipschitz_on UNIV (bh n p) \<and> L-lipschitz_on UNIV (sh n p)" for n
        using cut[OF p, of n] by blast
      show "bh n p x = b p x \<and> sh n p x = \<sigma> p x" if "x \<in> ?U n p" for n x
        using cut[OF p, of n] that by blast
      show "ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. bh n p) (\<lambda>_. sh n p) (Y n (p, x))" for n x
        using Ysol[of "(p, x)" n] zsp[of x] by simp
      show "\<Psi>h n (p, x) s w = dyadic_ext (\<lambda>q r. Y n (p, q) r w) x s"
        if "\<And>u. 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y n (p, q) r w) u" "0 \<le> s" for n x s w
        using that unfolding \<Psi>h_def cert_def Z_def by simp
      show "\<tau>h n (p, x) w = ito_exit_time (\<lambda>s w. dyadic_ext (\<lambda>q r. Y n (p, q) r w) x s) (?U n p) w"
        if c: "\<And>u. 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y n (p, q) r w) u" for n x w
      proof -
        have "\<tau>h n (p, x) w = (\<Sqinter>s\<in>{s. 0 \<le> s \<and> g n p (Z n (p, x) s w) \<le> 0}. ennreal s)"
          unfolding \<tau>h_def fst_conv by (rule regular_hitting_time_all) (use c in \<open>simp add: cert_def\<close>)
        also have "\<dots> = ito_exit_time (\<lambda>s w. dyadic_ext (\<lambda>q r. Y n (p, q) r w) x s) (?U n p) w"
          unfolding ito_exit_time_INF Z_def using gU[OF p] by simp
        finally show ?thesis .
      qed
    qed
    show ?thesis using fl ae unfolding \<zeta>_def \<Phi>_def by blast
  qed
  show thesis
  proof (rule that)
    show "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
      unfolding ito_lsde_param_flow_def using perp \<Phi>m \<zeta>lt by blast
  qed (rule \<zeta>le)
qed

corollary ito_lsde_param_flow_exists:
  assumes "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
  using ito_lsde_param_flow_stopping[OF assms] by blast

text \<open>Transfer from the augmented natural filtration of the Brownian motion to the augmentation
  of F.\<close>

lemma natural_augment_ident: "(\<lambda>w. w) \<in> ito_augment M F t \<rightarrow>\<^sub>M ito_augment M past t"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  interpret N: relative_brownian_motion W "ito_augment M past"
    by (rule natural_driver.relative_brownian_motion_ito_augment)
  have "subalgebra (ito_augment M F t) (ito_augment M past t)"
    unfolding subalgebra_def using natural_augment_sets_subset by (simp add: A.space_F N.space_F)
  then show ?thesis by (rule measurable_from_subalg) simp
qed

lemma natural_pair_transfer:
  assumes "f \<in> Q \<Otimes>\<^sub>M ito_augment M past t \<rightarrow>\<^sub>M N"
  shows "f \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M N"
proof -
  have "(\<lambda>z. (fst z, snd z)) \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M past t"
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd natural_augment_ident])
  from measurable_compose[OF this assms] show ?thesis by simp
qed

lemma natural_pair3_transfer:
  assumes "f \<in> Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M past t \<rightarrow>\<^sub>M N"
  shows "f \<in> Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M N"
proof -
  have "(\<lambda>z. (fst z, fst (snd z), snd (snd z))) \<in> Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M past t"
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd measurable_fst]
        measurable_compose[OF measurable_compose[OF measurable_snd measurable_snd] natural_augment_ident])
  from measurable_compose[OF this assms] show ?thesis by simp
qed

lemma natural_pair_sets_transfer:
  assumes S: "S \<in> sets (Q \<Otimes>\<^sub>M ito_augment M past t)"
  shows "S \<in> sets (Q \<Otimes>\<^sub>M ito_augment M F t)"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  interpret N: relative_brownian_motion W "ito_augment M past"
    by (rule natural_driver.relative_brownian_motion_ito_augment)
  have "(\<lambda>z. z) \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M past t"
    by (rule natural_pair_transfer[OF measurable_ident_sets[OF refl]])
  from measurable_sets[OF this S] have "S \<inter> space (Q \<Otimes>\<^sub>M ito_augment M F t) \<in> sets (Q \<Otimes>\<^sub>M ito_augment M F t)"
    by simp
  moreover have "S \<subseteq> space (Q \<Otimes>\<^sub>M ito_augment M F t)"
    using sets.sets_into_space[OF S] by (simp add: space_pair_measure A.space_F N.space_F)
  ultimately show ?thesis by (simp add: Int_absorb2)
qed

lemma ito_lsde_flow_natural_transfer:
  assumes "natural_driver.ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
  shows "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
proof -
  have sub: "sets (ito_augment M past t) \<subseteq> sets (ito_augment M F t)" for t
    by (rule natural_augment_sets_subset)
  have props: "ito_lsde_props G b \<sigma> (\<lambda>_. x) (\<Phi> x) (\<zeta> x)"
    if "natural_driver.ito_lsde_props G b \<sigma> (\<lambda>_. x) (\<Phi> x) (\<zeta> x)" for x
  proof -
    have sol: "ito_lsde_solution M (ito_augment M past) X G (\<lambda>_. x) b \<sigma> (\<Phi> x) (\<zeta> x)"
      and st: "ito_stopping_time M (ito_augment M past) (\<zeta> x)"
      and pr: "progressive_process M (ito_augment M past) 0 (\<Phi> x)"
      using that unfolding natural_driver.ito_lsde_props_def by blast+
    have "ito_lsde_solution M (ito_augment M F) X G (\<lambda>_. x) b \<sigma> (\<Phi> x) (\<zeta> x)"
      using sol unfolding ito_lsde_solution_def by (blast intro: ito_strong_solution_natural_transfer)
    moreover have "ito_stopping_time M (ito_augment M F) (\<zeta> x)"
      using st sub unfolding ito_stopping_time_def by blast
    moreover have "progressive_process M (ito_augment M F) 0 (\<Phi> x)"
      by (rule transfer_progressive[OF natural_driver.relative_brownian_motion_ito_augment
            relative_brownian_motion_ito_augment natural_augment_sets_subset pr])
    ultimately show ?thesis using that unfolding natural_driver.ito_lsde_props_def ito_lsde_props_def by blast
  qed
  show ?thesis
    using assms props natural_pair3_transfer natural_pair_sets_transfer
    unfolding natural_driver.ito_lsde_flow_def ito_lsde_flow_def by meson
qed

end

text \<open>A new context, so that the results above are available for the natural filtration
  through the interpretation natural_driver.\<close>

context relative_brownian_motion
begin

text \<open>The flow can be built in the augmented natural filtration of the Brownian motion, so
  that it is independent of the initial algebra. A random parameter chosen at time 0 is then
  handled by freezing (@{text indep_freeze} in @{theory Ito_Integral.Indep_Freeze}) instead of random coefficients.\<close>

theorem ito_lsde_param_flow_exists_natural:
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and "\<And>p x t. p \<in> space P \<Longrightarrow> x \<in> G p \<Longrightarrow>
      (\<lambda>w. \<Phi> p x t w) \<in> borel_measurable (ito_augment M (real_natural_filtration M W) (max 0 t))"
    and "\<And>p x. p \<in> space P \<Longrightarrow> x \<in> G p \<Longrightarrow>
      ito_stopping_time M (ito_augment M (real_natural_filtration M W)) (\<zeta> p x)"
proof -
  let ?Gs = "{(p, x). p \<in> space P \<and> x \<in> G p}"
  let ?Q = "restrict_space (P \<Otimes>\<^sub>M borel) ?Gs"
  obtain \<Phi> \<zeta> where fl: "natural_driver.ito_lsde_param_flow P G b \<sigma> \<Phi> \<zeta>"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets (?Q \<Otimes>\<^sub>M ito_augment M past t)"
    by (rule natural_driver.ito_lsde_param_flow_stopping[OF coeffs]) blast
  have pf: "\<And>p. p \<in> space P \<Longrightarrow> \<exists>\<Phi>' \<zeta>'. natural_driver.ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>' \<and>
       (AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w))"
    and jm: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((p, x), s, w). \<Phi> p x s w) \<in>
      borel_measurable (?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M past t)"
    and lt: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t} \<in>
      sets (?Q \<Otimes>\<^sub>M ito_augment M past t)"
    using fl unfolding natural_driver.ito_lsde_param_flow_def by blast+
  \<comment> \<open>Negative times are moved to time 0, as the measurability claim covers all times.\<close>
  define \<Phi>n where "\<Phi>n p x t w = \<Phi> p x (max 0 t) w" for p x t w
  have jmn: "(\<lambda>((p, x), s, w). \<Phi>n p x s w) \<in>
      borel_measurable (?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M past t)" if t: "0 \<le> t" for t
    by (rule measurable_cong[THEN iffD1, OF _ jm[OF t]])
      (auto simp: space_pair_measure space_restrict_space \<Phi>n_def)
  show thesis
  proof (rule that[of \<Phi>n \<zeta>])
    show "ito_lsde_param_flow P G b \<sigma> \<Phi>n \<zeta>"
      unfolding ito_lsde_param_flow_def
    proof (intro conjI ballI allI impI)
      fix p assume "p \<in> space P"
      then obtain \<Phi>' \<zeta>' where f: "natural_driver.ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>'"
        and ae: "AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi> p x t w)"
        using pf by blast
      have "ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>'" by (rule ito_lsde_flow_natural_transfer[OF f])
      moreover have "AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi>n p x t w)"
        using ae by (simp add: \<Phi>n_def)
      ultimately show "\<exists>\<Phi>' \<zeta>'. ito_lsde_flow (G p) (b p) (\<sigma> p) \<Phi>' \<zeta>' \<and>
          (AE w in M. \<forall>x\<in>G p. \<zeta>' x w = \<zeta> p x w \<and> (\<forall>t\<ge>0. \<Phi>' x t w = \<Phi>n p x t w))"
        by blast
    next
      fix t :: real assume t: "0 \<le> t"
      show "(\<lambda>((p, x), s, w). \<Phi>n p x s w) \<in>
          borel_measurable (?Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
        by (rule natural_pair3_transfer[OF jmn[OF t]])
    next
      fix t :: real assume t: "0 \<le> t"
      show "{((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w < ennreal t} \<in>
          sets (?Q \<Otimes>\<^sub>M ito_augment M F t)"
        by (rule natural_pair_sets_transfer[OF lt[OF t]])
    qed
  next
    fix p x and t :: real assume p: "p \<in> space P" "x \<in> G p"
    let ?t = "max 0 t"
    have "(\<lambda>w. ((p, x), ?t, w)) \<in> ito_augment M past ?t \<rightarrow>\<^sub>M
        ?Q \<Otimes>\<^sub>M restrict_space borel {0..?t} \<Otimes>\<^sub>M ito_augment M past ?t"
      using p by (intro measurable_Pair measurable_const measurable_ident_sets[OF refl])
        (auto simp: space_pair_measure space_restrict_space)
    from measurable_compose[OF this jm[of ?t]]
    show "(\<lambda>w. \<Phi>n p x t w) \<in> borel_measurable (ito_augment M (real_natural_filtration M W) (max 0 t))"
      by (simp add: \<Phi>n_def)
  next
    fix p x assume p: "p \<in> space P" "x \<in> G p"
    show "ito_stopping_time M (ito_augment M (real_natural_filtration M W)) (\<zeta> p x)"
      unfolding ito_stopping_time_def
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have "Pair (p, x) -` {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
          sets (ito_augment M past t)"
        by (rule sets_Pair1[OF st[OF t]])
      moreover have "Pair (p, x) -` {((p, x), w). p \<in> space P \<and> x \<in> G p \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} =
          {w \<in> space M. \<zeta> p x w \<le> ennreal t}"
        using p by auto
      ultimately show "{w \<in> space M. \<zeta> p x w \<le> ennreal t} \<in> sets (ito_augment M (real_natural_filtration M W) t)"
        by simp
    qed
  qed
qed

end

end
