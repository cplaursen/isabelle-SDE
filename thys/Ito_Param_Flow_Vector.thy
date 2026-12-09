theory Ito_Param_Flow_Vector
  imports Ito_Integral.Ito_Param_Flow_Regular Ito_Integral.Ito_Dynkin_Vector Ito_Integral.Ito_Vector_Filtration_Transfer
begin

section \<open>Measurable cut-offs in Euclidean spaces\<close>

text \<open>A fixed countable dense set of rational-coordinate vectors. It lets us reuse the
  scalar McShane extension while retaining measurability in a parameter.\<close>

definition param_dense :: "'v::euclidean_space set" where
  "param_dense = (\<lambda>f. \<Sum>i\<in>Basis. f i *\<^sub>R i) ` (Basis \<rightarrow>\<^sub>E \<rat>)"

lemma countable_param_dense: "countable (param_dense :: 'v::euclidean_space set)"
  unfolding param_dense_def
  by (intro countable_image countable_PiE finite_Basis) (auto simp: countable_rat)

lemma closure_param_dense: "closure (param_dense :: 'v::euclidean_space set) = UNIV"
proof -
  let ?D = "(\<Union>f\<in>Basis \<rightarrow> \<rat>. {\<Sum>i\<in>Basis. f i *\<^sub>R i}) :: 'v set"
  have sub: "?D \<subseteq> param_dense"
  proof
    fix x assume "x \<in> ?D"
    then obtain f where f: "f \<in> Basis \<rightarrow> \<rat>" and x: "x = (\<Sum>i\<in>Basis. f i *\<^sub>R i)" by blast
    have "restrict f Basis \<in> Basis \<rightarrow>\<^sub>E \<rat>" using f by auto
    then have "(\<Sum>i\<in>Basis. restrict f Basis i *\<^sub>R i) \<in> param_dense"
      unfolding param_dense_def by blast
    then show "x \<in> param_dense" by (simp add: x)
  qed
  have "UNIV = closure ?D" by (simp add: closure_rational_coordinates)
  also have "closure ?D \<subseteq> closure param_dense" by (rule closure_mono[OF sub])
  finally show ?thesis using closure_subset by blast
qed

lemma continuous_on_eq_param_dense_open:
  fixes f g :: "'v::euclidean_space \<Rightarrow> 'w::metric_space"
  assumes U: "open U" and f: "continuous_on U f" and g: "continuous_on U g"
    and eq: "\<And>q. q \<in> param_dense \<Longrightarrow> q \<in> U \<Longrightarrow> f q = g q" and x: "x \<in> U"
  shows "f x = g x"
proof -
  have "x \<in> closure (U \<inter> param_dense)"
    using open_Int_closure_subset[OF U, of param_dense] closure_param_dense x by auto
  then obtain s where s: "\<And>n. s n \<in> U \<inter> param_dense" "s \<longlonglongrightarrow> x"
    by (auto simp: closure_sequential)
  have "isCont f x" "isCont g x" using f g U x continuous_on_eq_continuous_at by blast+
  have "(\<lambda>n. f (s n)) \<longlonglongrightarrow> f x" "(\<lambda>n. g (s n)) \<longlonglongrightarrow> g x"
    by (rule isCont_tendsto_compose[OF _ s(2)], fact)+
  moreover have "(\<lambda>n. f (s n)) = (\<lambda>n. g (s n))" using s(1) eq by auto
  ultimately show ?thesis using LIMSEQ_unique by metis
qed

definition ito_lsde_param_const_md ::
  "'v::euclidean_space set \<Rightarrow> ('v \<Rightarrow> 'w::euclidean_space) \<Rightarrow> ('v \<Rightarrow> 'u::euclidean_space) \<Rightarrow> real" where
  "ito_lsde_param_const_md U b \<sigma> = real_of_ereal (\<Squnion>z\<in>param_dense \<times> param_dense. ereal
     (if fst z \<in> U \<and> snd z \<in> U \<and> fst z \<noteq> snd z
      then max (norm (b (fst z) - b (snd z)) / dist (fst z) (snd z))
               (norm (\<sigma> (fst z) - \<sigma> (snd z)) / dist (fst z) (snd z))
      else 0))"

text \<open>The vector parametric cut-off is the scalar parametric McShane extension in each
  coordinate. The Lipschitz bound for each cut-off is multiplied by the dimension of its codomain.\<close>

definition ito_lsde_param_cut_md ::
  "'v::euclidean_space set \<Rightarrow> ('v \<Rightarrow> 'w::euclidean_space) \<Rightarrow> ('v \<Rightarrow> 'u::euclidean_space) \<Rightarrow>
    ('v \<Rightarrow> 'z::euclidean_space) \<Rightarrow> 'v \<Rightarrow> 'z" where
  "ito_lsde_param_cut_md U b \<sigma> f x =
    (\<Sum>c\<in>Basis. ito_lsde_extend (param_dense \<inter> U) (ito_lsde_param_const_md U b \<sigma>)
      (\<lambda>y. f y \<bullet> c) x *\<^sub>R c)"

lemma ito_lsde_param_cut_md:
  fixes b :: "'v::euclidean_space \<Rightarrow> 'w::euclidean_space"
    and \<sigma> :: "'v \<Rightarrow> 'u::euclidean_space"
  assumes U: "open U" and lb: "L0-lipschitz_on U b" and ls: "L0-lipschitz_on U \<sigma>"
  shows "(ito_lsde_param_const_md U b \<sigma>)-lipschitz_on (param_dense \<inter> U) b"
    and "(ito_lsde_param_const_md U b \<sigma>)-lipschitz_on (param_dense \<inter> U) \<sigma>"
    and "(real DIM('w) * ito_lsde_param_const_md U b \<sigma>)-lipschitz_on UNIV (ito_lsde_param_cut_md U b \<sigma> b)"
    and "(real DIM('u) * ito_lsde_param_const_md U b \<sigma>)-lipschitz_on UNIV (ito_lsde_param_cut_md U b \<sigma> \<sigma>)"
    and "\<And>x. x \<in> U \<Longrightarrow> ito_lsde_param_cut_md U b \<sigma> b x = b x"
    and "\<And>x. x \<in> U \<Longrightarrow> ito_lsde_param_cut_md U b \<sigma> \<sigma> x = \<sigma> x"
proof -
  let ?S = "\<lambda>z. if fst z \<in> U \<and> snd z \<in> U \<and> fst z \<noteq> snd z
      then max (norm (b (fst z) - b (snd z)) / dist (fst z) (snd z))
               (norm (\<sigma> (fst z) - \<sigma> (snd z)) / dist (fst z) (snd z)) else 0"
  let ?L = "ito_lsde_param_const_md U b \<sigma>"
  let ?E = "\<Squnion>z\<in>param_dense \<times> param_dense. ereal (?S z)"
  have L0: "0 \<le> L0" by (rule lipschitz_on_nonneg[OF lb])
  have Sle: "?S z \<le> L0" for z
  proof (cases "fst z \<in> U \<and> snd z \<in> U \<and> fst z \<noteq> snd z")
    case True
    then have d: "0 < dist (fst z) (snd z)" by simp
    have "norm (b (fst z) - b (snd z)) \<le> L0 * dist (fst z) (snd z)"
      "norm (\<sigma> (fst z) - \<sigma> (snd z)) \<le> L0 * dist (fst z) (snd z)"
      using lipschitz_onD[OF lb, of "fst z" "snd z"] lipschitz_onD[OF ls, of "fst z" "snd z"] True
      by (auto simp: dist_norm)
    then show ?thesis using True d by (simp add: divide_le_eq)
  next
    case False
    show ?thesis by (simp only: False if_False L0)
  qed
  have Eu: "?E \<le> ereal L0" by (rule SUP_least) (simp add: Sle)
  have "param_dense \<noteq> ({} :: 'v set)" using closure_param_dense[where 'v = 'v] by auto
  then obtain q :: 'v where q: "q \<in> param_dense" by blast
  have El: "ereal 0 \<le> ?E" by (rule SUP_upper2[of "(q, q)"]) (use q in auto)
  have LE: "ereal ?L = ?E" unfolding ito_lsde_param_const_md_def using Eu El by (cases ?E) auto
  have SL: "?S z \<le> ?L" if "z \<in> param_dense \<times> param_dense" for z
  proof -
    have "ereal (?S z) \<le> ?E" by (rule SUP_upper[OF that])
    then show ?thesis unfolding LE[symmetric] by simp
  qed
  have Lnn: "0 \<le> ?L" using El unfolding LE[symmetric] by simp
  have slb: "dist (b x) (b y) \<le> ?L * dist x y"
    if x: "x \<in> param_dense \<inter> U" and y: "y \<in> param_dense \<inter> U" for x y
  proof (cases "x = y")
    case False
    then have d: "0 < dist x y" by simp
    have "dist (b x) (b y) / dist x y \<le> ?S (x, y)"
      using x y False by (auto simp: dist_norm)
    also have "\<dots> \<le> ?L" using SL[of "(x, y)"] x y by auto
    finally show ?thesis using d by (simp add: divide_le_eq mult.commute)
  qed simp
  have sls: "dist (\<sigma> x) (\<sigma> y) \<le> ?L * dist x y"
    if x: "x \<in> param_dense \<inter> U" and y: "y \<in> param_dense \<inter> U" for x y
  proof (cases "x = y")
    case False
    then have d: "0 < dist x y" by simp
    have "dist (\<sigma> x) (\<sigma> y) / dist x y \<le> ?S (x, y)"
      using x y False by (auto simp: dist_norm)
    also have "\<dots> \<le> ?L" using SL[of "(x, y)"] x y by auto
    finally show ?thesis using d by (simp add: divide_le_eq mult.commute)
  qed simp
  show lb': "?L-lipschitz_on (param_dense \<inter> U) b"
    by (intro lipschitz_onI Lnn slb)
  show ls': "?L-lipschitz_on (param_dense \<inter> U) \<sigma>"
    by (intro lipschitz_onI Lnn sls)
  show cb: "(real DIM('w) * ?L)-lipschitz_on UNIV (ito_lsde_param_cut_md U b \<sigma> b)"
    unfolding ito_lsde_param_cut_md_def by (rule ito_lsde_extend_md(1)[OF lb'])
  show cs: "(real DIM('u) * ?L)-lipschitz_on UNIV (ito_lsde_param_cut_md U b \<sigma> \<sigma>)"
    unfolding ito_lsde_param_cut_md_def by (rule ito_lsde_extend_md(1)[OF ls'])
  show "ito_lsde_param_cut_md U b \<sigma> b x = b x" if x: "x \<in> U" for x
  proof (rule continuous_on_eq_param_dense_open[OF U _ _ _ x])
    show "continuous_on U (ito_lsde_param_cut_md U b \<sigma> b)"
      by (rule continuous_on_subset[OF lipschitz_on_continuous_on[OF cb]]) simp
    show "continuous_on U b" by (rule lipschitz_on_continuous_on[OF lb])
    show "ito_lsde_param_cut_md U b \<sigma> b q = b q" if "q \<in> param_dense" "q \<in> U" for q
      unfolding ito_lsde_param_cut_md_def by (rule ito_lsde_extend_md(2)[OF lb']) (use that in blast)
  qed
  show "ito_lsde_param_cut_md U b \<sigma> \<sigma> x = \<sigma> x" if x: "x \<in> U" for x
  proof (rule continuous_on_eq_param_dense_open[OF U _ _ _ x])
    show "continuous_on U (ito_lsde_param_cut_md U b \<sigma> \<sigma>)"
      by (rule continuous_on_subset[OF lipschitz_on_continuous_on[OF cs]]) simp
    show "continuous_on U \<sigma>" by (rule lipschitz_on_continuous_on[OF ls])
    show "ito_lsde_param_cut_md U b \<sigma> \<sigma> q = \<sigma> q" if "q \<in> param_dense" "q \<in> U" for q
      unfolding ito_lsde_param_cut_md_def by (rule ito_lsde_extend_md(2)[OF ls']) (use that in blast)
  qed
qed

lemma ito_lsde_param_cut_md_measurable:
  fixes U :: "'p \<Rightarrow> 'v::euclidean_space set" and b :: "'p \<Rightarrow> 'v \<Rightarrow> 'w::euclidean_space"
    and \<sigma> :: "'p \<Rightarrow> 'v \<Rightarrow> 'u::euclidean_space" and f :: "'p \<Rightarrow> 'v \<Rightarrow> 'z::euclidean_space"
  assumes Um: "{(p, x). p \<in> space P \<and> x \<in> U p} \<in> sets (P \<Otimes>\<^sub>M borel)"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and fm: "(\<lambda>(p, x). f p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and lip: "\<And>p. p \<in> space P \<Longrightarrow>
      (ito_lsde_param_const_md (U p) (b p) (\<sigma> p))-lipschitz_on (param_dense \<inter> U p) (f p)"
  shows "(\<lambda>(p, x). ito_lsde_param_cut_md (U p) (b p) (\<sigma> p) (f p) x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
proof -
  let ?L = "\<lambda>p. ito_lsde_param_const_md (U p) (b p) (\<sigma> p)"
  have sec: "(\<lambda>p. (p, q)) \<in> P \<rightarrow>\<^sub>M P \<Otimes>\<^sub>M (borel :: 'v measure)" for q by measurable
  have Up: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>(p, x). x \<in> U p)"
  proof -
    have "{z \<in> space (P \<Otimes>\<^sub>M borel). (\<lambda>(p, x). x \<in> U p) z} = {(p, x). p \<in> space P \<and> x \<in> U p}"
      by (auto simp: space_pair_measure)
    then show ?thesis using Um by (simp add: pred_def)
  qed
  have Uq: "Measurable.pred P (\<lambda>p. q \<in> U p)" for q
    using measurable_compose[OF sec Up] by simp
  have hq: "(\<lambda>p. h p q) \<in> borel_measurable P"
    if "(\<lambda>(p, x). h p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    for h :: "'p \<Rightarrow> 'v \<Rightarrow> 'a::second_countable_topology" and q
    using measurable_compose[OF sec that] by simp
  have Lm: "?L \<in> borel_measurable P"
    unfolding ito_lsde_param_const_md_def
  proof (intro borel_measurable_real_of_ereal borel_measurable_SUP)
    show "countable (param_dense \<times> param_dense :: ('v \<times> 'v) set)"
      by (simp add: countable_param_dense)
    fix z :: "'v \<times> 'v"
    note [measurable] = Uq[of "fst z"] Uq[of "snd z"] hq[OF bm, of "fst z"] hq[OF bm, of "snd z"]
      hq[OF \<sigma>m, of "fst z"] hq[OF \<sigma>m, of "snd z"]
    show "(\<lambda>p. ereal (if fst z \<in> U p \<and> snd z \<in> U p \<and> fst z \<noteq> snd z
      then max (norm (b p (fst z) - b p (snd z)) / dist (fst z) (snd z))
               (norm (\<sigma> p (fst z) - \<sigma> p (snd z)) / dist (fst z) (snd z)) else 0))
      \<in> borel_measurable P" by measurable
  qed
  have Qm: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<exists>q\<in>param_dense. q \<in> U (fst z))"
  proof (rule measurable_pred_countable[OF countable_param_dense])
    fix q show "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>z. q \<in> U (fst z))"
      using Uq[of q] by measurable
  qed
  show ?thesis
    unfolding case_prod_unfold
  proof (rule borel_measurable_euclidean_space[THEN iffD2], intro ballI)
    fix c :: 'z assume c: "c \<in> Basis"
    have cut_c: "ito_lsde_param_cut_md (U p) (b p) (\<sigma> p) (f p) x \<bullet> c =
        ito_lsde_extend (param_dense \<inter> U p) (?L p) (\<lambda>y. f p y \<bullet> c) x" for p x
      by (simp only: ito_lsde_param_cut_md_def inner_sum_left_Basis[OF c])
    define E where "E = (\<lambda>(p, x). \<Sqinter>y\<in>param_dense. if y \<in> U p then
      ereal (f p y \<bullet> c + ?L p * dist x y) else \<infinity>)"
    have Em: "E \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
      unfolding E_def case_prod_unfold
    proof (rule borel_measurable_INF[OF countable_param_dense])
      fix y :: 'v
      have [measurable]: "Measurable.pred (P \<Otimes>\<^sub>M borel) (\<lambda>z. y \<in> U (fst z))"
        using Uq[of y] by measurable
      have [measurable]: "(\<lambda>z. f (fst z) y) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
        using hq[OF fm, of y] by measurable
      have [measurable]: "(\<lambda>z. ?L (fst z)) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
        using Lm by measurable
      show "(\<lambda>z. if y \<in> U (fst z) then
        ereal (f (fst z) y \<bullet> c + ?L (fst z) * dist (snd z) y) else \<infinity>)
        \<in> borel_measurable (P \<Otimes>\<^sub>M borel)" by measurable
    qed
    have eq: "ito_lsde_param_cut_md (U p) (b p) (\<sigma> p) (f p) x \<bullet> c =
        (if \<exists>q\<in>param_dense. q \<in> U p then real_of_ereal (E (p, x)) else Inf {})"
      if p: "p \<in> space P" for p x
    proof (cases "\<exists>q\<in>param_dense. q \<in> U p")
      case True
      then obtain q where q: "q \<in> param_dense \<inter> U p" by blast
      have fc: "(?L p)-lipschitz_on (param_dense \<inter> U p) (\<lambda>y. f p y \<bullet> c)"
      proof (rule lipschitz_onI)
        show "0 \<le> ?L p" by (rule lipschitz_on_nonneg[OF lip[OF p]])
        fix x y assume x: "x \<in> param_dense \<inter> U p" and y: "y \<in> param_dense \<inter> U p"
        have "dist (f p x \<bullet> c) (f p y \<bullet> c) = norm ((f p x - f p y) \<bullet> c)"
          by (simp add: dist_real_def inner_diff_left)
        also have "\<dots> \<le> norm (f p x - f p y)" using Basis_le_norm[OF c] by simp
        also have "\<dots> = dist (f p x) (f p y)" by (simp add: dist_norm)
        also have "\<dots> \<le> ?L p * dist x y" by (rule lipschitz_onD[OF lip[OF p] x y])
        finally show "dist (f p x \<bullet> c) (f p y \<bullet> c) \<le> ?L p * dist x y" .
      qed
      have bdd: "bdd_below ((\<lambda>y. f p y \<bullet> c + ?L p * dist x y) ` (param_dense \<inter> U p))"
        by (rule ito_lsde_extend_bdd[OF fc q])
      have ne: "(\<lambda>y. f p y \<bullet> c + ?L p * dist x y) ` (param_dense \<inter> U p) \<noteq> {}" using q by blast
      have "ereal (ito_lsde_param_cut_md (U p) (b p) (\<sigma> p) (f p) x \<bullet> c) =
          (\<Sqinter>y\<in>param_dense \<inter> U p. ereal (f p y \<bullet> c + ?L p * dist x y))"
        unfolding cut_c ito_lsde_extend_def using ereal_Inf'[OF bdd ne]
        by (simp add: image_image)
      also have "\<dots> = E (p, x)" unfolding E_def case_prod_conv
      proof (rule antisym)
        show "(\<Sqinter>y\<in>param_dense \<inter> U p. ereal (f p y \<bullet> c + ?L p * dist x y)) \<le>
            (\<Sqinter>y\<in>param_dense. if y \<in> U p then ereal (f p y \<bullet> c + ?L p * dist x y) else \<infinity>)"
        proof (rule INF_greatest)
          fix y :: 'v assume y: "y \<in> param_dense"
          show "(\<Sqinter>y\<in>param_dense \<inter> U p. ereal (f p y \<bullet> c + ?L p * dist x y)) \<le>
              (if y \<in> U p then ereal (f p y \<bullet> c + ?L p * dist x y) else \<infinity>)"
            using y by (cases "y \<in> U p") (auto intro!: INF_lower)
        qed
        show "(\<Sqinter>y\<in>param_dense. if y \<in> U p then ereal (f p y \<bullet> c + ?L p * dist x y) else \<infinity>) \<le>
            (\<Sqinter>y\<in>param_dense \<inter> U p. ereal (f p y \<bullet> c + ?L p * dist x y))"
        proof (rule INF_greatest)
          fix y :: 'v assume y: "y \<in> param_dense \<inter> U p"
          show "(\<Sqinter>y\<in>param_dense. if y \<in> U p then ereal (f p y \<bullet> c + ?L p * dist x y) else \<infinity>) \<le>
              ereal (f p y \<bullet> c + ?L p * dist x y)"
            by (rule INF_lower2[of y]) (use y in auto)
        qed
      qed
      finally have "E (p, x) = ereal (ito_lsde_param_cut_md (U p) (b p) (\<sigma> p) (f p) x \<bullet> c)" by simp
      then show ?thesis using True by simp
    next
      case False
      then have "param_dense \<inter> U p = {}" by blast
      then show ?thesis using False by (simp add: cut_c ito_lsde_extend_def)
    qed
    have "(\<lambda>z. if \<exists>q\<in>param_dense. q \<in> U (fst z) then real_of_ereal (E z) else Inf {})
        \<in> borel_measurable (P \<Otimes>\<^sub>M borel)" using Qm Em by measurable
    then show "(\<lambda>z. ito_lsde_param_cut_md (U (fst z)) (b (fst z)) (\<sigma> (fst z)) (f (fst z)) (snd z) \<bullet> c)
        \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: space_pair_measure eq)
  qed
qed

section \<open>Parametric flows of vector SDEs\<close>

text \<open>The vector analogue of @{theory Ito_Integral.Ito_Param_Flow}, for one Brownian driver and
  a state in a Euclidean space. Coefficients, domain and initial value depend on a parameter
  @{term p} from an arbitrary measurable space. For the parameter @{term p} and each initial
  value @{term x} of the domain, the constructed path is almost surely indistinguishable from
  a solution with all pathwise properties (@{const relative_brownian_motion.ito_lsde_props_md}),
  and it is jointly progressive in the parameter, the initial value, time and outcome; its
  lifetime is a joint stopping time. There is no continuity in the initial value: that needs
  moment estimates and a Kolmogorov criterion in several space dimensions. Instead the flow is
  regularised only in time (@{const pflow_reg}), which needs no space variable.

  The route: parametric Picard iteration for globally Lipschitz vector coefficients, with the
  scalar parametric Itô integral (@{thm [source] relative_brownian_motion.ito_integral_param})
  and the scalar parametric limit (@{thm [source] prob_space.param_limit_version}) applied to
  each coordinate; parametric cut-off coefficients; certification in time of the cut-off
  solutions; gluing at regular exit times
  (@{thm [source] filtered_probability_space.regular_hitting_time_stopping}).\<close>

subsection \<open>Parametric solutions of globally Lipschitz vector SDEs\<close>

context relative_brownian_motion
begin

lemma ito_param_progressive_inner:
  fixes Y :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes "ito_param_progressive P Y"
  shows "ito_param_progressive P (\<lambda>p s w. Y p s w \<bullet> c)"
  using ito_param_compose_progressive[OF assms, of "\<lambda>_ x. x \<bullet> c"] by simp

lemma ito_param_progressive_Basis:
  fixes J :: "'v::euclidean_space \<Rightarrow> 'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "\<And>c. c \<in> Basis \<Longrightarrow> ito_param_progressive P (J c)"
  shows "ito_param_progressive P (\<lambda>p s w. \<Sum>c\<in>Basis. J c p s w *\<^sub>R c)"
  unfolding ito_param_progressive_def
proof (intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  have "(\<lambda>(p, s, w). J c p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
    if "c \<in> Basis" for c using assms[OF that] t unfolding ito_param_progressive_def by blast
  then have "(\<lambda>z. \<Sum>c\<in>Basis. (\<lambda>(p, s, w). J c p s w) z *\<^sub>R c) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
    by (intro borel_measurable_sum borel_measurable_scaleR borel_measurable_const) auto
  then show "(\<lambda>(p, s, w). \<Sum>c\<in>Basis. J c p s w *\<^sub>R c) \<in>
      borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)"
    by (simp add: case_prod_unfold)
qed

lemma ito_param_S2v_continuous:
  assumes "\<And>T. 0 \<le> T \<Longrightarrow> Y \<in> filtered_probability_space.ito_S2v_space M (ito_augment M F) T"
  shows "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
proof -
  interpret AB: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have "AE w in M. \<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
    unfolding AE_all_countable using AB.ito_S2v_continuous[OF assms] by simp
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

lemma ito_eq_on_rat_vec:
  fixes f g :: "real \<Rightarrow> 'v::euclidean_space"
  assumes f: "continuous_on {0..T} f" and g: "continuous_on {0..T} g"
    and e: "\<And>q. q \<in> {0..T} \<inter> \<rat> \<Longrightarrow> f q = g q" and t: "t \<in> {0..T}"
  shows "f t = g t"
proof (rule euclidean_eqI)
  fix c :: 'v assume "c \<in> Basis"
  show "f t \<bullet> c = g t \<bullet> c"
    by (rule ito_eq_on_rat[where f = "\<lambda>s. f s \<bullet> c" and g = "\<lambda>s. g s \<bullet> c", OF _ _ _ t])
      (use f g e in \<open>auto intro!: continuous_intros\<close>)
qed

text \<open>The growth constant of @{thm [source] brownian_picard_md_lipschitz}.\<close>

definition lip_growth_const :: "real \<Rightarrow> ('v::real_normed_vector \<Rightarrow> 'v) \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> real" where
  "lip_growth_const L b \<sigma> = max L (max (norm (b 0)) (norm (\<sigma> 0)))"

lemma ito_param_picard_step_md:
  fixes P :: "'p measure" and b \<sigma> :: "'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v" and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes lip: "\<And>p. p \<in> space P \<Longrightarrow> (L p)-lipschitz_on UNIV (b p) \<and> (L p)-lipschitz_on UNIV (\<sigma> p)"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<xi>m: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and \<xi>2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (norm (\<xi> p w))\<^sup>2)"
    and Y: "ito_param_progressive P Y"
    and YS: "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y p \<in> filtered_probability_space.ito_S2v_space M (ito_augment M F) T"
  obtains Y' where "ito_param_progressive P Y'"
    "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> filtered_probability_space.ito_S2v_space M (ito_augment M F) T"
    "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> \<exists>U. brownian_picard_md.brownian_picard_md_rep W (ito_augment M F) T (\<xi> p)
       (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and> (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
    "\<And>p w. p \<in> space P \<Longrightarrow> Y' p 0 w = \<xi> p w"
proof -
  let ?A = "ito_augment M F"
  interpret AB: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?K = "\<lambda>p. lip_growth_const (L p) (b p) (\<sigma> p)"
  have \<xi>A: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF \<xi>m that] by simp
  have pic: "brownian_picard_md W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (L p) (?K p)" if "p \<in> space P" "0 \<le> T" for p T
    unfolding lip_growth_const_def
    by (rule AB.brownian_picard_md_lipschitz[OF \<xi>A[OF that(1)] \<xi>2[OF that(1)] that(2)])
      (use lip[OF that(1)] in blast)+
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)" if "p \<in> space P" for p
    by (rule ito_param_S2v_continuous[OF YS[OF that]])
  let ?H = "\<lambda>c p s w. \<sigma> p (Y p s w) \<bullet> c"
  have Hp: "ito_param_progressive P (?H c)" for c
    by (rule ito_param_compose_progressive[OF Y, of "\<lambda>p x. \<sigma> p x \<bullet> c"]) (use \<sigma>m in measurable)
  have \<sigma>c: "continuous_on UNIV (\<sigma> p)" if p: "p \<in> space P" for p
    using lip[OF p] lipschitz_on_continuous_on by blast
  have Hc: "AE w in M. continuous_on {0..} (\<lambda>s. ?H c p s w)" if p: "p \<in> space P" for p c
    using Yc[OF p] by eventually_elim (intro continuous_intros continuous_on_compose2[OF \<sigma>c[OF p]], auto)
  have Hb: "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((?H c p s w)\<^sup>2) \<partial>M) \<partial>restrict_space lborel {0<..T}) < \<infinity>"
    if p: "p \<in> space P" and T: "0 \<le> T" and c: "c \<in> Basis" for p T c
  proof -
    interpret pc: brownian_picard_md W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "?K p" by (rule pic[OF p T])
    let ?g = "\<lambda>w. ?K p * (1 + ito_S2v_sup T (Y p) w)"
    have g: "?g \<in> ito_L2_space M" by (rule pc.brownian_picard_md_growth_dominator[OF YS[OF p T]])
    have gi: "integrable M (\<lambda>w. (?g w)\<^sup>2)" using g by (simp add: ito_L2_space_iff)
    have bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?H c p s w\<bar> \<le> ?g w"
    proof (rule pc.brownian_picard_md_input_bound[where g="\<lambda>_ x. \<sigma> p x \<bullet> c", OF YS[OF p T]])
      show "\<bar>\<sigma> p x \<bullet> c\<bar> \<le> ?K p * (1 + norm x)" if "t \<in> {0..T}" for t x
        using Basis_le_norm[OF c, of "\<sigma> p x"] pc.state_growth(2)[OF that, of x] by simp
    qed simp
    let ?c = "\<integral>\<^sup>+w. ennreal ((?g w)\<^sup>2) \<partial>M"
    have cfin: "?c < \<infinity>" using nn_integral_eq_integral[OF gi] by simp
    have "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((?H c p s w)\<^sup>2) \<partial>M) \<partial>restrict_space lborel {0<..T}) \<le>
        (\<integral>\<^sup>+s. ?c \<partial>restrict_space lborel {0<..T})"
    proof (rule nn_integral_mono)
      fix s assume "s \<in> space (restrict_space lborel {0<..T})"
      then have s: "s \<in> {0..T}" by (auto simp: space_restrict_space)
      show "(\<integral>\<^sup>+w. ennreal ((?H c p s w)\<^sup>2) \<partial>M) \<le> ?c"
      proof (rule nn_integral_mono_AE)
        show "AE w in M. ennreal ((?H c p s w)\<^sup>2) \<le> ennreal ((?g w)\<^sup>2)"
          using bd
        proof eventually_elim
          fix w assume "\<forall>s\<in>{0..T}. \<bar>?H c p s w\<bar> \<le> ?g w"
          then have "\<bar>?H c p s w\<bar> \<le> ?g w" using s by blast
          then have "(?H c p s w)\<^sup>2 \<le> (?g w)\<^sup>2" by (metis abs_ge_zero abs_le_square_iff abs_of_nonneg order_trans)
          then show "ennreal ((?H c p s w)\<^sup>2) \<le> ennreal ((?g w)\<^sup>2)" by (rule ennreal_leI)
        qed
      qed
    qed
    also have "\<dots> = ?c * ennreal T"
      using T by (simp add: nn_integral_const emeasure_restrict_space space_restrict_space)
    also have "\<dots> < \<infinity>" using cfin by (simp add: ennreal_mult_less_top)
    finally show ?thesis .
  qed
  have "\<exists>J. ito_param_progressive P J \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. J p t w)) \<and>
      (\<forall>p\<in>space P. J p 0 = (\<lambda>_. 0)) \<and>
      (\<forall>p Q T t. p \<in> space P \<longrightarrow> predictable_process M ?A 0 Q \<longrightarrow>
        (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H c p s w) \<longrightarrow> t \<in> {0..T} \<longrightarrow>
        J p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t)" if c: "c \<in> Basis" for c
  proof -
    obtain J where "ito_param_progressive P J"
      "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
      "\<And>p. p \<in> space P \<Longrightarrow> J p 0 = (\<lambda>_. 0)"
      "\<And>p Q T t. p \<in> space P \<Longrightarrow> predictable_process M ?A 0 Q \<Longrightarrow>
        (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H c p s w) \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        J p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t"
      by (rule ito_integral_param[OF Hp Hc Hb[OF _ _ c]]) blast+
    then show ?thesis by blast
  qed
  then have "\<forall>c\<in>Basis. \<exists>J. ito_param_progressive P J \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. J p t w)) \<and>
      (\<forall>p\<in>space P. J p 0 = (\<lambda>_. 0)) \<and>
      (\<forall>p Q T t. p \<in> space P \<longrightarrow> predictable_process M ?A 0 Q \<longrightarrow>
        (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H c p s w) \<longrightarrow> t \<in> {0..T} \<longrightarrow>
        J p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t)" by blast
  from bchoice[OF this] obtain J where Jall: "\<forall>c\<in>Basis. ito_param_progressive P (J c) \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. J c p t w)) \<and>
      (\<forall>p\<in>space P. J c p 0 = (\<lambda>_. 0)) \<and>
      (\<forall>p Q T t. p \<in> space P \<longrightarrow> predictable_process M ?A 0 Q \<longrightarrow>
        (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H c p s w) \<longrightarrow> t \<in> {0..T} \<longrightarrow>
        J c p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t)" by blast
  have Jp: "\<And>c. c \<in> Basis \<Longrightarrow> ito_param_progressive P (J c)"
    and Jc: "\<And>c p. c \<in> Basis \<Longrightarrow> p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J c p t w)"
    and J0: "\<And>c p. c \<in> Basis \<Longrightarrow> p \<in> space P \<Longrightarrow> J c p 0 = (\<lambda>_. 0)"
    and Ji: "\<And>c p Q T t. c \<in> Basis \<Longrightarrow> p \<in> space P \<Longrightarrow> predictable_process M ?A 0 Q \<Longrightarrow>
      (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H c p s w) \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      J c p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod Q) t"
    using Jall by blast+
  define Y' where "Y' p t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) + (\<Sum>c\<in>Basis. J c p t w *\<^sub>R c)"
    for p t w
  have Dp: "ito_param_progressive P (\<lambda>p t w. LINT s:{0<..t}|lborel. b p (Y p s w))"
    unfolding ito_param_progressive_def
    using Y by (auto simp: ito_param_progressive_def intro!: param_drift_measurable[OF _ bm])
  have Y'p: "ito_param_progressive P Y'"
    unfolding Y'_def
    by (intro ito_param_add_progressive ito_param_const_progressive[OF \<xi>m] Dp ito_param_progressive_Basis Jp)
  have main: "\<exists>U. brownian_picard_md.brownian_picard_md_rep W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w) \<and> Y' p \<in> AB.ito_S2v_space T"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_picard_md W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "?K p" by (rule pic[OF p T])
    obtain U where U: "pc.brownian_picard_md_rep (Y p) U" by (rule pc.brownian_picard_md_rep_exists[OF YS[OF p T]])
    obtain Q JU where JU: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M ?A X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> p x \<bullet> c) (Y p) (Q c) (JU c)"
      and Ueq: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) + (\<Sum>c\<in>Basis. JU c t w *\<^sub>R c)"
      by (rule pc.brownian_picard_md_rep_equation[OF YS[OF p T] U]) blast
    have JJ': "AE w in M. \<forall>t\<in>{0..T}. J c p t w = JU c t w" if c: "c \<in> Basis" for c
    proof -
      have Q: "predictable_process M ?A 0 (Q c)" "AE w in M. \<forall>s\<in>{0..T}. Q c s w = \<sigma> p (Y p s w) \<bullet> c"
        "case_prod (Q c) \<in> ito_L2_space (ito_horizon.bracket_energy M ?A (\<lambda>t _. t) T)"
        "AE w in M. continuous_on {0..} (\<lambda>t. JU c t w)"
        "\<And>t. t \<in> {0..T} \<Longrightarrow> JU c t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod (Q c)) t"
        using JU[OF c] unfolding ito_sde_integral_witness_def by blast+
      have Jt: "J c p t \<in> ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod (Q c)) t" if "t \<in> {0..T}" for t
        by (rule Ji[OF c p Q(1) Q(2) that])
      have JJ: "AE w in M. J c p t w = JU c t w" if t: "t \<in> {0..T}" for t
      proof -
        from t have "0 \<le> t" "t \<le> T" by auto
        from pc.energy.ito_integral_at_class[OF this Q(3)] obtain Z where
          "Z \<in> ito_L2_space M" "ito_horizon.ito_integral_at M ?A X (\<lambda>t _. t) (case_prod (Q c)) t = ito_L2_class M Z"
          by blast
        then have "AE w in M. J c p t w = Z w" "AE w in M. JU c t w = Z w"
          using Jt[OF t] Q(5)[OF t] by (auto simp: ito_L2_class_def)
        then show ?thesis by eventually_elim simp
      qed
      have "AE w in M. \<forall>q\<in>{0..T} \<inter> \<rat>. J c p q w = JU c q w"
        by (rule AE_ball_countable[THEN iffD2]) (auto intro: JJ simp: countable_rat)
      then show ?thesis
        using Jc[OF c p] Q(4)
      proof eventually_elim
        fix w assume e: "\<forall>q\<in>{0..T} \<inter> \<rat>. J c p q w = JU c q w" and c1: "continuous_on {0..} (\<lambda>t. J c p t w)"
          and c2: "continuous_on {0..} (\<lambda>t. JU c t w)"
        show "\<forall>t\<in>{0..T}. J c p t w = JU c t w"
        proof
          fix t assume t: "t \<in> {0..T}"
          show "J c p t w = JU c t w"
            by (rule ito_eq_on_rat[where T=T, OF continuous_on_subset[OF c1] continuous_on_subset[OF c2] _ t])
              (use e in auto)
        qed
      qed
    qed
    have JJall: "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J c p t w = JU c t w"
      by (rule AE_finite_allI[OF finite_Basis JJ'])
    have eq: "AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w"
      using JJall Ueq
    proof eventually_elim
      fix w assume j: "\<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J c p t w = JU c t w"
        and u: "\<forall>t\<in>{0..T}. U t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) + (\<Sum>c\<in>Basis. JU c t w *\<^sub>R c)"
      show "\<forall>t\<in>{0..T}. Y' p t w = U t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(\<Sum>c\<in>Basis. J c p t w *\<^sub>R c) = (\<Sum>c\<in>Basis. JU c t w *\<^sub>R c)"
          using j t by (intro sum.cong) auto
        then show "Y' p t w = U t w" using u t by (simp add: Y'_def)
      qed
    qed
    have US: "U \<in> AB.ito_S2v_space T" by (rule pc.brownian_picard_md_rep_S2[OF YS[OF p T] U])
    have ad: "adapted_on {0..T} ?A (Y' p) borel"
      using ito_param_progressive_section(2)[OF Y'p p] unfolding adapted_def adapted_on_def by auto
    have uT: "T \<in> {0..T}" using T by simp
    have S2: "Y' p \<in> AB.ito_S2v_space T"
    proof (rule AB.ito_S2v_spaceI_bound[OF T ad _ AB.ito_S2v_sup_L2[OF US]])
      show "AE w in M. continuous_on {0..T} (\<lambda>t. Y' p t w)"
        using eq AB.ito_S2v_continuous[OF US] by eventually_elim (metis (no_types, lifting) continuous_on_cong)
      show "AE w in M. \<forall>t\<in>{0..T}. norm (Y' p t w) \<le> ito_S2v_sup T U w"
        using eq AB.ito_S2v_value_le[OF US uT] by eventually_elim auto
    qed
    show ?thesis using U eq S2 by blast
  qed
  show thesis
  proof (rule that[OF Y'p])
    show "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> AB.ito_S2v_space T" using main by blast
    show "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> \<exists>U. brownian_picard_md.brownian_picard_md_rep W ?A T (\<xi> p)
       (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and> (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)" using main by blast
    show "Y' p 0 w = \<xi> p w" if "p \<in> space P" for p w
      using J0[OF _ that] by (simp add: Y'_def set_lebesgue_integral_def)
  qed
qed


text \<open>Parametric solutions of globally Lipschitz vector SDEs by Picard iteration. Every path
  starts at the initial value.\<close>

theorem ito_lipschitz_solution_param_md:
  fixes P :: "'p measure" and b \<sigma> :: "'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v" and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes lip: "\<And>p. p \<in> space P \<Longrightarrow> (L p)-lipschitz_on UNIV (b p) \<and> (L p)-lipschitz_on UNIV (\<sigma> p)"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and \<xi>m: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and \<xi>2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (norm (\<xi> p w))\<^sup>2)"
  obtains Y where "ito_param_progressive P Y"
    and "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)"
    and "\<And>p. p \<in> space P \<Longrightarrow>
      ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_ _. \<sigma> p) (Y p)"
    and "\<And>p w. p \<in> space P \<Longrightarrow> Y p 0 w = \<xi> p w"
proof -
  let ?A = "ito_augment M F"
  interpret AB: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?K = "\<lambda>p. lip_growth_const (L p) (b p) (\<sigma> p)"
  have \<xi>A: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF \<xi>m that] by simp
  have pic: "brownian_picard_md W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (L p) (?K p)" if "p \<in> space P" "0 \<le> T" for p T
    unfolding lip_growth_const_def
    by (rule AB.brownian_picard_md_lipschitz[OF \<xi>A[OF that(1)] \<xi>2[OF that(1)] that(2)])
      (use lip[OF that(1)] in blast)+
  \<comment> \<open>The solutions for each parameter.\<close>
  have "\<forall>p\<in>space P. \<exists>Z. ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_ _. \<sigma> p) Z"
  proof
    fix p assume p: "p \<in> space P"
    obtain Z where "ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_ _. \<sigma> p) Z"
      by (rule brownian_md_lipschitz_solution_continuous[OF \<xi>A[OF p] \<xi>2[OF p], of "L p" "b p" "\<sigma> p"])
        (use lip[OF p] in blast)+
    then show "\<exists>Z. ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_ _. \<sigma> p) Z" by blast
  qed
  then obtain Z where Zsol: "\<And>p. p \<in> space P \<Longrightarrow>
      ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_ _. \<sigma> p) (Z p)"
    by metis
  have ZS: "Z p \<in> AB.ito_S2v_space T" if "p \<in> space P" "0 \<le> T" for p T
  proof -
    interpret pc: brownian_picard_md W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "?K p" by (rule pic[OF that])
    show ?thesis by (rule pc.brownian_strong_solution_md_on_imp_S2[OF ito_strong_solution_mdD[OF Zsol[OF that(1)] that(2)]])
  qed
  \<comment> \<open>The Picard iterates.\<close>
  define inv where "inv Y \<longleftrightarrow> ito_param_progressive P Y \<and> (\<forall>p\<in>space P. \<forall>T\<ge>0. Y p \<in> AB.ito_S2v_space T) \<and>
    (\<forall>p\<in>space P. \<forall>w. Y p 0 w = \<xi> p w)"
    for Y :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  define rel where "rel Y Y' \<longleftrightarrow> inv Y' \<and> (\<forall>p\<in>space P. \<forall>T\<ge>0. \<exists>U.
    brownian_picard_md.brownian_picard_md_rep W ?A T (\<xi> p) (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and>
    (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w))" for Y Y' :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  have step: "\<exists>Y'. rel Y Y'" if invY: "inv Y" for Y
  proof -
    obtain Y' where "ito_param_progressive P Y'"
      "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> AB.ito_S2v_space T"
      "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> \<exists>U. brownian_picard_md.brownian_picard_md_rep W ?A T (\<xi> p)
         (\<lambda>_. b p) (\<lambda>_. \<sigma> p) (Y p) U \<and> (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
      "\<And>p w. p \<in> space P \<Longrightarrow> Y' p 0 w = \<xi> p w"
      by (rule ito_param_picard_step_md[OF lip bm \<sigma>m \<xi>m \<xi>2, where Y=Y]) (use invY in \<open>auto simp: inv_def\<close>)
    then show ?thesis unfolding rel_def inv_def by blast
  qed
  define it where "it = rec_nat (\<lambda>p t w. \<xi> p w) (\<lambda>_ Y. SOME Y'. rel Y Y')"
  have it0: "it 0 = (\<lambda>p t w. \<xi> p w)" and itS: "it (Suc n) = (SOME Y'. rel (it n) Y')" for n
    by (simp_all add: it_def)
  have inv0: "inv (it 0)"
    unfolding inv_def it0
  proof (intro conjI ito_param_const_progressive[OF \<xi>m] ballI allI impI refl)
    fix p T assume p: "p \<in> space P" and T: "(0::real) \<le> T"
    show "(\<lambda>t w. \<xi> p w) \<in> AB.ito_S2v_space T"
      by (rule AB.ito_S2v_const[OF \<xi>A[OF p] \<xi>2[OF p]])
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
  have itS2: "it n p \<in> AB.ito_S2v_space T" if "p \<in> space P" "0 \<le> T" for n p T
    using invrel[of n] that by (simp add: inv_def)
  have it00: "it n p 0 w = \<xi> p w" if "p \<in> space P" for n p w
    using invrel[of n] that by (simp add: inv_def)
  \<comment> \<open>Convergence of the iterates for each parameter.\<close>
  let ?d = "\<lambda>n p t w. it n p t w - Z p t w"
  have conv: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal. (\<forall>k. D k \<in> borel_measurable M) \<and>
      (\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (it k p t w - Z p t w)) \<le> D k w) \<and>
      (\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0" if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_picard_md W ?A T "\<xi> p" "\<lambda>_. b p" "\<lambda>_. \<sigma> p" "L p" "?K p" by (rule pic[OF p T])
    have uT: "T \<in> {0..T}" using T by simp
    have dS: "?d n p \<in> AB.ito_S2v_space T" for n
      by (rule AB.ito_S2v_diff[OF T itS2[OF p T] ZS[OF p T]])
    obtain V where V: "pc.brownian_picard_md_rep (Z p) V" by (rule pc.brownian_picard_md_rep_exists[OF ZS[OF p T]])
    have VZ: "AE w in M. \<forall>t\<in>{0..T}. V t w = Z p t w"
      using pc.brownian_picard_md_fixed_iff[OF ZS[OF p T] V] ito_strong_solution_mdD[OF Zsol[OF p] T] by blast
    define C where "C = 2 * (L p)\<^sup>2 * (T + 4)"
    have C: "0 \<le> C" unfolding C_def using T by simp
    let ?m = "\<lambda>n u. ito_S2v_moment M u (?d n p)"
    have mstep: "?m (Suc n) u \<le> C * (LINT s:{0..u}|lborel. ?m n s)" if u: "u \<in> {0..T}" for n u
    proof -
      obtain U where U: "pc.brownian_picard_md_rep (it n p) U"
        and eqU: "AE w in M. \<forall>t\<in>{0..T}. it (Suc n) p t w = U t w"
        using invrel[of n] p T unfolding rel_def by blast
      have US: "U \<in> AB.ito_S2v_space T" by (rule pc.brownian_picard_md_rep_S2[OF itS2[OF p T] U])
      have VS: "V \<in> AB.ito_S2v_space T" by (rule pc.brownian_picard_md_rep_S2[OF ZS[OF p T] V])
      have eqd: "AE w in M. \<forall>t\<in>{0..u}. ?d (Suc n) p t w = U t w - V t w"
        using eqU VZ by eventually_elim (use u in auto)
      have "?m (Suc n) u = ito_S2v_moment M u (\<lambda>t w. U t w - V t w)"
        by (rule AB.ito_S2v_moment_cong_AE[OF dS AB.ito_S2v_diff[OF T US VS] u eqd])
      also have "\<dots> \<le> 2 * (L p)\<^sup>2 * (u + 4) * (LINT s:{0..u}|lborel. ?m n s)"
        by (rule pc.brownian_picard_md_diff_prefix_volterra[OF itS2[OF p T] ZS[OF p T] U V u])
      also have "\<dots> \<le> C * (LINT s:{0..u}|lborel. ?m n s)"
      proof (rule mult_right_mono)
        show "2 * (L p)\<^sup>2 * (u + 4) \<le> C" unfolding C_def using u by (intro mult_left_mono) auto
        show "0 \<le> (LINT s:{0..u}|lborel. ?m n s)"
          unfolding set_lebesgue_integral_def
          by (rule Bochner_Integration.integral_nonneg) simp
      qed
      finally show ?thesis .
    qed
    have mb: "?m n T \<le> (C * T) ^ n / fact n * ?m 0 T" for n
    proof (rule volterra_iterate_bound[where m="?m" and T=T, OF C _ _ mstep])
      show "?m 0 u \<le> ?m 0 T" if "u \<in> {0..T}" for u
        by (rule AB.ito_S2v_moment_mono[OF dS that uT]) (use that in auto)
      show "set_integrable lborel {0..u} (?m n)" if "u \<in> {0..T}" for n u
        by (rule AB.ito_S2v_moment_integrable[OF dS that])
    qed (use T in auto)
    define D where "D k w = ennreal (ito_S2v_sup T (?d k p) w)" for k w
    have supL: "ito_S2v_sup T (?d k p) \<in> ito_L2_space M" for k by (rule AB.ito_S2v_sup_L2[OF dS])
    show ?thesis
    proof (intro exI[of _ D] conjI allI)
      show "D k \<in> borel_measurable M" for k
        using supL[of k] unfolding D_def ito_L2_space_iff by simp
      show "AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (it k p t w - Z p t w)) \<le> D k w" for k
        using AB.ito_S2v_value_le[OF dS[of k] uT]
        by eventually_elim (auto simp: D_def intro!: ennreal_leI)
      let ?e = "\<lambda>k. \<integral>w. ito_S2v_sup T (?d k p) w \<partial>M"
      have ie: "(\<integral>\<^sup>+w. D k w \<partial>M) = ennreal (?e k)" for k
        unfolding D_def
        by (rule nn_integral_eq_integral) (use supL[of k] in \<open>auto simp: ito_L2_space_iff intro: natural.square_integrable_imp_integrable\<close>)
      have ie2: "?e k \<le> sqrt ((C * T) ^ k / fact k * ?m 0 T)" for k
      proof -
        have "(?e k)\<^sup>2 \<le> ?m k T"
          using AB.expectation_abs_square_le[OF supL[of k]]
          by (simp add: AB.ito_S2v_moment_sup[OF dS uT])
        also have "\<dots> \<le> (C * T) ^ k / fact k * ?m 0 T" by (rule mb)
        finally show ?thesis by (rule real_le_rsqrt)
      qed
      have e0: "0 \<le> ?e k" for k by simp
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
  \<comment> \<open>A jointly measurable limit, coordinate by coordinate.\<close>
  have lim: "\<exists>Jc. (\<forall>t\<ge>0. (\<lambda>(p, s, w). Jc p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)) \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. Jc p t w)) \<and>
      (\<forall>p T t. p \<in> space P \<longrightarrow> t \<in> {0..T} \<longrightarrow> (AE w in M. Jc p t w = Z p t w \<bullet> c)) \<and>
      (\<forall>p s w x. (\<forall>k. it k p s w \<bullet> c = x) \<longrightarrow> Jc p s w = x)" if c: "c \<in> Basis" for c
  proof -
    have itm: "\<And>k t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). it k p s w \<bullet> c) \<in>
        borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      using ito_param_progressive_inner[OF itP, of _ c] unfolding ito_param_progressive_def by blast
    have itc: "AE w in M. continuous_on {0..} (\<lambda>t. it k p t w \<bullet> c)" if "p \<in> space P" for k p
    proof -
      have "AE w in M. continuous_on {0..} (\<lambda>t. it k p t w)"
        by (rule ito_param_S2v_continuous) (rule itS2[OF that])
      then show ?thesis by eventually_elim (intro continuous_intros)
    qed
    have convc: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal. (\<forall>k. D k \<in> borel_measurable M) \<and>
        (\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>it k p t w \<bullet> c - Z p t w \<bullet> c\<bar> \<le> D k w) \<and>
        (\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0" if p: "p \<in> space P" and T: "0 \<le> T" for p T
    proof -
      obtain D :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where D: "\<forall>k. D k \<in> borel_measurable M"
        "\<forall>k. AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (it k p t w - Z p t w)) \<le> D k w"
        "(\<lambda>k. \<integral>\<^sup>+w. D k w \<partial>M) \<longlonglongrightarrow> 0"
        using conv[OF p T] by blast
      have cn: "\<bar>it k p t w \<bullet> c - Z p t w \<bullet> c\<bar> \<le> norm (it k p t w - Z p t w)" for k t w
        using Basis_le_norm[OF c, of "it k p t w - Z p t w"] by (simp add: inner_diff_left)
      have "AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>it k p t w \<bullet> c - Z p t w \<bullet> c\<bar> \<le> D k w" for k
        using D(2)[rule_format, of k] by eventually_elim (meson cn ennreal_leI order_trans)
      then show ?thesis using D(1,3) by blast
    qed
    obtain Jc where "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). Jc p s w) \<in>
        borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Jc p t w)"
      "\<And>p T t. p \<in> space P \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> AE w in M. Jc p t w = Z p t w \<bullet> c"
      "\<And>p s w x. (\<And>k. it k p s w \<bullet> c = x) \<Longrightarrow> Jc p s w = x"
      by (rule natural.param_limit_version[where G="?A" and Z="\<lambda>k p t w. it k p t w \<bullet> c" and I="\<lambda>p T t w. Z p t w \<bullet> c",
            OF AB.subalgebra_F itm itc convc]) blast+
    then show ?thesis by blast
  qed
  then have "\<forall>c\<in>Basis. \<exists>Jc. (\<forall>t\<ge>0. (\<lambda>(p, s, w). Jc p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)) \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. Jc p t w)) \<and>
      (\<forall>p T t. p \<in> space P \<longrightarrow> t \<in> {0..T} \<longrightarrow> (AE w in M. Jc p t w = Z p t w \<bullet> c)) \<and>
      (\<forall>p s w x. (\<forall>k. it k p s w \<bullet> c = x) \<longrightarrow> Jc p s w = x)" by blast
  from bchoice[OF this] obtain Jc where Jall: "\<forall>c\<in>Basis.
      (\<forall>t\<ge>0. (\<lambda>(p, s, w). Jc c p s w) \<in> borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)) \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. Jc c p t w)) \<and>
      (\<forall>p T t. p \<in> space P \<longrightarrow> t \<in> {0..T} \<longrightarrow> (AE w in M. Jc c p t w = Z p t w \<bullet> c)) \<and>
      (\<forall>p s w x. (\<forall>k. it k p s w \<bullet> c = x) \<longrightarrow> Jc c p s w = x)" by blast
  define Y where "Y p t w = (\<Sum>c\<in>Basis. Jc c p t w *\<^sub>R c)" for p t w
  have Yp: "ito_param_progressive P Y"
    unfolding Y_def
    by (rule ito_param_progressive_Basis) (use Jall in \<open>auto simp: ito_param_progressive_def\<close>)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)" if p: "p \<in> space P" for p
  proof -
    have "AE w in M. \<forall>c\<in>Basis. continuous_on {0..} (\<lambda>t. Jc c p t w)"
      by (rule AE_finite_allI[OF finite_Basis]) (use Jall p in blast)
    then show ?thesis unfolding Y_def by eventually_elim (intro continuous_intros, blast)
  qed
  have YZ: "AE w in M. Y p t w = Z p t w" if p: "p \<in> space P" and t: "0 \<le> t" for p t
  proof -
    have "AE w in M. \<forall>c\<in>Basis. Jc c p t w = Z p t w \<bullet> c"
      by (rule AE_finite_allI[OF finite_Basis]) (use Jall p t in \<open>meson atLeastAtMost_iff order_refl\<close>)
    then show ?thesis
      by eventually_elim (simp add: Y_def euclidean_representation)
  qed
  show thesis
  proof (rule that[OF Yp Yc])
    fix p assume p: "p \<in> space P"
    have Zc: "AE w in M. continuous_on {0..} (\<lambda>t. Z p t w)"
      by (rule ito_param_S2v_continuous) (rule ZS[OF p])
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
          by (rule ito_eq_on_rat_vec[where T=t, OF continuous_on_subset[OF c1] continuous_on_subset[OF c2]])
            (use e t in auto)
        then show "Z p t w = Y p t w" by simp
      qed
    qed
    show "ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<xi> p) (\<lambda>_. b p) (\<lambda>_ _. \<sigma> p) (Y p)"
      by (rule ito_strong_solution_md_AE_cong[OF Zsol[OF p] ito_param_progressive_section(2)[OF Yp p] eq])
  next
    fix p w assume p: "p \<in> space P"
    have "Jc c p 0 w = \<xi> p w \<bullet> c" if c: "c \<in> Basis" for c
    proof -
      have "\<forall>p s w x. (\<forall>k. it k p s w \<bullet> c = x) \<longrightarrow> Jc c p s w = x" using Jall c by blast
      then show ?thesis using it00[OF p] by simp
    qed
    then show "Y p 0 w = \<xi> p w" by (simp add: Y_def euclidean_representation)
  qed
qed

subsection \<open>Parametric local vector flows\<close>

text \<open>The solution property is for each fixed parameter and initial value. The associated
  null set may depend on both; joint progressivity and the joint stopping-time property hold
  on the entire parameter product.\<close>

definition ito_lsde_param_flow_md ::
  "'p measure \<Rightarrow> ('p \<Rightarrow> 'v::euclidean_space set) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta> \<longleftrightarrow>
    ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z)) \<and>
    (\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M F t)) \<and>
    (\<forall>p x. x \<notin> G p \<longrightarrow> (\<forall>t w. \<Phi> p x t w = x) \<and> (\<forall>w. \<zeta> p x w = 0)) \<and>
    (\<forall>p\<in>space P. \<forall>x\<in>G p. \<exists>Y Z. ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
      (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)))"

theorem ito_lsde_param_flow_md_exists:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta>"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  let ?Gs = "{(p, x). p \<in> space P \<and> x \<in> G p}"
  let ?Q = "restrict_space ?PB ?Gs"
  let ?U = "\<lambda>n p. ito_lsde_exhaust (G p) n"
  have op: "\<And>p. p \<in> space P \<Longrightarrow> open (G p)"
    and lc: "\<And>p. p \<in> space P \<Longrightarrow> ito_lsde_coeffs (G p) (b p) (\<sigma> p)"
    and Gm: "?Gs \<in> sets ?PB" and dm: "(\<lambda>(p, x). infdist x (- G p)) \<in> borel_measurable ?PB"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable ?Q" and \<sigma>m: "(\<lambda>(p, x). \<sigma> p x) \<in> borel_measurable ?Q"
    using coeffs unfolding ito_lsde_param_coeffs_def by blast+
  have Gp: "Measurable.pred ?PB (\<lambda>z. snd z \<in> G (fst z))"
  proof -
    have "{z \<in> space ?PB. snd z \<in> G (fst z)} = ?Gs" by (auto simp: space_pair_measure)
    then show ?thesis using Gm by (simp add: pred_def)
  qed
  let ?b0 = "\<lambda>p x. if x \<in> G p then b p x else 0"
  let ?s0 = "\<lambda>p x. if x \<in> G p then \<sigma> p x else 0"
  have b0m: "(\<lambda>(p, x). ?b0 p x) \<in> borel_measurable ?PB" and s0m: "(\<lambda>(p, x). ?s0 p x) \<in> borel_measurable ?PB"
  proof -
    have GPB: "?Gs \<inter> space ?PB \<in> sets ?PB" using Gm by (simp add: Int_absorb2 sets.sets_into_space)
    have bi: "(\<lambda>z. indicator ?Gs z *\<^sub>R (\<lambda>(p, x). b p x) z) \<in> borel_measurable ?PB"
      and si: "(\<lambda>z. indicator ?Gs z *\<^sub>R (\<lambda>(p, x). \<sigma> p x) z) \<in> borel_measurable ?PB"
      using bm \<sigma>m borel_measurable_restrict_space_iff[OF GPB] by blast+
    show "(\<lambda>(p, x). ?b0 p x) \<in> borel_measurable ?PB"
      by (rule measurable_cong[THEN iffD1, rotated, OF bi]) (auto simp: space_pair_measure indicator_def split: if_split_asm)
    show "(\<lambda>(p, x). ?s0 p x) \<in> borel_measurable ?PB"
      by (rule measurable_cong[THEN iffD1, rotated, OF si]) (auto simp: space_pair_measure indicator_def split: if_split_asm)
  qed
  define bh where "bh n p = ito_lsde_param_cut_md (?U n p) (?b0 p) (?s0 p) (?b0 p)" for n p
  define sh where "sh n p = ito_lsde_param_cut_md (?U n p) (?b0 p) (?s0 p) (?s0 p)" for n p
  let ?L = "\<lambda>n p. ito_lsde_param_const_md (?U n p) (?b0 p) (?s0 p)"
  let ?C = "\<lambda>n p. real DIM('v) * ?L n p"
  have cut:
    "(?L n p)-lipschitz_on (param_dense \<inter> ?U n p) (?b0 p)"
    "(?L n p)-lipschitz_on (param_dense \<inter> ?U n p) (?s0 p)"
    "(?C n p)-lipschitz_on UNIV (bh n p) \<and> (?C n p)-lipschitz_on UNIV (sh n p)"
    "\<And>x. x \<in> ?U n p \<Longrightarrow> bh n p x = b p x \<and> sh n p x = \<sigma> p x"
    if p: "p \<in> space P" for n p
  proof -
    have cc: "compact (closure (?U n p))" "closure (?U n p) \<subseteq> G p"
      using ito_lsde_exhaust_closure_subset[OF op[OF p]] by blast+
    obtain L0 where L0: "L0-lipschitz_on (closure (?U n p)) (b p)" "L0-lipschitz_on (closure (?U n p)) (\<sigma> p)"
      using lc[OF p] cc unfolding ito_lsde_coeffs_def by blast
    have UG: "?U n p \<subseteq> G p" using cc closure_subset by blast
    have "L0-lipschitz_on (?U n p) (b p)" "L0-lipschitz_on (?U n p) (\<sigma> p)"
      by (rule lipschitz_on_subset[OF L0(1) closure_subset], rule lipschitz_on_subset[OF L0(2) closure_subset])
    moreover have "L0-lipschitz_on (?U n p) (b p) = L0-lipschitz_on (?U n p) (?b0 p)"
      "L0-lipschitz_on (?U n p) (\<sigma> p) = L0-lipschitz_on (?U n p) (?s0 p)"
      using UG by (intro lipschitz_on_cong; force)+
    ultimately have l: "L0-lipschitz_on (?U n p) (?b0 p)" "L0-lipschitz_on (?U n p) (?s0 p)" by simp_all
    note c = ito_lsde_param_cut_md[OF open_ito_lsde_exhaust l]
    show "(?L n p)-lipschitz_on (param_dense \<inter> ?U n p) (?b0 p)"
      "(?L n p)-lipschitz_on (param_dense \<inter> ?U n p) (?s0 p)" by (rule c(1), rule c(2))
    show "(?C n p)-lipschitz_on UNIV (bh n p) \<and> (?C n p)-lipschitz_on UNIV (sh n p)"
      unfolding bh_def sh_def by (intro conjI c(3,4))
    show "bh n p x = b p x \<and> sh n p x = \<sigma> p x" if x: "x \<in> ?U n p" for x
      using c(5,6)[OF x] subsetD[OF UG x] unfolding bh_def sh_def by simp
  qed
  have bhm: "(\<lambda>(p, x). bh n p x) \<in> borel_measurable ?PB" and shm: "(\<lambda>(p, x). sh n p x) \<in> borel_measurable ?PB" for n
    unfolding bh_def sh_def
    by (rule ito_lsde_param_cut_md_measurable[OF ito_lsde_param_exhaust_measurable[OF coeffs] b0m s0m b0m cut(1)], assumption,
        rule ito_lsde_param_cut_md_measurable[OF ito_lsde_param_exhaust_measurable[OF coeffs] b0m s0m s0m cut(2)], assumption)
  have pr: "(\<lambda>zy. (fst (fst zy), snd zy)) \<in> ?PB \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M ?PB" by measurable
  have bsp: "fst z \<in> space P" if "z \<in> space ?PB" for z using that by (cases z) (simp add: space_pair_measure)
  let ?\<xi> = "\<lambda>z (_::'a). snd z"
  have "\<exists>Y. ito_param_progressive ?PB Y \<and> (\<forall>z\<in>space ?PB.
      (AE w in M. continuous_on {0..} (\<lambda>t. Y z t w)) \<and>
      ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (?\<xi> z)
        (\<lambda>_. bh n (fst z)) (\<lambda>_ _. sh n (fst z)) (Y z) \<and> (\<forall>w. Y z 0 w = snd z))" for n
  proof -
    have bm': "(\<lambda>(z, y). bh n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr bhm[of n]] by (simp add: case_prod_unfold)
    have sm': "(\<lambda>(z, y). sh n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr shm[of n]] by (simp add: case_prod_unfold)
    have \<xi>m: "(\<lambda>(z, w). ?\<xi> z w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M ?A 0)" by measurable
    have \<xi>2: "integrable M (\<lambda>w. (norm (?\<xi> z w))\<^sup>2)" for z :: "'p \<times> 'v" by simp
    show ?thesis
      by (rule ito_lipschitz_solution_param_md[where L = "\<lambda>z. ?C n (fst z)",
            OF cut(3)[OF bsp] bm' sm' \<xi>m \<xi>2]) (simp, blast)
  qed
  then obtain V where Vp: "\<And>n. ito_param_progressive ?PB (V n)"
    and Vc: "\<And>n z. z \<in> space ?PB \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. V n z t w)"
    and Vsol: "\<And>n z. z \<in> space ?PB \<Longrightarrow> ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t)
      (?\<xi> z) (\<lambda>_. bh n (fst z)) (\<lambda>_ _. sh n (fst z)) (V n z)"
    and V0: "\<And>n z w. z \<in> space ?PB \<Longrightarrow> V n z 0 w = snd z"
    by metis

  \<comment> \<open>Certify the scalar score, not a jointly continuous version of the vector stage.\<close>
  let ?isU = "\<lambda>p. 0 \<in> G p \<and> infdist 0 (- G p) = 0"
  define score where "score n p y = min (real n - norm y)
    (if ?isU p then 1 else infdist y (- G p) - inverse (real (Suc n)))" for n p y
  let ?H = "\<lambda>n z s w. score n (fst z) (V n z s w)"
  let ?cert = "\<lambda>n z s w. time_certified (\<lambda>r. ?H n z r w) s"
  let ?ext = "\<lambda>n z s w. time_ext (\<lambda>r. ?H n z r w) s"
  define \<tau> where "\<tau> n z w = regular_hitting_time (\<lambda>s. ?cert n z s w) (\<lambda>s. ?ext n z s w)" for n z w
  have scoreU: "score n p y \<le> 0 \<longleftrightarrow> y \<notin> ?U n p" if "p \<in> space P" for n p y
    using open_UNIV_iff_infdist_zero[OF op[OF that]]
    by (auto simp: score_def ito_lsde_exhaust_def min_le_iff_disj not_less)
  have scorec: "continuous_on UNIV (score n p)" for n p
    unfolding score_def by (cases "?isU p") (auto intro!: continuous_intros continuous_on_infdist)
  have isUm: "Measurable.pred P ?isU"
  proof -
    have sec: "(\<lambda>p. (p, 0)) \<in> P \<rightarrow>\<^sub>M ?PB" by measurable
    have "Measurable.pred P (\<lambda>p. (\<lambda>z. snd z \<in> G (fst z)) (p, 0))"
      by (rule measurable_compose[OF sec Gp])
    moreover have "(\<lambda>p. (\<lambda>(p, x). infdist x (- G p)) (p, 0)) \<in> borel_measurable P"
      by (rule measurable_compose[OF sec dm])
    ultimately show ?thesis by simp
  qed
  have scorem: "(\<lambda>(z, y). score n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)" for n
  proof -
    have [measurable]: "(\<lambda>zy. infdist (snd zy) (- G (fst (fst zy)))) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr dm] by (simp add: case_prod_unfold)
    have [measurable]: "Measurable.pred (?PB \<Otimes>\<^sub>M borel) (\<lambda>zy. ?isU (fst (fst zy)))"
      using isUm by measurable
    show ?thesis unfolding score_def case_prod_unfold by measurable
  qed
  have Hp: "ito_param_progressive ?PB (?H n)" for n
    by (rule ito_param_compose_progressive[OF Vp scorem])
  have Hm: "(\<lambda>(z, s, w). ?H n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for n t using Hp[of n] that unfolding ito_param_progressive_def by blast
  have \<tau>m: "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau> n z w \<le> ennreal t)" if t: "0 \<le> t" for n t
    unfolding \<tau>_def
  proof (rule A.regular_hitting_time_stopping[where g = "\<lambda>_ y. y" and V = "?ext n" and N = "?cert n"])
    show "(\<lambda>(z, s, w). ?ext n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      by (rule time_ext_param_measurable[OF Hm[OF t]])
    show "Measurable.pred (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t) (\<lambda>(z, s, w). ?cert n z s w)"
      by (rule time_certified_param_measurable[OF Hm[OF t]])
    show "(\<lambda>(z, y). y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel :: (('p \<times> 'v) \<times> real) measure)" by measurable
    show "?cert n z s w" if "?cert n z u w" "0 \<le> s" "s \<le> u" for z w u s
      by (rule time_certified_down[OF that])
    show "continuous_on {0..u} (\<lambda>s. ?ext n z s w)" if "?cert n z u w" for z w u
      by (rule time_ext_cert(1)[OF that])
    show "0 \<le> t" by (rule t)
  qed

  let ?glue = "\<lambda>z. ito_lsde_glue (\<lambda>n. V n z) (\<lambda>n. \<tau> n z) (?\<xi> z)"
  define \<Phi> where "\<Phi> p x t w = (if x \<in> G p then ?glue (p, x) t w else x)" for p x t w
  define \<zeta> where "\<zeta> p x w = (if x \<in> G p then (\<Squnion>n. \<tau> n (p, x) w) else 0)" for p x w
  have \<Phi>p: "ito_param_progressive ?PB (\<lambda>z. \<Phi> (fst z) (snd z))"
    unfolding ito_param_progressive_def
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    let ?R = "?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t"
    have Vm: "(\<lambda>(z, s, w). V n z s w) \<in> borel_measurable ?R" for n
      using Vp[of n] t unfolding ito_param_progressive_def by blast
    have glue: "(\<lambda>(z, s, w). ?glue z s w) \<in> borel_measurable ?R"
    proof (rule ito_lsde_glue_param_measurable[OF Vm _ _ t])
      fix n r assume r: "0 \<le> r" "r \<le> t"
      show "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau> n z w \<le> ennreal r)"
        by (rule ito_augment_pair_mono[OF r \<tau>m[OF r(1)]])
    next
      show "(\<lambda>(z, w). ?\<xi> z w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M ?A t)" by measurable
    qed
    have inG: "Measurable.pred ?R (\<lambda>v. snd (fst v) \<in> G (fst (fst v)))"
      by (rule measurable_compose[OF measurable_fst Gp])
    have xm: "(\<lambda>v. snd (fst v)) \<in> borel_measurable ?R"
      by (rule measurable_compose[OF measurable_fst measurable_snd])
    show "(\<lambda>(z, s, w). \<Phi> (fst z) (snd z) s w) \<in> borel_measurable ?R"
      using inG xm glue unfolding \<Phi>_def case_prod_unfold prod.collapse by measurable
  qed
  have \<zeta>le: "{((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in> sets (?PB \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    let ?R = "?PB \<Otimes>\<^sub>M ?A t"
    have all: "Measurable.pred ?R (\<lambda>v. \<forall>n. \<tau> n (fst v) (snd v) \<le> ennreal t)"
      by (rule pred_intros_countable(1)) (use \<tau>m[OF t] in \<open>simp add: case_prod_unfold\<close>)
    have inG: "Measurable.pred ?R (\<lambda>v. snd (fst v) \<in> G (fst (fst v)))"
      by (rule measurable_compose[OF measurable_fst Gp])
    have "Measurable.pred ?R (\<lambda>v. snd (fst v) \<in> G (fst (fst v)) \<longrightarrow> (\<forall>n. \<tau> n (fst v) (snd v) \<le> ennreal t))"
      using all inG by measurable
    then have "Measurable.pred ?R (\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t)"
      by (simp add: \<zeta>_def SUP_le_iff)
    moreover have "{v \<in> space ?R. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t} =
        {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}"
      by (auto simp: space_pair_measure A.space_F)
    ultimately show ?thesis by (simp add: pred_def)
  qed

  \<comment> \<open>Only the fixed-start comparison uses versions with everywhere continuous paths.\<close>
  have perp: "\<exists>Y Z. ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
      (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w))"
    if p: "p \<in> space P" and x: "x \<in> G p" for p x
  proof -
    let ?z = "(p, x)"
    have z: "?z \<in> space ?PB" using p by (simp add: space_pair_measure)
    have start: "(\<lambda>w. x) \<in> borel_measurable (?A 0)" by simp
    have ad_start: "adapted ?A (\<lambda>t w. x) borel" unfolding adapted_def adapted_on_def by simp
    let ?patched = "\<lambda>n U. adapted ?A U borel \<and> (AE w in M. \<forall>t. U t w = V n ?z t w) \<and>
      (\<forall>w. continuous_on {0..} (\<lambda>t. U t w) \<and> U 0 w = x)"
    have "\<exists>U. ?patched n U" for n
    proof (rule ito_augment_modification[OF ito_param_progressive_section(2)[OF Vp[of n] z] ad_start Vc[OF z, of n]])
      fix U assume ad: "adapted ?A U borel" and ae: "AE w in M. \<forall>t. U t w = V n ?z t w"
        and patch: "\<And>w. (continuous_on {0..} (\<lambda>t. V n ?z t w) \<and> (\<forall>t. U t w = V n ?z t w)) \<or> (\<forall>t. U t w = x)"
      have "continuous_on {0..} (\<lambda>t. U t w) \<and> U 0 w = x" for w
      proof -
        consider (stage) "continuous_on {0..} (\<lambda>t. V n ?z t w)" "(\<lambda>t. U t w) = (\<lambda>t. V n ?z t w)"
          | (initial) "(\<lambda>t. U t w) = (\<lambda>_. x)"
          using patch[of w] by auto
        then show ?thesis
        proof cases
          case stage
          have c: "continuous_on {0..} (\<lambda>t. U t w)"
            using arg_cong[OF stage(2), where f="continuous_on {0..}"] stage(1) by simp
          show ?thesis using c fun_cong[OF stage(2), of 0] V0[OF z, of n w] by simp
        next
          case initial
          have c: "continuous_on {0..} (\<lambda>t. U t w)"
            using arg_cong[OF initial, where f="continuous_on {0..}"] by simp
          show ?thesis using c fun_cong[OF initial, of 0] by simp
        qed
      qed
      then show ?thesis using ad ae by blast
    qed
    then have "\<forall>n. \<exists>U. ?patched n U" by blast
    from choice[OF this] obtain U where Uad: "\<And>n. adapted ?A (U n) borel"
      and Ueq: "\<And>n. AE w in M. \<forall>t. U n t w = V n ?z t w"
      and Uc: "\<And>n w. continuous_on {0..} (\<lambda>t. U n t w)" and U0: "\<And>n w. U n 0 w = x"
      by blast
    have Usol: "ito_strong_solution_md M ?A (\<lambda>_::unit. X) (\<lambda>_ t _. t) (\<lambda>_. x)
      (\<lambda>_. bh n p) (\<lambda>_ _. sh n p) (U n)" for n
    proof -
      have "AE w in M. \<forall>t\<ge>0. V n ?z t w = U n t w" using Ueq[of n] by eventually_elim auto
      from ito_strong_solution_md_AE_cong[OF Vsol[OF z, of n] Uad this] show ?thesis by simp
    qed
    have K: "compact {x}" "{x} \<subseteq> G p" "\<And>w. (\<lambda>_. x) w \<in> {x}" using x by simp_all
    have lip: "\<exists>L. L-lipschitz_on UNIV (bh n p) \<and> L-lipschitz_on UNIV (sh n p)" for n
      using cut(3)[OF p, of n] by blast
    let ?exit = "ito_lsde_tau (G p) U"
    obtain N Y Z where N: "N \<in> null_sets M"
      and Y: "Y = (\<lambda>t w. if w \<in> space M - N then ito_lsde_glue U ?exit (\<lambda>_. x) t w else x)"
      and Z: "Z = (\<lambda>w. if w \<in> space M - N then (\<Squnion>n. ?exit n w) else \<infinity>)"
      and props: "ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
      by (rule ito_lsde_exists_md_of_seq[where bh = "\<lambda>n. bh n p" and sh = "\<lambda>n. sh n p" and Yn = U,
            OF op[OF p] start K lip cut(4)[OF p] Usol Uad Uc U0])
        (assumption, rule that, assumption+, unfold ito_lsde_props_md_def, blast)
    have eq: "AE w in M. \<forall>n t. U n t w = V n ?z t w"
      unfolding AE_all_countable using Ueq by blast
    have "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
      using eq AE_not_in[OF N] AE_space
    proof eventually_elim
      fix w assume eq: "\<forall>n t. U n t w = V n ?z t w" and w: "w \<notin> N" "w \<in> space M"
      have exit: "\<tau> n ?z w = ?exit n w" for n
      proof -
        have c: "continuous_on {0..u} (\<lambda>s. score n p (U n s w))" if "0 \<le> u" for u
          by (rule continuous_on_compose2[OF scorec continuous_on_subset[OF Uc]]) auto
        have cert: "?cert n ?z u w" if "0 \<le> u" for u
          by (rule time_certified_of_continuous(1)[OF that c[OF that]]) (simp add: eq)
        have ext: "?ext n ?z s w = score n p (U n s w)" if "0 \<le> s" for s
          by (rule time_certified_of_continuous(2)[OF that c[OF that] _ that order_refl]) (simp add: eq)
        have hitset: "{s. 0 \<le> s \<and> ?ext n ?z s w \<le> 0} = {s. 0 \<le> s \<and> U n s w \<notin> ?U n p}"
          by (auto simp: ext[unfolded fst_conv] scoreU[OF p])
        have "\<tau> n ?z w = (\<Sqinter>s\<in>{s. 0 \<le> s \<and> ?ext n ?z s w \<le> 0}. ennreal s)"
          unfolding \<tau>_def by (rule regular_hitting_time_all[OF cert])
        also have "\<dots> = ?exit n w" unfolding hitset ito_lsde_tau_def ito_exit_time_INF ..
        finally show ?thesis .
      qed
      have seq: "(\<lambda>n. V n ?z (ito_stop (\<tau> n ?z) t w) w) = (\<lambda>n. U n (ito_stop (?exit n) t w) w)" for t
        by (intro ext) (simp add: ito_stop_def exit eq)
      show "\<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
        by (simp add: \<zeta>_def \<Phi>_def Y Z w x exit ito_lsde_glue_def seq)
    qed
    then show ?thesis using props by blast
  qed
  show thesis
  proof (rule that)
    show "ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta>"
      unfolding ito_lsde_param_flow_md_def
    proof (intro conjI \<Phi>p)
      show "\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in> sets (?PB \<Otimes>\<^sub>M ?A t)"
        by (intro allI impI \<zeta>le)
      show "\<forall>p x. x \<notin> G p \<longrightarrow> (\<forall>t w. \<Phi> p x t w = x) \<and> (\<forall>w. \<zeta> p x w = 0)"
        by (simp add: \<Phi>_def \<zeta>_def)
      show "\<forall>p\<in>space P. \<forall>x\<in>G p. \<exists>Y Z. ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
        (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w))"
        by (intro ballI perp)
    qed
  qed
qed

theorem ito_lsde_param_flow_md_good_AE:
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>" and flow: "ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta>"
    and p: "p \<in> space P" and x: "x \<in> G p"
  obtains Y Z where "ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
    and "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
      pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
proof -
  have op: "open (G p)" using coeffs p unfolding ito_lsde_param_coeffs_def by blast
  obtain Y Z where props: "ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
    and eq: "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
    using flow p x unfolding ito_lsde_param_flow_md_def by blast
  show thesis
  proof (rule that[OF props])
    from eq show "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
      pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
    proof eventually_elim
      fix w assume w: "\<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
      have initial: "Y 0 w = x" and pos: "0 < Z w"
        and c: "continuous_on {t. 0 \<le> t \<and> ennreal t < Z w} (\<lambda>t. Y t w)"
        and YG: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < Z w \<Longrightarrow> Y t w \<in> G p"
        using props unfolding ito_lsde_props_md_def by blast+
      note good = pflow_good_of_regular[of G p "\<lambda>t. Y t w" x \<zeta> w \<Phi>, OF op initial]
      show "\<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w) \<and>
        pflow_good G \<Phi> \<zeta> p x w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg \<Phi> p x t w = Y t w)"
        using good(1,2) w pos c YG by simp
    qed
  qed
qed

end

context relative_brownian_motion
begin

text \<open>One pair of processes satisfies the ambient flow contract while retaining the joint
  measurability of its construction in the augmented natural filtration.\<close>

theorem ito_lsde_param_flow_md_exists_natural:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes coeffs: "ito_lsde_param_coeffs P G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta>"
    and "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t)"
proof -
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  obtain \<Phi> \<zeta> where flow: "natural_driver.ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta>"
    by (rule natural_driver.ito_lsde_param_flow_md_exists[OF coeffs]) blast
  have prog: "natural_driver.ito_param_progressive ?PB (\<lambda>z. \<Phi> (fst z) (snd z))"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets (?PB \<Otimes>\<^sub>M ito_augment M past t)"
    using flow unfolding natural_driver.ito_lsde_param_flow_md_def by blast+
  show thesis
  proof (rule that[OF _ prog st])
    show "ito_lsde_param_flow_md P G b \<sigma> \<Phi> \<zeta>"
      unfolding ito_lsde_param_flow_md_def
    proof (intro conjI)
      show "ito_param_progressive ?PB (\<lambda>z. \<Phi> (fst z) (snd z))"
        using prog unfolding ito_param_progressive_def natural_driver.ito_param_progressive_def
        by (blast intro: natural_pair3_transfer)
      show "\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
          sets (?PB \<Otimes>\<^sub>M ito_augment M F t)"
        by (intro allI impI natural_pair_sets_transfer st)
      show "\<forall>p x. x \<notin> G p \<longrightarrow> (\<forall>t w. \<Phi> p x t w = x) \<and> (\<forall>w. \<zeta> p x w = 0)"
        using flow unfolding natural_driver.ito_lsde_param_flow_md_def by blast
      show "\<forall>p\<in>space P. \<forall>x\<in>G p. \<exists>Y Z. ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
        (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w))"
        using flow unfolding natural_driver.ito_lsde_param_flow_md_def
        by (blast intro: ito_lsde_props_md_natural_transfer)
    qed
  qed
qed

lemma pflow_reg_natural_progressive:
  assumes "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
  shows "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. pflow_reg \<Phi> (fst z) (snd z))"
  unfolding natural_driver.ito_param_progressive_def
proof (intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  have m: "(\<lambda>(z, s, w). \<Phi> (fst z) (snd z) s w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M past t)"
    using assms t unfolding natural_driver.ito_param_progressive_def by blast
  show "(\<lambda>(z, s, w). pflow_reg \<Phi> (fst z) (snd z) s w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M past t)"
    unfolding pflow_reg_def using time_ext_param_measurable[OF m] .
qed

end

context relative_multi_brownian
begin

abbreviation multi_param_progressive where
  "multi_param_progressive \<equiv>
    relative_brownian_motion.ito_param_progressive (W (undefined::'i)) F"

lemma multi_param_progressive_component:
  "multi_param_progressive P H \<longleftrightarrow>
    relative_brownian_motion.ito_param_progressive (W i) F P H"
proof -
  interpret B: relative_brownian_motion "W (undefined::'i)" F by (rule component)
  interpret I: relative_brownian_motion "W i" F by (rule component)
  show ?thesis by (simp only: B.ito_param_progressive_def I.ito_param_progressive_def source)
qed

lemma ito_integral_param_multi_family:
  fixes P :: "'p measure" and C :: "'c set"
    and H :: "'i \<Rightarrow> 'c \<Rightarrow> 'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Hp: "\<And>i c. c \<in> C \<Longrightarrow> multi_param_progressive P (H i c)"
    and Hc: "\<And>i c p. c \<in> C \<Longrightarrow> p \<in> space P \<Longrightarrow>
      AE w in M. continuous_on {0..} (\<lambda>s. H i c p s w)"
    and Hb: "\<And>i c p T. c \<in> C \<Longrightarrow> p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      (\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((H i c p s w)\<^sup>2) \<partial>M)
         \<partial>restrict_space lborel {0<..T}) < \<infinity>"
  obtains J where
    "\<And>i c. c \<in> C \<Longrightarrow> multi_param_progressive P (J i c)"
    "\<And>i c p. c \<in> C \<Longrightarrow> p \<in> space P \<Longrightarrow>
      AE w in M. continuous_on {0..} (\<lambda>t. J i c p t w)"
    "\<And>i c p. c \<in> C \<Longrightarrow> p \<in> space P \<Longrightarrow>
      J i c p 0 = (\<lambda>_. 0)"
    "\<And>i c p Q T t. c \<in> C \<Longrightarrow> p \<in> space P \<Longrightarrow>
      predictable_process M (ito_augment M F) 0 Q \<Longrightarrow>
      (AE w in M. \<forall>s\<in>{0..T}. Q s w = H i c p s w) \<Longrightarrow>
      t \<in> {0..T} \<Longrightarrow>
      J i c p t \<in> ito_horizon.ito_integral_at M (ito_augment M F)
        (X i) (\<lambda>t _. t) (case_prod Q) t"
proof -
  let ?A = "ito_augment M F"
  let ?good = "\<lambda>i c I.
    multi_param_progressive P I \<and>
    (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. I p t w)) \<and>
    (\<forall>p\<in>space P. I p 0 = (\<lambda>_. 0)) \<and>
    (\<forall>p Q T t. p \<in> space P \<longrightarrow>
      predictable_process M ?A 0 Q \<longrightarrow>
      (AE w in M. \<forall>s\<in>{0..T}. Q s w = H i c p s w) \<longrightarrow>
      t \<in> {0..T} \<longrightarrow>
      I p t \<in> ito_horizon.ito_integral_at M ?A (X i)
        (\<lambda>t _. t) (case_prod Q) t)"
  have ex: "\<exists>I. ?good i c I" if c: "c \<in> C" for i c
  proof -
    interpret Wi: relative_brownian_motion "W i" F by (rule component)
    note src = source[of i]
    have hip: "Wi.ito_param_progressive P (H i c)"
      by (rule multi_param_progressive_component[THEN iffD1, OF Hp[OF c]])
    have int: "\<exists>I. Wi.ito_param_progressive P I \<and>
        (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. I p t w)) \<and>
        (\<forall>p\<in>space P. I p 0 = (\<lambda>_. 0)) \<and>
        (\<forall>p Q T t. p \<in> space P \<longrightarrow> predictable_process M ?A 0 Q \<longrightarrow>
          (AE w in M. \<forall>s\<in>{0..T}. Q s w = H i c p s w) \<longrightarrow>
          t \<in> {0..T} \<longrightarrow>
          I p t \<in> ito_horizon.ito_integral_at M ?A (X i) (\<lambda>t _. t) (case_prod Q) t)"
      by (rule Wi.ito_integral_param[unfolded src, OF hip Hc[OF c] Hb[OF c]]) blast+
    then obtain I where ip: "Wi.ito_param_progressive P I"
      and ic: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. I p t w)"
      and i0: "\<And>p. p \<in> space P \<Longrightarrow> I p 0 = (\<lambda>_. 0)"
      and ii: "\<And>p Q T t. p \<in> space P \<Longrightarrow> predictable_process M ?A 0 Q \<Longrightarrow>
        (AE w in M. \<forall>s\<in>{0..T}. Q s w = H i c p s w) \<Longrightarrow>
        t \<in> {0..T} \<Longrightarrow>
        I p t \<in> ito_horizon.ito_integral_at M ?A (X i) (\<lambda>t _. t) (case_prod Q) t"
      by blast
    have ip': "multi_param_progressive P I"
      by (rule multi_param_progressive_component[THEN iffD2, OF ip])
    show ?thesis using ip' ic i0 ii by blast
  qed
  have allC: "\<forall>i. \<exists>J. \<forall>c\<in>C. ?good i c (J c)"
  proof
    fix i
    have "\<forall>c\<in>C. \<exists>I. ?good i c I" using ex by blast
    then show "\<exists>J. \<forall>c\<in>C. ?good i c (J c)" by (rule bchoice)
  qed
  from choice[OF allC] obtain J where "\<forall>i. \<forall>c\<in>C. ?good i c (J i c)" by blast
  then show thesis by (intro that[of J]) blast+
qed

end

lemma (in relative_brownian_motion) ito_sde_integral_witness_prefix_ae_eq:
  assumes T: "0 \<le> T"
    and wit: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y Q K"
    and Jc: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    and Jt: "\<And>t. t \<in> {0..T} \<Longrightarrow>
      J t \<in> ito_horizon.ito_integral_at M F X (\<lambda>t _. t) (case_prod Q) t"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = K t w"
proof -
  interpret B: brownian_horizon W F T
    by (intro brownian_horizon.intro relative_brownian_motion_axioms
        brownian_horizon_axioms.intro T)
  note D = B.energy.ito_sde_integral_witnessD[OF wit]
  have sub: "{0..T} \<subseteq> {0..}" using T by auto
  have Kc: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using D(6) by (rule AE_mp) (auto intro!: continuous_on_subset[OF _ sub])
  have Jcont: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using Jc by (rule AE_mp) (auto intro!: continuous_on_subset[OF _ sub])
  show ?thesis
    by (rule B.energy.ito_integral_process_unique[OF D(2) Jt D(7) Jcont Kc])
qed

context relative_multi_brownian
begin

lemma ito_param_picard_step_multi_md:
  fixes P :: "'p measure" and b :: "'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v"
    and \<sigma> :: "'p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes lip: "\<And>p. p \<in> space P \<Longrightarrow>
      (L p)-lipschitz_on UNIV (b p) \<and> (\<forall>i. (L p)-lipschitz_on UNIV (\<sigma> p i))"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and sm: "\<And>i. (\<lambda>(p, x). \<sigma> p i x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and xm: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and x2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (norm (\<xi> p w))\<^sup>2)"
    and Y: "multi_param_progressive P Y"
    and YS: "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      Y p \<in> filtered_probability_space.ito_S2v_space M (ito_augment M F) T"
  obtains Y' where "multi_param_progressive P Y'"
    "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      Y' p \<in> filtered_probability_space.ito_S2v_space M (ito_augment M F) T"
    "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      \<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M (ito_augment M F) W T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p) U \<and>
        (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
    "\<And>p w. p \<in> space P \<Longrightarrow> Y' p 0 w = \<xi> p w"
proof -
  let ?A = "ito_augment M F"
  let ?i = "undefined::'i"
  let ?Kb = "\<lambda>p. L p + norm (b p 0)"
  let ?Ks = "\<lambda>p. sqrt (\<Sum>i\<in>UNIV. (L p + norm (\<sigma> p i 0))^2)"
  interpret B: relative_brownian_motion "W ?i" F by (rule component)
  note src = source[of ?i]
  interpret A: relative_multi_brownian M ?A W
    by (rule relative_multi_brownian_ito_augment) unfold_locales
  have xA: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF xm that] by simp
  have pic: "brownian_multi_picard_md M ?A W T (\<xi> p)
        (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (L p) (?Kb p) (?Ks p) (\<lambda>_. L p)"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
    by (rule A.brownian_multi_picard_md_lipschitz[OF T xA[OF p] x2[OF p]])
      (use lip[OF p] in blast)+
  let ?H = "\<lambda>i c p s w. \<sigma> p i (Y p s w) \<bullet> c"
  have Hp: "multi_param_progressive P (?H i c)" if "c \<in> Basis" for i c
    by (rule B.ito_param_compose_progressive[OF Y, of "\<lambda>p x. \<sigma> p i x \<bullet> c"])
      (use sm[of i] in measurable)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>s. Y p s w)"
    if p: "p \<in> space P" for p
    by (rule B.ito_param_S2v_continuous[unfolded src, OF YS[OF p]])
  have sc: "continuous_on UNIV (\<sigma> p i)" if p: "p \<in> space P" for p i
    using lip[OF p] lipschitz_on_continuous_on by blast
  have Hc: "AE w in M. continuous_on {0..} (\<lambda>s. ?H i c p s w)"
    if "c \<in> Basis" and p: "p \<in> space P" for i c p
    using Yc[OF p] by eventually_elim
      (intro continuous_intros continuous_on_compose2[OF sc[OF p]], auto)
  have Hb: "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((?H i c p s w)\<^sup>2) \<partial>M)
      \<partial>restrict_space lborel {0<..T}) < \<infinity>"
    if c: "c \<in> Basis" and p: "p \<in> space P" and T: "0 \<le> T" for i c p T
  proof -
    interpret pc: brownian_multi_picard_md M ?A W T "\<xi> p"
        "\<lambda>_. b p" "\<lambda>i _. \<sigma> p i" "L p" "?Kb p" "?Ks p" "\<lambda>_. L p"
      by (rule pic[OF p T])
    show ?thesis by (rule pc.multi_column_nn_integral_finite[OF YS[OF p T] c])
  qed
  have fam: "\<exists>J. (\<forall>i c. c \<in> Basis \<longrightarrow> multi_param_progressive P (J i c)) \<and>
      (\<forall>i c p. c \<in> Basis \<longrightarrow> p \<in> space P \<longrightarrow>
        (AE w in M. continuous_on {0..} (\<lambda>t. J i c p t w))) \<and>
      (\<forall>i c p. c \<in> Basis \<longrightarrow> p \<in> space P \<longrightarrow> J i c p 0 = (\<lambda>_. 0)) \<and>
      (\<forall>i c p Q T t. c \<in> Basis \<longrightarrow> p \<in> space P \<longrightarrow>
        predictable_process M ?A 0 Q \<longrightarrow>
        (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H i c p s w) \<longrightarrow>
        t \<in> {0..T} \<longrightarrow>
        J i c p t \<in> ito_horizon.ito_integral_at M ?A (X i) (\<lambda>t _. t) (case_prod Q) t)"
    by (rule ito_integral_param_multi_family[where C=Basis and H="?H", OF Hp Hc Hb]) blast+
  from fam obtain J where Jp: "\<And>i c. c \<in> Basis \<Longrightarrow> multi_param_progressive P (J i c)"
    and Jc: "\<And>i c p. c \<in> Basis \<Longrightarrow> p \<in> space P \<Longrightarrow>
      AE w in M. continuous_on {0..} (\<lambda>t. J i c p t w)"
    and J0: "\<And>i c p. c \<in> Basis \<Longrightarrow> p \<in> space P \<Longrightarrow>
      J i c p 0 = (\<lambda>_. 0)"
    and Ji: "\<And>i c p Q T t. c \<in> Basis \<Longrightarrow> p \<in> space P \<Longrightarrow>
      predictable_process M ?A 0 Q \<Longrightarrow>
      (AE w in M. \<forall>s\<in>{0..T}. Q s w = ?H i c p s w) \<Longrightarrow>
      t \<in> {0..T} \<Longrightarrow>
      J i c p t \<in> ito_horizon.ito_integral_at M ?A (X i) (\<lambda>t _. t) (case_prod Q) t"
    by blast
  define Y' where "Y' p t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c p t w) *\<^sub>R c)" for p t w
  have Dp: "multi_param_progressive P (\<lambda>p t w. LINT s:{0<..t}|lborel. b p (Y p s w))"
    unfolding B.ito_param_progressive_def
    using Y by (auto simp: B.ito_param_progressive_def intro!: param_drift_measurable[OF _ bm])
  have sum_p: "multi_param_progressive P (\<lambda>p t w. \<Sum>i\<in>UNIV. J i c p t w)"
    if c: "c \<in> Basis" for c
  proof (unfold B.ito_param_progressive_def src, intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    let ?Q = "P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t"
    have m_i: "(\<lambda>(p, s, w). J i c p s w) \<in> borel_measurable ?Q" for i
    proof -
      from Jp[OF c] have "multi_param_progressive P (J i c)" .
      with t show ?thesis unfolding B.ito_param_progressive_def src by simp
    qed
    have sum_m: "(\<lambda>z. \<Sum>i\<in>UNIV. (\<lambda>(p, s, w). J i c p s w) z) \<in> borel_measurable ?Q"
      using m_i by (intro borel_measurable_sum) auto
    then show "(\<lambda>(p, s, w). \<Sum>i\<in>UNIV. J i c p s w) \<in> borel_measurable ?Q"
      by (simp add: case_prod_unfold)
  qed
  have Np: "multi_param_progressive P (\<lambda>p t w. \<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c p t w) *\<^sub>R c)"
    by (rule B.ito_param_progressive_Basis) (rule sum_p)
  have Y'p: "multi_param_progressive P Y'"
    unfolding Y'_def
    by (intro B.ito_param_add_progressive B.ito_param_const_progressive[unfolded src, OF xm] Dp Np)
  have main: "\<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M ?A W T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p) U \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w) \<and> Y' p \<in> A.ito_S2v_space T"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_multi_picard_md M ?A W T "\<xi> p"
        "\<lambda>_. b p" "\<lambda>i _. \<sigma> p i" "L p" "?Kb p" "?Ks p" "\<lambda>_. L p"
      by (rule pic[OF p T])
    note S = YS[OF p T]
    obtain U where U: "pc.brownian_multi_picard_md_rep (Y p) U"
      by (rule pc.brownian_multi_picard_md_rep_exists[OF S])
    obtain Q K where K: "\<And>i c. c \<in> Basis \<Longrightarrow>
        ito_sde_integral_witness M ?A (X i) (\<lambda>t _. t) T
          (\<lambda>s x. \<sigma> p i x \<bullet> c) (Y p) (Q i c) (K i c)"
      and Ueq: "AE w in M. \<forall>t\<in>{0..T}.
        U t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. K i c t w) *\<^sub>R c)"
      by (rule pc.brownian_multi_picard_md_rep_equation[OF S U]) blast
    have JK: "AE w in M. \<forall>t\<in>{0..T}. J i c p t w = K i c t w" if c: "c \<in> Basis" for i c
    proof -
      interpret I: relative_brownian_motion "W i" ?A by (rule A.component)
      have wit: "ito_sde_integral_witness M ?A (X i) (\<lambda>t _. t) T
          (\<lambda>s x. \<sigma> p i x \<bullet> c) (Y p) (Q i c) (K i c)"
        using K[OF c] .
      have Qp: "predictable_process M ?A 0 (Q i c)"
        and Qe: "AE w in M. \<forall>s\<in>{0..T}. Q i c s w = ?H i c p s w"
        using wit unfolding ito_sde_integral_witness_def by blast+
      show ?thesis
        by (rule I.ito_sde_integral_witness_prefix_ae_eq[unfolded source[of i],
              OF T wit Jc[OF c p] Ji[OF c p Qp Qe]])
    qed
    have jall: "AE w in M. \<forall>i\<in>UNIV. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J i c p t w = K i c t w"
      by (rule AE_finite_allI, simp, rule AE_finite_allI[OF finite_Basis]) (rule JK)
    have eq: "AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w"
      using jall Ueq
    proof eventually_elim
      fix w
      assume j: "\<forall>i\<in>UNIV. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J i c p t w = K i c t w"
        and u: "\<forall>t\<in>{0..T}. U t w = \<xi> p w + (LINT s:{0<..t}|lborel. b p (Y p s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. K i c t w) *\<^sub>R c)"
      show "\<forall>t\<in>{0..T}. Y' p t w = U t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have sums: "(\<Sum>i\<in>UNIV. J i c p t w) = (\<Sum>i\<in>UNIV. K i c t w)" if "c \<in> Basis" for c
          by (intro sum.cong) (use j t that in auto)
        have "(\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c p t w) *\<^sub>R c) =
            (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. K i c t w) *\<^sub>R c)"
          by (intro sum.cong) (use sums in auto)
        then show "Y' p t w = U t w" using u t by (simp add: Y'_def)
      qed
    qed
    have US: "U \<in> A.ito_S2v_space T"
      by (rule pc.brownian_multi_picard_md_rep_S2[OF S U])
    have ad: "adapted_on {0..T} ?A (Y' p) borel"
      using B.ito_param_progressive_section(2)[unfolded src, OF Y'p p]
      unfolding adapted_def adapted_on_def by auto
    have TT: "T \<in> {0..T}" using T by simp
    have S2: "Y' p \<in> A.ito_S2v_space T"
    proof (rule A.ito_S2v_spaceI_bound[OF T ad _ A.ito_S2v_sup_L2[OF US]])
      show "AE w in M. continuous_on {0..T} (\<lambda>t. Y' p t w)"
        using eq A.ito_S2v_continuous[OF US]
        by eventually_elim (metis (no_types, lifting) continuous_on_cong)
      show "AE w in M. \<forall>t\<in>{0..T}. norm (Y' p t w) \<le> ito_S2v_sup T U w"
        using eq A.ito_S2v_value_le[OF US TT] by eventually_elim auto
    qed
    show ?thesis using U eq S2 by blast
  qed
  show thesis
  proof (rule that[OF Y'p])
    show "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> A.ito_S2v_space T"
      using main by blast
    show "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      \<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M ?A W T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p) U \<and>
        (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
      using main by blast
    show "Y' p 0 w = \<xi> p w" if p: "p \<in> space P" for p w
      using J0[OF _ p] by (simp add: Y'_def set_lebesgue_integral_def)
  qed
qed

lemma ito_param_picard_iterates_multi_md:
  fixes P :: "'p measure" and b :: "'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v"
    and \<sigma> :: "'p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes lip: "\<And>p. p \<in> space P \<Longrightarrow>
      (L p)-lipschitz_on UNIV (b p) \<and> (\<forall>i. (L p)-lipschitz_on UNIV (\<sigma> p i))"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and sm: "\<And>i. (\<lambda>(p, x). \<sigma> p i x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and xm: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and x2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (norm (\<xi> p w))\<^sup>2)"
  obtains it where
    "it (0::nat) = (\<lambda>p (t::real) w. \<xi> p w)"
    "\<And>n. multi_param_progressive P (it n)"
    "\<And>n p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      it n p \<in> filtered_probability_space.ito_S2v_space M (ito_augment M F) T"
    "\<And>n p w. p \<in> space P \<Longrightarrow> it n p 0 w = \<xi> p w"
    "\<And>n p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      \<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M (ito_augment M F) W T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (it n p) U \<and>
        (AE w in M. \<forall>t\<in>{0..T}. it (Suc n) p t w = U t w)"
proof -
  let ?A = "ito_augment M F"
  let ?i = "undefined::'i"
  interpret B: relative_brownian_motion "W ?i" F by (rule component)
  note src = source[of ?i]
  interpret A: relative_multi_brownian M ?A W
    by (rule relative_multi_brownian_ito_augment) unfold_locales
  have xA: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF xm that] by simp
  define inv where "inv Y \<longleftrightarrow> multi_param_progressive P Y \<and>
    (\<forall>p\<in>space P. \<forall>T\<ge>0. Y p \<in> A.ito_S2v_space T) \<and>
    (\<forall>p\<in>space P. \<forall>w. Y p 0 w = \<xi> p w)"
    for Y :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  define rel where "rel Y Y' \<longleftrightarrow> inv Y' \<and>
    (\<forall>p\<in>space P. \<forall>T\<ge>0. \<exists>U.
      brownian_multi_picard_md.brownian_multi_picard_md_rep M ?A W T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p) U \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w))"
    for Y Y' :: "'p \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  have step: "\<exists>Y'. rel Y Y'" if invY: "inv Y" for Y
  proof -
    have Yp: "multi_param_progressive P Y"
      and YS: "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y p \<in> A.ito_S2v_space T"
      using invY unfolding inv_def by blast+
    obtain Y' where "multi_param_progressive P Y'"
      "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow> Y' p \<in> A.ito_S2v_space T"
      "\<And>p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
        \<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M ?A W T
          (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p) U \<and>
          (AE w in M. \<forall>t\<in>{0..T}. Y' p t w = U t w)"
      "\<And>p w. p \<in> space P \<Longrightarrow> Y' p 0 w = \<xi> p w"
      by (rule ito_param_picard_step_multi_md[OF lip bm sm xm x2 Yp YS]) auto
    then show ?thesis unfolding rel_def inv_def by blast
  qed
  define it where "it = rec_nat (\<lambda>p (t::real) w. \<xi> p w) (\<lambda>_ Y. SOME Y'. rel Y Y')"
  have it0: "it 0 = (\<lambda>p t w. \<xi> p w)"
    and itS: "it (Suc n) = (SOME Y'. rel (it n) Y')" for n
    by (simp_all add: it_def)
  have initP: "multi_param_progressive P (\<lambda>p (t::real) w. \<xi> p w)"
    by (rule B.ito_param_const_progressive[unfolded src, OF xm])
  have inv0: "inv (it 0)"
    unfolding inv_def it0
  proof (intro conjI initP ballI allI impI refl)
    fix p T assume p: "p \<in> space P" and T: "(0::real) \<le> T"
    show "(\<lambda>t w. \<xi> p w) \<in> A.ito_S2v_space T"
      by (rule A.ito_S2v_const[OF xA[OF p] x2[OF p]])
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
  have ip: "multi_param_progressive P (it n)" for n
    using invrel[of n] by (simp add: inv_def)
  have iS: "it n p \<in> A.ito_S2v_space T" if "p \<in> space P" "0 \<le> T" for n p T
    using invrel[of n] that by (simp add: inv_def)
  have i0: "it n p 0 w = \<xi> p w" if "p \<in> space P" for n p w
    using invrel[of n] that by (simp add: inv_def)
  have irep: "\<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M ?A W T
      (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (it n p) U \<and>
      (AE w in M. \<forall>t\<in>{0..T}. it (Suc n) p t w = U t w)"
    if "p \<in> space P" "0 \<le> T" for n p T
    using invrel[of n] that unfolding rel_def by blast
  show thesis using it0 ip iS i0 irep by (rule that)
qed

end

lemma (in brownian_multi_picard_md) brownian_multi_picard_md_iterates_domination:
  fixes it :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes Z: "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Z"
    and S: "\<And>n. it n \<in> ito_S2v_space T"
    and next_rep: "\<And>n. \<exists>U. brownian_multi_picard_md_rep (it n) U \<and>
      (AE w in M. \<forall>t\<in>{0..T}. it (Suc n) t w = U t w)"
  obtains D :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where
    "\<And>n. D n \<in> borel_measurable M"
    "\<And>n. AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (it n t w - Z t w)) \<le> D n w"
    "(\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
proof -
  note T0 = horizon_nonnegative
  have TT: "T \<in> {0..T}" using T0 by simp
  have ZS: "Z \<in> ito_S2v_space T"
    by (rule brownian_multi_strong_solution_md_on_imp_S2[OF Z])
  obtain V where V: "brownian_multi_picard_md_rep Z V"
    by (rule brownian_multi_picard_md_rep_exists[OF ZS])
  have VZ: "AE w in M. \<forall>t\<in>{0..T}. V t w = Z t w"
    using brownian_multi_picard_md_fixed_iff[OF ZS V] Z by blast
  have VS: "V \<in> ito_S2v_space T"
    by (rule brownian_multi_picard_md_rep_S2[OF ZS V])
  let ?d = "\<lambda>n t w. it n t w - Z t w"
  let ?m = "\<lambda>n u. ito_S2v_moment M u (?d n)"
  let ?C = "2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2))"
  have sum0: "0 \<le> (\<Sum>i\<in>UNIV. (Lc i)^2)"
    by (rule sum_nonneg) simp
  have C0: "0 \<le> ?C" using T0 sum0
    by (intro mult_nonneg_nonneg) (auto simp: zero_le_power2)
  have dS: "?d n \<in> ito_S2v_space T" for n
    by (rule ito_S2v_diff[OF T0 S ZS])
  have rec: "?m (Suc n) u \<le> ?C * (LINT s:{0..u}|lborel. ?m n s)"
    if u: "u \<in> {0..T}" for n u
  proof -
    obtain U where U: "brownian_multi_picard_md_rep (it n) U"
      and iU: "AE w in M. \<forall>t\<in>{0..T}. it (Suc n) t w = U t w"
      using next_rep[of n] by blast
    have US: "U \<in> ito_S2v_space T"
      by (rule brownian_multi_picard_md_rep_S2[OF S U])
    have eq: "AE w in M. \<forall>t\<in>{0..u}. ?d (Suc n) t w = U t w - V t w"
      using iU VZ by eventually_elim (use u in auto)
    have nn: "0 \<le> (LINT s:{0..u}|lborel. ?m n s)"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: indicator_def)
    have "?m (Suc n) u = ito_S2v_moment M u (\<lambda>t w. U t w - V t w)"
      by (rule ito_S2v_moment_cong_AE[OF dS ito_S2v_diff[OF T0 US VS] u eq])
    also have "\<dots> \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) *
        (LINT s:{0..u}|lborel. ?m n s)"
      by (rule brownian_multi_picard_md_rep_diff_prefix_volterra(2)[OF S ZS U V u])
    also have "\<dots> \<le> ?C * (LINT s:{0..u}|lborel. ?m n s)"
      by (intro mult_right_mono[OF _ nn] mult_left_mono add_right_mono mult_right_mono)
        (use u in auto)
    finally show ?thesis .
  qed
  have mi: "set_integrable lborel {0..u} (?m n)" if "u \<in> {0..T}" for n u
    by (rule ito_S2v_moment_integrable[OF dS that])
  have m0: "?m 0 u \<le> ?m 0 T" if "u \<in> {0..T}" for u
    by (rule ito_S2v_moment_mono[OF dS that TT]) (use that in simp)
  have mb: "?m n T \<le> ?m 0 T * (?C * T)^n / fact n" for n
    by (rule ito_volterra_iterate[where f="?m", OF C0 mi m0 rec TT])
  let ?s = "\<lambda>n. ito_S2v_sup T (?d n)"
  let ?e = "\<lambda>n. \<integral>w. ?s n w \<partial>M"
  let ?D = "\<lambda>n w. ennreal (?s n w)"
  have sL: "?s n \<in> ito_L2_space M" for n
    by (rule ito_S2v_sup_L2[OF dS])
  have Dm: "?D n \<in> borel_measurable M" for n
    using sL[of n] by (simp add: ito_L2_space_iff)
  have Db: "AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (?d n t w)) \<le> ?D n w" for n
    using ito_S2v_value_le[OF dS[of n] TT]
    by eventually_elim (auto intro!: ennreal_leI)
  have ie: "(\<integral>\<^sup>+w. ?D n w \<partial>M) = ennreal (?e n)" for n
    by (rule nn_integral_eq_integral)
      (use sL[of n] in \<open>auto simp: ito_L2_space_iff intro: square_integrable_imp_integrable\<close>)
  let ?b = "\<lambda>n. ((?C * T)^n / fact n) * ?m 0 T"
  have eb: "?e n \<le> sqrt (?b n)" for n
  proof -
    have "(?e n)^2 \<le> ?m n T"
      using expectation_abs_square_le[OF sL[of n]]
      by (simp add: ito_S2v_moment_sup[OF dS TT])
    also have "\<dots> \<le> ?b n"
      using mb[of n] by (simp add: divide_inverse mult_ac)
    finally show ?thesis by (rule real_le_rsqrt)
  qed
  have "(\<lambda>n. sqrt (?b n)) \<longlonglongrightarrow> sqrt (0 * ?m 0 T)"
    by (intro tendsto_real_sqrt tendsto_mult power_div_fact_tendsto_zero tendsto_const)
  then have blim: "(\<lambda>n. sqrt (?b n)) \<longlonglongrightarrow> 0" by simp
  have elim: "?e \<longlonglongrightarrow> 0"
  proof (rule tendsto_sandwich[OF _ _ tendsto_const blim])
    show "\<forall>\<^sub>F n in sequentially. 0 \<le> ?e n"
      by (intro always_eventually) simp
    show "\<forall>\<^sub>F n in sequentially. ?e n \<le> sqrt (?b n)"
      by (intro always_eventually allI) (rule eb)
  qed
  have Dlim: "(\<lambda>n. \<integral>\<^sup>+w. ?D n w \<partial>M) \<longlonglongrightarrow> 0"
    unfolding ie using tendsto_ennrealI[OF elim] by simp
  show thesis using Dm Db Dlim by (rule that[of ?D])
qed

context relative_multi_brownian
begin

theorem ito_lipschitz_solution_param_multi_md:
  fixes P :: "'p measure" and b :: "'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v"
    and \<sigma> :: "'p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<xi> :: "'p \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes lip: "\<And>p. p \<in> space P \<Longrightarrow>
      (L p)-lipschitz_on UNIV (b p) \<and> (\<forall>i. (L p)-lipschitz_on UNIV (\<sigma> p i))"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and sm: "\<And>i. (\<lambda>(p, x). \<sigma> p i x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and xm: "(\<lambda>(p, w). \<xi> p w) \<in> borel_measurable (P \<Otimes>\<^sub>M ito_augment M F 0)"
    and x2: "\<And>p. p \<in> space P \<Longrightarrow> integrable M (\<lambda>w. (norm (\<xi> p w))\<^sup>2)"
  obtains Y where "multi_param_progressive P Y"
    "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)"
    "\<And>p. p \<in> space P \<Longrightarrow>
      ito_strong_solution_md M (ito_augment M F) X (\<lambda>_ t _. t)
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p)"
    "\<And>p w. p \<in> space P \<Longrightarrow> Y p 0 w = \<xi> p w"
proof -
  let ?A = "ito_augment M F"
  let ?i = "undefined::'i"
  interpret B: relative_brownian_motion "W ?i" F by (rule component)
  note src = source[of ?i]
  interpret A: relative_multi_brownian M ?A W
    by (rule relative_multi_brownian_ito_augment) unfold_locales
  have xA: "\<xi> p \<in> borel_measurable (?A 0)" if "p \<in> space P" for p
    using measurable_Pair2[OF xm that] by simp
  have bl: "(L p)-lipschitz_on UNIV (b p)" if "p \<in> space P" for p
    using lip[OF that] by blast
  have sl: "(L p)-lipschitz_on UNIV (\<sigma> p i)" if "p \<in> space P" for p i
    using lip[OF that] by blast
  let ?ref = "\<lambda>p Z. ito_strong_solution_md M ?A X (\<lambda>_ t _. t)
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) Z \<and>
      (\<forall>w. continuous_on {0..} (\<lambda>t. Z t w))"
  have "\<forall>p\<in>space P. \<exists>Z. ?ref p Z"
  proof
    fix p assume p: "p \<in> space P"
    show "\<exists>Z. ?ref p Z"
      by (rule brownian_multi_md_lipschitz_solution_continuous[
            where \<sigma>="\<sigma> p", OF xA[OF p] x2[OF p] bl[OF p] sl[OF p]]) blast+
  qed
  from bchoice[OF this] obtain Z where ref: "\<forall>p\<in>space P. ?ref p (Z p)" by blast
  have Zsol: "ito_strong_solution_md M ?A X (\<lambda>_ t _. t)
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Z p)"
    and Zc: "continuous_on {0..} (\<lambda>t. Z p t w)"
    if "p \<in> space P" for p w
    using ref that by blast+

  obtain it where itP: "\<And>n. multi_param_progressive P (it n)"
    and itS: "\<And>n p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      it n p \<in> A.ito_S2v_space T"
    and it0: "\<And>n p w. p \<in> space P \<Longrightarrow> it n p 0 w = \<xi> p w"
    and itrep: "\<And>n p T. p \<in> space P \<Longrightarrow> 0 \<le> T \<Longrightarrow>
      \<exists>U. brownian_multi_picard_md.brownian_multi_picard_md_rep M ?A W T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (it n p) U \<and>
        (AE w in M. \<forall>t\<in>{0..T}. it (Suc n) p t w = U t w)"
    by (rule ito_param_picard_iterates_multi_md[OF lip bm sm xm x2]) auto
  have conv: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal.
      (\<forall>n. D n \<in> borel_measurable M) \<and>
      (\<forall>n. AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (it n p t w - Z p t w)) \<le> D n w) \<and>
      (\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
    if p: "p \<in> space P" and T: "0 \<le> T" for p T
  proof -
    interpret pc: brownian_multi_picard_md M ?A W T "\<xi> p"
      "\<lambda>_. b p" "\<lambda>i _. \<sigma> p i" "L p" "L p + norm (b p 0)"
      "sqrt (\<Sum>i\<in>UNIV. (L p + norm (\<sigma> p i 0))^2)" "\<lambda>_. L p"
      by (rule A.brownian_multi_picard_md_lipschitz[OF T xA[OF p] x2[OF p] bl[OF p] sl[OF p]])
    have solon: "ito_strong_solution_md_on M ?A X (\<lambda>_ t _. t) T
        (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Z p)"
      by (rule ito_strong_solution_mdD[OF Zsol[OF p] T])
    show ?thesis
      by (rule pc.brownian_multi_picard_md_iterates_domination[OF solon, where it="\<lambda>n. it n p"])
         (use itS[OF p T] itrep[OF p T] in \<open>blast+\<close>)
  qed
  let ?good = "\<lambda>c J. multi_param_progressive P J \<and>
      (\<forall>p\<in>space P. AE w in M. continuous_on {0..} (\<lambda>t. J p t w)) \<and>
      (\<forall>p T t. p \<in> space P \<longrightarrow> t \<in> {0..T} \<longrightarrow>
        (AE w in M. J p t w = Z p t w \<bullet> c)) \<and>
      (\<forall>p w. p \<in> space P \<longrightarrow> J p 0 w = \<xi> p w \<bullet> c)"
  have lim: "\<exists>J. ?good c J" if c: "c \<in> Basis" for c
  proof -
    have itm: "\<And>n t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). it n p s w \<bullet> c) \<in>
        borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    proof -
      fix n :: nat and t :: real assume t: "0 \<le> t"
      have "multi_param_progressive P (\<lambda>p s w. it n p s w \<bullet> c)"
        by (rule B.ito_param_progressive_inner[OF itP])
      then show "(\<lambda>(p, s, w). it n p s w \<bullet> c) \<in>
          borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
        using t unfolding B.ito_param_progressive_def src by blast
    qed
    have itc: "AE w in M. continuous_on {0..} (\<lambda>t. it n p t w \<bullet> c)"
      if p: "p \<in> space P" for n p
    proof -
      have "AE w in M. continuous_on {0..} (\<lambda>t. it n p t w)"
        by (rule B.ito_param_S2v_continuous[unfolded src]) (rule itS[OF p])
      then show ?thesis by eventually_elim (intro continuous_intros)
    qed
    have convc: "\<exists>D :: nat \<Rightarrow> 'a \<Rightarrow> ennreal.
        (\<forall>n. D n \<in> borel_measurable M) \<and>
        (\<forall>n. AE w in M. \<forall>t\<in>{0..T}.
          ennreal \<bar>it n p t w \<bullet> c - Z p t w \<bullet> c\<bar> \<le> D n w) \<and>
        (\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
      if p: "p \<in> space P" and T: "0 \<le> T" for p T
    proof -
      obtain D where Dm: "\<forall>n. D n \<in> borel_measurable M"
        and Db: "\<forall>n. AE w in M. \<forall>t\<in>{0..T}. ennreal (norm (it n p t w - Z p t w)) \<le> D n w"
        and Dl: "(\<lambda>n. \<integral>\<^sup>+w. D n w \<partial>M) \<longlonglongrightarrow> 0"
        using conv[OF p T] by blast
      have cn: "\<bar>it n p t w \<bullet> c - Z p t w \<bullet> c\<bar> \<le> norm (it n p t w - Z p t w)"
        for n t w
        using Basis_le_norm[OF c, of "it n p t w - Z p t w"] by (simp add: inner_diff_left)
      have "AE w in M. \<forall>t\<in>{0..T}. ennreal \<bar>it n p t w \<bullet> c - Z p t w \<bullet> c\<bar> \<le> D n w"
        for n
        using Db[rule_format, of n] by eventually_elim (meson cn ennreal_leI order_trans)
      then show ?thesis using Dm Dl by blast
    qed
    obtain J where Jm: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(p, s, w). J p s w) \<in>
        borel_measurable (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      and Jc: "\<And>p. p \<in> space P \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. J p t w)"
      and Je: "\<And>p T t. p \<in> space P \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        AE w in M. J p t w = Z p t w \<bullet> c"
      and Ja: "\<And>p s w x. (\<And>n. it n p s w \<bullet> c = x) \<Longrightarrow> J p s w = x"
      by (rule param_limit_version[where G="?A"
            and Z="\<lambda>n p t w. it n p t w \<bullet> c" and I="\<lambda>p T t w. Z p t w \<bullet> c",
            OF A.subalgebra_F itm itc convc]) blast+
    have Jp: "multi_param_progressive P J"
      unfolding B.ito_param_progressive_def src using Jm by blast
    have J0: "J p 0 w = \<xi> p w \<bullet> c" if "p \<in> space P" for p w
      by (rule Ja) (simp only: it0[OF that])
    show ?thesis using Jp Jc Je J0 by blast
  qed
  have "\<forall>c\<in>Basis. \<exists>J. ?good c J" using lim by blast
  from bchoice[OF this] obtain J where Js: "\<forall>c\<in>Basis. ?good c (J c)" by blast
  define Y where "Y p t w = (\<Sum>c\<in>Basis. J c p t w *\<^sub>R c)" for p t w
  have Yp: "multi_param_progressive P Y"
    unfolding Y_def by (rule B.ito_param_progressive_Basis) (use Js in blast)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y p t w)" if p: "p \<in> space P" for p
  proof -
    have "AE w in M. \<forall>c\<in>Basis. continuous_on {0..} (\<lambda>t. J c p t w)"
      by (rule AE_finite_allI[OF finite_Basis]) (use Js p in blast)
    then show ?thesis unfolding Y_def by eventually_elim (intro continuous_intros, blast)
  qed
  have YZ: "AE w in M. Y p t w = Z p t w" if p: "p \<in> space P" and t: "0 \<le> t" for p t
  proof -
    have "AE w in M. \<forall>c\<in>Basis. J c p t w = Z p t w \<bullet> c"
      by (rule AE_finite_allI[OF finite_Basis]) (use Js p t in \<open>meson atLeastAtMost_iff order_refl\<close>)
    then show ?thesis by eventually_elim (simp add: Y_def euclidean_representation)
  qed
  show thesis
  proof (rule that[OF Yp Yc])
    fix p assume p: "p \<in> space P"
    have "AE w in M. \<forall>q\<in>{0..} \<inter> \<rat>. Y p q w = Z p q w"
      by (rule AE_ball_countable[THEN iffD2]) (auto intro: YZ[OF p] simp: countable_rat)
    then have eq: "AE w in M. \<forall>t\<ge>0. Z p t w = Y p t w"
      using Yc[OF p]
    proof eventually_elim
      fix w assume e: "\<forall>q\<in>{0..} \<inter> \<rat>. Y p q w = Z p q w"
        and yc: "continuous_on {0..} (\<lambda>t. Y p t w)"
      show "\<forall>t\<ge>0. Z p t w = Y p t w"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        have "Y p t w = Z p t w"
          by (rule B.ito_eq_on_rat_vec[where T=t, OF continuous_on_subset[OF yc]
                continuous_on_subset[OF Zc[OF p]]]) (use e t in auto)
        then show "Z p t w = Y p t w" by simp
      qed
    qed
    have ad: "adapted ?A (Y p) borel"
      by (rule B.ito_param_progressive_section(2)[unfolded src, OF Yp p])
    show "ito_strong_solution_md M ?A X (\<lambda>_ t _. t)
          (\<xi> p) (\<lambda>_. b p) (\<lambda>i _. \<sigma> p i) (Y p)"
      by (rule ito_strong_solution_md_AE_cong[OF Zsol[OF p] ad eq])
  next
    fix p w assume p: "p \<in> space P"
    have "J c p 0 w = \<xi> p w \<bullet> c" if "c \<in> Basis" for c
      using Js p that by blast
    then show "Y p 0 w = \<xi> p w" by (simp add: Y_def euclidean_representation)
  qed
qed

end

context relative_brownian_motion
begin

lemma ito_lsde_param_multi_cutoffs_md:
  fixes G :: "'p \<Rightarrow> 'v::euclidean_space set"
    and b :: "'p \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<sigma> :: "'p \<Rightarrow> 'i::finite \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes coeffs: "\<And>i. ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
  obtains bh sh L where
    "\<And>n. (\<lambda>(p, x). bh n p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    "\<And>n i. (\<lambda>(p, x). sh n p i x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    "\<And>n p. p \<in> space P \<Longrightarrow>
      (L n p)-lipschitz_on UNIV (bh n p) \<and>
      (\<forall>i. (L n p)-lipschitz_on UNIV (sh n p i))"
    "\<And>n p x. p \<in> space P \<Longrightarrow> x \<in> ito_lsde_exhaust (G p) n \<Longrightarrow>
      bh n p x = b p x \<and> (\<forall>i. sh n p i x = \<sigma> p i x)"
proof -
  let ?i = "undefined::'i"
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  let ?Gs = "{(p, x). p \<in> space P \<and> x \<in> G p}"
  let ?Q = "restrict_space ?PB ?Gs"
  let ?U = "\<lambda>n p. ito_lsde_exhaust (G p) n"
  have op: "\<And>p. p \<in> space P \<Longrightarrow> open (G p)"
    and Gm: "?Gs \<in> sets ?PB"
    and bm: "(\<lambda>(p, x). b p x) \<in> borel_measurable ?Q"
    using coeffs unfolding ito_lsde_param_coeffs_def by blast+
  have lc: "\<And>p i. p \<in> space P \<Longrightarrow> ito_lsde_coeffs (G p) (b p) (\<sigma> p i)"
    and sm: "\<And>i. (\<lambda>(p, x). \<sigma> p i x) \<in> borel_measurable ?Q"
    using coeffs unfolding ito_lsde_param_coeffs_def by blast+
  have GPB: "?Gs \<inter> space ?PB \<in> sets ?PB"
    using Gm by (simp add: Int_absorb2 sets.sets_into_space)
  have zero_m: "(\<lambda>(p, x). if x \<in> G p then f p x else 0) \<in> borel_measurable ?PB"
    if fm: "(\<lambda>(p, x). f p x) \<in> borel_measurable ?Q"
    for f :: "'p \<Rightarrow> 'v \<Rightarrow> 'v"
  proof -
    have "(\<lambda>z. indicator ?Gs z *\<^sub>R (\<lambda>(p, x). f p x) z) \<in> borel_measurable ?PB"
      using fm borel_measurable_restrict_space_iff[OF GPB] by blast
    then show ?thesis
      by (rule measurable_cong[THEN iffD1, rotated])
        (auto simp: space_pair_measure indicator_def split: if_split_asm)
  qed
  let ?b0 = "\<lambda>p x. if x \<in> G p then b p x else 0"
  let ?s0 = "\<lambda>p i x. if x \<in> G p then \<sigma> p i x else 0"
  have b0m: "(\<lambda>(p, x). ?b0 p x) \<in> borel_measurable ?PB"
    by (rule zero_m[OF bm])
  have s0m: "(\<lambda>(p, x). ?s0 p i x) \<in> borel_measurable ?PB" for i
    by (rule zero_m[OF sm])
  let ?B = "\<lambda>n p i. ito_lsde_param_cut_md (?U n p) (?b0 p) (?s0 p i) (?b0 p)"
  let ?S = "\<lambda>n p i. ito_lsde_param_cut_md (?U n p) (?b0 p) (?s0 p i) (?s0 p i)"
  let ?L0 = "\<lambda>n p i. ito_lsde_param_const_md (?U n p) (?b0 p) (?s0 p i)"
  let ?C = "\<lambda>n p i. real DIM('v) * ?L0 n p i"
  have cut:
    "(?L0 n p i)-lipschitz_on (param_dense \<inter> ?U n p) (?b0 p)"
    "(?L0 n p i)-lipschitz_on (param_dense \<inter> ?U n p) (?s0 p i)"
    "(?C n p i)-lipschitz_on UNIV (?B n p i)"
    "(?C n p i)-lipschitz_on UNIV (?S n p i)"
    "\<And>x. x \<in> ?U n p \<Longrightarrow> ?B n p i x = b p x"
    "\<And>x. x \<in> ?U n p \<Longrightarrow> ?S n p i x = \<sigma> p i x"
    if p: "p \<in> space P" for n p i
  proof -
    have cc: "compact (closure (?U n p))" "closure (?U n p) \<subseteq> G p"
      using ito_lsde_exhaust_closure_subset[OF op[OF p]] by blast+
    obtain K where K: "K-lipschitz_on (closure (?U n p)) (b p)"
      "K-lipschitz_on (closure (?U n p)) (\<sigma> p i)"
      using lc[OF p] cc unfolding ito_lsde_coeffs_def by blast
    have UG: "?U n p \<subseteq> G p" using cc(2) closure_subset by blast
    have "K-lipschitz_on (?U n p) (b p)" "K-lipschitz_on (?U n p) (\<sigma> p i)"
      by (rule lipschitz_on_subset[OF K(1) closure_subset],
          rule lipschitz_on_subset[OF K(2) closure_subset])
    moreover have "K-lipschitz_on (?U n p) (b p) = K-lipschitz_on (?U n p) (?b0 p)"
      by (rule lipschitz_on_cong; use UG in force)
    moreover have "K-lipschitz_on (?U n p) (\<sigma> p i) = K-lipschitz_on (?U n p) (?s0 p i)"
      by (rule lipschitz_on_cong; use UG in force)
    ultimately have l: "K-lipschitz_on (?U n p) (?b0 p)"
      "K-lipschitz_on (?U n p) (?s0 p i)" by simp_all
    note c = ito_lsde_param_cut_md[OF open_ito_lsde_exhaust l]
    show "(?L0 n p i)-lipschitz_on (param_dense \<inter> ?U n p) (?b0 p)"
      "(?L0 n p i)-lipschitz_on (param_dense \<inter> ?U n p) (?s0 p i)"
      "(?C n p i)-lipschitz_on UNIV (?B n p i)"
      "(?C n p i)-lipschitz_on UNIV (?S n p i)"
      by (rule c(1), rule c(2), rule c(3), rule c(4))
    show "?B n p i x = b p x" "?S n p i x = \<sigma> p i x" if x: "x \<in> ?U n p" for x
      using c(5,6)[OF x] subsetD[OF UG x] by simp_all
  qed
  have Um: "{(p, x). p \<in> space P \<and> x \<in> ?U n p} \<in> sets ?PB" for n
    by (rule ito_lsde_param_exhaust_measurable[OF coeffs[of ?i]])
  have Bm: "(\<lambda>(p, x). ?B n p ?i x) \<in> borel_measurable ?PB" for n
    by (rule ito_lsde_param_cut_md_measurable[OF Um b0m s0m b0m cut(1)])
  have Sm: "(\<lambda>(p, x). ?S n p i x) \<in> borel_measurable ?PB" for n i
    by (rule ito_lsde_param_cut_md_measurable[OF Um b0m s0m s0m cut(2)])
  let ?L = "\<lambda>n p. \<Sum>i\<in>UNIV. ?C n p i"
  have L: "(?C n p i) \<le> ?L n p" if p: "p \<in> space P" for n p i
  proof (rule member_le_sum)
    show "finite (UNIV :: 'i set)" "i \<in> (UNIV :: 'i set)" by simp_all
    fix j assume "j \<in> (UNIV :: 'i set) - {i}"
    have "(?C n p j)-lipschitz_on UNIV (?S n p j)" using cut(4)[OF p] .
    then show "0 \<le> ?C n p j" by (rule lipschitz_on_nonneg)
  qed
  show thesis
  proof (rule that[of "\<lambda>n p. ?B n p ?i" ?S ?L, OF Bm Sm])
    fix n p assume p: "p \<in> space P"
    show "(?L n p)-lipschitz_on UNIV (?B n p ?i) \<and>
        (\<forall>i. (?L n p)-lipschitz_on UNIV (?S n p i))"
      by (intro conjI allI lipschitz_on_le[OF cut(3)[OF p] L[OF p]]
        lipschitz_on_le[OF cut(4)[OF p] L[OF p]])
  next
    fix n p x assume p: "p \<in> space P" and x: "x \<in> ?U n p"
    show "?B n p ?i x = b p x \<and> (\<forall>i. ?S n p i x = \<sigma> p i x)"
      by (intro conjI allI cut(5,6)[OF p x])
  qed
qed


text \<open>Jointly stopping exits from the compact exhaustion of a parametric family of open
  domains. The exit is certified by a scalar score on rational times, so no continuity of
  the stage paths is needed for measurability; on every continuous path it is the actual
  exit time.\<close>

lemma ito_lsde_param_exhaust_exits_md:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
    and V :: "nat \<Rightarrow> 'p \<times> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes op: "\<And>p. p \<in> space P \<Longrightarrow> open (G p)"
    and Gm: "{(p, x). p \<in> space P \<and> x \<in> G p} \<in> sets (P \<Otimes>\<^sub>M borel)"
    and dm: "(\<lambda>(p, x). infdist x (- G p)) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and Vp: "\<And>n. ito_param_progressive (P \<Otimes>\<^sub>M borel) (V n)"
  obtains \<tau> where
    "\<And>n t. 0 \<le> t \<Longrightarrow>
      Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M F t) (\<lambda>(z, w). \<tau> n z w \<le> ennreal t)"
    "\<And>n p x w. p \<in> space P \<Longrightarrow> continuous_on {0..} (\<lambda>t. V n (p, x) t w) \<Longrightarrow>
      \<tau> n (p, x) w = ito_exit_time (V n (p, x)) (ito_lsde_exhaust (G p) n) w"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  let ?U = "\<lambda>n p. ito_lsde_exhaust (G p) n"
  have Gp: "Measurable.pred ?PB (\<lambda>z. snd z \<in> G (fst z))"
  proof -
    have "{z \<in> space ?PB. snd z \<in> G (fst z)} = {(p, x). p \<in> space P \<and> x \<in> G p}"
      by (auto simp: space_pair_measure)
    then show ?thesis using Gm by (simp add: pred_def)
  qed
  have pr: "(\<lambda>zy. (fst (fst zy), snd zy)) \<in> ?PB \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M ?PB" by measurable
  let ?isU = "\<lambda>p. 0 \<in> G p \<and> infdist 0 (- G p) = 0"
  define score where "score n p y = min (real n - norm y)
    (if ?isU p then 1 else infdist y (- G p) - inverse (real (Suc n)))" for n p y
  let ?H = "\<lambda>n z s w. score n (fst z) (V n z s w)"
  let ?cert = "\<lambda>n z s w. time_certified (\<lambda>r. ?H n z r w) s"
  let ?ext = "\<lambda>n z s w. time_ext (\<lambda>r. ?H n z r w) s"
  define \<tau> where "\<tau> n z w = regular_hitting_time (\<lambda>s. ?cert n z s w) (\<lambda>s. ?ext n z s w)" for n z w
  have scoreU: "score n p y \<le> 0 \<longleftrightarrow> y \<notin> ?U n p" if "p \<in> space P" for n p y
    using open_UNIV_iff_infdist_zero[OF op[OF that]]
    by (auto simp: score_def ito_lsde_exhaust_def min_le_iff_disj not_less)
  have scorec: "continuous_on UNIV (score n p)" for n p
    unfolding score_def by (cases "?isU p") (auto intro!: continuous_intros continuous_on_infdist)
  have isUm: "Measurable.pred P ?isU"
  proof -
    have sec: "(\<lambda>p. (p, 0)) \<in> P \<rightarrow>\<^sub>M ?PB" by measurable
    have "Measurable.pred P (\<lambda>p. (\<lambda>z. snd z \<in> G (fst z)) (p, 0))"
      by (rule measurable_compose[OF sec Gp])
    moreover have "(\<lambda>p. (\<lambda>(p, x). infdist x (- G p)) (p, 0)) \<in> borel_measurable P"
      by (rule measurable_compose[OF sec dm])
    ultimately show ?thesis by simp
  qed
  have scorem: "(\<lambda>(z, y). score n (fst z) y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)" for n
  proof -
    have [measurable]: "(\<lambda>zy. infdist (snd zy) (- G (fst (fst zy)))) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel)"
      using measurable_compose[OF pr dm] by (simp add: case_prod_unfold)
    have [measurable]: "Measurable.pred (?PB \<Otimes>\<^sub>M borel) (\<lambda>zy. ?isU (fst (fst zy)))"
      using isUm by measurable
    show ?thesis unfolding score_def case_prod_unfold by measurable
  qed
  have Hp: "ito_param_progressive ?PB (?H n)" for n
    by (rule ito_param_compose_progressive[OF Vp scorem])
  have Hm: "(\<lambda>(z, s, w). ?H n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    if "0 \<le> t" for n t using Hp[of n] that unfolding ito_param_progressive_def by blast
  show thesis
  proof (rule that[of \<tau>])
    fix n :: nat and t :: real assume t: "0 \<le> t"
    show "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau> n z w \<le> ennreal t)"
      unfolding \<tau>_def
    proof (rule A.regular_hitting_time_stopping[where g = "\<lambda>_ y. y" and V = "?ext n" and N = "?cert n"])
      show "(\<lambda>(z, s, w). ?ext n z s w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
        by (rule time_ext_param_measurable[OF Hm[OF t]])
      show "Measurable.pred (?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t) (\<lambda>(z, s, w). ?cert n z s w)"
        by (rule time_certified_param_measurable[OF Hm[OF t]])
      show "(\<lambda>(z, y). y) \<in> borel_measurable (?PB \<Otimes>\<^sub>M borel :: (('p \<times> 'v) \<times> real) measure)" by measurable
      show "?cert n z s w" if "?cert n z u w" "0 \<le> s" "s \<le> u" for z w u s
        by (rule time_certified_down[OF that])
      show "continuous_on {0..u} (\<lambda>s. ?ext n z s w)" if "?cert n z u w" for z w u
        by (rule time_ext_cert(1)[OF that])
      show "0 \<le> t" by (rule t)
    qed
  next
    fix n p x w assume p: "p \<in> space P" and c0: "continuous_on {0..} (\<lambda>t. V n (p, x) t w)"
    let ?z = "(p, x)"
    have c: "continuous_on {0..u} (\<lambda>s. score n p (V n ?z s w))" if "0 \<le> u" for u
      by (rule continuous_on_compose2[OF scorec continuous_on_subset[OF c0]]) auto
    have cert: "?cert n ?z u w" if "0 \<le> u" for u
      by (rule time_certified_of_continuous(1)[OF that c[OF that]]) simp
    have ext: "?ext n ?z s w = score n p (V n ?z s w)" if "0 \<le> s" for s
      by (rule time_certified_of_continuous(2)[OF that c[OF that] _ that order_refl]) simp
    have hitset: "{s. 0 \<le> s \<and> ?ext n ?z s w \<le> 0} = {s. 0 \<le> s \<and> V n ?z s w \<notin> ?U n p}"
      by (auto simp: ext[unfolded fst_conv] scoreU[OF p])
    have "\<tau> n ?z w = (\<Sqinter>s\<in>{s. 0 \<le> s \<and> ?ext n ?z s w \<le> 0}. ennreal s)"
      unfolding \<tau>_def by (rule regular_hitting_time_all[OF cert])
    also have "\<dots> = ito_exit_time (V n ?z) (?U n p) w" unfolding hitset ito_exit_time_INF ..
    finally show "\<tau> n ?z w = ito_exit_time (V n ?z) (?U n p) w" .
  qed
qed

end

context relative_multi_brownian
begin

lemma ito_lsde_param_multi_stages_md:
  fixes P :: "'p measure"
    and bh :: "nat \<Rightarrow> 'p \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v"
    and sh :: "nat \<Rightarrow> 'p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and L :: "nat \<Rightarrow> 'p \<Rightarrow> real"
  assumes bm: "\<And>n. (\<lambda>(p, x). bh n p x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and sm: "\<And>n i. (\<lambda>(p, x). sh n p i x) \<in> borel_measurable (P \<Otimes>\<^sub>M borel)"
    and lip: "\<And>n p. p \<in> space P \<Longrightarrow>
      (L n p)-lipschitz_on UNIV (bh n p) \<and>
      (\<forall>i. (L n p)-lipschitz_on UNIV (sh n p i))"
  obtains V where
    "\<And>n. multi_param_progressive (P \<Otimes>\<^sub>M (borel :: 'v measure)) (V n)"
    "\<And>n z. z \<in> space (P \<Otimes>\<^sub>M (borel :: 'v measure)) \<Longrightarrow>
      AE w in M. continuous_on {0..} (\<lambda>t. V n z t w)"
    "\<And>n z. z \<in> space (P \<Otimes>\<^sub>M (borel :: 'v measure)) \<Longrightarrow>
      ito_strong_solution_md M (ito_augment M F) X (\<lambda>_ t _. t)
        (\<lambda>_. snd z) (\<lambda>_. bh n (fst z)) (\<lambda>i _. sh n (fst z) i) (V n z)"
    "\<And>n z w. z \<in> space (P \<Otimes>\<^sub>M (borel :: 'v measure)) \<Longrightarrow>
      V n z 0 w = snd z"
proof -
  let ?Q = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  let ?A = "ito_augment M F"
  let ?x = "\<lambda>z (_::'a). snd z"
  have pr: "(\<lambda>zy. (fst (fst zy), snd zy)) \<in> ?Q \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M ?Q"
    by measurable
  have bsp: "fst z \<in> space P" if "z \<in> space ?Q" for z
    using that by (cases z) (simp add: space_pair_measure)
  have bm': "(\<lambda>(z, y). bh n (fst z) y) \<in> borel_measurable (?Q \<Otimes>\<^sub>M borel)" for n
    using measurable_compose[OF pr bm[of n]] by (simp add: case_prod_unfold)
  have sm': "(\<lambda>(z, y). sh n (fst z) i y) \<in> borel_measurable (?Q \<Otimes>\<^sub>M borel)" for n i
    using measurable_compose[OF pr sm[of n i]] by (simp add: case_prod_unfold)
  have lip': "(L n (fst z))-lipschitz_on UNIV (bh n (fst z)) \<and>
      (\<forall>i. (L n (fst z))-lipschitz_on UNIV (sh n (fst z) i))"
    if z: "z \<in> space ?Q" for n z
    by (rule lip[OF bsp[OF z]])
  have xm: "(\<lambda>(z, w). ?x z w) \<in> borel_measurable (?Q \<Otimes>\<^sub>M ?A 0)"
    by measurable
  have x2: "integrable M (\<lambda>w. (norm (?x z w))\<^sup>2)"
    if "z \<in> space ?Q" for z :: "'p \<times> 'v"
    by simp
  let ?good = "\<lambda>n Y. multi_param_progressive ?Q Y \<and>
    (\<forall>z\<in>space ?Q.
      (AE w in M. continuous_on {0..} (\<lambda>t. Y z t w)) \<and>
      ito_strong_solution_md M ?A X (\<lambda>_ t _. t)
        (?x z) (\<lambda>_. bh n (fst z)) (\<lambda>i _. sh n (fst z) i) (Y z) \<and>
      (\<forall>w. Y z 0 w = snd z))"
  have ex: "\<forall>n. \<exists>Y. ?good n Y"
  proof
    fix n :: nat
    show "\<exists>Y. ?good n Y"
      by (rule ito_lipschitz_solution_param_multi_md[where P="?Q" and L="\<lambda>z. L n (fst z)"
            and b="\<lambda>z. bh n (fst z)" and \<sigma>="\<lambda>z i. sh n (fst z) i" and \<xi>="?x",
            OF lip' bm' sm' xm x2]) blast+
  qed
  from choice[OF ex] obtain V where V: "\<forall>n. ?good n (V n)" by blast
  show thesis
  proof (rule that[of V])
    show "multi_param_progressive ?Q (V n)" for n using V by blast
    fix n z assume z: "z \<in> space ?Q"
    show "AE w in M. continuous_on {0..} (\<lambda>t. V n z t w)"
      using V z by blast
  next
    fix n z assume z: "z \<in> space ?Q"
    show "ito_strong_solution_md M ?A X (\<lambda>_ t _. t)
        (?x z) (\<lambda>_. bh n (fst z)) (\<lambda>i _. sh n (fst z) i) (V n z)"
      using V z by blast
  next
    fix n z w assume z: "z \<in> space ?Q"
    show "V n z 0 w = snd z" using V z by blast
  qed
qed

text \<open>Parametric local vector flows driven by all components. The solution property is for
  each fixed parameter and initial value; joint progressivity and the joint stopping property
  hold on the entire parameter product.\<close>

definition ito_lsde_param_flow_multi_md ::
  "'p measure \<Rightarrow> ('p \<Rightarrow> 'v::euclidean_space set) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta> \<longleftrightarrow>
    multi_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z)) \<and>
    (\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M F t)) \<and>
    (\<forall>p x. x \<notin> G p \<longrightarrow> (\<forall>t w. \<Phi> p x t w = x) \<and> (\<forall>w. \<zeta> p x w = 0)) \<and>
    (\<forall>p\<in>space P. \<forall>x\<in>G p. \<exists>Y Z. ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
      (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)))"

theorem ito_lsde_param_flow_multi_md_exists:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
    and b :: "'p \<Rightarrow> 'v \<Rightarrow> 'v" and \<sigma> :: "'p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes coeffs: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta>"
proof -
  let ?i = "undefined :: 'i"
  let ?A = "ito_augment M F"
  interpret B: relative_brownian_motion "W ?i" F by (rule component)
  interpret A: filtered_probability_space M ?A by (rule ito_augment_filtered_probability_space)
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  let ?Gs = "{(p, x). p \<in> space P \<and> x \<in> G p}"
  have op: "\<And>p. p \<in> space P \<Longrightarrow> open (G p)"
    and Gm: "?Gs \<in> sets ?PB" and dm: "(\<lambda>(p, x). infdist x (- G p)) \<in> borel_measurable ?PB"
    using coeffs[of ?i] unfolding B.ito_lsde_param_coeffs_def by blast+
  have Gp: "Measurable.pred ?PB (\<lambda>z. snd z \<in> G (fst z))"
  proof -
    have "{z \<in> space ?PB. snd z \<in> G (fst z)} = ?Gs" by (auto simp: space_pair_measure)
    then show ?thesis using Gm by (simp add: pred_def)
  qed
  obtain bh sh L where bhm: "\<And>n. (\<lambda>(p, x). bh n p x) \<in> borel_measurable ?PB"
    and shm: "\<And>n i. (\<lambda>(p, x). sh n p i x) \<in> borel_measurable ?PB"
    and lip: "\<And>n p. p \<in> space P \<Longrightarrow>
      (L n p)-lipschitz_on UNIV (bh n p) \<and> (\<forall>i. (L n p)-lipschitz_on UNIV (sh n p i))"
    and agree: "\<And>n p x. p \<in> space P \<Longrightarrow> x \<in> ito_lsde_exhaust (G p) n \<Longrightarrow>
      bh n p x = b p x \<and> (\<forall>i. sh n p i x = \<sigma> p i x)"
    by (rule B.ito_lsde_param_multi_cutoffs_md[where \<sigma> = \<sigma>, OF coeffs]) blast
  obtain V where Vp: "\<And>n. multi_param_progressive ?PB (V n)"
    and Vc: "\<And>n z. z \<in> space ?PB \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. V n z t w)"
    and Vsol: "\<And>n z. z \<in> space ?PB \<Longrightarrow> ito_strong_solution_md M ?A X (\<lambda>_ t _. t)
      (\<lambda>_. snd z) (\<lambda>_. bh n (fst z)) (\<lambda>i _. sh n (fst z) i) (V n z)"
    and V0: "\<And>n z w. z \<in> space ?PB \<Longrightarrow> V n z 0 w = snd z"
    by (rule ito_lsde_param_multi_stages_md[where bh = bh and sh = sh and L = L, OF bhm shm lip])
      (assumption, rule that, assumption+)
  obtain \<tau> where \<tau>m: "\<And>n t. 0 \<le> t \<Longrightarrow> Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau> n z w \<le> ennreal t)"
    and \<tau>e: "\<And>n p x w. p \<in> space P \<Longrightarrow> continuous_on {0..} (\<lambda>t. V n (p, x) t w) \<Longrightarrow>
      \<tau> n (p, x) w = ito_exit_time (V n (p, x)) (ito_lsde_exhaust (G p) n) w"
    by (rule B.ito_lsde_param_exhaust_exits_md[where V = V, OF op Gm dm Vp, unfolded source])
      (assumption, rule that, assumption+)

  let ?\<xi> = "\<lambda>z (_::'a). snd z"
  let ?glue = "\<lambda>z. ito_lsde_glue (\<lambda>n. V n z) (\<lambda>n. \<tau> n z) (?\<xi> z)"
  define \<Phi> where "\<Phi> p x t w = (if x \<in> G p then ?glue (p, x) t w else x)" for p x t w
  define \<zeta> where "\<zeta> p x w = (if x \<in> G p then (\<Squnion>n. \<tau> n (p, x) w) else 0)" for p x w
  have \<Phi>p: "multi_param_progressive ?PB (\<lambda>z. \<Phi> (fst z) (snd z))"
    unfolding B.ito_param_progressive_def source
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    let ?R = "?PB \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t"
    have Vm: "(\<lambda>(z, s, w). V n z s w) \<in> borel_measurable ?R" for n
      using Vp[of n] t unfolding B.ito_param_progressive_def source by blast
    have glue: "(\<lambda>(z, s, w). ?glue z s w) \<in> borel_measurable ?R"
    proof (rule ito_lsde_glue_param_measurable[OF Vm _ _ t])
      fix n r assume r: "0 \<le> r" "r \<le> t"
      show "Measurable.pred (?PB \<Otimes>\<^sub>M ?A t) (\<lambda>(z, w). \<tau> n z w \<le> ennreal r)"
        by (rule B.ito_augment_pair_mono[unfolded source, OF r \<tau>m[OF r(1)]])
    next
      show "(\<lambda>(z, w). ?\<xi> z w) \<in> borel_measurable (?PB \<Otimes>\<^sub>M ?A t)" by measurable
    qed
    have inG: "Measurable.pred ?R (\<lambda>v. snd (fst v) \<in> G (fst (fst v)))"
      by (rule measurable_compose[OF measurable_fst Gp])
    have xm: "(\<lambda>v. snd (fst v)) \<in> borel_measurable ?R"
      by (rule measurable_compose[OF measurable_fst measurable_snd])
    show "(\<lambda>(z, s, w). \<Phi> (fst z) (snd z) s w) \<in> borel_measurable ?R"
      using inG xm glue unfolding \<Phi>_def case_prod_unfold prod.collapse by measurable
  qed
  have \<zeta>le: "{((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in> sets (?PB \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    let ?R = "?PB \<Otimes>\<^sub>M ?A t"
    have all: "Measurable.pred ?R (\<lambda>v. \<forall>n. \<tau> n (fst v) (snd v) \<le> ennreal t)"
      by (rule pred_intros_countable(1)) (use \<tau>m[OF t] in \<open>simp add: case_prod_unfold\<close>)
    have inG: "Measurable.pred ?R (\<lambda>v. snd (fst v) \<in> G (fst (fst v)))"
      by (rule measurable_compose[OF measurable_fst Gp])
    have "Measurable.pred ?R (\<lambda>v. snd (fst v) \<in> G (fst (fst v)) \<longrightarrow> (\<forall>n. \<tau> n (fst v) (snd v) \<le> ennreal t))"
      using all inG by measurable
    then have "Measurable.pred ?R (\<lambda>v. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t)"
      by (simp add: \<zeta>_def SUP_le_iff)
    moreover have "{v \<in> space ?R. \<zeta> (fst (fst v)) (snd (fst v)) (snd v) \<le> ennreal t} =
        {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t}"
      by (auto simp: space_pair_measure B.space_F)
    ultimately show ?thesis by (simp add: pred_def)
  qed

  \<comment> \<open>Only the fixed-start comparison uses versions with everywhere continuous paths.\<close>
  have perp: "\<exists>Y Z. ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
      (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w))"
    if p: "p \<in> space P" and x: "x \<in> G p" for p x
  proof -
    let ?z = "(p, x)"
    have z: "?z \<in> space ?PB" using p by (simp add: space_pair_measure)
    have start: "(\<lambda>w. x) \<in> borel_measurable (?A 0)" by simp
    have ad_start: "adapted ?A (\<lambda>t w. x) borel" unfolding adapted_def adapted_on_def by simp
    let ?patched = "\<lambda>n U. adapted ?A U borel \<and> (AE w in M. \<forall>t. U t w = V n ?z t w) \<and>
      (\<forall>w. continuous_on {0..} (\<lambda>t. U t w) \<and> U 0 w = x)"
    have "\<exists>U. ?patched n U" for n
    proof (rule ito_augment_modification[OF B.ito_param_progressive_section(2)[OF Vp[of n] z, unfolded source] ad_start Vc[OF z, of n]])
      fix U assume ad: "adapted ?A U borel" and ae: "AE w in M. \<forall>t. U t w = V n ?z t w"
        and patch: "\<And>w. (continuous_on {0..} (\<lambda>t. V n ?z t w) \<and> (\<forall>t. U t w = V n ?z t w)) \<or> (\<forall>t. U t w = x)"
      have "continuous_on {0..} (\<lambda>t. U t w) \<and> U 0 w = x" for w
      proof -
        consider (stage) "continuous_on {0..} (\<lambda>t. V n ?z t w)" "(\<lambda>t. U t w) = (\<lambda>t. V n ?z t w)"
          | (initial) "(\<lambda>t. U t w) = (\<lambda>_. x)"
          using patch[of w] by auto
        then show ?thesis
        proof cases
          case stage
          have c: "continuous_on {0..} (\<lambda>t. U t w)"
            using arg_cong[OF stage(2), where f="continuous_on {0..}"] stage(1) by simp
          show ?thesis using c fun_cong[OF stage(2), of 0] V0[OF z, of n w] by simp
        next
          case initial
          have c: "continuous_on {0..} (\<lambda>t. U t w)"
            using arg_cong[OF initial, where f="continuous_on {0..}"] by simp
          show ?thesis using c fun_cong[OF initial, of 0] by simp
        qed
      qed
      then show ?thesis using ad ae by blast
    qed
    then have "\<forall>n. \<exists>U. ?patched n U" by blast
    from choice[OF this] obtain U where Uad: "\<And>n. adapted ?A (U n) borel"
      and Ueq: "\<And>n. AE w in M. \<forall>t. U n t w = V n ?z t w"
      and Uc: "\<And>n w. continuous_on {0..} (\<lambda>t. U n t w)" and U0: "\<And>n w. U n 0 w = x"
      by blast
    have Usol: "ito_strong_solution_md M ?A X (\<lambda>_ t _. t) (\<lambda>_. x)
      (\<lambda>_. bh n p) (\<lambda>i _. sh n p i) (U n)" for n
    proof -
      have "AE w in M. \<forall>t\<ge>0. V n ?z t w = U n t w" using Ueq[of n] by eventually_elim auto
      from ito_strong_solution_md_AE_cong[OF Vsol[OF z, of n] Uad this] show ?thesis by simp
    qed
    have K: "compact {x}" "{x} \<subseteq> G p" "\<And>w. (\<lambda>_. x) w \<in> {x}" using x by simp_all
    have liph: "\<exists>L. L-lipschitz_on UNIV (bh n p) \<and> (\<forall>i. L-lipschitz_on UNIV (sh n p i))" for n
      using lip[OF p, of n] by blast
    have agreeh: "bh n p y = b p y \<and> (\<forall>i. sh n p i y = \<sigma> p i y)"
      if "y \<in> ito_lsde_exhaust (G p) n" for n y
      by (rule agree[OF p that])
    let ?exit = "ito_lsde_tau (G p) U"
    obtain N Y Z where N: "N \<in> null_sets M"
      and Y: "Y = (\<lambda>t w. if w \<in> space M - N then ito_lsde_glue U ?exit (\<lambda>_. x) t w else x)"
      and Z: "Z = (\<lambda>w. if w \<in> space M - N then (\<Squnion>n. ?exit n w) else \<infinity>)"
      and props: "ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z"
      by (rule ito_lsde_exists_multi_of_seq[where bh = "\<lambda>n. bh n p" and sh = "\<lambda>i n. sh n p i" and Yn = U
            and \<sigma> = "\<sigma> p", OF op[OF p] start K liph agreeh Usol Uad Uc U0])
        (assumption, rule that, assumption+, unfold ito_lsde_props_multi_md_def, blast)
    have eq: "AE w in M. \<forall>n t. U n t w = V n ?z t w"
      unfolding AE_all_countable using Ueq by blast
    have "AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
      using eq AE_not_in[OF N] AE_space
    proof eventually_elim
      fix w assume eq: "\<forall>n t. U n t w = V n ?z t w" and w: "w \<notin> N" "w \<in> space M"
      have exit: "\<tau> n ?z w = ?exit n w" for n
      proof -
        have Vfun: "(\<lambda>t. V n ?z t w) = (\<lambda>t. U n t w)" using eq by simp
        have c: "continuous_on {0..} (\<lambda>t. V n ?z t w)" unfolding Vfun by (rule Uc)
        have "\<tau> n ?z w = ito_exit_time (V n ?z) (ito_lsde_exhaust (G p) n) w"
          by (rule \<tau>e[OF p c])
        also have "\<dots> = ito_exit_time (U n) (ito_lsde_exhaust (G p) n) w"
          unfolding ito_exit_time_INF using eq by simp
        finally show ?thesis by (simp add: ito_lsde_tau_def)
      qed
      have seq: "(\<lambda>n. V n ?z (ito_stop (\<tau> n ?z) t w) w) = (\<lambda>n. U n (ito_stop (?exit n) t w) w)" for t
        by (intro ext) (simp add: ito_stop_def exit eq)
      show "\<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w)"
        by (simp add: \<zeta>_def \<Phi>_def Y Z w x exit ito_lsde_glue_def seq)
    qed
    then show ?thesis using props by blast
  qed
  show thesis
  proof (rule that)
    show "ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta>"
      unfolding ito_lsde_param_flow_multi_md_def
    proof (intro conjI \<Phi>p)
      show "\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in> sets (?PB \<Otimes>\<^sub>M ?A t)"
        by (intro allI impI \<zeta>le)
      show "\<forall>p x. x \<notin> G p \<longrightarrow> (\<forall>t w. \<Phi> p x t w = x) \<and> (\<forall>w. \<zeta> p x w = 0)"
        by (simp add: \<Phi>_def \<zeta>_def)
      show "\<forall>p\<in>space P. \<forall>x\<in>G p. \<exists>Y Z. ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
        (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w))"
        by (intro ballI perp)
    qed
  qed
qed

text \<open>Transfer from the augmented joint natural filtration to the augmentation of F.\<close>

lemma multi_past_augment_sets_subset:
  "sets (ito_augment M multi_past t) \<subseteq> sets (ito_augment M F t)"
proof -
  interpret N: relative_multi_brownian M multi_past W by (rule relative_multi_brownian_multi_past)
  show ?thesis unfolding sets_ito_augment N.sets_ito_augment
    by (rule sigma_sets_mono') (use multi_past_sets_subset in blast)
qed

lemma multi_past_augment_ident: "(\<lambda>w. w) \<in> ito_augment M F t \<rightarrow>\<^sub>M ito_augment M multi_past t"
proof -
  have "subalgebra (ito_augment M F t) (ito_augment M multi_past t)"
    unfolding subalgebra_def using multi_past_augment_sets_subset by simp
  then show ?thesis by (rule measurable_from_subalg) simp
qed

lemma multi_past_pair_transfer:
  assumes "f \<in> Q \<Otimes>\<^sub>M ito_augment M multi_past t \<rightarrow>\<^sub>M N"
  shows "f \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M N"
proof -
  have "(\<lambda>z. (fst z, snd z)) \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M multi_past t"
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd multi_past_augment_ident])
  from measurable_compose[OF this assms] show ?thesis by simp
qed

lemma multi_past_pair3_transfer:
  assumes "f \<in> Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M multi_past t \<rightarrow>\<^sub>M N"
  shows "f \<in> Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M N"
proof -
  have "(\<lambda>z. (fst z, fst (snd z), snd (snd z))) \<in>
      Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M R \<Otimes>\<^sub>M ito_augment M multi_past t"
    by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd measurable_fst]
        measurable_compose[OF measurable_compose[OF measurable_snd measurable_snd] multi_past_augment_ident])
  from measurable_compose[OF this assms] show ?thesis by simp
qed

lemma multi_past_pair_sets_transfer:
  assumes S: "S \<in> sets (Q \<Otimes>\<^sub>M ito_augment M multi_past t)"
  shows "S \<in> sets (Q \<Otimes>\<^sub>M ito_augment M F t)"
proof -
  have "(\<lambda>z. z) \<in> Q \<Otimes>\<^sub>M ito_augment M F t \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M ito_augment M multi_past t"
    by (rule multi_past_pair_transfer[OF measurable_ident_sets[OF refl]])
  from measurable_sets[OF this S]
  have "S \<inter> space (Q \<Otimes>\<^sub>M ito_augment M F t) \<in> sets (Q \<Otimes>\<^sub>M ito_augment M F t)" by simp
  moreover have "S \<subseteq> space (Q \<Otimes>\<^sub>M ito_augment M F t)"
    using sets.sets_into_space[OF S] by (simp add: space_pair_measure)
  ultimately show ?thesis by (simp add: Int_absorb2)
qed

text \<open>One pair of processes satisfies the ambient flow contract while retaining joint
  progressivity and the joint stopping property in the augmented joint natural filtration.\<close>

theorem ito_lsde_param_flow_multi_md_exists_natural:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
    and b :: "'p \<Rightarrow> 'v \<Rightarrow> 'v" and \<sigma> :: "'p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes coeffs: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta>"
    and "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) multi_past
      (P \<Otimes>\<^sub>M borel) (\<lambda>z. \<Phi> (fst z) (snd z))"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M multi_past t)"
proof -
  let ?PB = "P \<Otimes>\<^sub>M (borel :: 'v measure)"
  let ?i = "undefined::'i"
  interpret N: relative_multi_brownian M multi_past W by (rule relative_multi_brownian_multi_past)
  interpret B: relative_brownian_motion "W ?i" F by (rule component)
  interpret NB: relative_brownian_motion "W ?i" multi_past by (rule N.component)
  obtain \<Phi> \<zeta> where flow: "N.ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta>"
    by (rule N.ito_lsde_param_flow_multi_md_exists[where \<sigma> = \<sigma>, OF coeffs]) blast
  have prog: "NB.ito_param_progressive ?PB (\<lambda>z. \<Phi> (fst z) (snd z))"
    and st: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
      sets (?PB \<Otimes>\<^sub>M ito_augment M multi_past t)"
    using flow unfolding N.ito_lsde_param_flow_multi_md_def by blast+
  have sub: "\<And>t. 0 \<le> t \<Longrightarrow> sets (multi_past t) \<subseteq> sets (F t)"
    by (rule multi_past_sets_subset)
  have Fm: "relative_multi_brownian M F W"
    by (rule relative_multi_brownian_axioms)
  show thesis
  proof (rule that[OF _ prog st])
    show "ito_lsde_param_flow_multi_md P G b \<sigma> \<Phi> \<zeta>"
      unfolding ito_lsde_param_flow_multi_md_def
    proof (intro conjI)
      show "multi_param_progressive ?PB (\<lambda>z. \<Phi> (fst z) (snd z))"
        using prog unfolding B.ito_param_progressive_def NB.ito_param_progressive_def source
        by (blast intro: multi_past_pair3_transfer)
      show "\<forall>t\<ge>0. {((p, x), w). p \<in> space P \<and> w \<in> space M \<and> \<zeta> p x w \<le> ennreal t} \<in>
          sets (?PB \<Otimes>\<^sub>M ito_augment M F t)"
        by (intro allI impI multi_past_pair_sets_transfer st)
      show "\<forall>p x. x \<notin> G p \<longrightarrow> (\<forall>t w. \<Phi> p x t w = x) \<and> (\<forall>w. \<zeta> p x w = 0)"
        using flow unfolding N.ito_lsde_param_flow_multi_md_def by blast
      show "\<forall>p\<in>space P. \<forall>x\<in>G p. \<exists>Y Z. ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. x) Y Z \<and>
        (AE w in M. \<zeta> p x w = Z w \<and> (\<forall>t\<ge>0. \<Phi> p x t w = Y t w))"
        using flow unfolding N.ito_lsde_param_flow_multi_md_def
        by (blast intro: transfer_lsde_props_multi_md[OF relative_multi_brownian_multi_past Fm sub])
    qed
  qed
qed

end

end
