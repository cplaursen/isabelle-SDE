theory Ito_Elementary
  imports Ito_Energy
begin

section \<open>Elementary predictable integrals\<close>

text \<open>The raw finite sum below explicitly takes its driver X. It uses a
  finite list of interval/coefficient triples (a,b,xi), and clips the driver
  increments at the evaluation time t. It does not assert that the intervals
  form a partition, that t is nonnegative, or that coefficients are predictable
  or integrable. The results below impose these conditions separately.\<close>

definition ito_elementary_sum ::
  "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
   (real \<times> real \<times> ('a \<Rightarrow> real)) list \<Rightarrow>
   real \<Rightarrow> 'a \<Rightarrow> real"
where
  "ito_elementary_sum X steps t w =
    sum_list (map (\<lambda>(a,b,xi). xi w * (X (min t b) w - X (min t a) w)) steps)"

lemma ito_elementary_sum_empty [simp]:
  "ito_elementary_sum X [] t w = 0"
  by (simp add: ito_elementary_sum_def)

subsection \<open>Strict grids and evaluation\<close>

text \<open>A grid lists the successive right endpoints; the initial endpoint is
  supplied separately. Coefficients are indexed by the right endpoint, but
  their information is tested at the left endpoint.\<close>

fun ito_partition :: "real \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> bool" where
  "ito_partition a T [] = (a = T)"
| "ito_partition a T (b # bs) = (a < b \<and> ito_partition b T bs)"

fun ito_on_cells :: "(real \<Rightarrow> real \<Rightarrow> bool) \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> bool" where
  "ito_on_cells P a [] = True"
| "ito_on_cells P a (b # bs) = (P a b \<and> ito_on_cells P b bs)"

fun ito_steps where
  "ito_steps a [] C = []"
| "ito_steps a (b # bs) C = (a,b,C b) # ito_steps b bs C"

abbreviation ito_grid_sum where
  "ito_grid_sum X a bs C \<equiv> ito_elementary_sum X (ito_steps a bs C)"

lemma ito_grid_sum_Cons [simp]:
  "ito_grid_sum X a (b#bs) C t w = C b w * (X (min t b) w - X (min t a) w) +
     ito_grid_sum X b bs C t w"
  by (simp add: ito_elementary_sum_def)

declare ito_steps.simps(2)[simp del]

fun ito_step :: "real \<Rightarrow> real list \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_step a [] C t w = 0"
| "ito_step a (b#bs) C t w = (if t \<in> {a<..b} then C b w else 0) + ito_step b bs C t w"

lemma ito_partition_bounds:
  "ito_partition a T bs \<Longrightarrow> a \<le> T \<and> (\<forall>b\<in>set bs. a < b \<and> b \<le> T)"
  by (induction bs arbitrary: a) (auto intro: less_imp_le less_le_trans less_trans)

lemma ito_partition_order:
  "ito_partition a T bs \<Longrightarrow> sorted bs \<and> distinct bs"
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have gr: "ito_partition b T bs" by simp
  show ?case using Cons.IH[OF gr] ito_partition_bounds[OF gr] by (auto simp: less_imp_le)
qed simp

lemma ito_partition_zero [simp]: "ito_partition a a bs \<longleftrightarrow> bs = []"
  by (cases bs) (auto dest: ito_partition_bounds)

lemma ito_step_outside:
  "ito_partition a T bs \<Longrightarrow> t \<notin> {a<..T} \<Longrightarrow> ito_step a bs C t w = 0"
  by (induction bs arbitrary: a) (auto dest: ito_partition_bounds)

lemma ito_grid_sum_before:
  "ito_partition a T bs \<Longrightarrow> t \<le> a \<Longrightarrow> ito_grid_sum X a bs C t w = 0"
  by (induction bs arbitrary: a) (auto simp: min_absorb1)

lemma ito_elementary_at_zero:
  assumes "ito_partition 0 T bs"
  shows "ito_step 0 bs C 0 w = 0" "ito_grid_sum X 0 bs C 0 w = 0"
  by (rule ito_step_outside[OF assms], simp) (rule ito_grid_sum_before[OF assms order_refl])

lemma ito_step_endpoint:
  "ito_partition a T bs \<Longrightarrow> u \<in> set bs \<Longrightarrow> ito_step a bs C u w = C u w"
proof (induction bs arbitrary: a)
  case (Cons b bs)
  have tail: "ito_partition b T bs" using Cons by simp
  show ?case using Cons.prems Cons.IH[OF tail] ito_partition_bounds[OF tail]
    by (cases "u = b") (auto simp: ito_step_outside[OF tail])
qed simp

lemma ito_on_cells_cong:
  "(\<And>s b. b \<in> set bs \<Longrightarrow> P s b = Q s b) \<Longrightarrow> ito_on_cells P a bs = ito_on_cells Q a bs"
  by (induction bs arbitrary: a) auto

lemma ito_grid_sum_cong:
  "(\<And>b. b \<in> set bs \<Longrightarrow> C b w = D b w) \<Longrightarrow> ito_grid_sum X a bs C t w = ito_grid_sum X a bs D t w"
  by (induction bs arbitrary: a) auto

lemma ito_step_cong:
  "(\<And>b. b \<in> set bs \<Longrightarrow> C b w = D b w) \<Longrightarrow> ito_step a bs C t w = ito_step a bs D t w"
  by (induction bs arbitrary: a) auto

lemma ito_coefficient_AE_cong:
  assumes "\<And>b. b \<in> set bs \<Longrightarrow> AE w in M. C b w = D b w"
  shows "AE w in M. \<forall>t. ito_step a bs C t w = ito_step a bs D t w \<and>
                      ito_grid_sum X a bs C t w = ito_grid_sum X a bs D t w"
proof -
  have "AE w in M. \<forall>b\<in>set bs. C b w = D b w"
    by (rule eventually_ball_finite[OF finite_set]) (blast intro: assms)
  then show ?thesis by eventually_elim (blast intro: ito_step_cong ito_grid_sum_cong)
qed

subsection \<open>Common refinements\<close>

abbreviation constant_on_cells where
  "constant_on_cells a bs h \<equiv> ito_on_cells (\<lambda>s b. \<forall>u\<in>{s<..b}. h u = h b) a bs"

lemma constant_on_cells_cong:
  assumes "ito_partition a T bs" "\<And>u. u \<in> {a<..T} \<Longrightarrow> h u = k u"
  shows "constant_on_cells a bs h = constant_on_cells a bs k"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  have ab: "a < b" and grid: "ito_partition b T bs" using Cons.prems by simp_all
  have bt: "b \<le> T" using ito_partition_bounds[OF grid] by simp
  have tail: "constant_on_cells b bs h = constant_on_cells b bs k"
    by (rule Cons.IH[OF grid]) (use Cons.prems(2) ab in auto)
  show ?case using tail Cons.prems(2) ab bt by auto
qed simp

lemma ito_step_constant:
  assumes "ito_partition a T bs"
  shows "constant_on_cells a bs (\<lambda>u. ito_step a bs C u w)"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  have grid: "ito_partition b T bs" using Cons.prems by simp
  have tail: "ito_on_cells (\<lambda>s v. \<forall>u\<in>{s<..v}. ito_step a (b#bs) C u w = ito_step a (b#bs) C v w) b bs"
  proof -
    have eq: "ito_step a (b#bs) C u w = ito_step b bs C u w" if "u \<in> {b<..T}" for u
      using that by simp
    show ?thesis using constant_on_cells_cong[OF grid eq] Cons.IH[OF grid] by simp
  qed
  show ?case using tail Cons.prems ito_step_outside[OF grid, of _ C w] by auto
qed simp

text \<open>Inserting a new endpoint inside a cell copies its old right-end
  value. The two stopped increments telescope for every driver path, not
  merely almost surely.\<close>

lemma ito_insert_knot:
  assumes grid: "ito_partition a T bs" and u: "a < u" "u \<le> T" "u \<notin> set bs"
    and cell: "constant_on_cells a bs (\<lambda>s. H s w)"
  shows "ito_partition a T (insort u bs) \<and> constant_on_cells a (insort u bs) (\<lambda>s. H s w) \<and>
    ito_grid_sum X a (insort u bs) H t w = ito_grid_sum X a bs H t w"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have ab: "a < b" and grid: "ito_partition b T bs" using Cons.prems(1) by simp_all
  have ub: "u \<noteq> b" and notin: "u \<notin> set bs" using Cons.prems(4) by simp_all
  note parts = Cons.prems(5)[unfolded ito_on_cells.simps(2)]
  have head: "\<And>v. v \<in> {a<..b} \<Longrightarrow> H v w = H b w" by (rule bspec[OF parts[THEN conjunct1]])
  have tail: "constant_on_cells b bs (\<lambda>s. H s w)" by (rule parts[THEN conjunct2])
  show ?case
  proof (cases "u < b")
    case True
    have au: "a < u" by (rule Cons.prems(2))
    have eq: "H u w = H b w" by (rule head) (use au True in auto)
    have left: "v \<in> {a<..u} \<Longrightarrow> H v w = H u w" for v
      unfolding eq by (rule head) (use True in auto)
    have right: "v \<in> {u<..b} \<Longrightarrow> H v w = H b w" for v
      by (rule head) (use au in auto)
    have "ito_partition a T (u#b#bs)" using au True grid by simp
    moreover have "constant_on_cells a (u#b#bs) (\<lambda>s. H s w)"
      unfolding ito_on_cells.simps(2) by (intro conjI ballI left right tail)
    moreover have "ito_grid_sum X a (u#b#bs) H t w = ito_grid_sum X a (b#bs) H t w"
      by (simp add: eq algebra_simps)
    ultimately show ?thesis using True by (simp only: insort_key.simps if_True id_apply less_imp_le)
  next
    case False
    have bu: "b < u" using False ub by simp
    note refined = Cons.IH[OF grid bu Cons.prems(3) notin tail]
    have "ito_partition a T (b # insort u bs)" using ab refined by simp
    moreover have "constant_on_cells a (b # insort u bs) (\<lambda>s. H s w)"
      unfolding ito_on_cells.simps(2) by (intro conjI ballI head refined[THEN conjunct2, THEN conjunct1])
    moreover have "ito_grid_sum X a (b # insort u bs) H t w = ito_grid_sum X a (b#bs) H t w"
      by (simp only: ito_grid_sum_Cons refined[THEN conjunct2, THEN conjunct2])
    ultimately show ?thesis using bu by (simp only: insort_key.simps id_apply linorder_not_le[symmetric] if_False)
  qed
qed

lemma ito_refine_grid:
  assumes grid: "ito_partition a T bs" and cell: "constant_on_cells a bs (\<lambda>s. H s w)"
    and fin: "finite V" and bounds: "V \<subseteq> {a<..T}"
  defines "rs \<equiv> sorted_list_of_set (set bs \<union> V)"
  shows "ito_partition a T rs \<and> constant_on_cells a rs (\<lambda>s. H s w) \<and>
    ito_grid_sum X a rs H t w = ito_grid_sum X a bs H t w"
  unfolding rs_def using fin bounds
proof (induction V rule: finite_induct)
  case empty
  then show ?case using grid cell ito_partition_order[OF grid]
    by (simp add: sorted_list_of_set_sort_remdups distinct_remdups_id sorted_sort_id)
next
  case (insert u V)
  let ?rs = "sorted_list_of_set (set bs \<union> V)"
  have ih: "ito_partition a T ?rs \<and> constant_on_cells a ?rs (\<lambda>s. H s w) \<and>
    ito_grid_sum X a ?rs H t w = ito_grid_sum X a bs H t w" using insert by auto
  show ?case
  proof (cases "u \<in> set bs \<union> V")
    case True
    hence "set bs \<union> insert u V = set bs \<union> V" by blast
    thus ?thesis using ih by simp
  next
    case False
    have "u \<notin> set ?rs" using insert False by simp
    with ito_insert_knot[of a T ?rs u H w X t] ih insert.prems False insert.hyps
    show ?thesis by (simp add: Un_insert_right sorted_list_of_set_insert)
  qed
qed

lemma ito_representation_independent:
  assumes p: "ito_partition a T ps" and q: "ito_partition a T qs"
    and eq: "\<And>u. u \<in> {a<..T} \<Longrightarrow> ito_step a ps C u w = ito_step a qs D u w"
  shows "ito_grid_sum X a ps C t w = ito_grid_sum X a qs D t w"
proof -
  let ?H = "ito_step a ps C" and ?J = "ito_step a qs D"
  let ?rs = "sorted_list_of_set (set ps \<union> set qs)"
  have bounds: "set ps \<subseteq> {a<..T}" "set qs \<subseteq> {a<..T}" using ito_partition_bounds[OF p] ito_partition_bounds[OF q] by auto
  have left: "ito_grid_sum X a ?rs ?H t w = ito_grid_sum X a ps ?H t w"
    using ito_refine_grid[where H="?H" and w=w, OF p ito_step_constant[OF p] finite_set bounds(2)] by blast
  have right: "ito_grid_sum X a ?rs ?J t w = ito_grid_sum X a qs ?J t w"
    using ito_refine_grid[where H="?J" and w=w, OF q ito_step_constant[OF q] finite_set bounds(1)] by (simp add: Un_commute)
  have "ito_grid_sum X a ps C t w = ito_grid_sum X a ps ?H t w"
    by (rule ito_grid_sum_cong) (simp add: ito_step_endpoint[OF p])
  also have "... = ito_grid_sum X a ?rs ?H t w" by (rule left[symmetric])
  also have "... = ito_grid_sum X a ?rs ?J t w" by (rule ito_grid_sum_cong) (use eq bounds in auto)
  also have "... = ito_grid_sum X a qs ?J t w" by (rule right)
  also have "... = ito_grid_sum X a qs D t w" by (rule ito_grid_sum_cong) (simp add: ito_step_endpoint[OF q])
  finally show ?thesis .
qed

lemma ito_grid_sum_driver_linear:
  "ito_grid_sum (\<lambda>u w. c * X u w + d * Y u w) a bs C t w =
    c * ito_grid_sum X a bs C t w + d * ito_grid_sum Y a bs C t w"
  by (induction bs arbitrary: a) (simp_all add: algebra_simps)

lemma ito_grid_sum_add_driver:
  "ito_grid_sum (\<lambda>u w. X u w + Y u w) a bs C t w =
    ito_grid_sum X a bs C t w + ito_grid_sum Y a bs C t w"
  using ito_grid_sum_driver_linear[where c=1 and d=1] by simp

lemma ito_grid_sum_frozen_driver:
  assumes "ito_partition a T bs" "b \<le> a"
  shows "ito_grid_sum (\<lambda>u w. X (min u b) w) a bs C t w = 0"
  using assms
proof (induction bs arbitrary: a)
  case (Cons c cs)
  then have "b \<le> c" by auto
  with Cons show ?case by (simp add: min.assoc min.absorb2)
qed simp

lemma ito_grid_sum_associate_same_grid:
  assumes "ito_partition a T bs"
  shows "ito_grid_sum (ito_grid_sum X a bs C) a bs D t w =
    ito_grid_sum X a bs (\<lambda>b w. D b w * C b w) t w"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  have ab: "a < b" and grid: "ito_partition b T bs" using Cons.prems by simp_all
  let ?V = "\<lambda>u w. C b w * (X (min u b) w - X (min u a) w)"
  let ?J = "ito_grid_sum X b bs C"
  have inner: "ito_grid_sum X a (b#bs) C = (\<lambda>u w. ?V u w + ?J u w)" by (intro ext) simp
  have head: "?V (min t b) w - ?V (min t a) w = C b w * (X (min t b) w - X (min t a) w)"
    using ab by (simp add: min.assoc min.absorb2)
  have tail: "ito_grid_sum ?V b bs D t w = 0"
  proof -
    have "(\<lambda>u w. ?V (min u b) w) = ?V"
      using ab by (auto simp: min.assoc min.absorb2)
    then show ?thesis using ito_grid_sum_frozen_driver[OF grid order_refl, of ?V D t w] by simp
  qed
  show ?case
    unfolding inner ito_grid_sum_Cons[of _ a b bs D] ito_grid_sum_add_driver
    by (simp only: ito_grid_sum_Cons head tail Cons.IH[OF grid]
      ito_grid_sum_before[OF grid min.cobounded2]
      ito_grid_sum_before[OF grid less_imp_le[OF le_less_trans[OF min.cobounded2 ab]]]
      diff_zero mult_zero_right add_0 mult.assoc)
qed simp

lemma ito_grid_sum_associate_refine:
  fixes C D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes p: "ito_partition a T ps" and q: "ito_partition a T qs"
  defines "P \<equiv> ito_step a ps C" and "Q \<equiv> ito_step a qs D"
    and "rs \<equiv> sorted_list_of_set (set ps \<union> set qs)"
  shows "ito_grid_sum (ito_grid_sum X a ps C) a qs D t w =
    ito_grid_sum X a rs (\<lambda>b w. Q b w * P b w) t w"
proof -
  have bounds: "set ps \<subseteq> {a<..T}" "set qs \<subseteq> {a<..T}"
    using ito_partition_bounds[OF p] ito_partition_bounds[OF q] by auto
  have p_sum: "ito_grid_sum X a rs P u v = ito_grid_sum X a ps P u v" for u v
    using ito_refine_grid[where H=P and w=v and X=X and t=u,
      OF p _ finite_set bounds(2)] by (auto simp: P_def rs_def ito_step_constant[OF p])
  have grid: "ito_partition a T rs"
    using ito_refine_grid[where H=P and w=w, OF p _ finite_set bounds(2)]
    by (auto simp: P_def rs_def ito_step_constant[OF p])
  have inner: "ito_grid_sum X a ps C = ito_grid_sum X a rs P"
  proof (intro ext)
    fix u v
    have "ito_grid_sum X a ps C u v = ito_grid_sum X a ps P u v"
      unfolding P_def by (rule ito_grid_sum_cong) (simp add: ito_step_endpoint[OF p])
    also have "... = ito_grid_sum X a rs P u v" by (rule p_sum[symmetric])
    finally show "ito_grid_sum X a ps C u v = ito_grid_sum X a rs P u v" .
  qed
  let ?J = "ito_grid_sum X a rs P"
  have q_sum: "ito_grid_sum ?J a rs Q t w = ito_grid_sum ?J a qs Q t w"
    using ito_refine_grid[where H=Q and w=w and X="?J" and t=t,
      OF q _ finite_set bounds(1)] by (auto simp: Q_def rs_def Un_commute ito_step_constant[OF q])
  have "ito_grid_sum ?J a qs D t w = ito_grid_sum ?J a qs Q t w"
    unfolding Q_def by (rule ito_grid_sum_cong) (simp add: ito_step_endpoint[OF q])
  also have "... = ito_grid_sum ?J a rs Q t w" by (rule q_sum[symmetric])
  also have "... = ito_grid_sum X a rs (\<lambda>b w. Q b w * P b w) t w"
    by (rule ito_grid_sum_associate_same_grid[OF grid])
  finally show ?thesis unfolding inner .
qed

lemma ito_grid_sum_linear:
  "ito_grid_sum X a bs (\<lambda>u w. c * H u w + d * J u w) t w =
     c * ito_grid_sum X a bs H t w + d * ito_grid_sum X a bs J t w"
  by (induction bs arbitrary: a) (simp_all add: algebra_simps)

lemma ito_step_head:
  assumes "ito_partition b T bs" "t \<in> {a<..b}"
  shows "ito_step a (b#bs) C t w = C b w"
  using assms by (simp add: ito_step_outside[OF assms(1)])

lemma ito_step_abs_bound:
  assumes "ito_partition a T bs" "0 \<le> B" "\<And>b. b \<in> set bs \<Longrightarrow> \<bar>C b w\<bar> \<le> B"
  shows "\<bar>ito_step a bs C t w\<bar> \<le> B"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have p: "ito_partition b T bs" by simp
  show ?case
  proof (cases "t \<in> {a<..b}")
    case True
    show ?thesis unfolding ito_step_head[OF p True] by (rule Cons.prems(3)) simp
  next
    case False
    show ?thesis using Cons.IH[OF p Cons.prems(2)] Cons.prems(3)
      by (simp only: ito_step.simps(2) False if_False add_0) simp
  qed
qed simp

lemma ito_step_reconstruct:
  assumes "ito_partition a T bs" "constant_on_cells a bs (\<lambda>u. H u w)"
    "t \<in> {a<..T}"
  shows "ito_step a bs H t w = H t w"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have grid: "ito_partition b T bs" using Cons.prems(1) by simp
  note parts = Cons.prems(2)[unfolded ito_on_cells.simps(2)]
  show ?case
  proof (cases "t \<le> b")
    case True
    have t: "t \<in> {a<..b}" using True Cons.prems(3) by simp
    show ?thesis using bspec[OF parts[THEN conjunct1] t] ito_step_head[OF grid t, of H w] by simp
  next
    case False
    then have t: "t \<in> {b<..T}" using Cons.prems(3) by simp
    show ?thesis using Cons.IH[OF grid parts[THEN conjunct2] t] False by simp
  qed
qed

lemma ito_on_cellsI:
  assumes "ito_partition a T bs"
    and cell: "\<And>s b. a \<le> s \<Longrightarrow> s < b \<Longrightarrow> b \<le> T \<Longrightarrow>
      set bs \<inter> {s<..<b} = {} \<Longrightarrow> P s b"
  shows "ito_on_cells P a bs"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  have ab: "a < b" and grid: "ito_partition b T bs" using Cons.prems(1) by simp_all
  from ito_partition_bounds[OF grid] have bT: "b \<le> T" and greater: "\<And>u. u \<in> set bs \<Longrightarrow> b < u" by auto
  have "P a b" by (rule Cons.prems(2)[OF order_refl ab bT]) (use greater in \<open>auto; metis less_asym\<close>)
  moreover have "ito_on_cells P b bs"
    by (rule Cons.IH[OF grid], rule Cons.prems(2)) (use ab in auto)
  ultimately show ?case by simp
qed simp

subsection \<open>Past measurability and admissible refinements\<close>

abbreviation ito_past_measurable ::
  "(real \<Rightarrow> 'a measure) \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> bool" where
  "ito_past_measurable F a bs C \<equiv> ito_on_cells (\<lambda>s b. C b \<in> borel_measurable (F s)) a bs"

context filtered_probability_space
begin

lemma measurable_ito_step_right:
  assumes "ito_partition a T bs" "ito_past_measurable F a bs C"
    "a \<le> s" "s < b" "b \<le> T" "set bs \<inter> {s<..<b} = {}"
  shows "ito_step a bs C b \<in> borel_measurable (F s)"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  have grid: "ito_partition q T qs" and mq: "C q \<in> borel_measurable (F a)"
    and tail: "ito_past_measurable F q qs C" using Cons.prems(1,2) by simp_all
  show ?case
  proof (cases "b \<le> q")
    case True
    have b: "b \<in> {a<..q}" using True Cons.prems(3,4) by auto
    show ?thesis using measurable_F_mono[OF Cons.prems(3) mq]
      by (simp only: ito_step_head[OF grid b, abs_def])
  next
    case False
    have qs: "q \<le> s" using False Cons.prems(6) by auto
    with Cons.IH[OF grid tail qs Cons.prems(4,5)] Cons.prems(6) False show ?thesis by auto
  qed
qed

lemma measurable_ito_step_product:
  assumes "ito_past_measurable F a bs C"
  shows "(\<lambda>(t,w). ito_step a bs C t w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by (simp add: case_prod_unfold)
next
  case (Cons b bs)
  have "C b \<in> borel_measurable (F a)" using Cons.prems by simp
  from measurable_F_imp_M[OF this] have [measurable]: "C b \<in> borel_measurable M" .
  have [measurable]: "(\<lambda>(t,w). ito_step b bs C t w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
    using Cons.IH Cons.prems by simp
  show ?case unfolding case_prod_unfold ito_step.simps by measurable
qed

lemma ito_refine_step:
  assumes grid: "ito_partition a T bs" and meas: "ito_past_measurable F a bs C"
    and fin: "finite V" and bounds: "V \<subseteq> {a<..T}"
  defines "rs \<equiv> sorted_list_of_set (set bs \<union> V)"
    and "H \<equiv> ito_step a bs C"
  shows "ito_partition a T rs" and "ito_past_measurable F a rs H"
    and "ito_step a rs H t w = H t w"
    and "ito_grid_sum X a rs H t w = ito_grid_sum X a bs C t w"
proof -
  have ref: "ito_partition a T rs \<and> constant_on_cells a rs (\<lambda>u. H u w) \<and>
    ito_grid_sum X a rs H t w = ito_grid_sum X a bs H t w"
    unfolding rs_def H_def by (rule ito_refine_grid[where H="ito_step a bs C" and w=w, OF grid ito_step_constant[OF grid] fin bounds])
  then show rg: "ito_partition a T rs" by blast
  have sub: "set bs \<subseteq> set rs" using fin by (simp add: rs_def)
  show "ito_past_measurable F a rs H" unfolding H_def
    by (rule ito_on_cellsI[OF rg], rule measurable_ito_step_right[OF grid meas]) (use sub in auto)
  show "ito_step a rs H t w = H t w"
  proof (cases "t \<in> {a<..T}")
    case True
    with ref show ?thesis by (blast intro: ito_step_reconstruct)
  next
    case False
    then show ?thesis by (simp add: ito_step_outside[OF rg] ito_step_outside[OF grid] H_def)
  qed
  have "ito_grid_sum X a bs H t w = ito_grid_sum X a bs C t w"
    unfolding H_def by (rule ito_grid_sum_cong) (simp add: ito_step_endpoint[OF grid])
  with ref show "ito_grid_sum X a rs H t w = ito_grid_sum X a bs C t w" by simp
qed

lemma ito_step_linear:
  "ito_step a bs (\<lambda>u w. c * H u w + d * J u w) t w =
    c * ito_step a bs H t w + d * ito_step a bs J t w"
  by (induction bs arbitrary: a) (simp_all add: algebra_simps)

lemma ito_past_measurable_linear:
  assumes "ito_past_measurable F a bs H" "ito_past_measurable F a bs J"
  shows "ito_past_measurable F a bs (\<lambda>u w. c * H u w + d * J u w)"
  using assms by (induction bs arbitrary: a) (auto intro!: borel_measurable_add borel_measurable_times measurable_const)

end

lemma ito_representation_independent_AE:
  assumes "ito_partition a T ps" "ito_partition a T qs"
    "AE w in M. \<forall>u\<in>{a<..T}. ito_step a ps C u w = ito_step a qs D u w"
  shows "AE w in M. \<forall>t. ito_grid_sum X a ps C t w = ito_grid_sum X a qs D t w"
  using assms(3) by eventually_elim (blast intro: ito_representation_independent[OF assms(1,2)])

lemma ito_step_fixed_time_AE:
  assumes p: "ito_partition a T ps" and q: "ito_partition a T qs"
    and eq: "\<And>u. u \<in> {a<..T} \<Longrightarrow> AE w in M. ito_step a ps C u w = ito_step a qs D u w"
  shows "AE w in M. \<forall>t\<in>{a<..T}. ito_step a ps C t w = ito_step a qs D t w"
proof -
  let ?rs = "sorted_list_of_set (set ps \<union> set qs)"
  let ?H = "ito_step a ps C" and ?J = "ito_step a qs D"
  have bounds: "set ps \<subseteq> {a<..T}" "set qs \<subseteq> {a<..T}"
    using ito_partition_bounds[OF p] ito_partition_bounds[OF q] by auto
  have h: "ito_partition a T ?rs" "constant_on_cells a ?rs (\<lambda>u. ?H u w)" for w
    using ito_refine_grid[where H="?H" and w=w, OF p ito_step_constant[OF p] finite_set bounds(2)] by blast+
  have j: "constant_on_cells a ?rs (\<lambda>u. ?J u w)" for w
    using ito_refine_grid[where H="?J" and w=w, OF q ito_step_constant[OF q] finite_set bounds(1)]
    by (simp add: Un_commute)
  have co: "AE w in M. ?H u w = ?J u w" if "u \<in> set ?rs" for u
    by (rule eq) (use bounds that in auto)
  have ae: "AE w in M. \<forall>u\<in>set ?rs. ?H u w = ?J u w"
    by (rule eventually_ball_finite[OF finite_set]) (blast intro: co)
  have eq_on: "\<forall>t\<in>{a<..T}. ?H t w = ?J t w" if "\<forall>u\<in>set ?rs. ?H u w = ?J u w" for w
  proof
    fix t assume t: "t \<in> {a<..T}"
    have "?H t w = ito_step a ?rs ?H t w"
      by (rule ito_step_reconstruct[where H="?H" and w=w, OF h t, symmetric])
    also have "... = ito_step a ?rs ?J t w" by (rule ito_step_cong) (use that in blast)
    also have "... = ?J t w"
      by (rule ito_step_reconstruct[where H="?J" and w=w, OF h(1) j t])
    finally show "?H t w = ?J t w" .
  qed
  from ae show ?thesis by eventually_elim (rule eq_on)
qed

lemma ito_representation_independent_fixed_time_AE:
  assumes "ito_partition a T ps" "ito_partition a T qs"
    "\<And>u. u \<in> {a<..T} \<Longrightarrow> AE w in M. ito_step a ps C u w = ito_step a qs D u w"
  shows "AE w in M. \<forall>t. ito_grid_sum X a ps C t w = ito_grid_sum X a qs D t w"
  by (rule ito_representation_independent_AE[OF assms(1,2)], rule ito_step_fixed_time_AE[OF assms(1,2)])
    (rule assms(3))

context ito_horizon
begin

lemma measurable_ito_step_predictable:
  assumes "0 \<le> a" "ito_partition a U bs" "ito_past_measurable F a bs C"
  shows "(\<lambda>(t,w). ito_step a bs C t w) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by (simp add: case_prod_unfold)
next
  case (Cons b bs)
  have ab: "a < b" and grid: "ito_partition b U bs" using Cons.prems(2) by simp_all
  have m: "C b \<in> borel_measurable (F a)" and tail: "ito_past_measurable F b bs C"
    using Cons.prems(3) by simp_all
  let ?f = "\<lambda>z. if fst z \<in> {a<..b} then C b (snd z) else 0"
  have pre: "?f -` B \<inter> space afp.\<Sigma>\<^sub>P =
    (if 0 \<in> B then (space afp.\<Sigma>\<^sub>P - ({a<..b} \<times> space M)) else {}) \<union>
      ({a<..b} \<times> (C b -` B \<inter> space (F a)))" for B
    using Cons.prems(1) by (auto simp: afp.space_predictable_sigma space_F split: if_splits)
  have rect: "{a<..b} \<times> space M \<in> sets afp.\<Sigma>\<^sub>P"
    using predictable_rectangle[OF Cons.prems(1) sets.top[of "F a"], of b] by (simp only: space_F)
  have head: "?f \<in> borel_measurable afp.\<Sigma>\<^sub>P"
  proof (rule measurableI)
    fix B :: "real set" assume B: "B \<in> sets borel"
    show "?f -` B \<inter> space afp.\<Sigma>\<^sub>P \<in> sets afp.\<Sigma>\<^sub>P"
      unfolding pre
    proof (rule sets.Un)
      show "(if 0 \<in> B then space afp.\<Sigma>\<^sub>P - ({a<..b} \<times> space M) else {}) \<in> sets afp.\<Sigma>\<^sub>P"
        using sets.Diff[OF sets.top rect] sets.empty_sets[of "afp.\<Sigma>\<^sub>P"] by (cases "0 \<in> B") simp_all
      show "{a<..b} \<times> (C b -` B \<inter> space (F a)) \<in> sets afp.\<Sigma>\<^sub>P"
        by (rule predictable_rectangle[OF Cons.prems(1) measurable_sets[OF m B]])
    qed
  qed simp
  have "0 \<le> b" using Cons.prems(1) ab by simp
  from head Cons.IH[OF this grid tail] show ?case
    unfolding case_prod_unfold ito_step.simps by (rule borel_measurable_add)
qed

lemma ito_step_predictable:
  assumes "ito_partition 0 U bs" "ito_past_measurable F 0 bs C"
  shows "predictable_process M F 0 (ito_step 0 bs C)"
  using measurable_ito_step_predictable[OF order_refl assms] by unfold_locales

lemma measurable_ito_step_bracket_energy:
  assumes "0 \<le> a" "ito_partition a U bs" "ito_past_measurable F a bs C"
  shows "(\<lambda>(t,w). ito_step a bs C t w) \<in> borel_measurable bracket_energy"
  using measurable_restrict_space1[OF measurable_ito_step_predictable[OF assms], of energy_carrier]
  by (simp cong: measurable_cong_sets)

end

subsection \<open>Bracket energy of elementary processes\<close>

fun ito_grid_energy :: "'a measure \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    real \<Rightarrow> real list \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ennreal" where
  "ito_grid_energy M A a [] C = 0"
| "ito_grid_energy M A a (b#bs) C =
     (\<integral>\<^sup>+w. ennreal ((C b w)^2 * (A b w - A a w)) \<partial>M) + ito_grid_energy M A b bs C"

abbreviation ito_finite_energy where
  "ito_finite_energy M A a bs C \<equiv>
    ito_on_cells (\<lambda>s b. integrable M (\<lambda>w. (C b w)^2 * (A b w - A s w))) a bs"

context ito_horizon
begin

abbreviation ito_step_energy where
  "ito_step_energy a bs C \<equiv> (\<integral>\<^sup>+z. ennreal ((ito_step a bs C (fst z) (snd z))^2) \<partial>bracket_energy)"

lemma ito_step_energy_single:
  assumes a: "0 \<le> a" and ab: "a < b" and bT: "b \<le> T" and m: "C b \<in> borel_measurable (F a)"
  shows "ito_step_energy a [b] C = (\<integral>\<^sup>+w. ennreal ((C b w)^2 * (A b w - A a w)) \<partial>M)"
proof -
  have [measurable]: "(\<lambda>z. ito_step a [b] C (fst z) (snd z)) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF a, where U=b, unfolded case_prod_unfold]) (simp_all add: ab m)
  have cell: "{a<..b} \<in> sets (horizon_kernel w)" for w
    using a bT by (auto simp: sets_restrict_space_iff)
  have mass: "emeasure (horizon_kernel w) {a<..b} = ennreal (A b w - A a w)" if "w \<in> bracket_good" for w
  proof -
    have "emeasure (horizon_kernel w) {a<..b} = emeasure (bracket_kernel w) {a<..b}"
      by (rule emeasure_restrict_space) (use a bT in auto)
    also have "... = ennreal (A b w - A a w)"
      using a ab bT that by (simp add: bracket_kernel_Ioc bracket_clock_def min_absorb2 max_absorb2 less_imp_le
          order_trans[OF a less_imp_le[OF ab]] less_le_trans[OF ab bT, THEN less_imp_le])
    finally show ?thesis .
  qed
  have path: "(\<integral>\<^sup>+t. ennreal ((ito_step a [b] C t w)^2) \<partial>horizon_kernel w) =
      ennreal ((C b w)^2) * emeasure (horizon_kernel w) {a<..b}" for w
  proof -
    have "(\<integral>\<^sup>+t. ennreal ((ito_step a [b] C t w)^2) \<partial>horizon_kernel w) =
        (\<integral>\<^sup>+t. ennreal ((C b w)^2) * indicator {a<..b} t \<partial>horizon_kernel w)"
      by (intro nn_integral_cong) (simp add: indicator_def)
    then show ?thesis by (simp add: nn_integral_cmult_indicator[OF cell])
  qed
  have me: "(\<lambda>z. ennreal ((ito_step a [b] C (fst z) (snd z))^2)) \<in> borel_measurable bracket_energy"
    by measurable
  have good: "AE w in M. w \<in> bracket_good" using bracket_good_properties by blast
  show ?thesis unfolding bracket_energy_nn_integral[OF me]
    by (rule nn_integral_cong_AE) (use good in \<open>eventually_elim, simp only: path mass fst_conv snd_conv ennreal_mult' zero_le_power2\<close>)
qed

lemma ito_step_energy_eq_grid_energy:
  assumes "0 \<le> a" "ito_partition a T bs" "ito_past_measurable F a bs C"
  shows "ito_step_energy a bs C = ito_grid_energy M A a bs C"
  using assms
proof (induction bs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have ab: "a < b" and grid: "ito_partition b T bs" and m: "C b \<in> borel_measurable (F a)"
    and tail: "ito_past_measurable F b bs C" using Cons.prems by simp_all
  have b0: "0 \<le> b" and bT: "b \<le> T" using Cons.prems(1) ab ito_partition_bounds[OF grid] by auto
  have [measurable]: "(\<lambda>z. ito_step a [b] C (fst z) (snd z)) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF Cons.prems(1), where U=b, unfolded case_prod_unfold]) (simp_all add: ab m)
  have [measurable]: "(\<lambda>z. ito_step b bs C (fst z) (snd z)) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF b0 grid tail, unfolded case_prod_unfold])
  have "ito_step_energy a (b#bs) C =
      (\<integral>\<^sup>+z. ennreal ((ito_step a [b] C (fst z) (snd z))^2) +
             ennreal ((ito_step b bs C (fst z) (snd z))^2) \<partial>bracket_energy)"
    by (intro nn_integral_cong) (simp add: ito_step_outside[OF grid])
  also have "... = ito_step_energy a [b] C + ito_step_energy b bs C"
    by (rule nn_integral_add) (simp only: borel_measurable_ennreal_iff[OF zero_le_power2], rule borel_measurable_power, fact)+
  also have "... = ito_grid_energy M A a (b#bs) C"
    by (simp only: ito_grid_energy.simps(2) ito_step_energy_single[where C=C, OF Cons.prems(1) ab bT m] Cons.IH[OF b0 grid tail])
  finally show ?case .
qed

lemma integrable_weighted_cell_iff:
  assumes s: "0 \<le> s" and sb: "s \<le> b" and C: "C \<in> borel_measurable (F s)"
  shows "integrable M (\<lambda>w. (C w)^2 * (A b w - A s w)) \<longleftrightarrow>
    (\<integral>\<^sup>+w. ennreal ((C w)^2 * (A b w - A s w)) \<partial>M) < \<infinity>"
proof -
  let ?f = "\<lambda>w. (C w)^2 * (A b w - A s w)"
  have [measurable]: "C \<in> borel_measurable M" by (rule measurable_F_imp_M[OF C])
  have [measurable]: "A s \<in> borel_measurable M" "A b \<in> borel_measurable M"
    by (intro borel_measurable_integrable A_integrable s order_trans[OF s sb])+
  have me: "?f \<in> borel_measurable M" by measurable
  have nn: "AE w in M. 0 \<le> ?f w"
    using A_paths by eventually_elim (auto intro!: mult_nonneg_nonneg simp: s sb)
  have "(\<integral>\<^sup>+w. ennreal (norm (?f w)) \<partial>M) = (\<integral>\<^sup>+w. ennreal (?f w) \<partial>M)"
    by (rule nn_integral_cong_AE) (use nn in \<open>eventually_elim, simp add: real_norm_def\<close>)
  then show ?thesis by (simp add: integrable_iff_bounded me)
qed

lemma ito_grid_energy_finite_iff:
  assumes "0 \<le> a" "ito_partition a T bs" "ito_past_measurable F a bs C"
  shows "ito_grid_energy M A a bs C < \<infinity> \<longleftrightarrow> ito_finite_energy M A a bs C"
  using assms
proof (induction bs arbitrary: a)
  case Cons
  then show ?case by (auto simp: integrable_weighted_cell_iff less_imp_le intro: less_le_trans)
qed simp

lemma ito_step_square_integrable_iff:
  assumes "0 \<le> a" "ito_partition a T bs" "ito_past_measurable F a bs C"
  shows "integrable bracket_energy (\<lambda>z. (ito_step a bs C (fst z) (snd z))^2) \<longleftrightarrow>
    ito_finite_energy M A a bs C"
proof -
  have [measurable]: "(\<lambda>z. ito_step a bs C (fst z) (snd z)) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF assms, unfolded case_prod_unfold])
  have "(\<lambda>z. (ito_step a bs C (fst z) (snd z))^2) \<in> borel_measurable bracket_energy"
    by measurable
  then have "integrable bracket_energy (\<lambda>z. (ito_step a bs C (fst z) (snd z))^2) \<longleftrightarrow>
      ito_step_energy a bs C < \<infinity>"
    by (simp add: integrable_iff_bounded real_norm_def)
  also have "... \<longleftrightarrow> ito_finite_energy M A a bs C"
    unfolding ito_step_energy_eq_grid_energy[OF assms] by (rule ito_grid_energy_finite_iff[OF assms])
  finally show ?thesis .
qed

text \<open>Energy is invariant under equality almost everywhere for the bracket
  measure. No corresponding congruence for the sum under this weaker
  equality is used here. The sum congruences above use pointwise or M-AE
  input equality.\<close>

lemma ito_step_sample_AE_imp_energy_AE:
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D"
    and eq: "AE w in M. \<forall>u\<in>{0<..T}. ito_step 0 ps C u w = ito_step 0 qs D u w"
  shows "AE z in bracket_energy. ito_step 0 ps C (fst z) (snd z) = ito_step 0 qs D (fst z) (snd z)"
proof -
  let ?H = "\<lambda>z. ito_step 0 ps C (fst z) (snd z)"
  let ?J = "\<lambda>z. ito_step 0 qs D (fst z) (snd z)"
  let ?E = "{z\<in>space bracket_energy. ?H z \<noteq> ?J z}"
  note [measurable] = measurable_ito_step_bracket_energy[OF order_refl p, unfolded case_prod_unfold]
    measurable_ito_step_bracket_energy[OF order_refl q, unfolded case_prod_unfold]
  have E: "?E \<in> sets bracket_energy" by measurable
  have empty: "(\<lambda>t. (t,w)) -` ?E = {}" if "\<forall>u\<in>{0<..T}. ito_step 0 ps C u w = ito_step 0 qs D u w" for w
    using that by (auto simp: space_bracket_energy)
  have "emeasure bracket_energy ?E = (\<integral>\<^sup>+w. 0 \<partial>M)"
    unfolding emeasure_bracket_energy[OF E]
  proof (rule nn_integral_cong_AE)
    from eq show "AE w in M. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E) = 0"
      by eventually_elim (simp only: empty emeasure_empty)
  qed
  then show ?thesis by (simp add: AE_iff_measurable[OF E refl])
qed

lemma ito_grid_energy_cong_AE:
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D"
    and eq: "AE z in bracket_energy. ito_step 0 ps C (fst z) (snd z) = ito_step 0 qs D (fst z) (snd z)"
  shows "ito_grid_energy M A 0 ps C = ito_grid_energy M A 0 qs D"
proof -
  have "ito_step_energy 0 ps C = ito_step_energy 0 qs D"
    by (rule nn_integral_cong_AE) (use eq in \<open>eventually_elim, simp\<close>)
  then show ?thesis using ito_step_energy_eq_grid_energy[OF order_refl p]
    ito_step_energy_eq_grid_energy[OF order_refl q] by simp
qed

lemma ito_elementary_zero_horizon:
  assumes "T = 0" "ito_partition 0 T bs"
  shows "bs = []" "ito_step 0 bs C t w = 0" "ito_grid_sum X 0 bs C t w = 0"
    "ito_grid_energy M A 0 bs C = 0" "ito_finite_energy M A 0 bs C"
  using assms by simp_all

lemma ito_grid_energy_refine:
  assumes grid: "ito_partition a T bs" and meas: "ito_past_measurable F a bs C"
    and fin: "finite V" and bounds: "V \<subseteq> {a<..T}" and a: "0 \<le> a"
  defines "rs \<equiv> sorted_list_of_set (set bs \<union> V)" and "H \<equiv> ito_step a bs C"
  shows "ito_grid_energy M A a rs H = ito_grid_energy M A a bs C"
    and "ito_finite_energy M A a rs H \<longleftrightarrow> ito_finite_energy M A a bs C"
proof -
  note ref = ito_refine_step[OF grid meas fin bounds, folded rs_def H_def]
  have eq: "ito_step a rs (ito_step a bs C) t w = ito_step a bs C t w" for t w
    using ref(3) unfolding H_def .
  have "ito_step_energy a rs H = ito_step_energy a bs C"
    by (rule nn_integral_cong) (simp only: H_def eq)
  then show "ito_grid_energy M A a rs H = ito_grid_energy M A a bs C"
    unfolding ito_step_energy_eq_grid_energy[OF a ref(1,2)] ito_step_energy_eq_grid_energy[OF a grid meas] .
  then show "ito_finite_energy M A a rs H \<longleftrightarrow> ito_finite_energy M A a bs C"
    using ito_grid_energy_finite_iff[OF a ref(1,2)] ito_grid_energy_finite_iff[OF a grid meas] by simp
qed

lemma bounded_ito_finite_energy:
  assumes "0 \<le> a" "ito_partition a T bs" "ito_past_measurable F a bs C"
    and bound: "\<And>b. b \<in> set bs \<Longrightarrow> AE w in M. \<bar>C b w\<bar> \<le> K b"
  shows "ito_finite_energy M A a bs C"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  have b: "0 \<le> b" and grid: "ito_partition b T bs" and m: "C b \<in> borel_measurable (F a)"
    and tail: "ito_past_measurable F b bs C" using Cons.prems by (auto intro: less_imp_le order_trans)
  let ?g = "\<lambda>w. A b w - A a w"
  have g: "integrable M ?g" using A_integrable[OF b] A_integrable[OF Cons.prems(1)] by simp
  have head: "integrable M (\<lambda>w. (C b w)^2 * ?g w)"
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>w. (K b)^2 * ?g w"])
    show "integrable M (\<lambda>w. (K b)^2 * ?g w)" using g by simp
    show "(\<lambda>w. (C b w)^2 * ?g w) \<in> borel_measurable M"
      using measurable_F_imp_M[OF m] borel_measurable_integrable[OF g] by measurable
    have "AE w in M. \<bar>C b w\<bar> \<le> K b" by (rule Cons.prems(4)) simp
    then show "AE w in M. norm ((C b w)^2 * ?g w) \<le> norm ((K b)^2 * ?g w)"
      by eventually_elim (simp add: abs_mult, intro mult_right_mono,
        metis abs_ge_zero power_mono power2_abs, simp)
  qed
  from head Cons.IH[OF b grid tail] Cons.prems(4) show ?case by simp
qed simp

lemma ito_finite_energy_linear:
  assumes grid: "0 \<le> a" "ito_partition a T bs"
    and m: "ito_past_measurable F a bs C" "ito_past_measurable F a bs D"
    and en: "ito_finite_energy M A a bs C" "ito_finite_energy M A a bs D"
  shows "ito_finite_energy M A a bs (\<lambda>u w. c * C u w + d * D u w)"
proof -
  let ?L = "\<lambda>u w. c * C u w + d * D u w"
  let ?H = "\<lambda>z. ito_step a bs C (fst z) (snd z)"
  let ?J = "\<lambda>z. ito_step a bs D (fst z) (snd z)"
  have mL: "ito_past_measurable F a bs ?L" by (rule ito_past_measurable_linear[OF m])
  have i: "integrable bracket_energy (\<lambda>z. (?H z)^2)" "integrable bracket_energy (\<lambda>z. (?J z)^2)"
    using en ito_step_square_integrable_iff[OF grid m(1)] ito_step_square_integrable_iff[OF grid m(2)] by blast+
  have "integrable bracket_energy (\<lambda>z. (ito_step a bs ?L (fst z) (snd z))^2)"
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>z. (2*c^2)*(?H z)^2 + (2*d^2)*(?J z)^2"])
    show "integrable bracket_energy (\<lambda>z. (2*c^2)*(?H z)^2 + (2*d^2)*(?J z)^2)" using i by simp
    have [measurable]: "(\<lambda>z. ito_step a bs ?L (fst z) (snd z)) \<in> borel_measurable bracket_energy"
      by (rule measurable_ito_step_bracket_energy[OF grid mL, unfolded case_prod_unfold])
    show "(\<lambda>z. (ito_step a bs ?L (fst z) (snd z))^2) \<in> borel_measurable bracket_energy"
      by (rule borel_measurable_power) fact
    have "norm ((c * ?H z + d * ?J z)^2) \<le> norm ((2*c^2)*(?H z)^2 + (2*d^2)*(?J z)^2)" for z
      using zero_le_power2[of "c * ?H z - d * ?J z"]
      by (simp add: abs_of_nonneg add_nonneg_nonneg mult_nonneg_nonneg real_norm_def,
          simp add: algebra_simps power2_eq_square)
    then show "AE z in bracket_energy. norm ((ito_step a bs ?L (fst z) (snd z))^2) \<le>
      norm ((2*c^2)*(?H z)^2 + (2*d^2)*(?J z)^2)" by (simp only: ito_step_linear eventuallyI)
  qed
  then show ?thesis by (rule ito_step_square_integrable_iff[OF grid mL, THEN iffD1])
qed

lemma ito_elementary_linear:
  fixes c d :: real
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
  defines "rs \<equiv> sorted_list_of_set (set ps \<union> set qs)"
    and "L \<equiv> \<lambda>u w. c * ito_step 0 ps C u w + d * ito_step 0 qs D u w"
  shows "ito_partition 0 T rs" "ito_past_measurable F 0 rs L" "ito_finite_energy M A 0 rs L"
    "ito_step 0 rs L t w = L t w"
    "ito_grid_sum X 0 rs L t w = c * ito_grid_sum X 0 ps C t w + d * ito_grid_sum X 0 qs D t w"
proof -
  let ?H = "ito_step 0 ps C" and ?J = "ito_step 0 qs D"
  have bounds: "set ps \<subseteq> {0<..T}" "set qs \<subseteq> {0<..T}"
    using ito_partition_bounds[OF p(1)] ito_partition_bounds[OF q(1)] by auto
  have swap: "sorted_list_of_set (set qs \<union> set ps) = rs" unfolding rs_def by (simp only: Un_commute)
  note left = ito_refine_step[OF p(1,2) finite_set bounds(2), folded rs_def]
  note right = ito_refine_step[OF q(1,2) finite_set bounds(1), unfolded swap]
  show "ito_partition 0 T rs" by (rule left(1))
  show "ito_past_measurable F 0 rs L" unfolding L_def by (rule ito_past_measurable_linear[OF left(2) right(2)])
  have eH: "ito_finite_energy M A 0 rs ?H" using p(3)
    by (rule ito_grid_energy_refine(2)[OF p(1,2) finite_set bounds(2) order_refl, folded rs_def, THEN iffD2])
  have eJ: "ito_finite_energy M A 0 rs ?J" using q(3)
    by (rule ito_grid_energy_refine(2)[OF q(1,2) finite_set bounds(1) order_refl, unfolded swap, THEN iffD2])
  show "ito_finite_energy M A 0 rs L" unfolding L_def
    by (rule ito_finite_energy_linear[OF order_refl left(1,2) right(2) eH eJ])
  show "ito_step 0 rs L t w = L t w" unfolding L_def by (simp only: ito_step_linear left(3) right(3))
  show "ito_grid_sum X 0 rs L t w = c * ito_grid_sum X 0 ps C t w + d * ito_grid_sum X 0 qs D t w"
    unfolding L_def by (simp only: ito_grid_sum_linear left(4) right(4))
qed

end

subsection \<open>Elementary identities\<close>

lemma ito_grid_sum_constant:
  assumes "ito_partition a T bs"
  shows "ito_grid_sum X a bs (\<lambda>_ _. c) t w = c * (X (min t T) w - X (min t a) w)"
  using assms by (induction bs arbitrary: a) (simp_all add: algebra_simps)

end
