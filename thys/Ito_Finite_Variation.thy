theory Ito_Finite_Variation
  imports Ito_Filtration
begin

section \<open>Signed integration on continuous finite-variation paths\<close>

text \<open>Finite ordered observations (including repeated times) give an
  interval variation usable with both supported versions of Isabelle.\<close>

definition ito_variation_sums :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real set" where
  "ito_variation_sums v a b = {r. \<exists>N p. mono_on {..N} p \<and> a \<le> p 0 \<and> p N \<le> b \<and>
    r = (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>)}"

definition ito_bounded_variation :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> bool" where
  "ito_bounded_variation v T \<longleftrightarrow> bdd_above (ito_variation_sums v 0 T)"

lemma ito_bounded_variation_compose_nonexpansive:
  assumes v: "ito_bounded_variation v T"
    and h: "\<And>x y. \<bar>h x - h y\<bar> \<le> \<bar>x - y\<bar>"
  shows "ito_bounded_variation (h \<circ> v) T"
proof -
  obtain C where C: "\<And>x. x \<in> ito_variation_sums v 0 T \<Longrightarrow> x \<le> C"
    using v unfolding ito_bounded_variation_def bdd_above_def by blast
  show ?thesis unfolding ito_bounded_variation_def
  proof (rule bdd_aboveI[where M=C])
    fix x assume "x \<in> ito_variation_sums (h \<circ> v) 0 T"
    then obtain N p where p: "mono_on {..N} p" "0 \<le> p 0" "p N \<le> T"
      and x: "x = (\<Sum>k<N. \<bar>h (v (p (Suc k))) - h (v (p k))\<bar>)"
      unfolding ito_variation_sums_def by auto
    let ?S = "\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>"
    have "x \<le> ?S" unfolding x by (intro sum_mono h)
    also have "?S \<le> C" by (rule C) (unfold ito_variation_sums_def, use p in blast)
    finally show "x \<le> C" .
  qed
qed

context
begin

private abbreviation variation where "variation v a b \<equiv> Sup (ito_variation_sums v a b)"

private lemma variation_sumsI:
  assumes "mono_on {..N} p" "a \<le> p 0" "p N \<le> b"
  shows "(\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>) \<in> ito_variation_sums v a b"
  unfolding ito_variation_sums_def using assms by blast

private lemma variation_sums_mono:
  "a \<le> a' \<Longrightarrow> b' \<le> b \<Longrightarrow> ito_variation_sums v a' b' \<subseteq> ito_variation_sums v a b"
  unfolding ito_variation_sums_def by (blast intro: order_trans)

private lemma variation_sums_zero:
  "a \<le> b \<Longrightarrow> 0 \<in> ito_variation_sums v a b"
  unfolding ito_variation_sums_def by (intro CollectI exI[of _ 0] exI[of _ "\<lambda>_. a"]) (simp add: mono_on_def)

private lemma variation_sums_increment:
  "a \<le> b \<Longrightarrow> \<bar>v b - v a\<bar> \<in> ito_variation_sums v a b"
  unfolding ito_variation_sums_def
  by (intro CollectI exI[of _ 1] exI[of _ "\<lambda>k. if k = 0 then a else b"]) (auto intro!: mono_onI)

private lemma variation_sums_join:
  assumes "r \<in> ito_variation_sums v a b" "s \<in> ito_variation_sums v b c"
  obtains u where "u \<in> ito_variation_sums v a c" "r + s \<le> u"
proof -
  from assms obtain N p K q where p: "mono_on {..N} p" "a \<le> p 0" "p N \<le> b"
    and q: "mono_on {..K} q" "b \<le> q 0" "q K \<le> c"
    and r: "r = (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>)"
    and s: "s = (\<Sum>k<K. \<bar>v (q (Suc k)) - v (q k)\<bar>)"
    unfolding ito_variation_sums_def by blast
  let ?L = "Suc N + K"
  let ?h = "\<lambda>i. if i \<le> N then p i else q (i - Suc N)"
  let ?d = "\<lambda>i. \<bar>v (?h (Suc i)) - v (?h i)\<bar>"
  have mono: "mono_on {..?L} ?h"
  proof (rule mono_onI)
    fix i j assume i: "i \<in> {..?L}" and j: "j \<in> {..?L}" and ij: "i \<le> j"
    have "p i \<le> p j" if "j \<le> N"
      by (rule mono_onD[OF p(1)]) (use ij that in auto)
    moreover have "p i \<le> q (j - Suc N)" if "i \<le> N" "N < j"
      using mono_onD[OF p(1), of i N] mono_onD[OF q(1), of 0 "j - Suc N"] p(3) q(2) j that
      by force
    moreover have "q (i - Suc N) \<le> q (j - Suc N)"
      by (rule mono_onD[OF q(1)]) (use i j ij in auto)
    ultimately show "?h i \<le> ?h j" using ij by auto
  qed
  have endpoints: "a \<le> ?h 0" "?h ?L \<le> c" using p q by simp_all
  have "(\<Sum>i<?L. ?d i) = (\<Sum>i<Suc N. ?d i) + (\<Sum>i=Suc N..<?L. ?d i)"
    using sum.atLeastLessThan_concat[of 0 "Suc N" ?L ?d, symmetric, OF zero_le le_add1]
    by (simp only: atLeast0LessThan)
  also have "(\<Sum>i<Suc N. ?d i) = r + ?d N"
    unfolding sum.lessThan_Suc r by (intro arg_cong2[where f="(+)"] sum.cong) auto
  also have "(\<Sum>i=Suc N..<?L. ?d i) = s"
  proof -
    have "(\<Sum>i=Suc N..<?L. ?d i) = (\<Sum>i=0..<K. ?d (Suc N + i))"
      using sum.shift_bounds_nat_ivl[of ?d 0 "Suc N" K]
      by (simp only: add_0_left add.commute)
    also have "\<dots> = s" unfolding s by (intro sum.cong) (simp_all add: add.assoc atLeast0LessThan)
    finally show ?thesis .
  qed
  finally have "r + s \<le> (\<Sum>i<?L. ?d i)" by linarith
  moreover have "(\<Sum>i<?L. ?d i) \<in> ito_variation_sums v a c"
    unfolding ito_variation_sums_def using mono endpoints by blast
  ultimately show thesis by (rule that[rotated])
qed

private lemma variation_add:
  assumes ab: "a \<le> b" and bc: "b \<le> c" and bd: "bdd_above (ito_variation_sums v a c)"
  shows "variation v a c = variation v a b + variation v b c"
proof -
  let ?A = "ito_variation_sums v a b"
  let ?B = "ito_variation_sums v b c"
  let ?C = "ito_variation_sums v a c"
  have ba: "bdd_above ?A" and bb: "bdd_above ?B"
    using bd variation_sums_mono[OF order_refl bc, of v] variation_sums_mono[OF ab order_refl, of v]
    by (meson bdd_above_mono)+
  have ne: "?A \<noteq> {}" "?B \<noteq> {}" "?C \<noteq> {}"
    using variation_sums_zero[OF ab, of v] variation_sums_zero[OF bc, of v]
      variation_sums_zero[OF order_trans[OF ab bc], of v] by auto
  have upper: "r + s \<le> Sup ?C" if "r \<in> ?A" "s \<in> ?B" for r s
    by (rule variation_sums_join[OF that]) (meson cSup_upper bd order_trans)
  have "r + Sup ?B \<le> Sup ?C" if r: "r \<in> ?A" for r
  proof -
    have "Sup ?B \<le> Sup ?C - r"
      by (rule cSup_least[OF ne(2)]) (use upper[OF r] in \<open>auto simp: le_diff_eq add.commute\<close>)
    then show ?thesis by linarith
  qed
  then have "Sup ?A \<le> Sup ?C - Sup ?B"
    by (intro cSup_least[OF ne(1)]) (auto simp: le_diff_eq)
  then have "Sup ?A + Sup ?B \<le> Sup ?C" by linarith
  moreover have "Sup ?C \<le> Sup ?A + Sup ?B"
  proof (rule cSup_least[OF ne(3)])
    fix r assume "r \<in> ?C"
    then obtain N p where p: "mono_on {..N} p" "a \<le> p 0" "p N \<le> c"
      and r: "r = (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>)"
      unfolding ito_variation_sums_def by blast
    let ?l = "\<lambda>i. min b (p i)"
    let ?h = "\<lambda>i. max b (p i)"
    let ?d = "\<lambda>q k. \<bar>v (q (Suc k)) - v (q k)\<bar>"
    have ml: "mono_on {..N} ?l" and mh: "mono_on {..N} ?h"
      proof -
      show "mono_on {..N} ?l" by (rule mono_onI, rule min.mono[OF order_refl], erule (2) mono_onD[OF p(1)])
      show "mono_on {..N} ?h" by (rule mono_onI, rule max.mono[OF order_refl], erule (2) mono_onD[OF p(1)])
    qed
    have parts: "(\<Sum>k<N. ?d ?l k) \<in> ?A" "(\<Sum>k<N. ?d ?h k) \<in> ?B"
    proof -
      show "(\<Sum>k<N. ?d ?l k) \<in> ?A" by (rule variation_sumsI[OF ml]) (use p ab in simp_all)
      show "(\<Sum>k<N. ?d ?h k) \<in> ?B" by (rule variation_sumsI[OF mh]) (use p bc in simp_all)
    qed
    have l: "(\<Sum>k<N. ?d ?l k) \<le> Sup ?A" and h: "(\<Sum>k<N. ?d ?h k) \<le> Sup ?B"
      using cSup_upper[OF parts(1) ba] cSup_upper[OF parts(2) bb] by auto
    have "r \<le> (\<Sum>k<N. ?d ?l k) + (\<Sum>k<N. ?d ?h k)"
      unfolding r sum.distrib[symmetric]
    proof (rule sum_mono)
      fix k assume "k \<in> {..<N}"
      then have "p k \<le> p (Suc k)" by (intro mono_onD[OF p(1)]) auto
      then show "?d p k \<le> ?d ?l k + ?d ?h k"
        by (auto simp: min_def max_def intro: abs_triangle_ineq4)
    qed
    with l h show "r \<le> Sup ?A + Sup ?B" by linarith
  qed
  ultimately show ?thesis by linarith
qed

private lemma variation_approx:
  assumes bv: "ito_bounded_variation v T" and cont: "continuous_on {0..T} v"
    and a: "continuous_on {0..T} a" and b: "continuous_on {0..T} b"
    and bounds: "\<And>y. y \<in> {0..T} \<Longrightarrow> 0 \<le> a y \<and> a y \<le> b y \<and> b y \<le> T"
    and x: "x \<in> {0..T}" and e: "0 < e"
  obtains P where "continuous_on {0..T} P"
    "\<And>y. y \<in> {0..T} \<Longrightarrow> P y \<le> variation v (a y) (b y)"
    "variation v (a x) (b x) - e < P x"
proof -
  have bd: "bdd_above (ito_variation_sums v (a y) (b y))" if "y \<in> {0..T}" for y
    using bv bounds[OF that] unfolding ito_bounded_variation_def
    by (meson bdd_above_mono variation_sums_mono)
  have ne: "ito_variation_sums v (a x) (b x) \<noteq> {}"
    using variation_sums_zero bounds[OF x] by blast
  have "variation v (a x) (b x) - e < variation v (a x) (b x)" using e by simp
  then have "\<exists>r\<in>ito_variation_sums v (a x) (b x). variation v (a x) (b x) - e < r"
    by (rule less_cSup_iff[OF ne bd[OF x], THEN iffD1])
  then obtain N p where p: "mono_on {..N} p" "a x \<le> p 0" "p N \<le> b x"
    and close: "variation v (a x) (b x) - e < (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>)"
    unfolding ito_variation_sums_def by blast
  let ?q = "\<lambda>y i. max (a y) (min (b y) (p i))"
  let ?P = "\<lambda>y. \<Sum>k<N. \<bar>v (?q y (Suc k)) - v (?q y k)\<bar>"
  have cp: "continuous_on {0..T} (\<lambda>y. v (?q y i))" for i
  proof (rule continuous_on_compose2[OF cont])
    show "continuous_on {0..T} (\<lambda>y. ?q y i)" by (intro continuous_intros a b)
    show "(\<lambda>y. ?q y i) ` {0..T} \<subseteq> {0..T}"
    proof (rule image_subsetI)
      fix y assume "y \<in> {0..T}"
      then show "?q y i \<in> {0..T}" using bounds[of y] by (auto intro: order_trans)
    qed
  qed
  show thesis
  proof (rule that[of ?P])
    show "continuous_on {0..T} ?P" by (intro continuous_intros cp)
    show "?P y \<le> variation v (a y) (b y)" if y: "y \<in> {0..T}" for y
    proof (rule cSup_upper[OF _ bd[OF y]], rule variation_sumsI)
      show "mono_on {..N} (?q y)"
        by (rule mono_onI, rule max.mono[OF order_refl], rule min.mono[OF order_refl],
            erule (2) mono_onD[OF p(1)])
      show "a y \<le> ?q y 0" by simp
      show "?q y N \<le> b y" using bounds[OF y] by simp
    qed
    have eq: "?q x i = p i" if "i \<le> N" for i
      using mono_onD[OF p(1), of 0 i] mono_onD[OF p(1), of i N] p(2,3) that
      by (auto intro: order_trans)
    have "?P x = (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>)"
      by (rule sum.cong) (auto simp: eq less_imp_le)
    with close show "variation v (a x) (b x) - e < ?P x" by simp
  qed
qed

private lemma variation_prefix_continuous:
  assumes bv: "ito_bounded_variation v T" and cont: "continuous_on {0..T} v"
  shows "continuous_on {0..T} (variation v 0)"
  unfolding continuous_on_iff
proof (intro ballI allI impI)
  fix x e :: real assume x: "x \<in> {0..T}" and e: "0 < e"
  let ?V = "variation v 0"
  let ?W = "\<lambda>t. variation v t T"
  have add: "?V y + ?W y = ?V T" if "y \<in> {0..T}" for y
    using variation_add[of 0 y T v] that bv by (auto simp: ito_bounded_variation_def)
  obtain P where P: "continuous_on {0..T} P" "\<And>y. y \<in> {0..T} \<Longrightarrow> P y \<le> ?V y"
    "?V x - e/2 < P x"
    by (rule variation_approx[OF bv cont, of "\<lambda>_. 0" id x "e/2", simplified]) (use x e in auto)
  obtain Q where Q: "continuous_on {0..T} Q" "\<And>y. y \<in> {0..T} \<Longrightarrow> Q y \<le> ?W y"
    "?W x - e/2 < Q x"
    by (rule variation_approx[OF bv cont, of id "\<lambda>_. T" x "e/2", simplified]) (use x e in auto)
  have half: "0 < e/2" using e by simp
  obtain dP where dP: "0 < dP" "\<And>y. y \<in> {0..T} \<Longrightarrow> dist y x < dP \<Longrightarrow> dist (P y) (P x) < e/2"
    using P(1)[unfolded continuous_on_iff, rule_format, OF x half] by blast
  obtain dQ where dQ: "0 < dQ" "\<And>y. y \<in> {0..T} \<Longrightarrow> dist y x < dQ \<Longrightarrow> dist (Q y) (Q x) < e/2"
    using Q(1)[unfolded continuous_on_iff, rule_format, OF x half] by blast
  show "\<exists>d>0. \<forall>y\<in>{0..T}. dist y x < d \<longrightarrow> dist (?V y) (?V x) < e"
  proof (intro exI[of _ "min dP dQ"] conjI ballI impI)
    show "0 < min dP dQ" using dP dQ by simp
    fix y assume y: "y \<in> {0..T}" and d: "dist y x < min dP dQ"
    have p: "dist (P y) (P x) < e/2" and q: "dist (Q y) (Q x) < e/2"
      using d dP(2)[OF y] dQ(2)[OF y] by auto
    show "dist (?V y) (?V x) < e"
      using p q P(2)[OF y] Q(2)[OF y] P(3) Q(3) add[OF x] add[OF y]
      unfolding dist_real_def abs_less_iff by (elim conjE; intro conjI; linarith)
  qed
qed

lemma continuous_bv_jordan_clocks:
  assumes T: "0 \<le> T" and v: "continuous_on {0..T} v" "ito_bounded_variation v T"
  obtains p q :: "real \<Rightarrow> real" where "continuous_on UNIV p" "continuous_on UNIV q"
    "mono p" "mono q" "\<And>s t. s \<in> {0..T} \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      v t - v s = (p t - p s) - (q t - q s)"
proof -
  let ?c = "\<lambda>t. max 0 (min T t)"
  let ?V = "variation v 0"
  let ?p = "\<lambda>t. (?V (?c t) + (v (?c t) - v 0)) / 2"
  let ?q = "\<lambda>t. (?V (?c t) - (v (?c t) - v 0)) / 2"
  have c: "?c t \<in> {0..T}" for t using T by simp
  have cm: "mono ?c" by (intro monoI max.mono min.mono order_refl)
  have cv: "continuous_on UNIV (\<lambda>t. v (?c t))"
    by (rule continuous_on_compose2[OF v(1)]) (intro continuous_intros, auto intro: c)
  have cV: "continuous_on UNIV (\<lambda>t. ?V (?c t))"
    by (rule continuous_on_compose2[OF variation_prefix_continuous[OF v(2,1)]]) (intro continuous_intros, auto intro: c)
  have bound: "\<bar>v (?c t) - v (?c s)\<bar> \<le> ?V (?c t) - ?V (?c s)" if "s \<le> t" for s t
  proof -
    have st: "?c s \<le> ?c t" by (rule monoD[OF cm that])
    have bd: "bdd_above (ito_variation_sums v 0 (?c t))"
      using v(2) c[of t] unfolding ito_bounded_variation_def by (auto intro: bdd_above_mono[OF _ variation_sums_mono])
    have bds: "bdd_above (ito_variation_sums v (?c s) (?c t))"
      using bd c[of s] by (auto intro: bdd_above_mono[OF _ variation_sums_mono])
    have "\<bar>v (?c t) - v (?c s)\<bar> \<le> variation v (?c s) (?c t)"
      by (rule cSup_upper[OF variation_sums_increment[OF st] bds])
    then show ?thesis using variation_add[OF _ st bd] c[of s] by fastforce
  qed
  show thesis
  proof (rule that[of ?p ?q])
    show "continuous_on UNIV ?p" "continuous_on UNIV ?q" by (intro continuous_intros cv cV, simp)+
    show "mono ?p" "mono ?q" by (intro monoI; drule bound; simp add: abs_le_iff; linarith)+
    show "v t - v s = (?p t - ?p s) - (?q t - ?q s)" if "s \<in> {0..T}" "t \<in> {0..T}" for s t
      using that by (auto simp: max.absorb2 min.absorb2 field_simps algebra_simps)
  qed
qed

private lemma continuous_clock_Ioc:
  assumes A: "mono A" "continuous_on UNIV A" and ab: "a \<le> b"
  shows "emeasure (interval_measure A) {a<..b} < \<infinity>"
    and "measure (interval_measure A) {a<..b} = A b - A a"
proof -
  have right: "continuous (at_right x) A" for x
    using A(2) unfolding continuous_on_eq_continuous_within
    by (meson UNIV_I continuous_within_subset subset_UNIV)
  show "emeasure (interval_measure A) {a<..b} < \<infinity>"
    by (simp add: emeasure_interval_measure_Ioc[OF ab monoD[OF A(1)] right])
  show "measure (interval_measure A) {a<..b} = A b - A a"
    by (rule measure_interval_measure_Ioc[OF ab monoD[OF A(1)] right])
qed

private lemma continuous_weight_Ioc_integrable:
  fixes g :: "real \<Rightarrow> real"
  assumes A: "mono A" "continuous_on UNIV A" and g: "continuous_on {0..T} g"
    and ab: "0 \<le> a" "a \<le> b" "b \<le> T"
  shows "set_integrable (interval_measure A) {a<..b} g"
proof -
  let ?M = "interval_measure A"
  let ?I = "{a<..b}"
  have fin: "emeasure ?M ?I < \<infinity>" by (rule continuous_clock_Ioc(1)[OF A ab(2)])
  obtain B where B: "0 \<le> B" "\<And>x. x \<in> {0..T} \<Longrightarrow> norm (g x) \<le> B"
    by (rule continuous_on_compact_bound[OF compact_Icc g]) blast
  have gI: "continuous_on ?I g" by (rule continuous_on_subset[OF g]) (use ab in auto)
  show ?thesis
  proof (rule set_integrable_bound[of ?M ?I "\<lambda>_. B" g])
    show "set_integrable ?M ?I (\<lambda>_. B)" unfolding set_integrable_def
      by (rule integrable_indicator) (use fin in simp_all)
    show "set_borel_measurable ?M ?I g"
      unfolding set_borel_measurable_def
      using borel_measurable_continuous_on_indicator[OF _ gI]
      by (simp add: measurable_cong_sets[of ?M borel])
    show "AE x in ?M. x \<in> ?I \<longrightarrow> norm (g x) \<le> norm B"
      by (intro AE_I2) (use ab B in \<open>auto simp: abs_of_nonneg\<close>)
  qed
qed

private lemma stieltjes_cell_error:
  assumes A: "mono A" "continuous_on UNIV A" and g: "continuous_on {0..T} g"
    and ab: "0 \<le> a" "a \<le> b" "b \<le> T"
    and osc: "\<And>x. x \<in> {a<..b} \<Longrightarrow> \<bar>g x - g a\<bar> \<le> d"
  shows "\<bar>g a * (A b - A a) - (LINT x:{a<..b}|interval_measure A. g x)\<bar> \<le> d * (A b - A a)"
proof -
  let ?I = "{a<..b}"
  let ?M = "interval_measure A"
  have fin: "emeasure ?M ?I < \<infinity>" and mass: "measure ?M ?I = A b - A a"
    by (rule continuous_clock_Ioc[OF A ab(2)])+
  have const: "set_integrable ?M ?I (\<lambda>_. c)" for c :: real
    unfolding set_integrable_def by (rule integrable_indicator) (use fin in simp_all)
  have int: "set_integrable ?M ?I g" by (rule continuous_weight_Ioc_integrable[OF A g ab])
  have f: "set_integrable ?M ?I (\<lambda>x. g a - g x)" by (rule set_integral_diff(1)[OF const int])
  have int_const: "(LINT x:?I|?M. c) = c * (A b - A a)" for c :: real
    by (subst set_integral_const) (use fin mass in \<open>auto simp: mult.commute\<close>)
  have eq: "(LINT x:?I|?M. g a - g x) = g a * (A b - A a) - (LINT x:?I|?M. g x)"
    using set_integral_diff(2)[OF const int, of "g a"] by (simp only: int_const)
  have "(LINT x:?I|?M. -d) \<le> (LINT x:?I|?M. g a - g x)"
  proof (rule set_integral_mono_banach[OF const f])
    fix x assume "x \<in> ?I"
    from osc[OF this, unfolded abs_le_iff, THEN conjunct1] show "-d \<le> g a - g x" by linarith
  qed
  moreover have "(LINT x:?I|?M. g a - g x) \<le> (LINT x:?I|?M. d)"
  proof (rule set_integral_mono_banach[OF f const])
    fix x assume "x \<in> ?I"
    from osc[OF this, unfolded abs_le_iff, THEN conjunct2] show "g a - g x \<le> d" by linarith
  qed
  ultimately show ?thesis unfolding int_const eq by (simp add: abs_le_iff)
qed

private lemma stieltjes_partition_error:
  assumes A: "mono A" "continuous_on UNIV A" and g: "continuous_on {0..T} g"
    and p: "mono p" "p 0 = 0" "p N \<le> T"
    and osc: "\<And>i x. i < N \<Longrightarrow> x \<in> {p i<..p (Suc i)} \<Longrightarrow> \<bar>g x - g (p i)\<bar> \<le> d"
  shows "\<bar>(\<Sum>i<N. g (p i) * (A (p (Suc i)) - A (p i))) -
          (LINT x:{0<..p N}|interval_measure A. g x)\<bar> \<le> d * (A (p N) - A 0)"
proof -
  let ?I = "\<lambda>i. {p i<..p (Suc i)}"
  let ?M = "interval_measure A"
  have cover: "(\<Union>i<k. ?I i) = {0<..p k}" for k
  proof (induction k)
    case (Suc k)
    have "p 0 \<le> p k" "p k \<le> p (Suc k)" by (intro monoD[OF p(1)], simp)+
    with Suc.IH p(2) show ?case by (auto simp: lessThan_Suc)
  qed (simp add: p(2))
  have disj: "disjoint_family_on ?I {..<N}"
    unfolding disjoint_family_on_def
  proof (intro ballI impI)
    fix i j assume "i \<in> {..<N}" "j \<in> {..<N}" "i \<noteq> j"
    then have "p (Suc i) \<le> p j \<or> p (Suc j) \<le> p i"
      by (metis Suc_leI less_linear monoD[OF p(1)])
    then show "?I i \<inter> ?I j = {}" by auto
  qed
  have ranges: "0 \<le> p i" "p i \<le> p (Suc i)" "p (Suc i) \<le> T" if "i < N" for i
    using p(2,3) monoD[OF p(1), of 0 i] monoD[OF p(1), of i "Suc i"]
      monoD[OF p(1), of "Suc i" N] that by auto
  have sum_int: "(LINT x:{0<..p N}|?M. g x) = (\<Sum>i<N. LINT x:?I i|?M. g x)"
    unfolding cover[symmetric]
    by (rule set_integral_finite_Union[OF finite_lessThan disj])
       (auto intro: continuous_weight_Ioc_integrable[OF A g] ranges)
  let ?e = "\<lambda>i. g (p i) * (A (p (Suc i)) - A (p i)) - (LINT x:?I i|?M. g x)"
  have "\<bar>(\<Sum>i<N. ?e i)\<bar> \<le> (\<Sum>i<N. \<bar>?e i\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<N. d * (A (p (Suc i)) - A (p i)))"
    by (rule sum_mono) (auto intro: stieltjes_cell_error[OF A g] ranges osc)
  also have "\<dots> = d * (A (p N) - A 0)"
    by (simp only: sum_distrib_left[symmetric] sum_lessThan_telescope[where f="\<lambda>k. A (p k)"] p(2))
  finally show ?thesis by (simp only: sum_int sum_subtractf)
qed

definition capped_dyadic_stieltjes_sum ::
  "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "capped_dyadic_stieltjes_sum T g v n t =
    (let p = (\<lambda>k::nat. min (max 0 t) (T * real k / 2^n)) in
      \<Sum>k<2^n. g (p k) * (v (p (Suc k)) - v (p k)))"

text \<open>The total limit does not test a path event. Its signed integral
  interpretation is only asserted for continuous paths of finite variation.
  A capped cell uses the observation at its left end; a future cell has
  coincident capped endpoints and contributes zero.\<close>

definition signed_stieltjes_integral ::
  "real \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "signed_stieltjes_integral T g v t = lim (\<lambda>n. capped_dyadic_stieltjes_sum T g v n t)"

lemma capped_dyadic_stieltjes_sum_zero [simp]:
  "capped_dyadic_stieltjes_sum 0 g v n t = 0"
  "0 \<le> T \<Longrightarrow> capped_dyadic_stieltjes_sum T g v n 0 = 0"
  by (simp_all add: capped_dyadic_stieltjes_sum_def min_absorb2)

lemma signed_stieltjes_integral_zero [simp]:
  "signed_stieltjes_integral 0 g v t = 0" "0 \<le> T \<Longrightarrow> signed_stieltjes_integral T g v 0 = 0"
  unfolding signed_stieltjes_integral_def by simp_all

lemma signed_stieltjes_integral_cong_prefix:
  assumes t: "0 \<le> t" "0 \<le> T"
    and g: "\<And>s. s \<in> {0..t} \<Longrightarrow> g s = h s"
    and v: "\<And>s u. s \<in> {0..t} \<Longrightarrow> u \<in> {0..t} \<Longrightarrow> v u - v s = z u - z s"
  shows "signed_stieltjes_integral T g v t = signed_stieltjes_integral T h z t"
proof -
  let ?p = "\<lambda>n k::nat. min (max 0 t) (T * real k / 2^n)"
  have p: "?p n k \<in> {0..t}" for n k using t by simp
  show ?thesis unfolding signed_stieltjes_integral_def capped_dyadic_stieltjes_sum_def Let_def
    by (intro arg_cong[where f=lim] ext sum.cong refl) (simp only: g[OF p] v[OF p p])
qed

private lemma dyadic_time_mono:
  "0 \<le> T \<Longrightarrow> mono (\<lambda>k::nat. T * real k / 2^n)"
  by (intro monoI) (simp add: divide_right_mono mult_left_mono)

lemma capped_dyadic_stieltjes_sum_freeze:
  assumes T: "0 \<le> T" and t: "T \<le> t"
  shows "capped_dyadic_stieltjes_sum T g v n t = capped_dyadic_stieltjes_sum T g v n T"
proof -
  have grid: "T * real k / 2^n \<le> T" if "k \<le> 2^n" for k :: nat
    using monoD[OF dyadic_time_mono[of T n, OF T] that] by simp
  have cap: "min (max 0 t) (T * real k / 2^n) = min (max 0 T) (T * real k / 2^n)"
    if "k \<le> 2^n" for k :: nat
    using grid[OF that] T t by (auto simp: min.absorb2 intro: order_trans)
  show ?thesis unfolding capped_dyadic_stieltjes_sum_def Let_def
    by (intro sum.cong refl) (auto simp only: lessThan_iff cap less_imp_le Suc_leI)
qed

lemma signed_stieltjes_integral_freeze:
  "0 \<le> T \<Longrightarrow> T \<le> t \<Longrightarrow> signed_stieltjes_integral T g v t = signed_stieltjes_integral T g v T"
  unfolding signed_stieltjes_integral_def
  by (intro arg_cong[where f=lim] ext capped_dyadic_stieltjes_sum_freeze)

lemma capped_dyadic_stieltjes_sum_continuous:
  assumes T: "0 \<le> T" and g: "continuous_on {0..T} g" and v: "continuous_on {0..T} v"
  shows "continuous_on {0..T} (capped_dyadic_stieltjes_sum T g v n)"
proof -
  let ?p = "\<lambda>t k::nat. min (max 0 t) (T * real k / 2^n)"
  have cap: "continuous_on {0..T} (\<lambda>t. h (?p t k))" if "continuous_on {0..T} h" for h :: "real \<Rightarrow> real" and k
    by (rule continuous_on_compose2[OF that]) (intro continuous_intros, use T in auto)
  show ?thesis unfolding capped_dyadic_stieltjes_sum_def Let_def
    by (intro continuous_intros cap[OF g] cap[OF v])
qed

lemma capped_dyadic_stieltjes_sum_uniform_signed:
  assumes T: "0 \<le> T" and g: "continuous_on {0..T} g"
    and p: "mono p" "continuous_on UNIV p" and q: "mono q" "continuous_on UNIV q"
    and incr: "\<And>s t. s \<in> {0..T} \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      v t - v s = (p t - p s) - (q t - q s)"
  shows "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T g v)
    (\<lambda>t. (LINT x:{0<..t}|interval_measure p. g x) - (LINT x:{0<..t}|interval_measure q. g x)) sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  let ?B = "(p T - p 0) + (q T - q 0)"
  let ?eps = "e / (1 + ?B)"
  have B: "0 \<le> ?B" using monoD[OF p(1) T] monoD[OF q(1) T] by simp
  then have eps: "0 < ?eps" using e by simp
  have uniform: "uniformly_continuous_on {0..T} g" by (rule compact_uniformly_continuous[OF g compact_Icc])
  obtain d where d: "0 < d" and mod:
    "\<And>x y. x \<in> {0..T} \<Longrightarrow> y \<in> {0..T} \<Longrightarrow> dist y x < d \<Longrightarrow> dist (g y) (g x) < ?eps"
    using uniformly_continuous_onE[OF uniform eps] by blast
  have "(\<lambda>n. T / (2::real)^n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
  from tendstoD[OF this d] have "\<forall>\<^sub>F n in sequentially. T / 2^n < d"
    using T by (auto elim!: eventually_mono simp: dist_real_def abs_of_nonneg)
  then show "\<forall>\<^sub>F n in sequentially. \<forall>t\<in>{0..T}. dist (capped_dyadic_stieltjes_sum T g v n t)
      ((LINT x:{0<..t}|interval_measure p. g x) - (LINT x:{0<..t}|interval_measure q. g x)) < e"
  proof eventually_elim
    fix n assume mesh: "T / 2^n < d"
    show "\<forall>t\<in>{0..T}. dist (capped_dyadic_stieltjes_sum T g v n t)
      ((LINT x:{0<..t}|interval_measure p. g x) - (LINT x:{0<..t}|interval_measure q. g x)) < e"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      let ?N = "2^n :: nat"
      let ?r = "\<lambda>k::nat. T * real k / 2^n"
      let ?c = "\<lambda>k. min t (?r k)"
      let ?S = "\<lambda>A. \<Sum>k<?N. g (?c k) * (A (?c (Suc k)) - A (?c k))"
      let ?I = "\<lambda>A. LINT x:{0<..t}|interval_measure A. g x"
      have cm: "mono ?c" by (intro monoI min.mono order_refl monoD[OF dyadic_time_mono[of T n, OF T]])
      have c0: "?c 0 = 0" and cN: "?c ?N = t" using t by (simp_all add: min.absorb2 min.absorb1)
      have c: "?c k \<in> {0..T}" for k using t T by (auto intro: min.coboundedI1)
      have osc: "\<bar>g x - g (?c k)\<bar> \<le> ?eps" if x: "x \<in> {?c k<..?c (Suc k)}" for k x
      proof -
        have md: "?r (Suc k) - ?r k = T / 2^n"
          by (simp add: diff_divide_distrib[symmetric] algebra_simps)
        have cap: "?c (Suc k) - ?c k \<le> ?r (Suc k) - ?r k"
          using monoD[OF dyadic_time_mono[of T n, OF T], of k "Suc k"]
          by (auto simp: min_def split: if_splits)
        have xd: "dist x (?c k) < d" using x cap mesh md by (simp add: dist_real_def abs_of_nonneg; linarith)
        have xT: "x \<in> {0..T}" using x c[of "Suc k"] c[of k] by (meson greaterThanAtMost_iff atLeastAtMost_iff le_less_trans less_imp_le order_trans)
        show ?thesis using mod[OF c[of k] xT xd] by (simp only: dist_real_def less_imp_le)
      qed
      have err: "\<bar>?S A - ?I A\<bar> \<le> ?eps * (A t - A 0)"
        if "mono A" "continuous_on UNIV A" for A
        using stieltjes_partition_error[OF that g cm c0, of ?N ?eps] cN t osc by simp
      have cap0: "max 0 t = t" using t by (simp add: max.absorb2)
      have diff: "capped_dyadic_stieltjes_sum T g v n t = ?S p - ?S q"
        unfolding capped_dyadic_stieltjes_sum_def Let_def
        by (simp only: cap0 incr[OF c c] right_diff_distrib sum_subtractf)
      have "\<bar>(?S p - ?S q) - (?I p - ?I q)\<bar> \<le> \<bar>?S p - ?I p\<bar> + \<bar>?S q - ?I q\<bar>"
        using abs_triangle_ineq4[of "?S p - ?I p" "?S q - ?I q"] by (simp add: algebra_simps)
      also have "\<dots> \<le> ?eps * ?B"
      proof -
        have "?eps * (p t - p 0) \<le> ?eps * (p T - p 0)"
          by (intro mult_left_mono diff_right_mono monoD[OF p(1)]) (use t eps in auto)
        moreover have "?eps * (q t - q 0) \<le> ?eps * (q T - q 0)"
          by (intro mult_left_mono diff_right_mono monoD[OF q(1)]) (use t eps in auto)
        ultimately show ?thesis using err[OF p] err[OF q] by (simp add: distrib_left; linarith)
      qed
      also have "\<dots> < e" using B e by (simp add: divide_simps)
      finally show "dist (capped_dyadic_stieltjes_sum T g v n t) (?I p - ?I q) < e"
        by (simp only: dist_real_def diff)
    qed
  qed
qed

lemma signed_stieltjes_integral_increment:
  assumes T: "0 \<le> T" and g: "continuous_on {0..T} g"
    and p: "mono p" "continuous_on UNIV p" and q: "mono q" "continuous_on UNIV q"
    and incr: "\<And>u v'. u \<in> {0..T} \<Longrightarrow> v' \<in> {0..T} \<Longrightarrow>
      v v' - v u = (p v' - p u) - (q v' - q u)"
    and st: "0 \<le> s" "s \<le> t" "t \<le> T"
  shows "signed_stieltjes_integral T g v t - signed_stieltjes_integral T g v s =
    (LINT x:{s<..t}|interval_measure p. g x) - (LINT x:{s<..t}|interval_measure q. g x)"
proof -
  have u: "u \<in> {0..T}" if "u = s \<or> u = t" for u using st that by auto
  have eq: "signed_stieltjes_integral T g v u =
    (LINT x:{0<..u}|interval_measure p. g x) - (LINT x:{0<..u}|interval_measure q. g x)"
    if "u \<in> {0..T}" for u
    unfolding signed_stieltjes_integral_def
    by (rule limI, rule tendsto_uniform_limitI[OF capped_dyadic_stieltjes_sum_uniform_signed[OF T g p q incr] that])
  have split: "(LINT x:{0<..t}|interval_measure A. g x) =
    (LINT x:{0<..s}|interval_measure A. g x) + (LINT x:{s<..t}|interval_measure A. g x)"
    if A: "mono A" "continuous_on UNIV A" for A
  proof -
    have union: "{0<..s} \<union> {s<..t} = {0<..t}" using st by auto
    show ?thesis using st
      by (intro set_integral_Un[of "{0<..s}" "{s<..t}", unfolded union])
         (auto intro!: continuous_weight_Ioc_integrable[OF A g] intro: order_trans)
  qed
  show ?thesis using eq[OF u, of t] eq[OF u, of s] split[OF p] split[OF q] by simp
qed

lemma signed_stieltjes_integral_restrict_prefix:
  assumes t: "t \<in> {0..S}" and ST: "S \<le> T"
    and g: "continuous_on {0..T} g"
    and v: "continuous_on {0..T} v" "ito_bounded_variation v T"
  shows "signed_stieltjes_integral S g v t = signed_stieltjes_integral T g v t"
proof -
  have S: "0 \<le> S" and T: "0 \<le> T" and t': "0 \<le> t" "t \<le> S" "t \<le> T"
    using t ST by auto
  obtain p q where pq: "continuous_on UNIV p" "continuous_on UNIV q" "mono p" "mono q"
    and d: "\<And>u s. u \<in> {0..T} \<Longrightarrow> s \<in> {0..T} \<Longrightarrow>
      v s - v u = (p s - p u) - (q s - q u)"
    by (rule continuous_bv_jordan_clocks[OF T v]) blast
  have sub: "{0..S} \<subseteq> {0..T}" using ST by auto
  have gS: "continuous_on {0..S} g" by (rule continuous_on_subset[OF g sub])
  note eqS = signed_stieltjes_integral_increment[OF S gS pq(3,1,4,2) d[OF subsetD[OF sub] subsetD[OF sub]] order_refl t'(1,2)]
  note eqT = signed_stieltjes_integral_increment[OF T g pq(3,1,4,2) d order_refl t'(1,3)]
  from eqS eqT show ?thesis by (simp add: S T)
qed

lemma signed_stieltjes_integral_uniform:
  assumes T: "0 \<le> T" and g: "continuous_on {0..T} g"
    and v: "continuous_on {0..T} v" "ito_bounded_variation v T"
  shows "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T g v) (signed_stieltjes_integral T g v) sequentially"
proof -
  obtain p q where pq: "continuous_on UNIV p" "continuous_on UNIV q" "mono p" "mono q"
    "\<And>s t. s \<in> {0..T} \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> v t - v s = (p t - p s) - (q t - q s)"
    by (rule continuous_bv_jordan_clocks[OF T v]) blast
  from capped_dyadic_stieltjes_sum_uniform_signed[OF T g pq(3,1,4,2,5)] show ?thesis
    unfolding signed_stieltjes_integral_def
    by (rule uniformly_convergent_uniform_limit_iff[THEN iffD1, OF uniformly_convergentI])
qed

lemma signed_stieltjes_integral_continuous:
  assumes T: "0 \<le> T" and g: "continuous_on {0..T} g"
    and v: "continuous_on {0..T} v" "ito_bounded_variation v T"
  shows "continuous_on {0..} (signed_stieltjes_integral T g v)"
proof -
  have C: "continuous_on {0..T} (signed_stieltjes_integral T g v)"
    by (rule uniform_limit_theorem[OF _ signed_stieltjes_integral_uniform[OF T g v]])
       (simp_all add: capped_dyadic_stieltjes_sum_continuous[OF T g v(1)])
  have "continuous_on {0..} (\<lambda>t. signed_stieltjes_integral T g v (min T t))"
    by (rule continuous_on_compose2[OF C]) (intro continuous_intros, use T in auto)
  then show ?thesis
    by (rule continuous_on_eq)
       (auto simp: min_def intro: signed_stieltjes_integral_freeze[OF T, symmetric] less_imp_le)
qed

lemma signed_stieltjes_integral_constant:
  assumes T: "0 \<le> T" and t: "0 \<le> t"
  shows "signed_stieltjes_integral T (\<lambda>_. a) v t = a * (v (min t T) - v 0)"
proof -
  have "capped_dyadic_stieltjes_sum T (\<lambda>_. a) v n t = a * (v (min t T) - v 0)" for n
  proof -
    let ?p = "\<lambda>k::nat. min (max 0 t) (T * real k / 2^n)"
    show ?thesis unfolding capped_dyadic_stieltjes_sum_def Let_def
      by (simp only: sum_distrib_left[symmetric] sum_lessThan_telescope[where f="\<lambda>k. v (?p k)"])
         (use t in \<open>simp add: max.absorb2 min.absorb2\<close>)
  qed
  then show ?thesis unfolding signed_stieltjes_integral_def by simp
qed

end

context filtered_probability_space
begin

lemma capped_dyadic_stieltjes_sum_adapted:
  assumes T: "0 \<le> T" and t: "0 \<le> t" and G: "adapted F G borel" and V: "adapted F V borel"
  shows "(\<lambda>w. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. V s w) n t) \<in> borel_measurable (F t)"
proof -
  let ?p = "\<lambda>k::nat. min (max 0 t) (T * real k / 2^n)"
  have past: "Y (?p k) \<in> borel_measurable (F t)" if "adapted F Y borel" for k and Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
    by (rule measurable_F_mono[OF _ adaptedD[OF that]]) (use T t in auto)
  note [measurable] = past[OF G] past[OF V]
  show ?thesis unfolding capped_dyadic_stieltjes_sum_def Let_def by measurable
qed

lemma signed_stieltjes_integral_process:
  assumes T: "0 \<le> T" and G: "adapted F G borel" and V: "adapted F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w) \<and>
      continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
  defines "I \<equiv> \<lambda>t w. signed_stieltjes_integral T (\<lambda>s. G s w) (\<lambda>s. V s w) t"
  shows "adapted F I borel"
    and "AE w in M. continuous_on {0..} (\<lambda>t. I t w) \<and> uniform_limit {0..T}
      (\<lambda>n t. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. V s w) n t) (\<lambda>t. I t w) sequentially"
proof -
  show "adapted F I borel" unfolding adapted_def adapted_on_def I_def signed_stieltjes_integral_def
    by (intro ballI borel_measurable_lim_metric capped_dyadic_stieltjes_sum_adapted[OF T _ G V]) simp_all
  show "AE w in M. continuous_on {0..} (\<lambda>t. I t w) \<and> uniform_limit {0..T}
      (\<lambda>n t. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. V s w) n t) (\<lambda>t. I t w) sequentially"
    using paths unfolding I_def
    by eventually_elim (auto intro: signed_stieltjes_integral_uniform[OF T] signed_stieltjes_integral_continuous[OF T])
qed

end

end
