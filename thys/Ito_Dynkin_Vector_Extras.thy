theory Ito_Dynkin_Vector_Extras
  imports Ito_Dynkin_Vector
begin

section \<open>Small C^2 facts for the vector Dynkin formula\<close>
text \<open>U1: a bounded linear functional plus a constant is C^2.\<close>
lemma ito_c2_on_md_blinfun_affine:
  fixes l :: "'v::euclidean_space \<Rightarrow>\<^sub>L real"
  shows "ito_c2_on_md S (\<lambda>x. l x + a) (\<lambda>_. l) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x
  show "((\<lambda>x. blinfun_apply l x + a) has_derivative blinfun_apply l) (at x)"
    by (auto intro!: derivative_eq_intros blinfun.bounded_linear_right)
  show "((\<lambda>_. l) has_derivative blinfun_apply 0) (at x)"
    by (simp add: has_derivative_const zero_blinfun.rep_eq)
qed simp

text \<open>U2: ito_c2_on_md_compose_real with the outer function C^2 only on a set containing the range.\<close>
lemma ito_c2_on_md_compose_real_on:
  fixes h :: "'v::euclidean_space \<Rightarrow> real"
  assumes q: "ito_c2_on U q q' q''" and h: "ito_c2_on_md S h Dh D2h" and hU: "h ` S \<subseteq> U"
  shows "ito_c2_on_md S (\<lambda>x. q (h x)) (\<lambda>x. q' (h x) *\<^sub>R Dh x)
    (\<lambda>x. q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x assume x: "x \<in> S"
  have hx: "h x \<in> U" using hU x by blast
  note dh = ito_c2_on_mdD(1,2)[OF h x]
  have dq: "(q has_derivative (*) (q' (h x))) (at (h x))"
    "(q' has_derivative (*) (q'' (h x))) (at (h x))"
    using ito_c2_onD(1,2)[OF q hx] by (simp_all add: has_field_derivative_def)
  have c1: "((\<lambda>x. q (h x)) has_derivative (\<lambda>u. q' (h x) * Dh x u)) (at x)"
    using diff_chain_at[OF dh(1) dq(1)] by (simp add: comp_def)
  then show "((\<lambda>x. q (h x)) has_derivative blinfun_apply (q' (h x) *\<^sub>R Dh x)) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.scaleR_left)
  have c2: "((\<lambda>x. q' (h x)) has_derivative (\<lambda>u. q'' (h x) * Dh x u)) (at x)"
    using diff_chain_at[OF dh(1) dq(2)] by (simp add: comp_def)
  have "((\<lambda>x. q' (h x) *\<^sub>R Dh x) has_derivative (\<lambda>u. q' (h x) *\<^sub>R D2h x u + (q'' (h x) * Dh x u) *\<^sub>R Dh x)) (at x)"
    by (rule has_derivative_scaleR[OF c2 dh(2)])
  then show "((\<lambda>x. q' (h x) *\<^sub>R Dh x) has_derivative
      blinfun_apply (q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.add_left blinfun.scaleR_left
        blinfun_scaleR_left.rep_eq mult.commute)
next
  have cq: "continuous_on U q'" "continuous_on U q''"
    using ito_c2_on_continuous_on(2)[OF q] ito_c2_onD(3)[OF q] by blast+
  note ch = ito_c2_on_md_continuous_on[OF h] ito_c2_on_mdD(3)[OF h]
  have sl: "continuous_on S (\<lambda>x. blinfun_scaleR_left (Dh x))"
    by (intro bounded_linear.continuous_on[OF bounded_linear_blinfun_scaleR_left] ch)
  have "continuous_on S (\<lambda>x. q' (h x))" "continuous_on S (\<lambda>x. q'' (h x))"
    by (intro continuous_on_compose2[OF cq(1) ch(1) hU] continuous_on_compose2[OF cq(2) ch(1) hU])+
  then show "continuous_on S (\<lambda>x. q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))"
    by (intro continuous_intros ch sl)
qed


text \<open>Composition with a scalar function that is \<open>C\<^sup>2\<close> on a set containing the range, in the
  form of a closure rule. It is not tagged @{text ito_c2_md_intros}: its outer function is not
  determined by the goal. Pass an instance for a user's scalar function as an
  @{text intro} fact of @{method ito_c2}.\<close>

lemma ito_c2_on_md_compose_on:
  fixes h :: "'v::euclidean_space \<Rightarrow> real"
  assumes q: "ito_c2_on U q q' q''" and h: "ito_c2_on_md A h Dh D2h" and hU: "\<And>v. v \<in> A \<Longrightarrow> h v \<in> U"
  shows "ito_c2_on_md A (\<lambda>v. q (h v)) (\<lambda>v. q' (h v) *\<^sub>R Dh v)
    (\<lambda>v. q' (h v) *\<^sub>R D2h v + q'' (h v) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
  by (rule ito_c2_on_md_compose_real_on[OF q h]) (use hU in blast)

text \<open>Functions that are \<open>C\<^sup>2\<close> only on part of the line: the denominator, the logarithm and
  the square root are applied to a function that is nonzero or positive on @{term A}. The side
  condition is left to the caller.\<close>

lemma ito_c2_on_md_inverse [ito_c2_md_intros]:
  assumes h: "ito_c2_on_md A h Dh D2h" and nz: "\<And>v. v \<in> A \<Longrightarrow> h v \<noteq> 0"
  shows "ito_c2_on_md A (\<lambda>v. inverse (h v)) (\<lambda>v. (- (inverse (h v))\<^sup>2) *\<^sub>R Dh v)
    (\<lambda>v. (- (inverse (h v))\<^sup>2) *\<^sub>R D2h v + (2 * inverse (h v) ^ 3) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on {y::real. y \<noteq> 0} inverse (\<lambda>y. - (inverse y)\<^sup>2) (\<lambda>y. 2 * inverse y ^ 3)"
    unfolding ito_c2_on_def
  proof (intro conjI ballI)
    fix y :: real assume y: "y \<in> {y. y \<noteq> 0}"
    then have y0: "y \<noteq> 0" by simp
    show "(inverse has_real_derivative - (inverse y)\<^sup>2) (at y)"
      using DERIV_inverse[OF y0] by (simp add: power2_eq_square)
  next
    fix y :: real assume y: "y \<in> {y. y \<noteq> 0}"
    then have y0: "y \<noteq> 0" by simp
    show "((\<lambda>y. - (inverse y)\<^sup>2) has_real_derivative 2 * inverse y ^ 3) (at y)"
      by (rule DERIV_cong[OF DERIV_minus[OF DERIV_power[OF DERIV_inverse[OF y0]]]])
        (simp add: field_simps power2_eq_square power3_eq_cube)
  next
    show "continuous_on {y::real. y \<noteq> 0} (\<lambda>y. 2 * inverse y ^ 3)"
      by (intro continuous_intros) auto
  qed
  show ?thesis
    by (rule ito_c2_on_md_compose_on[OF q h]) (use nz in simp)
qed

lemma ito_c2_on_md_divide [ito_c2_md_intros]:
  assumes f: "ito_c2_on_md A f Df D2f" and g: "ito_c2_on_md A g Dg D2g"
    and nz: "\<And>v. v \<in> A \<Longrightarrow> g v \<noteq> 0"
  shows "ito_c2_on_md A (\<lambda>v. f v / g v)
    (\<lambda>v. f v *\<^sub>R ((- (inverse (g v))\<^sup>2) *\<^sub>R Dg v) + inverse (g v) *\<^sub>R Df v)
    (\<lambda>v. f v *\<^sub>R ((- (inverse (g v))\<^sup>2) *\<^sub>R D2g v + (2 * inverse (g v) ^ 3) *\<^sub>R (blinfun_scaleR_left (Dg v) o\<^sub>L Dg v)) +
      (blinfun_scaleR_left ((- (inverse (g v))\<^sup>2) *\<^sub>R Dg v) o\<^sub>L Df v) + inverse (g v) *\<^sub>R D2f v +
      (blinfun_scaleR_left (Df v) o\<^sub>L ((- (inverse (g v))\<^sup>2) *\<^sub>R Dg v)))"
  using ito_c2_on_md_mult[OF f ito_c2_on_md_inverse[OF g nz]] by (simp add: divide_inverse)

lemma ito_c2_on_md_ln [ito_c2_md_intros]:
  assumes h: "ito_c2_on_md A h Dh D2h" and pos: "\<And>v. v \<in> A \<Longrightarrow> 0 < h v"
  shows "ito_c2_on_md A (\<lambda>v. ln (h v)) (\<lambda>v. inverse (h v) *\<^sub>R Dh v)
    (\<lambda>v. inverse (h v) *\<^sub>R D2h v + (- (inverse (h v))\<^sup>2) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on {0<..} ln inverse (\<lambda>y. - (inverse y)\<^sup>2)"
    unfolding ito_c2_on_def
  proof (intro conjI ballI)
    fix y :: real assume y: "y \<in> {0<..}"
    then have y0: "0 < y" by simp
    show "(ln has_real_derivative inverse y) (at y)" by (rule DERIV_ln[OF y0])
  next
    fix y :: real assume y: "y \<in> {0<..}"
    then have y0: "0 < y" by simp
    show "(inverse has_real_derivative - (inverse y)\<^sup>2) (at y)"
      using DERIV_inverse[OF y0[THEN less_imp_neq, THEN not_sym]] by (simp add: power2_eq_square)
  next
    show "continuous_on {0<..} (\<lambda>y::real. - (inverse y)\<^sup>2)"
      by (intro continuous_intros) auto
  qed
  show ?thesis
    by (rule ito_c2_on_md_compose_on[OF q h]) (use pos in simp)
qed

lemma ito_c2_on_md_sqrt [ito_c2_md_intros]:
  assumes h: "ito_c2_on_md A h Dh D2h" and pos: "\<And>v. v \<in> A \<Longrightarrow> 0 < h v"
  shows "ito_c2_on_md A (\<lambda>v. sqrt (h v)) (\<lambda>v. (inverse (sqrt (h v)) / 2) *\<^sub>R Dh v)
    (\<lambda>v. (inverse (sqrt (h v)) / 2) *\<^sub>R D2h v +
      (- (inverse (sqrt (h v)) ^ 3) / 4) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on {0<..} sqrt (\<lambda>y. inverse (sqrt y) / 2) (\<lambda>y. - (inverse (sqrt y) ^ 3) / 4)"
    unfolding ito_c2_on_def
  proof (intro conjI ballI)
    fix y :: real assume y: "y \<in> {0<..}"
    then have y0: "0 < y" by simp
    show "(sqrt has_real_derivative inverse (sqrt y) / 2) (at y)" by (rule DERIV_real_sqrt[OF y0])
  next
    fix y :: real assume y: "y \<in> {0<..}"
    then have y0: "0 < y" by simp
    have s: "sqrt y \<noteq> 0" using y0 by simp
    have h2: "(inverse has_real_derivative - (inverse (sqrt y))\<^sup>2) (at (sqrt y))"
      using DERIV_inverse[OF s] by (simp add: power2_eq_square)
    have h3: "((\<lambda>y. inverse (sqrt y)) has_real_derivative - (inverse (sqrt y))\<^sup>2 * (inverse (sqrt y) / 2)) (at y)"
      by (rule DERIV_chain2[OF h2 DERIV_real_sqrt[OF y0]])
    have "((\<lambda>y. inverse (sqrt y) / 2) has_real_derivative - (inverse (sqrt y))\<^sup>2 * (inverse (sqrt y) / 2) / 2) (at y)"
      by (rule DERIV_cdivide[OF h3])
    then show "((\<lambda>y. inverse (sqrt y) / 2) has_real_derivative - (inverse (sqrt y) ^ 3) / 4) (at y)"
      by (simp add: field_simps power3_eq_cube power2_eq_square)
  next
    show "continuous_on {0<..} (\<lambda>y. - (inverse (sqrt y) ^ 3) / 4)"
      by (intro continuous_intros) auto
  qed
  show ?thesis
    by (rule ito_c2_on_md_compose_on[OF q h]) (use pos in simp)
qed

end
