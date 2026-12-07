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

end
