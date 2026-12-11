theory Ito_Dynkin_Vector
  imports Ito_Local_Lipschitz_SDE_Vector
begin

section \<open>Dynkin's formula and Ville's inequality for vector SDEs\<close>

text \<open>The vector analogue of the second half of @{theory Ito_Integral.Ito_Dynkin}: a \<open>C\<^sup>2\<close>
  calculus for functions on a Euclidean space (sums, products, composition with a scalar
  function), compactly supported \<open>C\<^sup>2\<close> extensions, Itô's formula along a globally Lipschitz
  vector solution, and, for the solutions of locally Lipschitz vector equations
  (@{text ito_lsde_process_md}), the martingale property of the Dynkin processes, Dynkin's
  supermartingale and Ville's inequality. The pathwise part and the passage from the Dynkin
  martingale to Ville's inequality are the generic ones of @{locale ito_lsde_paths}.\<close>

subsection \<open>A \<open>C\<^sup>2\<close> calculus in Euclidean space\<close>

lemma ito_c2_on_md_sum [ito_c2_md_intros]:
  fixes f :: "'i \<Rightarrow> 'v::euclidean_space \<Rightarrow> real"
  assumes "\<And>i. i \<in> I \<Longrightarrow> ito_c2_on_md S (f i) (Df i) (D2f i)"
  shows "ito_c2_on_md S (\<lambda>x. \<Sum>i\<in>I. f i x) (\<lambda>x. \<Sum>i\<in>I. Df i x) (\<lambda>x. \<Sum>i\<in>I. D2f i x)"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x assume x: "x \<in> S"
  show "((\<lambda>x. \<Sum>i\<in>I. f i x) has_derivative blinfun_apply (\<Sum>i\<in>I. Df i x)) (at x)"
    unfolding blinfun.sum_left[abs_def]
    by (rule has_derivative_sum) (use ito_c2_on_mdD(1)[OF assms x] in blast)
  show "((\<lambda>x. \<Sum>i\<in>I. Df i x) has_derivative blinfun_apply (\<Sum>i\<in>I. D2f i x)) (at x)"
    unfolding blinfun.sum_left[abs_def]
    by (rule has_derivative_sum) (use ito_c2_on_mdD(2)[OF assms x] in blast)
next
  show "continuous_on S (\<lambda>x. \<Sum>i\<in>I. D2f i x)"
    by (intro continuous_on_sum ito_c2_on_mdD(3)[OF assms])
qed

lemma ito_c2_on_md_mult [ito_c2_md_intros]:
  fixes f g :: "'v::euclidean_space \<Rightarrow> real"
  assumes f: "ito_c2_on_md S f Df D2f" and g: "ito_c2_on_md S g Dg D2g"
  shows "ito_c2_on_md S (\<lambda>x. f x * g x) (\<lambda>x. f x *\<^sub>R Dg x + g x *\<^sub>R Df x)
    (\<lambda>x. f x *\<^sub>R D2g x + (blinfun_scaleR_left (Dg x) o\<^sub>L Df x) +
      g x *\<^sub>R D2f x + (blinfun_scaleR_left (Df x) o\<^sub>L Dg x))"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x assume x: "x \<in> S"
  note df = ito_c2_on_mdD(1,2)[OF f x] and dg = ito_c2_on_mdD(1,2)[OF g x]
  show "((\<lambda>x. f x * g x) has_derivative blinfun_apply (f x *\<^sub>R Dg x + g x *\<^sub>R Df x)) (at x)"
    using has_derivative_mult[OF df(1) dg(1)]
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.add_left blinfun.scaleR_left algebra_simps)
  have "((\<lambda>x. f x *\<^sub>R Dg x + g x *\<^sub>R Df x) has_derivative
      (\<lambda>h. (f x *\<^sub>R D2g x h + Df x h *\<^sub>R Dg x) + (g x *\<^sub>R D2f x h + Dg x h *\<^sub>R Df x))) (at x)"
    by (intro has_derivative_add has_derivative_scaleR df dg)
  then show "((\<lambda>x. f x *\<^sub>R Dg x + g x *\<^sub>R Df x) has_derivative
      blinfun_apply (f x *\<^sub>R D2g x + (blinfun_scaleR_left (Dg x) o\<^sub>L Df x) +
      g x *\<^sub>R D2f x + (blinfun_scaleR_left (Df x) o\<^sub>L Dg x))) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.add_left blinfun.scaleR_left
        blinfun_scaleR_left.rep_eq)
next
  note cf = ito_c2_on_md_continuous_on[OF f] ito_c2_on_mdD(3)[OF f]
  note cg = ito_c2_on_md_continuous_on[OF g] ito_c2_on_mdD(3)[OF g]
  have sl: "continuous_on S (\<lambda>x. blinfun_scaleR_left (Dg x))" "continuous_on S (\<lambda>x. blinfun_scaleR_left (Df x))"
    by (intro bounded_linear.continuous_on[OF bounded_linear_blinfun_scaleR_left] cf cg)+
  show "continuous_on S (\<lambda>x. f x *\<^sub>R D2g x + (blinfun_scaleR_left (Dg x) o\<^sub>L Df x) +
      g x *\<^sub>R D2f x + (blinfun_scaleR_left (Df x) o\<^sub>L Dg x))"
    by (intro continuous_intros cf cg sl)
qed

text \<open>Composition with a scalar \<open>C\<^sup>2\<close> function.\<close>

lemma ito_c2_on_md_compose_real:
  fixes h :: "'v::euclidean_space \<Rightarrow> real"
  assumes q: "ito_c2_on UNIV q q' q''" and h: "ito_c2_on_md S h Dh D2h"
  shows "ito_c2_on_md S (\<lambda>x. q (h x)) (\<lambda>x. q' (h x) *\<^sub>R Dh x)
    (\<lambda>x. q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x assume x: "x \<in> S"
  note dh = ito_c2_on_mdD(1,2)[OF h x]
  have dq: "(q has_derivative (*) (q' (h x))) (at (h x))"
    "(q' has_derivative (*) (q'' (h x))) (at (h x))"
    using ito_c2_onD(1,2)[OF q, of "h x"] by (simp_all add: has_field_derivative_def)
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
  have cq: "continuous_on UNIV q'" "continuous_on UNIV q''"
    using ito_c2_on_continuous_on(2)[OF q] ito_c2_onD(3)[OF q] by blast+
  note ch = ito_c2_on_md_continuous_on[OF h] ito_c2_on_mdD(3)[OF h]
  have sl: "continuous_on S (\<lambda>x. blinfun_scaleR_left (Dh x))"
    by (intro bounded_linear.continuous_on[OF bounded_linear_blinfun_scaleR_left] ch)
  have "continuous_on S (\<lambda>x. q' (h x))" "continuous_on S (\<lambda>x. q'' (h x))"
    by (intro continuous_on_compose2[OF cq(1) ch(1)] continuous_on_compose2[OF cq(2) ch(1)]; simp)+
  then show "continuous_on S (\<lambda>x. q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))"
    by (intro continuous_intros ch sl)
qed

lemma ito_c2_on_md_exp [ito_c2_md_intros]:
  assumes "ito_c2_on_md A h Dh D2h"
  shows "ito_c2_on_md A (\<lambda>v. exp (h v)) (\<lambda>v. exp (h v) *\<^sub>R Dh v)
    (\<lambda>v. exp (h v) *\<^sub>R D2h v + exp (h v) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
  using ito_c2_on_md_compose_real[of exp exp exp, OF _ assms]
  by (simp add: ito_c2_on_def DERIV_exp continuous_on_exp continuous_on_id)

lemma ito_c2_on_md_power2 [ito_c2_md_intros]:
  assumes "ito_c2_on_md A h Dh D2h"
  shows "ito_c2_on_md A (\<lambda>v. (h v)\<^sup>2) (\<lambda>v. (2 * h v) *\<^sub>R Dh v)
    (\<lambda>v. (2 * h v) *\<^sub>R D2h v + 2 *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on UNIV (\<lambda>y::real. y\<^sup>2) (\<lambda>y. 2 * y) (\<lambda>_. 2)"
    by (auto simp: ito_c2_on_def intro!: derivative_eq_intros continuous_intros)
  show ?thesis using ito_c2_on_md_compose_real[OF q assms] by simp
qed

lemma ito_c2_on_md_power [ito_c2_md_intros]:
  assumes "ito_c2_on_md A h Dh D2h"
  shows "ito_c2_on_md A (\<lambda>v. h v ^ n) (\<lambda>v. (real n * h v ^ (n - 1)) *\<^sub>R Dh v)
    (\<lambda>v. (real n * h v ^ (n - 1)) *\<^sub>R D2h v +
      (real n * real (n - 1) * h v ^ (n - 2)) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on UNIV (\<lambda>y::real. y ^ n) (\<lambda>y. real n * y ^ (n - 1))
      (\<lambda>y. real n * real (n - 1) * y ^ (n - 2))"
    unfolding ito_c2_on_def
  proof (intro conjI ballI)
    fix y :: real
    show "((\<lambda>y. y ^ n) has_real_derivative real n * y ^ (n - 1)) (at y)"
      using DERIV_pow[of n y UNIV] by simp
  next
    fix y :: real
    have "((\<lambda>y. real n * y ^ (n - 1)) has_real_derivative real n * (real (n - 1) * y ^ (n - 1 - 1))) (at y)"
      by (intro DERIV_cmult) (use DERIV_pow[of "n - 1" y UNIV] in simp)
    then show "((\<lambda>y. real n * y ^ (n - 1)) has_real_derivative real n * real (n - 1) * y ^ (n - 2)) (at y)"
      by (simp add: mult.assoc numeral_2_eq_2 diff_diff_left)
  qed (auto intro!: continuous_intros)
  show ?thesis using ito_c2_on_md_compose_real[OF q assms] by simp
qed

lemma ito_c2_on_md_sin [ito_c2_md_intros]:
  assumes "ito_c2_on_md A h Dh D2h"
  shows "ito_c2_on_md A (\<lambda>v. sin (h v)) (\<lambda>v. cos (h v) *\<^sub>R Dh v)
    (\<lambda>v. cos (h v) *\<^sub>R D2h v + (- sin (h v)) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on UNIV sin cos (\<lambda>y. - sin y)"
    by (auto simp: ito_c2_on_def intro!: derivative_eq_intros continuous_intros)
  show ?thesis using ito_c2_on_md_compose_real[OF q assms] by simp
qed

lemma ito_c2_on_md_cos [ito_c2_md_intros]:
  assumes "ito_c2_on_md A h Dh D2h"
  shows "ito_c2_on_md A (\<lambda>v. cos (h v)) (\<lambda>v. (- sin (h v)) *\<^sub>R Dh v)
    (\<lambda>v. (- sin (h v)) *\<^sub>R D2h v + (- cos (h v)) *\<^sub>R (blinfun_scaleR_left (Dh v) o\<^sub>L Dh v))"
proof -
  have q: "ito_c2_on UNIV cos (\<lambda>y. - sin y) (\<lambda>y. - cos y)"
    by (auto simp: ito_c2_on_def intro!: derivative_eq_intros continuous_intros)
  show ?thesis using ito_c2_on_md_compose_real[OF q assms] by simp
qed

text \<open>The squared distance to a point.\<close>

lemma ito_c2_on_md_dist_sq [ito_c2_md_intros]:
  fixes z :: "'v::euclidean_space"
  shows "ito_c2_on_md S (\<lambda>x. (x - z) \<bullet> (x - z)) (\<lambda>x. 2 *\<^sub>R blinfun_inner_left (x - z))
    (\<lambda>_. 2 *\<^sub>R Blinfun blinfun_inner_left)"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x
  have d: "((\<lambda>x. x - z) has_derivative (\<lambda>h. h)) (at x)" by (auto intro!: derivative_eq_intros)
  show "((\<lambda>x. (x - z) \<bullet> (x - z)) has_derivative blinfun_apply (2 *\<^sub>R blinfun_inner_left (x - z))) (at x)"
    using has_derivative_inner[OF d d]
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.scaleR_left blinfun_inner_left.rep_eq inner_commute)
  have bl: "bounded_linear (blinfun_inner_left :: 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real)" by (rule bounded_linear_blinfun_inner_left)
  have "((\<lambda>x. 2 *\<^sub>R blinfun_inner_left (x - z)) has_derivative (\<lambda>h. 2 *\<^sub>R blinfun_inner_left h)) (at x)"
    by (intro has_derivative_scaleR_right bounded_linear.has_derivative[OF bl d])
  then show "((\<lambda>x. 2 *\<^sub>R blinfun_inner_left (x - z)) has_derivative
      blinfun_apply (2 *\<^sub>R Blinfun blinfun_inner_left)) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.scaleR_left bounded_linear_Blinfun_apply[OF bl])
qed simp

subsection \<open>Bump functions and compactly supported extensions\<close>

lemma blinfun_scaleR_left_zero [simp]: "blinfun_scaleR_left 0 = 0"
  by (rule blinfun_eqI) (simp add: blinfun_scaleR_left.rep_eq)

lemma blinfun_compose_zero_right_md [simp]: "f o\<^sub>L 0 = 0"
  by (rule blinfun_eqI) simp

lemma ito_c2_on_step: "ito_c2_on UNIV ito_c2_step ito_c2_step' ito_c2_step''"
  unfolding ito_c2_on_def
  using ito_c2_step_has_derivative ito_c2_step'_has_derivative continuous_on_ito_c2_step'' by blast

text \<open>For a compact @{term K} inside an open @{term V} of a Euclidean space there is a \<open>C\<^sup>2\<close>
  function equal to @{text 1} on an open neighbourhood @{term W} of @{term K} and vanishing,
  with its derivatives, outside a compact @{term C} with @{text "W \<subseteq> C \<subseteq> V"}: a smooth step of
  a finite sum of smooth steps of squared distances to points of @{term K}.\<close>

lemma ito_c2_bump_md:
  fixes K V :: "'v::euclidean_space set"
  assumes V: "open V" and K: "compact K" "K \<subseteq> V"
  obtains \<phi> D\<phi> D2\<phi> W C where "open W" "K \<subseteq> W" "compact C" "W \<subseteq> C" "C \<subseteq> V"
    "ito_c2_on_md UNIV \<phi> D\<phi> D2\<phi>"
    "\<And>x. x \<in> W \<Longrightarrow> \<phi> x = 1 \<and> D\<phi> x = 0 \<and> D2\<phi> x = 0"
    "\<And>x. x \<notin> C \<Longrightarrow> \<phi> x = 0 \<and> D\<phi> x = 0 \<and> D2\<phi> x = 0"
proof -
  have "\<exists>r. 0 < r \<and> cball x (3 * r) \<subseteq> V" if "x \<in> K" for x
  proof -
    have "x \<in> V" using K(2) that by blast
    then obtain e where e: "0 < e" "cball x e \<subseteq> V" using V unfolding open_contains_cball by blast
    then show ?thesis by (intro exI[of _ "e / 3"]) simp
  qed
  then obtain r where r: "\<And>x. x \<in> K \<Longrightarrow> 0 < r x" "\<And>x. x \<in> K \<Longrightarrow> cball x (3 * r x) \<subseteq> V"
    by metis
  obtain T where T: "T \<subseteq> K" "finite T" "K \<subseteq> (\<Union>x\<in>T. ball x (r x))"
    by (rule compactE_image[OF K(1), of K "\<lambda>x. ball x (r x)"]) (use r(1) in auto)
  have rT: "0 < r x" if "x \<in> T" for x using r(1) T(1) that by blast
  define u where "u x n = (4 * (r x)\<^sup>2 - n) * inverse (3 * (r x)\<^sup>2)" for x and n :: real
  define Q where "Q x n = ito_c2_step (u x n)" for x n
  define Q' where "Q' x n = ito_c2_step' (u x n) * (- inverse (3 * (r x)\<^sup>2))" for x n
  define Q'' where "Q'' x n = ito_c2_step'' (u x n) * (- inverse (3 * (r x)\<^sup>2))\<^sup>2 + ito_c2_step' (u x n) * 0" for x n
  have Qc2: "ito_c2_on UNIV (Q x) (Q' x) (Q'' x)" if x: "x \<in> T" for x
    unfolding ito_c2_on_def
  proof (intro conjI ballI)
    fix n :: real
    have du: "(u x has_real_derivative (- inverse (3 * (r x)\<^sup>2))) (at n)"
      unfolding u_def[abs_def] by (auto intro!: derivative_eq_intros)
    have dc: "((\<lambda>_. - inverse (3 * (r x)\<^sup>2)) has_real_derivative 0) (at n)" by simp
    note ch = ito_c2_step_chain[where g="u x" and g'="\<lambda>_. - inverse (3 * (r x)\<^sup>2)" and g''="\<lambda>_. 0", OF du dc]
    show "(Q x has_real_derivative Q' x n) (at n)" using ch(1) by (simp add: Q_def[abs_def] Q'_def)
    show "(Q' x has_real_derivative Q'' x n) (at n)" using ch(2) by (simp add: Q'_def[abs_def] Q''_def)
  next
    show "continuous_on UNIV (Q'' x)"
      unfolding Q''_def[abs_def] u_def by (intro continuous_intros) (use rT[OF x] in auto)
  qed
  define \<psi> where "\<psi> x y = Q x ((y - x) \<bullet> (y - x))" for x y :: 'v
  define D\<psi> where "D\<psi> x y = Q' x ((y - x) \<bullet> (y - x)) *\<^sub>R (2 *\<^sub>R blinfun_inner_left (y - x))" for x y :: 'v
  define D2\<psi> where "D2\<psi> x y = Q' x ((y - x) \<bullet> (y - x)) *\<^sub>R (2 *\<^sub>R Blinfun blinfun_inner_left) +
    Q'' x ((y - x) \<bullet> (y - x)) *\<^sub>R (blinfun_scaleR_left (2 *\<^sub>R blinfun_inner_left (y - x)) o\<^sub>L
      (2 *\<^sub>R blinfun_inner_left (y - x)))" for x y :: 'v
  have \<psi>c2: "ito_c2_on_md UNIV (\<psi> x) (D\<psi> x) (D2\<psi> x)" if "x \<in> T" for x
    unfolding \<psi>_def[abs_def] D\<psi>_def[abs_def] D2\<psi>_def[abs_def]
    by (rule ito_c2_on_md_compose_real[OF Qc2[OF that] ito_c2_on_md_dist_sq])
  define S where "S y = (\<Sum>x\<in>T. \<psi> x y)" for y
  define DS where "DS y = (\<Sum>x\<in>T. D\<psi> x y)" for y
  define D2S where "D2S y = (\<Sum>x\<in>T. D2\<psi> x y)" for y
  have Sc2: "ito_c2_on_md UNIV S DS D2S"
    unfolding S_def[abs_def] DS_def[abs_def] D2S_def[abs_def] by (rule ito_c2_on_md_sum[OF \<psi>c2])
  define \<phi> where "\<phi> y = ito_c2_step (S y)" for y
  define D\<phi> where "D\<phi> y = ito_c2_step' (S y) *\<^sub>R DS y" for y
  define D2\<phi> where "D2\<phi> y = ito_c2_step' (S y) *\<^sub>R D2S y + ito_c2_step'' (S y) *\<^sub>R (blinfun_scaleR_left (DS y) o\<^sub>L DS y)" for y
  have \<phi>c2: "ito_c2_on_md UNIV \<phi> D\<phi> D2\<phi>"
    unfolding \<phi>_def[abs_def] D\<phi>_def[abs_def] D2\<phi>_def[abs_def] by (rule ito_c2_on_md_compose_real[OF ito_c2_on_step Sc2])
  have \<psi>_nn: "0 \<le> \<psi> x y" for x y unfolding \<psi>_def Q_def by (rule ito_c2_step_bounds)
  define W where "W = (\<Union>x\<in>T. ball x (r x))"
  define C where "C = (\<Union>x\<in>T. cball x (2 * r x))"
  show thesis
  proof (rule that[of W C \<phi> D\<phi> D2\<phi>])
    show "open W" unfolding W_def by auto
    show "K \<subseteq> W" unfolding W_def by (rule T(3))
    show "compact C" unfolding C_def using T(2) by (auto intro!: compact_UN)
    show "W \<subseteq> C" unfolding W_def C_def using rT by force
    show "C \<subseteq> V"
    proof -
      have "cball x (2 * r x) \<subseteq> cball x (3 * r x)" if "x \<in> T" for x
        using rT[OF that] by (intro subset_cball) simp
      then show ?thesis unfolding C_def using r(2) T(1) by blast
    qed
    show "ito_c2_on_md UNIV \<phi> D\<phi> D2\<phi>" by (rule \<phi>c2)
    show "\<phi> x = 1 \<and> D\<phi> x = 0 \<and> D2\<phi> x = 0" if x: "x \<in> W" for x
    proof -
      obtain z where z: "z \<in> T" "dist z x < r z" using x unfolding W_def by auto
      have "norm (x - z) < r z" using z by (simp add: dist_norm norm_minus_commute)
      then have "(norm (x - z))\<^sup>2 < (r z)\<^sup>2" using rT[OF z(1)] by (intro power_strict_mono) auto
      then have "(x - z) \<bullet> (x - z) < (r z)\<^sup>2" by (simp add: power2_norm_eq_inner)
      then have "1 \<le> u z ((x - z) \<bullet> (x - z))" using rT[OF z(1)] by (simp add: u_def field_simps)
      then have "1 \<le> \<psi> z x" unfolding \<psi>_def Q_def by (simp add: ito_c2_step_eq_1)
      also have "\<psi> z x \<le> S x" unfolding S_def by (rule member_le_sum[OF z(1) _ T(2)]) (rule \<psi>_nn)
      finally show ?thesis unfolding \<phi>_def D\<phi>_def D2\<phi>_def by (simp add: ito_c2_step_ge_1)
    qed
    show "\<phi> x = 0 \<and> D\<phi> x = 0 \<and> D2\<phi> x = 0" if x: "x \<notin> C" for x
    proof -
      have "\<psi> z x = 0" if z: "z \<in> T" for z
      proof -
        have "2 * r z < dist z x" using x z unfolding C_def by auto
        then have "2 * r z < norm (x - z)" by (simp add: dist_norm norm_minus_commute)
        then have "(2 * r z)\<^sup>2 < (norm (x - z))\<^sup>2" using rT[OF z] by (intro power_strict_mono) auto
        then have "(2 * r z)\<^sup>2 < (x - z) \<bullet> (x - z)" by (simp add: power2_norm_eq_inner)
        then have "u z ((x - z) \<bullet> (x - z)) \<le> 0" using rT[OF z] by (simp add: u_def field_simps power2_eq_square)
        then show ?thesis unfolding \<psi>_def Q_def by (simp add: ito_c2_step_eq_0)
      qed
      then have "S x = 0" unfolding S_def by simp
      then show ?thesis unfolding \<phi>_def D\<phi>_def D2\<phi>_def by (simp add: ito_c2_step_eq_0)
    qed
  qed
qed

text \<open>Every function that is \<open>C\<^sup>2\<close> on an open set @{term V} agrees, with its first two
  derivatives, near a compact @{text "K \<subseteq> V"} with a compactly supported \<open>C\<^sup>2\<close> function.\<close>

theorem ito_c2_extension_md:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and K V :: "'v set"
  assumes V: "open V" and K: "compact K" "K \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
  obtains g Dg D2g W C where "open W" "K \<subseteq> W" "compact C" "W \<subseteq> C" "C \<subseteq> V"
    "ito_c2_on_md UNIV g Dg D2g"
    "\<And>x. x \<in> W \<Longrightarrow> g x = f x \<and> Dg x = Df x \<and> D2g x = D2f x"
    "\<And>x. x \<notin> C \<Longrightarrow> g x = 0 \<and> Dg x = 0 \<and> D2g x = 0"
proof -
  obtain \<phi> D\<phi> D2\<phi> W C where W: "open W" "K \<subseteq> W" "compact C" "W \<subseteq> C" "C \<subseteq> V"
    and \<phi>: "ito_c2_on_md UNIV \<phi> D\<phi> D2\<phi>"
    and one: "\<And>x. x \<in> W \<Longrightarrow> \<phi> x = 1 \<and> D\<phi> x = 0 \<and> D2\<phi> x = 0"
    and zero: "\<And>x. x \<notin> C \<Longrightarrow> \<phi> x = 0 \<and> D\<phi> x = 0 \<and> D2\<phi> x = 0"
    by (rule ito_c2_bump_md[OF V K]) blast
  have \<phi>V: "ito_c2_on_md V \<phi> D\<phi> D2\<phi>" using \<phi> unfolding ito_c2_on_md_def by (blast intro: continuous_on_subset)
  note p = ito_c2_on_md_mult[OF \<phi>V f]
  define Dp where "Dp x = \<phi> x *\<^sub>R Df x + f x *\<^sub>R D\<phi> x" for x
  define D2p where "D2p x = \<phi> x *\<^sub>R D2f x + (blinfun_scaleR_left (Df x) o\<^sub>L D\<phi> x) +
      f x *\<^sub>R D2\<phi> x + (blinfun_scaleR_left (D\<phi> x) o\<^sub>L Df x)" for x
  have pV: "ito_c2_on_md V (\<lambda>x. \<phi> x * f x) Dp D2p"
    using p unfolding Dp_def[abs_def] D2p_def[abs_def] .
  define g where "g x = (if x \<in> V then \<phi> x * f x else 0)" for x
  define Dg where "Dg x = (if x \<in> V then Dp x else 0)" for x
  define D2g where "D2g x = (if x \<in> V then D2p x else 0)" for x
  have C: "closed C" using W(3) by (rule compact_imp_closed)
  have out: "g x = 0 \<and> Dg x = 0 \<and> D2g x = 0" if "x \<notin> C" for x
    using zero[OF that] by (simp add: g_def Dg_def D2g_def Dp_def D2p_def)
  have dg: "(g has_derivative blinfun_apply (Dg x)) (at x) \<and> (Dg has_derivative blinfun_apply (D2g x)) (at x)" for x
  proof (cases "x \<in> V")
    case True
    have 1: "(g has_derivative blinfun_apply (Dg x)) (at x)"
      using has_derivative_transform_within_open[OF ito_c2_on_mdD(1)[OF pV True] V True, of g]
      by (simp add: g_def Dg_def True)
    have 2: "(Dg has_derivative blinfun_apply (D2g x)) (at x)"
      using has_derivative_transform_within_open[OF ito_c2_on_mdD(2)[OF pV True] V True, of Dg]
      by (simp add: Dg_def D2g_def True)
    show ?thesis using 1 2 by blast
  next
    case False
    then have x: "x \<in> - C" using W(5) by blast
    have "(g has_derivative (\<lambda>_. 0)) (at x)"
      by (rule has_derivative_transform_within_open[OF has_derivative_const open_Compl[OF C] x]) (use out in simp)
    moreover have "(Dg has_derivative (\<lambda>_. 0)) (at x)"
      by (rule has_derivative_transform_within_open[OF has_derivative_const open_Compl[OF C] x]) (use out in simp)
    ultimately show ?thesis using out[of x] x by (simp add: zero_blinfun.rep_eq)
  qed
  have cg: "continuous_on UNIV D2g"
  proof -
    have "continuous_on V D2g"
      by (rule continuous_on_cong[THEN iffD1, OF refl _ ito_c2_on_mdD(3)[OF pV]]) (simp add: D2g_def)
    moreover have "continuous_on (- C) D2g"
      by (rule continuous_on_cong[THEN iffD1, OF refl _ continuous_on_const[of _ 0]]) (use out in auto)
    ultimately have "continuous_on (V \<union> - C) D2g" by (intro continuous_on_open_Un V open_Compl C)
    moreover have "V \<union> - C = UNIV" using W(5) by blast
    ultimately show ?thesis by simp
  qed
  show thesis
  proof (rule that[OF W])
    show "ito_c2_on_md UNIV g Dg D2g" unfolding ito_c2_on_md_def using dg cg by blast
    show "g x = f x \<and> Dg x = Df x \<and> D2g x = D2f x" if "x \<in> W" for x
      using one[OF that] that W(4,5) by (auto simp: g_def Dg_def D2g_def Dp_def D2p_def)
  qed (rule out)
qed

corollary ito_c2_extension_md_bounded:
  fixes g :: "'v::euclidean_space \<Rightarrow> real"
  assumes g: "ito_c2_on_md UNIV g Dg D2g" and C: "compact C"
    and out: "\<And>x. x \<notin> C \<Longrightarrow> g x = 0 \<and> Dg x = 0 \<and> D2g x = 0"
  shows "\<exists>B. \<forall>x. \<bar>g x\<bar> \<le> B \<and> norm (Dg x) \<le> B \<and> norm (D2g x) \<le> B"
proof -
  have c: "continuous_on C (\<lambda>x. \<bar>g x\<bar> + norm (Dg x) + norm (D2g x))"
  proof -
    note c = ito_c2_on_md_continuous_on[OF g] ito_c2_on_mdD(3)[OF g]
    have "continuous_on UNIV (\<lambda>x. \<bar>g x\<bar> + norm (Dg x) + norm (D2g x))"
      by (intro continuous_intros c)
    then show ?thesis by (rule continuous_on_subset) simp
  qed
  obtain B where B: "\<And>x. x \<in> C \<Longrightarrow> norm (\<bar>g x\<bar> + norm (Dg x) + norm (D2g x)) \<le> B"
    using compact_imp_bounded[OF compact_continuous_image[OF c C]] unfolding bounded_iff by blast
  show ?thesis
  proof (intro exI allI)
    fix x show "\<bar>g x\<bar> \<le> max B 0 \<and> norm (Dg x) \<le> max B 0 \<and> norm (D2g x) \<le> max B 0"
    proof (cases "x \<in> C")
      case True
      have "\<bar>g x\<bar> + norm (Dg x) + norm (D2g x) \<le> B" using B[OF True] by simp
      moreover have "0 \<le> norm (Dg x)" "0 \<le> norm (D2g x)" "0 \<le> \<bar>g x\<bar>" by simp_all
      ultimately have "\<bar>g x\<bar> \<le> B" "norm (Dg x) \<le> B" "norm (D2g x) \<le> B" by linarith+
      then show ?thesis by simp
    next
      case False then show ?thesis using out[of x] by simp
    qed
  qed
qed

subsection \<open>Itô's formula along a globally Lipschitz vector solution\<close>

context relative_brownian_motion
begin

text \<open>The vector form of @{thm [source] ito_formula_strong_solution}: for a solution of a
  vector equation with continuous coefficients and a \<open>C\<^sup>2\<close> function with bounded gradient,
  @{text "g(Z) - g(\<xi>)"} minus the time integral of the generator is a continuous martingale on
  the horizon.\<close>

lemma ito_formula_strong_solution_md:
  fixes b' \<sigma>' :: "'v::euclidean_space \<Rightarrow> 'v" and g :: "'v \<Rightarrow> real" and \<xi> :: "'a \<Rightarrow> 'v"
    and Z :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes null: "\<And>t. null_sets M \<subseteq> sets (F t)"
    and T: "0 \<le> T" and Z: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
    and cb: "continuous_on UNIV b'" "continuous_on UNIV \<sigma>'"
    and g: "ito_c2_on_md UNIV g Dg D2g" and B: "\<And>x. norm (Dg x) \<le> B"
  obtains S where "martingale M F 0 S" "progressive_process M F 0 S" "S 0 = 0"
    "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
    "AE w in M. \<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g (Z s w)) = S t w"
proof -
  interpret H: brownian_horizon W F T by unfold_locales (rule T)
  obtain P J where \<xi>: "\<xi> \<in> borel_measurable (F 0)" and ad: "adapted_on {0..T} F Z borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
    and wit: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma>' x \<bullet> c) Z (P c) (J c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' (Z s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
    using Z unfolding ito_strong_solution_md_on_single by blast
  have WD: "AE w in M. \<forall>s\<in>{0..T}. P c s w = \<sigma>' (Z s w) \<bullet> c"
    "case_prod (P c) \<in> ito_L2_space H.energy.bracket_energy"
    "J c 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J c t = J c T" "progressive_process M F 0 (J c)"
    "AE w in M. continuous_on {0..} (\<lambda>t. J c t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J c t \<in> H.energy.ito_integral_at (case_prod (P c)) t" if c: "c \<in> Basis" for c
    using H.energy.ito_sde_integral_witnessD[OF wit[OF c]] by blast+
  have Pp: "predictable_process M F 0 (P c)" if "c \<in> Basis" for c
    using wit[OF that] unfolding ito_sde_integral_witness_def by blast
  \<comment> \<open>A version of the solution with all paths continuous\<close>
  let ?Zc = "\<lambda>t w. Z (min t T) w"
  have Zc_ad: "adapted F ?Zc borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume t: "t \<in> {0..}"
    have "Z (min t T) \<in> borel_measurable (F (min t T))" using adapted_onD[OF ad, of "min t T"] t T by simp
    then show "?Zc t \<in> borel_measurable (F t)" by (rule measurable_F_mono[OF min.cobounded1])
  qed
  have Zc_cont: "AE w in M. continuous_on {0..} (\<lambda>t. ?Zc t w)"
    using cont
  proof eventually_elim
    fix w assume c: "continuous_on {0..T} (\<lambda>t. Z t w)"
    show "continuous_on {0..} (\<lambda>t. ?Zc t w)"
      by (rule continuous_on_compose2[OF c]) (auto intro!: continuous_intros simp: T)
  qed
  obtain Z1 where Z1: "adapted (ito_augment M F) Z1 borel" "\<And>w. continuous_on {0..} (\<lambda>t. Z1 t w)"
    "AE w in M. \<forall>t. Z1 t w = ?Zc t w"
    by (rule ito_augment_continuous_version[OF Zc_ad Zc_cont]) blast
  have Z1_ad: "adapted F Z1 borel" by (rule adapted_ito_augment_null[OF null Z1(1)])
  \<comment> \<open>The drift along the continuous version, coordinatewise\<close>
  define V where "V s w = (\<Sum>c\<in>Basis. (LINT u:{0<..s}|lborel. b' (Z1 u w) \<bullet> c) *\<^sub>R c)" for s w
  have Vc: "V s w \<bullet> c = (LINT u:{0<..s}|lborel. b' (Z1 u w) \<bullet> c)" if "c \<in> Basis" for s w c
    unfolding V_def by (rule inner_sum_Basis_coordinate[OF that])
  have cbZ: "continuous_on {0..T} (\<lambda>u. b' (Z1 u w) \<bullet> c)" for w c
    by (intro continuous_intros continuous_on_subset[OF continuous_on_compose2[OF cb(1) Z1(2)[of w]]]) auto
  have Vad: "adapted_on {0..T} F V borel"
  proof -
    have coord: "(\<lambda>w. LINT u:{0<..t}|lborel. b' (Z1 u w) \<bullet> c) \<in> borel_measurable (F t)"
      if c: "c \<in> Basis" and t: "t \<in> {0..T}" for c t
    proof -
      have Bad: "adapted F (\<lambda>s w. b' (Z1 s w) \<bullet> c) borel"
        unfolding adapted_def adapted_on_def
      proof (intro ballI)
        fix s :: real assume s: "s \<in> {0..}"
        have "(\<lambda>w. b' (Z1 s w)) \<in> borel_measurable (F s)"
          by (rule measurable_compose[OF adaptedD[OF Z1_ad] borel_measurable_continuous_onI[OF cb(1)]]) (use s in simp)
        then show "(\<lambda>w. b' (Z1 s w) \<bullet> c) \<in> borel_measurable (F s)" by measurable
      qed
      have Bpred: "predictable_process M F 0 (\<lambda>s w. b' (Z1 s w) \<bullet> c)"
        by (rule continuous_adapted_predictable[OF Bad])
          (intro continuous_intros continuous_on_compose2[OF cb(1) Z1(2)] subset_UNIV)
      have "adapted F (ito_drift_prefix T (\<lambda>s w. b' (Z1 s w) \<bullet> c)) borel" by (rule ito_predictable_drift_adapted[OF T Bpred])
      moreover have "ito_drift_prefix T (\<lambda>s w. b' (Z1 s w) \<bullet> c) t = (\<lambda>w. LINT u:{0<..t}|lborel. b' (Z1 u w) \<bullet> c)"
        using t by (intro ext) (simp add: ito_drift_prefix_def min_absorb1)
      ultimately show ?thesis using adaptedD t by fastforce
    qed
    show ?thesis unfolding adapted_on_def V_def
      by (intro ballI borel_measurable_sum borel_measurable_scaleR coord borel_measurable_const) auto
  qed
  have Vpaths: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>c\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T)" for w
  proof -
    have g0: "continuous_on {0..T} (\<lambda>_::real. 0::real)" by simp
    have "continuous_on {0..T} (\<lambda>s. LINT u:{0<..s}|lborel. b' (Z1 u w) \<bullet> c)" for c
      using ito_drift_stieltjes(1)[OF T cbZ g0] .
    then have "continuous_on {0..T} (\<lambda>s. V s w)" unfolding V_def by (intro continuous_intros) auto
    moreover have "ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T" if c: "c \<in> Basis" for c
      using ito_drift_stieltjes(2)[OF T cbZ g0, of w c] by (simp add: Vc[OF c])
    ultimately show ?thesis by blast
  qed
  \<comment> \<open>The stochastic term and its integrand, coordinatewise\<close>
  define Hs where "Hs s w = (\<Sum>c\<in>Basis. P c s w *\<^sub>R c)" for s w
  define J' where "J' t w = (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)" for t w
  have Hc: "(\<lambda>s w. Hs s w \<bullet> c) = P c" if "c \<in> Basis" for c
    unfolding Hs_def using inner_sum_Basis_coordinate[OF that] by (intro ext) simp
  have Jc: "(\<lambda>w. J' t w \<bullet> c) = J c t" if "c \<in> Basis" for c t
    unfolding J'_def using inner_sum_Basis_coordinate[OF that] by (intro ext) simp
  have Hp: "predictable_process M F 0 (\<lambda>s w. Hs s w \<bullet> c)" if "c \<in> Basis" for c
    using Pp[OF that] Hc[OF that] by simp
  have HL2: "(\<lambda>(s, w). Hs s w \<bullet> c) \<in> ito_L2_space H.energy.bracket_energy" if "c \<in> Basis" for c
    using WD(2)[OF that] Hc[OF that] by (simp add: case_prod_beta')
  have Jrep: "(\<lambda>w. J' t w \<bullet> c) \<in> H.energy.ito_integral_at (\<lambda>(s, w). Hs s w \<bullet> c) t"
    if "c \<in> Basis" "t \<in> {0..T}" for c t
    using WD(7)[OF that] Hc[OF that(1)] Jc[OF that(1)] by (simp add: case_prod_beta')
  have Jad: "adapted_on {0..T} F J' borel"
  proof -
    have "J c t \<in> borel_measurable (F t)" if "c \<in> Basis" "t \<in> {0..T}" for c t
    proof -
      interpret Jp: progressive_process M F 0 "J c" by (rule WD(5)[OF that(1)])
      show ?thesis using Jp.adapted[of t] that(2) by simp
    qed
    then show ?thesis unfolding adapted_on_def J'_def
      by (intro ballI borel_measurable_sum borel_measurable_scaleR borel_measurable_const) auto
  qed
  have Jcont: "AE w in M. continuous_on {0..T} (\<lambda>t. J' t w)"
  proof -
    have "AE w in M. \<forall>c\<in>Basis. continuous_on {0..} (\<lambda>t. J c t w)"
      by (rule AE_finite_allI[OF finite_Basis]) (rule WD(6))
    then show ?thesis
    proof eventually_elim
      fix w assume "\<forall>c\<in>Basis. continuous_on {0..} (\<lambda>t. J c t w)"
      then show "continuous_on {0..T} (\<lambda>t. J' t w)"
        unfolding J'_def by (intro continuous_intros) (auto intro: continuous_on_subset)
    qed
  qed
  have PZ: "AE w in M. \<forall>c\<in>Basis. \<forall>s\<in>{0..T}. P c s w = \<sigma>' (Z s w) \<bullet> c"
    by (rule AE_finite_allI[OF finite_Basis]) (rule WD(1))
  have Jzero: "J' 0 w = 0" for w using WD(3) unfolding J'_def by simp
  define Y where "Y s w = \<xi> w + V s w + J' s w" for s w
  have ZY: "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y t w \<and> Z1 t w = Z t w"
    using eq Z1(3)
  proof eventually_elim
    fix w assume e: "\<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' (Z s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
      and z1: "\<forall>t. Z1 t w = Z (min t T) w"
    have z1': "Z1 t w = Z t w" if "t \<in> {0..T}" for t using z1 that by (simp add: min_absorb1)
    have V: "V t w = (LINT s:{0<..t}|lborel. b' (Z s w))" if t: "t \<in> {0..T}" for t
    proof -
      have i: "set_integrable lborel {0<..t} (\<lambda>u. b' (Z1 u w))"
      proof -
        have "continuous_on {0..t} (\<lambda>u. b' (Z1 u w))"
          by (intro continuous_on_subset[OF continuous_on_compose2[OF cb(1) Z1(2)[of w]]]) auto
        then show ?thesis by (rule ito_continuous_set_integrable) (use t in auto)
      qed
      have "V t w = (\<Sum>c\<in>Basis. ((LINT u:{0<..t}|lborel. b' (Z1 u w)) \<bullet> c) *\<^sub>R c)"
        unfolding V_def using set_integral_inner_Basis[OF i] by simp
      also have "\<dots> = (LINT u:{0<..t}|lborel. b' (Z1 u w))" by (rule euclidean_representation)
      also have "\<dots> = (LINT s:{0<..t}|lborel. b' (Z s w))"
        by (rule set_lebesgue_integral_cong) (use t z1' in auto)
      finally show ?thesis .
    qed
    show "\<forall>t\<in>{0..T}. Z t w = Y t w \<and> Z1 t w = Z t w"
      using e z1' V unfolding Y_def J'_def by auto
  qed
  have Dgc: "continuous_on UNIV Dg" and D2gc: "continuous_on UNIV D2g"
    using ito_c2_on_md_continuous_on(2)[OF g] ito_c2_on_mdD(3)[OF g] by blast+
  have dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. (\<lambda>_ x. g x) u x) has_real_derivative (\<lambda>_ _. 0::real) s x) (at s)"
    by simp
  have dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>_ x. g x) s has_derivative blinfun_apply ((\<lambda>_. Dg) s x)) (at x)"
    using ito_c2_on_mdD(1)[OF g] by simp
  have dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>_. Dg) s has_derivative blinfun_apply ((\<lambda>_. D2g) s x)) (at x)"
    using ito_c2_on_mdD(2)[OF g] by simp
  have ct: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_ _. 0::real))" by simp
  have cx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_. Dg))"
    unfolding case_prod_unfold by (intro continuous_on_compose2[OF Dgc continuous_on_snd]) auto
  have cxx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_. D2g))"
    unfolding case_prod_unfold by (intro continuous_on_compose2[OF D2gc continuous_on_snd]) auto
  have bound: "\<exists>B'\<ge>0. AE w in M. \<forall>s\<in>{0..T}. norm ((\<lambda>_. Dg) s (Y s w)) \<le> B'"
    by (rule exI[of _ "max B 0"], intro conjI AE_I2 ballI) (auto intro: order_trans[OF B])
  have Vae: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    using Vpaths by simp
  have Yw: "\<xi> w + V s w + J' s w \<equiv> Y s w" for s w by (simp add: Y_def)
  obtain Q I where Q: "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = Dg (Y s w) (Hs s w)"
    and QL2: "case_prod Q \<in> ito_L2_space H.energy.bracket_energy"
    and Ip: "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
      "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    and Irep: "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> H.energy.ito_integral_at (case_prod Q) t"
    and formula: "AE w in M. \<forall>t\<in>{0..T}. g (Y t w) - g (Y 0 w) =
        (LINT s:{0<..t}|lborel. 0) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Dg (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
        (LINT s:{0<..t}|H.energy.bracket_kernel w. D2g (Y s w) (Hs s w) (Hs s w)) / 2"
    by (rule H.energy.md_ito_formula_finite[where f="\<lambda>_ x. g x" and ft="\<lambda>_ _. 0" and Df="\<lambda>_. Dg"
          and D2f="\<lambda>_. D2g" and y=\<xi> and V=V and J=J' and H=Hs,
          OF Hp HL2 Jrep Jad Jcont \<xi> Vad Vae dt dx dxx ct cx cxx bound[unfolded Y_def], unfolded Yw])
      (assumption | rule that)+
  interpret Ip: progressive_process M F 0 I by (rule Ip(1))
  have Iad: "adapted F I borel"
    unfolding adapted_def adapted_on_def by (intro ballI) (rule Ip.adapted, simp)
  have Imart: "martingale M F 0 I"
    by (rule H.energy.ito_integral_process_martingale(1)[OF QL2 Iad Ip(3) Irep])
  have bg: "AE w in M. w \<in> driver.bracket_good" using driver.bracket_good_properties by blast
  have final: "AE w in M. \<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g (Z s w)) = I t w"
    using formula ZY PZ Vae Jcont bg
  proof eventually_elim
    fix w
    assume fw: "\<forall>t\<in>{0..T}. g (Y t w) - g (Y 0 w) =
        (LINT s:{0<..t}|lborel. 0) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Dg (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
        (LINT s:{0<..t}|H.energy.bracket_kernel w. D2g (Y s w) (Hs s w) (Hs s w)) / 2"
      and zy: "\<forall>t\<in>{0..T}. Z t w = Y t w \<and> Z1 t w = Z t w"
      and pz: "\<forall>c\<in>Basis. \<forall>s\<in>{0..T}. P c s w = \<sigma>' (Z s w) \<bullet> c"
      and vw: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
      and jc: "continuous_on {0..T} (\<lambda>t. J' t w)"
      and kg: "w \<in> driver.bracket_good"
    have cY: "continuous_on {0..T} (\<lambda>s. Y s w)" unfolding Y_def using vw jc by (intro continuous_intros) auto
    have cZ: "continuous_on {0..T} (\<lambda>s. Z s w)"
      by (rule continuous_on_cong[THEN iffD1, OF refl _ cY]) (use zy in simp)
    have Hz: "Hs s w = \<sigma>' (Z s w)" if "s \<in> {0..T}" for s
    proof -
      have "Hs s w = (\<Sum>c\<in>Basis. (\<sigma>' (Z s w) \<bullet> c) *\<^sub>R c)" unfolding Hs_def using pz that by simp
      also have "\<dots> = \<sigma>' (Z s w)" by (rule euclidean_representation)
      finally show ?thesis .
    qed
    have V0: "V 0 w = 0" by (simp add: V_def set_lebesgue_integral_def)
    have Y0: "Y 0 w = \<xi> w" by (simp add: Y_def V0 Jzero)
    have cDb: "continuous_on {0..T} (\<lambda>s. Dg (Y s w) b)" for b
      by (intro continuous_intros blinfun.continuous_on continuous_on_compose2[OF Dgc cY]) auto
    have gen_c: "continuous_on {0..T} (\<lambda>s. Dg (Z s w) (b' (Z s w)))"
        "continuous_on {0..T} (\<lambda>s. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)))"
      by (intro blinfun.continuous_on continuous_on_compose2[OF Dgc cZ] continuous_on_compose2[OF D2gc cZ]
          continuous_on_compose2[OF cb(1) cZ] continuous_on_compose2[OF cb(2) cZ]; simp)+
    show "\<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) -
        (LINT s:{0<..t}|lborel. ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g (Z s w)) = I t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      then have sub: "{0<..t} \<subseteq> {0..T}" by auto
      have Zt: "Z t w = Y t w" using zy t by simp
      have st: "signed_stieltjes_integral T (\<lambda>s. Dg (Y s w) b) (\<lambda>s. V s w \<bullet> b) t =
          (LINT s:{0<..t}|lborel. Dg (Y s w) b * (b' (Z1 s w) \<bullet> b))" if b: "b \<in> Basis" for b
        using ito_drift_stieltjes(3)[OF T cbZ[of w b] cDb[of b] t] by (simp add: Vc[OF b])
      have ib: "set_integrable lborel {0<..t} (\<lambda>s. Dg (Y s w) b * (b' (Z1 s w) \<bullet> b))" for b
        by (rule ito_continuous_set_integrable[where T=T]) (use t in \<open>auto intro!: continuous_intros cDb cbZ\<close>)
      have sum: "(\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Dg (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) =
          (LINT s:{0<..t}|lborel. Dg (Z s w) (b' (Z s w)))"
      proof -
        have "(\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Dg (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) =
            (\<Sum>b\<in>Basis. LINT s:{0<..t}|lborel. Dg (Y s w) b * (b' (Z1 s w) \<bullet> b))"
          by (rule sum.cong[OF refl st])
        also have "\<dots> = (LINT s:{0<..t}|lborel. \<Sum>b\<in>Basis. Dg (Y s w) b * (b' (Z1 s w) \<bullet> b))"
          by (rule set_integral_sum_finite[symmetric]) (rule ib)
        also have "\<dots> = (LINT s:{0<..t}|lborel. Dg (Z s w) (b' (Z s w)))"
        proof (rule set_lebesgue_integral_cong)
          show "\<forall>s. s \<in> {0<..t} \<longrightarrow> (\<Sum>b\<in>Basis. Dg (Y s w) b * (b' (Z1 s w) \<bullet> b)) = Dg (Z s w) (b' (Z s w))"
          proof (intro allI impI)
            fix s assume "s \<in> {0<..t}"
            then have s: "s \<in> {0..T}" using sub by blast
            have "Dg (Z s w) (b' (Z s w)) = Dg (Z s w) (\<Sum>b\<in>Basis. (b' (Z s w) \<bullet> b) *\<^sub>R b)"
              by (simp only: euclidean_representation)
            also have "\<dots> = (\<Sum>b\<in>Basis. Dg (Z s w) b * (b' (Z s w) \<bullet> b))"
              by (simp add: blinfun.sum_right blinfun.scaleR_right mult.commute)
            finally show "(\<Sum>b\<in>Basis. Dg (Y s w) b * (b' (Z1 s w) \<bullet> b)) = Dg (Z s w) (b' (Z s w))"
              using zy s by simp
          qed
        qed simp
        finally show ?thesis .
      qed
      have br: "(LINT s:{0<..t}|H.energy.bracket_kernel w. D2g (Y s w) (Hs s w) (Hs s w)) =
          (LINT s:{0<..t}|lborel. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)))"
      proof -
        have "(LINT s:{0<..t}|H.energy.bracket_kernel w. D2g (Y s w) (Hs s w) (Hs s w)) =
            (LINT s:{0<..t}|density lborel (indicator {0<..T}). D2g (Y s w) (Hs s w) (Hs s w))"
          by (simp add: H.brownian_path_kernel[OF kg])
        also have "\<dots> = (LINT s:{0<..t}|lborel. D2g (Y s w) (Hs s w) (Hs s w))"
          by (rule set_lebesgue_integral_density_indicator_superset) (use t in auto)
        also have "\<dots> = (LINT s:{0<..t}|lborel. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)))"
          by (rule set_lebesgue_integral_cong) (use sub zy Hz in auto)
        finally show ?thesis .
      qed
      have gen: "(LINT s:{0<..t}|lborel. ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g (Z s w)) =
          (LINT s:{0<..t}|lborel. Dg (Z s w) (b' (Z s w))) +
          (LINT s:{0<..t}|lborel. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w))) / 2"
      proof -
        have i1: "set_integrable lborel {0<..t} (\<lambda>s. Dg (Z s w) (b' (Z s w)))"
          by (rule ito_continuous_set_integrable[OF gen_c(1)]) (use t in auto)
        have i2: "set_integrable lborel {0<..t} (\<lambda>s. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)) / 2)"
          by (rule set_integrable_divide, rule ito_continuous_set_integrable[OF gen_c(2)]) (use t in auto)
        have "(LINT s:{0<..t}|lborel. ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g (Z s w)) =
            (LINT s:{0<..t}|lborel. Dg (Z s w) (b' (Z s w)) + D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)) / 2)"
          by (simp only: ito_generator_md_single)
        also have "\<dots> = (LINT s:{0<..t}|lborel. Dg (Z s w) (b' (Z s w))) +
            (LINT s:{0<..t}|lborel. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)) / 2)"
          by (rule set_integral_add(2)[OF i1 i2])
        also have "(LINT s:{0<..t}|lborel. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w)) / 2) =
            (LINT s:{0<..t}|lborel. D2g (Z s w) (\<sigma>' (Z s w)) (\<sigma>' (Z s w))) / 2"
          by (rule set_integral_divide_zero)
        finally show ?thesis .
      qed
      show "g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g (Z s w)) = I t w"
        using fw[rule_format, OF t] unfolding sum br gen Zt Y0 by simp
    qed
  qed
  show thesis by (rule that[OF Imart Ip(1) Ip(2) Ip(4) final])
qed

end

section \<open>Locally Lipschitz vector equations: the Dynkin formula and Ville's inequality\<close>

text \<open>The vector analogue of @{locale ito_lsde_process}: a maximal solution of a vector equation
  with one Brownian driver and locally Lipschitz coefficients on an open set @{term G}, with
  all of its pathwise properties.  Its path properties form the locale @{locale ito_lsde_paths},
  so the generic supermartingale and Ville results apply.\<close>

locale ito_lsde_process_md = relative_brownian_motion W F
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure" +
  fixes G :: "'v::euclidean_space set" and b \<sigma> :: "'v \<Rightarrow> 'v" and \<xi> :: "'a \<Rightarrow> 'v"
    and Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and \<zeta> :: "'a \<Rightarrow> ennreal"
  assumes open_G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and solution: "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    and progressive: "progressive_process M (ito_augment M F) 0 Y"
    and initial: "\<And>w. Y 0 w = \<xi> w" and initial_G: "\<And>w. \<xi> w \<in> G"
    and paths: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    and exit_before: "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    and lifetime: "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"

sublocale ito_lsde_process_md \<subseteq> paths?: ito_lsde_paths W F G \<xi> Y \<zeta>
  by (intro ito_lsde_paths.intro ito_lsde_paths_axioms.intro relative_brownian_motion_axioms
      open_G progressive initial initial_G paths exit_before lifetime)

context relative_brownian_motion
begin

lemma ito_lsde_props_md_process:
  assumes "ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta>" "open G" "ito_lsde_coeffs G b \<sigma>" "\<And>w. \<xi> w \<in> G"
  shows "ito_lsde_process_md W F G b \<sigma> \<xi> Y \<zeta>"
  using assms unfolding ito_lsde_props_md_def
  by (intro ito_lsde_process_md.intro relative_brownian_motion_axioms ito_lsde_process_md_axioms.intro) blast+

lemma ito_lsde_process_md_exists:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>" and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    and K: "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  obtains Y \<zeta> where "ito_lsde_process_md W F G b \<sigma> \<xi> Y \<zeta>"
proof -
  obtain Y \<zeta> where "ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta>" using ito_lsde_props_md_exist[OF G coeffs \<xi> K] by blast
  then show thesis using K(2,3) by (intro that ito_lsde_props_md_process[OF _ G coeffs]) blast+
qed

text \<open>On the real line the vector and the scalar notions coincide.\<close>

lemma ito_lsde_process_md_real:
  fixes G :: "real set" and b \<sigma> :: "real \<Rightarrow> real"
  shows "ito_lsde_process_md W F G b \<sigma> \<xi> Y \<zeta> \<longleftrightarrow> ito_lsde_process W F G b \<sigma> \<xi> Y \<zeta>"
  unfolding ito_lsde_process_md_def ito_lsde_process_md_axioms_def ito_lsde_process_def
    ito_lsde_process_axioms_def ito_lsde_solution_md_real ..

end

context ito_lsde_process_md
begin

theorem dynkin_martingale_md:
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "closure U \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
  shows "martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f (ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f))"
proof -
  let ?\<tau> = "ito_exit_time Y U" and ?C = "closure U"
  let ?Lf = "ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f"
  from U have cC: "compact ?C" and CG: "?C \<subseteq> G" unfolding ito_lsde_inner_def by blast+
  obtain g Dg D2g W Cc where W: "open W" "?C \<subseteq> W" "compact Cc" "W \<subseteq> Cc" "Cc \<subseteq> V"
    and g: "ito_c2_on_md UNIV g Dg D2g"
    and gW: "\<And>x. x \<in> W \<Longrightarrow> g x = f x \<and> Dg x = Df x \<and> D2g x = D2f x"
    and gout: "\<And>x. x \<notin> Cc \<Longrightarrow> g x = 0 \<and> Dg x = 0 \<and> D2g x = 0"
    by (rule ito_c2_extension_md[OF V(1) cC V(2) f]) blast
  obtain B where B: "\<And>x. norm (Dg x) \<le> B"
    using ito_c2_extension_md_bounded[OF g W(3) gout] by blast
  define b' where "b' = ito_lsde_cutoff_md ?C b \<sigma> b"
  define \<sigma>' where "\<sigma>' = ito_lsde_cutoff_md ?C b \<sigma> \<sigma>"
  note cut = ito_lsde_cutoff_md[OF coeffs cC CG]
  define L where "L = real DIM('v) * ito_lsde_cutoff_const ?C b \<sigma>"
  have lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
    unfolding b'_def \<sigma>'_def L_def using cut(1,2) by blast+
  have b'C: "\<And>x. x \<in> ?C \<Longrightarrow> b' x = b x" and \<sigma>'C: "\<And>x. x \<in> ?C \<Longrightarrow> \<sigma>' x = \<sigma> x"
    unfolding b'_def \<sigma>'_def using cut(3,4) by blast+
  have cb: "continuous_on UNIV b'" "continuous_on UNIV \<sigma>'" using lip by (blast intro: lipschitz_on_continuous_on)+
  have sol1: "\<forall>U\<in>ito_lsde_inner G. \<forall>b'' \<sigma>'' L. L-lipschitz_on UNIV b'' \<longrightarrow> (\<forall>i. L-lipschitz_on UNIV (\<sigma>'' i)) \<longrightarrow>
      (\<forall>x\<in>U. b'' x = b x \<and> (\<forall>i. \<sigma>'' i x = \<sigma> x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M Fa (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b'') (\<lambda>i _. \<sigma>'' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
    using solution unfolding ito_lsde_solution_md_def by blast
  obtain Z where Zs: "ito_strong_solution_md M Fa (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
    and ZA: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ?\<tau> w \<longrightarrow> Y t w = Z t w"
    using sol1[rule_format, OF U lip(1), of "\<lambda>_. \<sigma>'"] lip(2) b'C \<sigma>'C closure_subset by blast
  have null: "\<And>t. null_sets M \<subseteq> sets (Fa t)" by (rule null_sets_subset_ito_augment)
  let ?L = "ito_generator_md b' (\<lambda>_::unit. \<sigma>') Dg D2g"
  have cL: "continuous_on UNIV ?L"
    by (intro continuous_on_ito_generator_md cb ito_c2_on_md_continuous_on(2)[OF g] ito_c2_on_mdD(3)[OF g])
  have stop_le: "ennreal s \<le> ?\<tau> w \<Longrightarrow> 0 \<le> s \<Longrightarrow> ito_stop ?\<tau> s w = s" for s w
    by (simp add: ito_stop_def min_def)
  have DDg: "ito_dynkin_process Y ?\<tau> f ?Lf t w =
      g (Y (ito_stop ?\<tau> t w) w) - g (Y 0 w) - (LINT s:{0<..ito_stop ?\<tau> t w}|lborel. ?L (Y s w))" for t w
  proof (cases "\<xi> w \<in> U")
    case True
    let ?\<sigma> = "ito_stop ?\<tau> t w"
    have inC: "Y s w \<in> ?C" if "s \<in> {0..?\<sigma>}" for s
    proof -
      have "ennreal s \<le> ennreal ?\<sigma>" using that by (intro ennreal_leI) simp
      also have "\<dots> \<le> ?\<tau> w" by simp
      finally have "ito_stop ?\<tau> s w = s" using that by (intro stop_le) simp_all
      then show ?thesis using stopped_in_closure[OF U True, of s] by simp
    qed
    have "?\<sigma> \<in> {0..?\<sigma>}" using ito_stop_nonneg[of ?\<tau> t w] by simp
    then have s1: "Y ?\<sigma> w \<in> ?C" by (rule inC)
    have s0: "Y 0 w \<in> ?C" using inC[of 0] ito_stop_nonneg[of ?\<tau> t w] by simp
    have "(LINT s:{0<..?\<sigma>}|lborel. ?Lf (Y s w)) = (LINT s:{0<..?\<sigma>}|lborel. ?L (Y s w))"
    proof (rule set_lebesgue_integral_cong)
      show "{0<..?\<sigma>} \<in> sets lborel" by simp
    next
      show "\<forall>s. s \<in> {0<..?\<sigma>} \<longrightarrow> ?Lf (Y s w) = ?L (Y s w)"
      proof (intro allI impI)
        fix s assume s: "s \<in> {0<..?\<sigma>}"
        have yC: "Y s w \<in> ?C" by (rule inC) (use s in auto)
        have yW: "Y s w \<in> W" by (rule subsetD[OF W(2) yC])
        show "?Lf (Y s w) = ?L (Y s w)"
          unfolding ito_generator_md_single using gW[OF yW] b'C[OF yC] \<sigma>'C[OF yC] by simp
      qed
    qed
    moreover have "f (Y ?\<sigma> w) = g (Y ?\<sigma> w)" using gW[OF subsetD[OF W(2) s1]] by simp
    moreover have "f (Y 0 w) = g (Y 0 w)" using gW[OF subsetD[OF W(2) s0]] by simp
    ultimately show ?thesis unfolding ito_dynkin_process_def by simp
  next
    case False
    then have "?\<tau> w = 0" using exit_zero by blast
    then have "ito_stop ?\<tau> t w = 0" by (simp add: ito_stop_def)
    then show ?thesis unfolding ito_dynkin_process_def by (simp add: set_lebesgue_integral_def)
  qed
  have Dad: "adapted Fa (ito_dynkin_process Y ?\<tau> f ?Lf) borel"
    unfolding DDg[abs_def] using dynkin_adapted[OF U ito_c2_on_md_continuous_on(1)[OF g] cL] by (simp add: DDg[abs_def])
  show ?thesis
  proof (rule aug.martingale_from_horizon_versions[OF Dad])
    fix T :: real assume T: "0 \<le> T"
    have Zon: "ito_strong_solution_md_on M Fa (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
      by (rule ito_strong_solution_mdD[OF Zs T])
    obtain S where S: "martingale M Fa 0 S" "progressive_process M Fa 0 S" "S 0 = 0"
      "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
      "AE w in M. \<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ?L (Z s w)) = S t w"
      by (rule aug.ito_formula_strong_solution_md[OF null T Zon cb g B])
    have St: "martingale M Fa 0 (\<lambda>t w. S (ito_stop ?\<tau> t w) w)"
      by (rule aug.martingale_ito_stop[OF exit_stopping_time[OF U] S(1,2,4)])
    show "\<exists>S'. martingale M Fa 0 S' \<and> (\<forall>t\<in>{0..T}. AE w in M. ito_dynkin_process Y ?\<tau> f ?Lf t w = S' t w)"
    proof (rule exI[of _ "\<lambda>t w. S (ito_stop ?\<tau> t w) w"], rule conjI[OF St], intro ballI)
      fix t assume t: "t \<in> {0..T}"
      show "AE w in M. ito_dynkin_process Y ?\<tau> f ?Lf t w = S (ito_stop ?\<tau> t w) w"
        using ZA S(5)
      proof eventually_elim
        fix w assume za: "\<forall>t\<ge>0. ennreal t \<le> ?\<tau> w \<longrightarrow> Y t w = Z t w"
          and fo: "\<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ?L (Z s w)) = S t w"
        let ?\<sigma> = "ito_stop ?\<tau> t w"
        have \<sigma>0: "0 \<le> ?\<sigma>" by (rule ito_stop_nonneg)
        have t0: "0 \<le> t" using t by simp
        have e: "ennreal ?\<sigma> \<le> ennreal t" using t0 by simp
        have \<sigma>t: "?\<sigma> \<le> t" by (rule iffD1[OF ennreal_le_iff[OF t0] e])
        show "ito_dynkin_process Y ?\<tau> f ?Lf t w = S ?\<sigma> w"
        proof (cases "\<xi> w \<in> U")
          case True
          have YZ: "Y s w = Z s w" if "s \<in> {0..?\<sigma>}" for s
          proof -
            have "ennreal s \<le> ennreal ?\<sigma>" using that by (intro ennreal_leI) simp
            also have "\<dots> \<le> ?\<tau> w" by simp
            finally show ?thesis using za that by simp
          qed
          have "(LINT s:{0<..?\<sigma>}|lborel. ?L (Y s w)) = (LINT s:{0<..?\<sigma>}|lborel. ?L (Z s w))"
            by (rule set_lebesgue_integral_cong) (use YZ in auto)
          moreover have "Y ?\<sigma> w = Z ?\<sigma> w" using YZ \<sigma>0 by simp
          moreover have "Y 0 w = \<xi> w" by (rule initial)
          moreover have "g (Z ?\<sigma> w) - g (\<xi> w) - (LINT s:{0<..?\<sigma>}|lborel. ?L (Z s w)) = S ?\<sigma> w"
            using fo \<sigma>0 \<sigma>t t by auto
          ultimately show ?thesis by (simp add: DDg)
        next
          case False
          then have "?\<tau> w = 0" using exit_zero by blast
          then have s0: "?\<sigma> = 0" by (simp add: ito_stop_def)
          show ?thesis using DDg[of t w] S(3) s0 by (simp add: set_lebesgue_integral_def)
        qed
      qed
    qed
  qed
qed

lemma generator_md_continuous_on:
  assumes V: "S \<subseteq> V" "S \<subseteq> G" and f: "ito_c2_on_md V f Df D2f"
  shows "continuous_on S (ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f)"
proof -
  have cb: "continuous_on G b" "continuous_on G \<sigma>" by (rule ito_lsde_coeffs_continuous_on[OF open_G coeffs])+
  have cf: "continuous_on V Df" "continuous_on V D2f"
    using ito_c2_on_md_continuous_on(2)[OF f] ito_c2_on_mdD(3)[OF f] by blast+
  show ?thesis
    by (intro continuous_on_ito_generator_md continuous_on_subset[OF cb(1) V(2)] continuous_on_subset[OF cb(2) V(2)]
        continuous_on_subset[OF cf(1) V(1)] continuous_on_subset[OF cf(2) V(1)])
qed

lemma dynkin_martingale_md_inner:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f" and U: "U \<in> ito_lsde_inner G"
  shows "martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f (ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f))"
proof -
  have "closure U \<subseteq> V" using U V(2) unfolding ito_lsde_inner_def by blast
  then show ?thesis by (rule dynkin_martingale_md[OF U V(1) _ f])
qed

theorem dynkin_supermartingale_md:
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
    and nn: "\<And>x. x \<in> U \<Longrightarrow> 0 \<le> f x" and nn0: "\<And>w. 0 \<le> f (\<xi> w)"
    and gen: "\<And>x. x \<in> U \<Longrightarrow> ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))"
  shows "supermartingale M Fa 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
    and "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)"
    and "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
proof -
  have clG: "closure U \<subseteq> G" using U unfolding ito_lsde_inner_def by blast
  have cL: "continuous_on (closure U) (ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f)"
    by (rule generator_md_continuous_on[OF _ clG f]) (use clG V(2) in blast)
  note r = dynkin_supermartingale_gen[OF U V ito_c2_on_md_continuous_on(1)[OF f] cL nn nn0 gen int
      dynkin_martingale_md_inner[OF V f U]]
  show "supermartingale M Fa 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))" by (rule r(1))
  show "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)" by (rule r(2))
  show "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))" by (rule r(3))
qed

text \<open>Ville's inequality for a vector solution: a nonnegative \<open>C\<^sup>2\<close> function with nonpositive
  generator on @{term G} exceeds @{term c} before the lifetime with probability at most its
  initial mean divided by @{term c}.\<close>

theorem ville_lsde_event_md:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and A: "A \<in> sets (Fa 0)"
  shows "{w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
  using ville_lsde_event_gen[OF V ito_c2_on_md_continuous_on(1)[OF f] generator_md_continuous_on[OF V(2) order_refl f]
        nn gen int c dynkin_martingale_md_inner[OF V f] A] by blast+

theorem ville_lsde_md:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
  shows "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
  using ville_lsde_gen[OF V ito_c2_on_md_continuous_on(1)[OF f] generator_md_continuous_on[OF V(2) order_refl f]
        nn gen int c dynkin_martingale_md_inner[OF V f]] by blast+

end

section \<open>Several Brownian drivers: the Dynkin formula and Ville's inequality\<close>

text \<open>A maximal solution of a vector equation with a finite family of Brownian drivers and
  locally Lipschitz columns. Its path properties are those of @{locale ito_lsde_paths} for any one
  component (they do not depend on the driver), so the generic supermartingale and Ville results
  apply once the stopped Dynkin process is a martingale; that comes from
  @{text md_multi_dynkin_formula_local}.\<close>

locale ito_lsde_process_multi_md = relative_multi_brownian M F W
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process" +
  fixes G :: "'v::euclidean_space set" and b :: "'v \<Rightarrow> 'v" and \<sigma> :: "'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<xi> :: "'a \<Rightarrow> 'v" and Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and \<zeta> :: "'a \<Rightarrow> ennreal"
  assumes open_G: "open G" and coeffs: "\<And>i. ito_lsde_coeffs G b (\<sigma> i)"
    and solution: "ito_lsde_solution_md M (ito_augment M F) X G \<xi> b \<sigma> Y \<zeta>"
    and progressive: "progressive_process M (ito_augment M F) 0 Y"
    and initial: "\<And>w. Y 0 w = \<xi> w" and initial_G: "\<And>w. \<xi> w \<in> G"
    and paths: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    and exit_before: "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    and lifetime: "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"

text \<open>The pathwise properties do not depend on the driver: the generic locale for one component.\<close>

sublocale ito_lsde_process_multi_md \<subseteq> paths: ito_lsde_paths "W undefined" F G \<xi> Y \<zeta>
  rewrites "proc_source (W undefined) = M"
  by (intro ito_lsde_paths.intro ito_lsde_paths_axioms.intro component)
    (simp_all only: source, (assumption | rule open_G progressive initial initial_G paths exit_before lifetime)+)

context relative_multi_brownian
begin

lemma ito_lsde_props_multi_md_process:
  assumes "ito_lsde_props_multi_md G b \<sigma> \<xi> Y \<zeta>" "open G" "\<And>i. ito_lsde_coeffs G b (\<sigma> i)"
    "\<And>w. \<xi> w \<in> G"
  shows "ito_lsde_process_multi_md M F W G b \<sigma> \<xi> Y \<zeta>"
  using assms unfolding ito_lsde_props_multi_md_def
  by (intro ito_lsde_process_multi_md.intro relative_multi_brownian_axioms ito_lsde_process_multi_md_axioms.intro) blast+

lemma ito_lsde_process_multi_md_exists:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b :: "'v \<Rightarrow> 'v" and \<sigma> :: "'i \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes G: "open G" and coeffs: "\<And>i. ito_lsde_coeffs G b (\<sigma> i)"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    and K: "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  obtains Y \<zeta> where "ito_lsde_process_multi_md M F W G b \<sigma> \<xi> Y \<zeta>"
proof -
  obtain Y \<zeta> where "ito_lsde_props_multi_md G b \<sigma> \<xi> Y \<zeta>"
    using ito_lsde_props_multi_md_exist[where \<sigma>=\<sigma>, OF G coeffs \<xi> K] by blast
  then show thesis using K(2,3) by (intro that ito_lsde_props_multi_md_process[OF _ G coeffs]) blast+
qed

text \<open>A local integral of a bounded predictable integrand against one Brownian component is a martingale.\<close>

lemma local_integral_bounded_martingale:
  assumes Q: "predictable_process M F 0 Q" and bd: "AE w in M. \<forall>s\<ge>0. \<bar>Q s w\<bar> \<le> K"
    and I: "local_ito_integral_rep M F (X i) (\<lambda>t _. t) Q I"
  shows "martingale M F 0 I"
proof -
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  have Ip: "progressive_process M F 0 I" and I0: "I 0 = 0" using I unfolding local_ito_integral_rep_def by blast+
  interpret Ipp: progressive_process M F 0 I by (rule Ip)
  have ad: "adapted F I borel" unfolding adapted_def adapted_on_def by (intro ballI) (rule Ipp.adapted, simp)
  show ?thesis
  proof (rule martingale_from_horizon_versions[OF ad])
    fix T :: real assume T: "0 \<le> T"
    interpret H: brownian_horizon "W i" F T rewrites "proc_source (W i) = M"
    proof -
      show "brownian_horizon (W i) F T" by unfold_locales (rule T)
      show "proc_source (W i) = M" by (rule source)
    qed
    have Qb: "AE w in M. \<forall>s\<in>{0..T}. \<bar>Q s w\<bar> \<le> K" using bd by eventually_elim auto
    have L2: "case_prod Q \<in> ito_L2_space H.energy.bracket_energy"
      by (rule H.brownian_predictable_L2_bound(1)[where C="\<lambda>_. K", OF Q _ Qb]) simp
    obtain K' where K': "K' 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> K' u = K' T" "progressive_process M F 0 K'"
      "AE w in M. continuous_on {0..} (\<lambda>t. K' t w)" "\<And>t. t \<in> {0..T} \<Longrightarrow> K' t \<in> H.energy.ito_integral_at (case_prod Q) t"
      and KL: "\<And>L. local_ito_integral_rep M F (X i) (\<lambda>t _. t) (ito_horizon_cut T Q) L \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. L t w = K' t w"
      by (rule H.energy.ito_horizon_cut_local_integral_normalized[OF Q L2]) blast
    obtain Lc where Lc: "local_ito_integral_rep M F (X i) (\<lambda>t _. t) (ito_horizon_cut T Q) Lc"
      using H.energy.ito_horizon_cut_local_integral_exists[OF Q L2] by blast
    have GP: "AE w in M. \<forall>s\<in>{0<..T}. Q s w = ito_horizon_cut T Q s w"
      by (rule AE_I2) (simp add: ito_horizon_cut_def)
    have IL: "AE w in M. \<forall>t\<in>{0..T}. I t w = Lc t w"
      by (rule H.driver.bracket.local_ito_integral_rep_compare_horizon[OF I Lc Q predictable_ito_horizon_cut[OF Q] H.horizon_nonnegative GP])
    interpret Kp: progressive_process M F 0 K' by (rule K'(3))
    have Kad: "adapted F K' borel" unfolding adapted_def adapted_on_def by (intro ballI) (rule Kp.adapted, simp)
    have "martingale M F 0 K'"
      by (rule H.energy.ito_integral_process_martingale(1)[OF L2 Kad K'(2) K'(5)])
    then show "\<exists>S. martingale M F 0 S \<and> (\<forall>t\<in>{0..T}. AE w in M. I t w = S t w)"
      using IL KL[OF Lc] by (intro exI[of _ K']) (auto elim: eventually_mono)
  qed
qed

text \<open>Itô's formula along a globally Lipschitz several-driver solution with a test function whose
  gradient is bounded along the columns: the Dynkin remainder is a continuous martingale.\<close>

lemma ito_formula_strong_solution_multi_md:
  fixes b' :: "'v::euclidean_space \<Rightarrow> 'v" and \<sigma>' :: "'i \<Rightarrow> 'v \<Rightarrow> 'v" and g :: "'v \<Rightarrow> real"
    and \<xi> :: "'a \<Rightarrow> 'v" and Z :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes Z: "ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z"
    and lip: "L-lipschitz_on UNIV b'" "\<And>i. L-lipschitz_on UNIV (\<sigma>' i)"
    and g: "ito_c2_on_md UNIV g Dg D2g" and bq: "\<And>i x. norm (Dg x (\<sigma>' i x)) \<le> Bq"
  obtains S where "martingale M F 0 S" "progressive_process M F 0 S" "S 0 = 0"
    "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
    "AE w in M. \<forall>t\<ge>0. g (Z t w) - g (\<xi> w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Z s w)) = S t w"
proof -
  have cb: "continuous_on UNIV b'" "\<And>i. continuous_on UNIV (\<sigma>' i)"
    using lip by (blast intro: lipschitz_on_continuous_on)+
  have joint: "(\<lambda>(t::real, x). if t \<in> {0..} then \<sigma>' i x else 0) \<in> borel_measurable borel" for i
  proof -
    have L0: "0 \<le> L" using lip(1) unfolding lipschitz_on_def by blast
    show ?thesis
      by (rule ito_coefficient_joint_borel_on_vec[where c="\<lambda>_. \<sigma>' i" and L=L and S="{0..}", OF borel_measurable_const _ L0])
        (use lipschitz_onD[OF lip(2)[of i]] in \<open>auto simp: dist_norm\<close>)
  qed
  obtain H J where HJ: "ito_vec_integrable M F (\<lambda>i t _. t) H" "ito_vec_integral_rep M F X (\<lambda>i t _. t) H J"
    "AE w in M. \<forall>t\<ge>0. \<forall>i. H i t w = \<sigma>' i (Z t w)"
    "AE w in M. \<forall>t\<ge>0. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' (Z s w)) + J t w"
    by (rule ito_strong_solution_md_vec_integral[OF Z joint])
  obtain I where I: "\<And>i c. c \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (\<lambda>t _. t) (\<lambda>s w. H i s w \<bullet> c) (I i c)"
    and Jeq: "\<And>t w. J t w = (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I i c t w) *\<^sub>R c)"
    by (rule ito_vec_integral_repE[OF HJ(2)]) blast
  define J' where "J' i t w = (\<Sum>c\<in>Basis. I i c t w *\<^sub>R c)" for i t w
  have J'c: "J' i t w \<bullet> c = I i c t w" if "c \<in> Basis" for i t w c
    unfolding J'_def by (rule inner_Basis_sum_scaleR[OF that])
  have J'sum: "(\<Sum>i\<in>UNIV. J' i t w) = J t w" for t w
    unfolding J'_def Jeq by (simp add: scaleR_sum_left) (rule sum.swap)
  have I0: "I i c 0 = 0" if "c \<in> Basis" for i c using I[OF that] unfolding local_ito_integral_rep_def by blast
  have J'0: "J' i 0 w = 0" for i w unfolding J'_def by (simp add: I0)
  obtain Z' where Z': "predictable_process M F 0 Z'" "AE w in M. \<forall>t\<ge>0. Z' t w = Z t w"
    by (rule AE_continuous_adapted_predictable_version[OF ito_strong_solution_md_adapted[OF Z]
          ito_strong_solution_md_continuous[OF Z]]) blast
  define \<beta> where "\<beta> s w = b' (Z' s w)" for s w
  have bj: "case_prod (\<lambda>(t::real) x. b' x \<bullet> c) \<in> borel_measurable borel" for c :: 'v
  proof -
    have "(\<lambda>p::real\<times>'v. b' (snd p) \<bullet> c) \<in> borel_measurable borel"
      by (intro borel_measurable_inner borel_measurable_const borel_measurable_continuous_onI
          continuous_on_compose2[OF cb(1) continuous_on_snd]) auto
    then show ?thesis by (simp add: case_prod_beta')
  qed
  have \<beta>p: "predictable_process M F 0 (\<lambda>s w. \<beta> s w \<bullet> c)" if "c \<in> Basis" for c
    unfolding \<beta>_def by (rule predictable_process.compose_predictable[OF Z'(1) afp.measurable_predictable_sigma_fst' bj])
  define Yv where "Yv s w = \<xi> w + (\<Sum>c\<in>Basis. (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) *\<^sub>R c) + (\<Sum>i\<in>UNIV. J' i s w)" for s w
  have ZY: "AE w in M. \<forall>t\<ge>0. Yv t w = Z t w"
    using HJ(4) Z'(2) ito_strong_solution_md_continuous[OF Z]
  proof eventually_elim
    fix w assume e: "\<forall>t\<ge>0. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' (Z s w)) + J t w"
      and z: "\<forall>t\<ge>0. Z' t w = Z t w" and c: "continuous_on {0..} (\<lambda>t. Z t w)"
    show "\<forall>t\<ge>0. Yv t w = Z t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have i: "set_integrable lborel {0<..t} (\<lambda>u. b' (Z u w))"
        by (rule ito_continuous_set_integrable[where T=t])
          (use t c in \<open>auto intro!: continuous_intros continuous_on_compose2[OF cb(1)] continuous_on_subset[OF c]\<close>)
      have "(\<Sum>c\<in>Basis. (LINT u:{0<..t}|lborel. \<beta> u w \<bullet> c) *\<^sub>R c) =
          (\<Sum>c\<in>Basis. (LINT u:{0<..t}|lborel. b' (Z u w) \<bullet> c) *\<^sub>R c)"
        by (intro sum.cong refl arg_cong2[where f=scaleR] set_lebesgue_integral_cong) (use z in \<open>auto simp: \<beta>_def\<close>)
      also have "\<dots> = (\<Sum>c\<in>Basis. ((LINT u:{0<..t}|lborel. b' (Z u w)) \<bullet> c) *\<^sub>R c)"
        using set_integral_inner_Basis[OF i] by simp
      also have "\<dots> = (LINT u:{0<..t}|lborel. b' (Z u w))" by (rule euclidean_representation)
      finally show "Yv t w = Z t w" using e[rule_format, OF t] J'sum unfolding Yv_def by simp
    qed
  qed
  have Hp: "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)"
    "\<And>n. AE w in M. ito_bracket.ito_path_energy M (\<lambda>t _. t) (\<lambda>s w. H i s w \<bullet> c) (real (Suc n)) w < top"
    if "c \<in> Basis" for i c using HJ(1) that unfolding ito_vec_integrable_def by blast+
  have Jl: "local_ito_integral_rep M F (X i) (\<lambda>t _. t) (\<lambda>s w. H i s w \<bullet> c) (\<lambda>t w. J' i t w \<bullet> c)"
    if "c \<in> Basis" for i c using I[OF that] by (simp add: J'c[OF that])
  have y0: "\<xi> \<in> borel_measurable (F 0)"
    using ito_strong_solution_mdD[OF Z order_refl] unfolding ito_strong_solution_md_on_def by blast
  have \<beta>c: "AE w in M. continuous_on {0..} (\<lambda>s. \<beta> s w)"
    using Z'(2) ito_strong_solution_md_continuous[OF Z]
  proof eventually_elim
    fix w assume z: "\<forall>t\<ge>0. Z' t w = Z t w" and c: "continuous_on {0..} (\<lambda>t. Z t w)"
    have k: "continuous_on {0..} (\<lambda>s. b' (Z s w))" by (rule continuous_on_compose2[OF cb(1) c]) simp
    have e: "\<And>s. s \<in> {0..} \<Longrightarrow> b' (Z s w) = \<beta> s w" using z by (simp add: \<beta>_def)
    show "continuous_on {0..} (\<lambda>s. \<beta> s w)" by (rule iffD1[OF continuous_on_cong[OF refl e] k])
  qed
  have drift: "AE w in M. \<forall>s>0. \<beta> s w = b' (Yv s w)" using Z'(2) ZY by eventually_elim (auto simp: \<beta>_def)
  have diffusion: "AE w in M. \<forall>i. \<forall>s>0. H i s w = \<sigma>' i (Yv s w)" using HJ(3) ZY by eventually_elim auto
  note R = md_multi_dynkin_formula_local[where f=g and y=\<xi> and \<beta>=\<beta> and H=H and J="J'", OF g cb(1) cb(2) Hp(1) Hp(2) Jl y0 \<beta>p \<beta>c
      drift[unfolded Yv_def] diffusion[unfolded Yv_def], folded Yv_def]
  obtain Q I2 where Q: "\<And>i. predictable_process M F 0 (Q i)" "\<And>i. AE w in M. \<forall>s\<ge>0. Q i s w = Dg (Yv s w) (H i s w)"
    "\<And>i. local_ito_integral_rep M F (X i) (\<lambda>t _. t) (Q i) (I2 i)"
    and fm: "AE w in M. \<forall>t\<ge>0. g (Yv t w) - g (Yv 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Yv s w)) = (\<Sum>i\<in>UNIV. I2 i t w)"
    by (rule R; (assumption | (rule that; assumption+))+)
  have Qb: "AE w in M. \<forall>s\<ge>0. \<bar>Q i s w\<bar> \<le> Bq" for i
    using Q(2)[of i] ZY HJ(3)
  proof eventually_elim
    fix w assume q: "\<forall>s\<ge>0. Q i s w = Dg (Yv s w) (H i s w)" and zy: "\<forall>t\<ge>0. Yv t w = Z t w"
      and h: "\<forall>t\<ge>0. \<forall>i. H i t w = \<sigma>' i (Z t w)"
    show "\<forall>s\<ge>0. \<bar>Q i s w\<bar> \<le> Bq"
    proof (intro allI impI)
      fix s :: real assume s: "0 \<le> s"
      have "Q i s w = Dg (Z s w) (\<sigma>' i (Z s w))" using q h zy s by simp
      then show "\<bar>Q i s w\<bar> \<le> Bq" using bq[of "Z s w" i] by simp
    qed
  qed
  have mart: "martingale M F 0 (I2 i)" for i by (rule local_integral_bounded_martingale[OF Q(1) Qb Q(3)])
  have prog: "progressive_process M F 0 (I2 i)" for i using Q(3)[of i] unfolding local_ito_integral_rep_def by blast
  have I20: "I2 i 0 = 0" for i using Q(3)[of i] unfolding local_ito_integral_rep_def by blast
  have I2c: "AE w in M. continuous_on {0..} (\<lambda>t. I2 i t w)" for i
    using Q(3)[of i] unfolding local_ito_integral_rep_def by blast
  have Sprog: "progressive_process M F 0 (\<lambda>t w. \<Sum>i\<in>UNIV. I2 i t w)"
  proof (unfold_locales)
    fix r :: real assume r: "0 \<le> r"
    show "case_prod (\<lambda>t w. \<Sum>i\<in>UNIV. I2 i t w) \<in> borel_measurable (restrict_space borel {0..r} \<Otimes>\<^sub>M F r)"
    proof -
      have "case_prod (I2 i) \<in> borel_measurable (restrict_space borel {0..r} \<Otimes>\<^sub>M F r)" for i
        using progressive_process.progressive[OF prog[of i] r] by simp
      then show ?thesis unfolding case_prod_unfold by (intro borel_measurable_sum) auto
    qed
  qed
  have Sc: "AE w in M. continuous_on {0..} (\<lambda>t. \<Sum>i\<in>UNIV. I2 i t w)"
  proof -
    have "AE w in M. \<forall>i\<in>UNIV. continuous_on {0..} (\<lambda>t. I2 i t w)" by (rule AE_finite_allI, simp, rule I2c)
    then show ?thesis by eventually_elim (auto intro: continuous_intros)
  qed
  show thesis
  proof (rule that[of "\<lambda>t w. \<Sum>i\<in>UNIV. I2 i t w"])
    show "martingale M F 0 (\<lambda>t w. \<Sum>i\<in>UNIV. I2 i t w)" by (rule martingale_sum) (simp_all add: mart)
    show "progressive_process M F 0 (\<lambda>t w. \<Sum>i\<in>UNIV. I2 i t w)" by (rule Sprog)
    show "(\<lambda>t w. \<Sum>i\<in>UNIV. I2 i t w) 0 = 0" by (simp add: I20 zero_fun_def)
    show "AE w in M. continuous_on {0..} (\<lambda>t. \<Sum>i\<in>UNIV. I2 i t w)" by (rule Sc)
    show "AE w in M. \<forall>t\<ge>0. g (Z t w) - g (\<xi> w) -
        (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Z s w)) = (\<Sum>i\<in>UNIV. I2 i t w)"
      using fm ZY
    proof eventually_elim
      fix w assume f: "\<forall>t\<ge>0. g (Yv t w) - g (Yv 0 w) -
          (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Yv s w)) = (\<Sum>i\<in>UNIV. I2 i t w)"
        and zy: "\<forall>t\<ge>0. Yv t w = Z t w"
      show "\<forall>t\<ge>0. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Z s w)) = (\<Sum>i\<in>UNIV. I2 i t w)"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        have Y0: "Yv 0 w = \<xi> w" by (simp add: Yv_def J'0 set_lebesgue_integral_def)
        have "(LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Yv s w)) =
            (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Z s w))"
          by (rule set_lebesgue_integral_cong) (use zy in auto)
        then show "g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ito_generator_md b' \<sigma>' Dg D2g (Z s w)) = (\<Sum>i\<in>UNIV. I2 i t w)"
          using f[rule_format, OF t] zy t Y0 by simp
      qed
    qed
  qed
qed

end

context ito_lsde_process_multi_md
begin

theorem dynkin_martingale_multi_md:
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "closure U \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
  shows "martingale M (ito_augment M F) 0
    (ito_dynkin_process Y (ito_exit_time Y U) f (ito_generator_md b \<sigma> Df D2f))"
proof -
  let ?\<tau> = "ito_exit_time Y U" and ?C = "closure U"
  let ?Lf = "ito_generator_md b \<sigma> Df D2f"
  interpret augm: relative_multi_brownian M "ito_augment M F" W
    by (rule relative_multi_brownian_ito_augment) unfold_locales
  from U have cC: "compact ?C" and CG: "?C \<subseteq> G" unfolding ito_lsde_inner_def by blast+
  obtain g Dg D2g Wo Cc where Wo: "open Wo" "?C \<subseteq> Wo" "compact Cc" "Wo \<subseteq> Cc" "Cc \<subseteq> V"
    and g: "ito_c2_on_md UNIV g Dg D2g"
    and gW: "\<And>x. x \<in> Wo \<Longrightarrow> g x = f x \<and> Dg x = Df x \<and> D2g x = D2f x"
    and gout: "\<And>x. x \<notin> Cc \<Longrightarrow> g x = 0 \<and> Dg x = 0 \<and> D2g x = 0"
    by (rule ito_c2_extension_md[OF V(1) cC V(2) f]) blast
  obtain B where B: "\<And>x. norm (Dg x) \<le> B"
    using ito_c2_extension_md_bounded[OF g Wo(3) gout] by blast
  define \<sigma>' where "\<sigma>' i = ito_lsde_cutoff_md ?C b (\<sigma> i) (\<sigma> i)" for i
  define b' where "b' = ito_lsde_cutoff_md ?C b (\<sigma> undefined) b"
  define Li where "Li i = real DIM('v) * ito_lsde_cutoff_const ?C b (\<sigma> i)" for i
  have cut: "(real DIM('v) * ito_lsde_cutoff_const ?C b (\<sigma> i))-lipschitz_on UNIV (ito_lsde_cutoff_md ?C b (\<sigma> i) b)"
    "(real DIM('v) * ito_lsde_cutoff_const ?C b (\<sigma> i))-lipschitz_on UNIV (ito_lsde_cutoff_md ?C b (\<sigma> i) (\<sigma> i))"
    "\<And>x. x \<in> ?C \<Longrightarrow> ito_lsde_cutoff_md ?C b (\<sigma> i) b x = b x"
    "\<And>x. x \<in> ?C \<Longrightarrow> ito_lsde_cutoff_md ?C b (\<sigma> i) (\<sigma> i) x = \<sigma> i x" for i
    using ito_lsde_cutoff_md[OF coeffs[of i] cC CG] by blast+
  have Li0: "0 \<le> Li i" for i
    using cut(2)[of i] unfolding Li_def lipschitz_on_def by blast
  define L where "L = (\<Sum>i\<in>UNIV. Li i)"
  have LiL: "Li i \<le> L" for i unfolding L_def by (rule member_le_sum) (use Li0 in auto)
  have lipmono: "K-lipschitz_on UNIV f" if "K'-lipschitz_on UNIV f" "K' \<le> K" for K K' :: real and f :: "'v \<Rightarrow> 'v"
  proof -
    have "0 \<le> K" using that unfolding lipschitz_on_def by auto
    moreover have "\<forall>x\<in>UNIV. \<forall>y\<in>UNIV. dist (f x) (f y) \<le> K * dist x y"
    proof (intro ballI)
      fix x y :: 'v
      have "dist (f x) (f y) \<le> K' * dist x y" using lipschitz_onD[OF that(1)] by simp
      also have "\<dots> \<le> K * dist x y" using that(2) by (intro mult_right_mono) auto
      finally show "dist (f x) (f y) \<le> K * dist x y" .
    qed
    ultimately show ?thesis unfolding lipschitz_on_def by blast
  qed
  have LiL': "real DIM('v) * ito_lsde_cutoff_const ?C b (\<sigma> i) \<le> L" for i using LiL[of i] unfolding Li_def .
  have lip: "L-lipschitz_on UNIV b'" "\<And>i. L-lipschitz_on UNIV (\<sigma>' i)"
  proof -
    show "L-lipschitz_on UNIV b'" unfolding b'_def by (rule lipmono[OF cut(1)[of undefined] LiL'])
    show "L-lipschitz_on UNIV (\<sigma>' i)" for i unfolding \<sigma>'_def by (rule lipmono[OF cut(2)[of i] LiL'])
  qed
  have b'C: "\<And>x. x \<in> ?C \<Longrightarrow> b' x = b x" and \<sigma>'C: "\<And>i x. x \<in> ?C \<Longrightarrow> \<sigma>' i x = \<sigma> i x"
  proof -
    show "\<And>x. x \<in> ?C \<Longrightarrow> b' x = b x" unfolding b'_def by (rule cut(3))
    show "\<And>i x. x \<in> ?C \<Longrightarrow> \<sigma>' i x = \<sigma> i x" unfolding \<sigma>'_def by (rule cut(4))
  qed
  have cb: "continuous_on UNIV b'" "\<And>i. continuous_on UNIV (\<sigma>' i)"
    using lipschitz_on_continuous_on[OF lip(1)] lipschitz_on_continuous_on[OF lip(2)] by blast+
  have sol1: "\<forall>U\<in>ito_lsde_inner G. \<forall>(b'' :: 'v \<Rightarrow> 'v) (\<sigma>'' :: 'i \<Rightarrow> 'v \<Rightarrow> 'v) (L :: real). L-lipschitz_on UNIV b'' \<longrightarrow> (\<forall>i. L-lipschitz_on UNIV (\<sigma>'' i)) \<longrightarrow>
      (\<forall>x\<in>U. b'' x = b x \<and> (\<forall>i. \<sigma>'' i x = \<sigma> i x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M (ito_augment M F) (\<lambda>i. process (W i)) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b'') (\<lambda>i _. \<sigma>'' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
    using solution unfolding ito_lsde_solution_md_def by blast
  obtain Z where Zs: "ito_strong_solution_md M (ito_augment M F) (\<lambda>i. process (W i)) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z"
    and ZA: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ?\<tau> w \<longrightarrow> Y t w = Z t w"
    using sol1[rule_format, OF U lip(1), of \<sigma>'] lip(2) b'C \<sigma>'C closure_subset by blast
  have null: "\<And>t. null_sets M \<subseteq> sets ((ito_augment M F) t)" by (rule null_sets_subset_ito_augment)
  let ?L = "ito_generator_md b' \<sigma>' Dg D2g"
  have cL: "continuous_on UNIV ?L"
    by (intro continuous_on_ito_generator_md cb(1) cb(2) ito_c2_on_md_continuous_on(2)[OF g] ito_c2_on_mdD(3)[OF g])
  have "\<exists>K. \<forall>x\<in>Cc. norm (\<sigma>' i x) \<le> K" for i
    using compact_imp_bounded[OF compact_continuous_image[OF continuous_on_subset[OF cb(2)[of i] subset_UNIV] Wo(3)]]
    unfolding bounded_iff by blast
  then obtain Ki where Ki: "\<And>i x. x \<in> Cc \<Longrightarrow> norm (\<sigma>' i x) \<le> Ki i" by metis
  define K where "K = (\<Sum>i\<in>UNIV. \<bar>Ki i\<bar>)"
  have K0: "0 \<le> K" unfolding K_def by (simp add: sum_nonneg)
  have KiK: "norm (\<sigma>' i x) \<le> K" if "x \<in> Cc" for i x
  proof -
    have "norm (\<sigma>' i x) \<le> \<bar>Ki i\<bar>" by (rule order_trans[OF Ki[OF that]]) simp
    also have "\<dots> \<le> K" unfolding K_def by (rule member_le_sum) auto
    finally show ?thesis .
  qed
  have B0: "0 \<le> B" using B[of 0] norm_ge_zero order_trans by blast
  have bq: "norm (Dg x (\<sigma>' i x)) \<le> B * K" for i x
  proof (cases "x \<in> Cc")
    case True
    have "norm (Dg x (\<sigma>' i x)) \<le> norm (Dg x) * norm (\<sigma>' i x)" by (rule norm_blinfun)
    also have "\<dots> \<le> B * K" using B[of x] KiK[OF True] by (intro mult_mono) (auto simp: B0 K0 order_trans[OF norm_ge_zero])
    finally show ?thesis .
  next
    case False
    then show ?thesis using gout[of x] by (simp add: B0 K0)
  qed
  have stop_le: "ennreal s \<le> ?\<tau> w \<Longrightarrow> 0 \<le> s \<Longrightarrow> ito_stop ?\<tau> s w = s" for s w
    by (simp add: ito_stop_def min_def)
  have DDg: "ito_dynkin_process Y ?\<tau> f ?Lf t w =
      g (Y (ito_stop ?\<tau> t w) w) - g (Y 0 w) - (LINT s:{0<..ito_stop ?\<tau> t w}|lborel. ?L (Y s w))" for t w
  proof (cases "\<xi> w \<in> U")
    case True
    let ?\<sigma> = "ito_stop ?\<tau> t w"
    have inC: "Y s w \<in> ?C" if "s \<in> {0..?\<sigma>}" for s
    proof -
      have "ennreal s \<le> ennreal ?\<sigma>" using that by (intro ennreal_leI) simp
      also have "\<dots> \<le> ?\<tau> w" by simp
      finally have "ito_stop ?\<tau> s w = s" using that by (intro stop_le) simp_all
      then show ?thesis using paths.stopped_in_closure[OF U True, of s] by simp
    qed
    have "?\<sigma> \<in> {0..?\<sigma>}" using ito_stop_nonneg[of ?\<tau> t w] by simp
    then have s1: "Y ?\<sigma> w \<in> ?C" by (rule inC)
    have s0: "Y 0 w \<in> ?C" using inC[of 0] ito_stop_nonneg[of ?\<tau> t w] by simp
    have "(LINT s:{0<..?\<sigma>}|lborel. ?Lf (Y s w)) = (LINT s:{0<..?\<sigma>}|lborel. ?L (Y s w))"
    proof (rule set_lebesgue_integral_cong)
      show "{0<..?\<sigma>} \<in> sets lborel" by simp
    next
      show "\<forall>s. s \<in> {0<..?\<sigma>} \<longrightarrow> ?Lf (Y s w) = ?L (Y s w)"
      proof (intro allI impI)
        fix s assume s: "s \<in> {0<..?\<sigma>}"
        have yC: "Y s w \<in> ?C" by (rule inC) (use s in auto)
        have yW: "Y s w \<in> Wo" by (rule subsetD[OF Wo(2) yC])
        show "?Lf (Y s w) = ?L (Y s w)"
          unfolding ito_generator_md_def using gW[OF yW] b'C[OF yC] \<sigma>'C[OF yC] by simp
      qed
    qed
    moreover have "f (Y ?\<sigma> w) = g (Y ?\<sigma> w)" using gW[OF subsetD[OF Wo(2) s1]] by simp
    moreover have "f (Y 0 w) = g (Y 0 w)" using gW[OF subsetD[OF Wo(2) s0]] by simp
    ultimately show ?thesis unfolding ito_dynkin_process_def by simp
  next
    case False
    then have "?\<tau> w = 0" using paths.exit_zero by blast
    then have "ito_stop ?\<tau> t w = 0" by (simp add: ito_stop_def)
    then show ?thesis unfolding ito_dynkin_process_def by (simp add: set_lebesgue_integral_def)
  qed
  have Dad: "adapted (ito_augment M F) (ito_dynkin_process Y ?\<tau> f ?Lf) borel"
    unfolding DDg[abs_def] using paths.dynkin_adapted[OF U ito_c2_on_md_continuous_on(1)[OF g] cL] by (simp add: DDg[abs_def])
  show ?thesis
  proof (rule paths.aug.martingale_from_horizon_versions[OF Dad])
    fix T :: real assume T: "0 \<le> T"
    obtain S where S: "martingale M (ito_augment M F) 0 S" "progressive_process M (ito_augment M F) 0 S" "S 0 = 0"
      "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
      "AE w in M. \<forall>t\<ge>0. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ?L (Z s w)) = S t w"
      by (rule augm.ito_formula_strong_solution_multi_md[OF Zs lip g bq])
    have St: "martingale M (ito_augment M F) 0 (\<lambda>t w. S (ito_stop ?\<tau> t w) w)"
      by (rule paths.aug.martingale_ito_stop[OF paths.exit_stopping_time[OF U] S(1,2,4)])
    show "\<exists>S'. martingale M (ito_augment M F) 0 S' \<and> (\<forall>t\<in>{0..T}. AE w in M. ito_dynkin_process Y ?\<tau> f ?Lf t w = S' t w)"
    proof (rule exI[of _ "\<lambda>t w. S (ito_stop ?\<tau> t w) w"], rule conjI[OF St], intro ballI)
      fix t assume t: "t \<in> {0..T}"
      show "AE w in M. ito_dynkin_process Y ?\<tau> f ?Lf t w = S (ito_stop ?\<tau> t w) w"
        using ZA S(5)
      proof eventually_elim
        fix w assume za: "\<forall>t\<ge>0. ennreal t \<le> ?\<tau> w \<longrightarrow> Y t w = Z t w"
          and fo: "\<forall>t\<ge>0. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ?L (Z s w)) = S t w"
        let ?\<sigma> = "ito_stop ?\<tau> t w"
        have \<sigma>0: "0 \<le> ?\<sigma>" by (rule ito_stop_nonneg)
        have t0: "0 \<le> t" using t by simp
        have e: "ennreal ?\<sigma> \<le> ennreal t" using t0 by simp
        have \<sigma>t: "?\<sigma> \<le> t" by (rule iffD1[OF ennreal_le_iff[OF t0] e])
        show "ito_dynkin_process Y ?\<tau> f ?Lf t w = S ?\<sigma> w"
        proof (cases "\<xi> w \<in> U")
          case True
          have YZ: "Y s w = Z s w" if "s \<in> {0..?\<sigma>}" for s
          proof -
            have "ennreal s \<le> ennreal ?\<sigma>" using that by (intro ennreal_leI) simp
            also have "\<dots> \<le> ?\<tau> w" by simp
            finally show ?thesis using za that by simp
          qed
          have "(LINT s:{0<..?\<sigma>}|lborel. ?L (Y s w)) = (LINT s:{0<..?\<sigma>}|lborel. ?L (Z s w))"
            by (rule set_lebesgue_integral_cong) (use YZ in auto)
          moreover have "Y ?\<sigma> w = Z ?\<sigma> w" using YZ \<sigma>0 by simp
          moreover have "Y 0 w = \<xi> w" by (rule initial)
          moreover have "g (Z ?\<sigma> w) - g (\<xi> w) - (LINT s:{0<..?\<sigma>}|lborel. ?L (Z s w)) = S ?\<sigma> w"
            using fo \<sigma>0 \<sigma>t t by auto
          ultimately show ?thesis by (simp add: DDg)
        next
          case False
          then have "?\<tau> w = 0" using paths.exit_zero by blast
          then have s0: "?\<sigma> = 0" by (simp add: ito_stop_def)
          show ?thesis using DDg[of t w] S(3) s0 by (simp add: set_lebesgue_integral_def)
        qed
      qed
    qed
  qed
qed


text \<open>The generator of the several-driver equation is continuous on a subset of the open set where the
  coefficients and the derivatives of the test function are.\<close>

lemma generator_multi_md_continuous_on:
  assumes V: "S \<subseteq> V" "S \<subseteq> G" and f: "ito_c2_on_md V f Df D2f"
  shows "continuous_on S (ito_generator_md b \<sigma> Df D2f)"
proof -
  have cb: "continuous_on G b" "\<And>i. continuous_on G (\<sigma> i)"
    using ito_lsde_coeffs_continuous_on[OF open_G coeffs] by blast+
  have cf: "continuous_on V Df" "continuous_on V D2f"
    using ito_c2_on_md_continuous_on(2)[OF f] ito_c2_on_mdD(3)[OF f] by blast+
  show ?thesis
    by (intro continuous_on_ito_generator_md continuous_on_subset[OF cb(1) V(2)] continuous_on_subset[OF cb(2) V(2)]
        continuous_on_subset[OF cf(1) V(1)] continuous_on_subset[OF cf(2) V(1)])
qed

lemma dynkin_martingale_multi_md_inner:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f" and U: "U \<in> ito_lsde_inner G"
  shows "martingale M (ito_augment M F) 0
    (ito_dynkin_process Y (ito_exit_time Y U) f (ito_generator_md b \<sigma> Df D2f))"
proof -
  have "closure U \<subseteq> V" using U V(2) unfolding ito_lsde_inner_def by blast
  then show ?thesis by (rule dynkin_martingale_multi_md[OF U V(1) _ f])
qed

theorem dynkin_supermartingale_multi_md:
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
    and nn: "\<And>x. x \<in> U \<Longrightarrow> 0 \<le> f x" and nn0: "\<And>w. 0 \<le> f (\<xi> w)"
    and gen: "\<And>x. x \<in> U \<Longrightarrow> ito_generator_md b \<sigma> Df D2f x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))"
  shows "supermartingale M (ito_augment M F) 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
    and "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)"
    and "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
proof -
  have clG: "closure U \<subseteq> G" using U unfolding ito_lsde_inner_def by blast
  have cL: "continuous_on (closure U) (ito_generator_md b \<sigma> Df D2f)"
    by (rule generator_multi_md_continuous_on[OF _ clG f]) (use clG V(2) in blast)
  note r = paths.dynkin_supermartingale_gen[OF U V ito_c2_on_md_continuous_on(1)[OF f] cL nn nn0 gen int
      dynkin_martingale_multi_md_inner[OF V f U]]
  show "supermartingale M (ito_augment M F) 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))" by (rule r(1))
  show "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)" by (rule r(2))
  show "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))" by (rule r(3))
qed

theorem ville_lsde_event_multi_md:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> ito_generator_md b \<sigma> Df D2f x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and A: "A \<in> sets (ito_augment M F 0)"
  shows "{w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
  using paths.ville_lsde_event_gen[OF V ito_c2_on_md_continuous_on(1)[OF f] generator_multi_md_continuous_on[OF V(2) order_refl f]
        nn gen int c dynkin_martingale_multi_md_inner[OF V f] A] by blast+

theorem ville_lsde_multi_md:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on_md V f Df D2f"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> ito_generator_md b \<sigma> Df D2f x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
  shows "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
  using paths.ville_lsde_gen[OF V ito_c2_on_md_continuous_on(1)[OF f] generator_multi_md_continuous_on[OF V(2) order_refl f]
        nn gen int c dynkin_martingale_multi_md_inner[OF V f]] by blast+

end

end
