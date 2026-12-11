theory Ito_Dynkin
  imports
    Ito_Integral.Ito_Formula
    Ito_Integral.Ito_Local_SDE_Comparison
    Ito_Integral.Ito_Local_Lipschitz_SDE
    "Ito_Integral.Ville_Inequality"
begin

section \<open>Smooth cut-offs and \<open>C\<^sup>2\<close> extensions on the real line\<close>

text \<open>A function is \<open>C\<^sup>2\<close> on an open set @{term V} with the given first and
  second derivatives. Continuity of @{term f} and @{term f'} on @{term V}
  follows from differentiability.\<close>

definition ito_c2_on :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> bool" where
  "ito_c2_on V f f' f'' \<longleftrightarrow>
    (\<forall>x\<in>V. (f has_real_derivative f' x) (at x) \<and> (f' has_real_derivative f'' x) (at x)) \<and>
    continuous_on V f''"

lemma ito_c2_onD:
  assumes "ito_c2_on V f f' f''"
  shows "\<And>x. x \<in> V \<Longrightarrow> (f has_real_derivative f' x) (at x)"
    "\<And>x. x \<in> V \<Longrightarrow> (f' has_real_derivative f'' x) (at x)"
    "continuous_on V f''"
  using assms unfolding ito_c2_on_def by blast+

lemma ito_c2_on_continuous_on:
  assumes "ito_c2_on V f f' f''"
  shows "continuous_on V f" "continuous_on V f'"
  using ito_c2_onD[OF assms]
  by (auto intro!: continuous_at_imp_continuous_on DERIV_isCont)

lemma ito_c2_on_subset: "ito_c2_on V f f' f'' \<Longrightarrow> W \<subseteq> V \<Longrightarrow> ito_c2_on W f f' f''"
  unfolding ito_c2_on_def by (blast intro: continuous_on_subset)

subsection \<open>A \<open>C\<^sup>2\<close> step function\<close>

text \<open>The quintic smoothstep: @{text 0} below @{text 0}, @{text 1} above
  @{text 1}, and its first two derivatives vanish at both ends.\<close>

definition ito_c2_step :: "real \<Rightarrow> real" where
  "ito_c2_step t = (if t \<le> 0 then 0 else if 1 \<le> t then 1 else t^3 * (10 - 15 * t + 6 * t^2))"

definition ito_c2_step' :: "real \<Rightarrow> real" where
  "ito_c2_step' t = (if t \<le> 0 then 0 else if 1 \<le> t then 0 else 30 * t^2 * (1 - t)^2)"

definition ito_c2_step'' :: "real \<Rightarrow> real" where
  "ito_c2_step'' t = (if t \<le> 0 then 0 else if 1 \<le> t then 0 else 60 * t * (1 - t) * (1 - 2 * t))"

lemma ito_real_derivative_glue:
  fixes f g h :: "real \<Rightarrow> real"
  assumes g: "(g has_real_derivative D) (at x)" and h: "(h has_real_derivative D) (at x)"
    and d: "0 < d"
    and fg: "\<And>y. y \<le> x \<Longrightarrow> x - d < y \<Longrightarrow> f y = g y"
    and fh: "\<And>y. x \<le> y \<Longrightarrow> y < x + d \<Longrightarrow> f y = h y"
  shows "(f has_real_derivative D) (at x)"
proof -
  have l: "(f has_real_derivative D) (at x within {..x})"
    by (rule has_field_derivative_transform_within[OF has_field_derivative_at_within[OF g] d])
      (auto simp: fg dist_real_def)
  have r: "(f has_real_derivative D) (at x within {x..})"
    by (rule has_field_derivative_transform_within[OF has_field_derivative_at_within[OF h] d])
      (auto simp: fh dist_real_def)
  have "{..x} \<union> {x..} = (UNIV :: real set)" by auto
  then have "at x = at x within ({..x} \<union> {x..})" by simp
  then show ?thesis using l r unfolding has_field_derivative_iff by (simp add: Lim_within_Un)
qed

lemma ito_c2_step_poly:
  "((\<lambda>t. t^3 * (10 - 15 * t + 6 * t^2)) has_real_derivative 30 * t^2 * (1 - t)^2) (at t)"
  "((\<lambda>t. 30 * t^2 * (1 - t)^2) has_real_derivative 60 * t * (1 - t) * (1 - 2 * t)) (at t)"
  by (auto intro!: derivative_eq_intros simp: algebra_simps power2_eq_square power3_eq_cube)

lemma ito_piecewise_derivative_01:
  fixes p p' :: "real \<Rightarrow> real"
  assumes p: "\<And>t. (p has_real_derivative p' t) (at t)"
    and ends: "p 0 = a" "p 1 = c" "p' 0 = 0" "p' 1 = 0"
  shows "((\<lambda>t. if t \<le> 0 then a else if 1 \<le> t then c else p t) has_real_derivative
    (if t \<le> 0 then 0 else if 1 \<le> t then 0 else p' t)) (at t)"
proof -
  let ?f = "\<lambda>t. if t \<le> 0 then a else if 1 \<le> t then c else p t"
  consider "t < 0" | "t = 0" | "0 < t" "t < 1" | "t = 1" | "1 < t" by linarith
  then show ?thesis
  proof cases
    case 1
    have "((\<lambda>_. a) has_real_derivative 0) (at t)" by (rule DERIV_const)
    then have "(?f has_real_derivative 0) (at t)"
      by (rule has_field_derivative_transform_within_open[where S="{..<0}"]) (use 1 in auto)
    then show ?thesis using 1 by simp
  next
    case 2
    have "(?f has_real_derivative 0) (at 0)"
      by (rule ito_real_derivative_glue[OF DERIV_const p[of 0, unfolded ends(3)] zero_less_one])
        (use ends in auto)
    then show ?thesis using 2 by simp
  next
    case 3
    have "(?f has_real_derivative p' t) (at t)"
      by (rule has_field_derivative_transform_within_open[OF p, where S="{0<..<1}"]) (use 3 in auto)
    then show ?thesis using 3 by simp
  next
    case 4
    have "(?f has_real_derivative 0) (at 1)"
      by (rule ito_real_derivative_glue[OF p[of 1, unfolded ends(4)] DERIV_const zero_less_one])
        (use ends in auto)
    then show ?thesis using 4 by simp
  next
    case 5
    have "((\<lambda>_. c) has_real_derivative 0) (at t)" by (rule DERIV_const)
    then have "(?f has_real_derivative 0) (at t)"
      by (rule has_field_derivative_transform_within_open[where S="{1<..}"]) (use 5 in auto)
    then show ?thesis using 5 by simp
  qed
qed

lemma ito_c2_step_has_derivative: "(ito_c2_step has_real_derivative ito_c2_step' t) (at t)"
  unfolding ito_c2_step_def[abs_def] ito_c2_step'_def
  by (rule ito_piecewise_derivative_01[OF ito_c2_step_poly(1)]) simp_all

lemma ito_c2_step'_has_derivative: "(ito_c2_step' has_real_derivative ito_c2_step'' t) (at t)"
  unfolding ito_c2_step'_def[abs_def] ito_c2_step''_def
  by (rule ito_piecewise_derivative_01[OF ito_c2_step_poly(2)]) simp_all

lemma ito_c2_step''_clamp: "ito_c2_step'' t = (\<lambda>u. 60 * u * (1 - u) * (1 - 2 * u)) (max 0 (min 1 t))"
  by (simp add: ito_c2_step''_def max_def min_def)

lemma continuous_on_ito_c2_step'': "continuous_on A ito_c2_step''"
  unfolding ito_c2_step''_clamp[abs_def] by (intro continuous_intros)

lemma ito_c2_step_bounds: "0 \<le> ito_c2_step t" "ito_c2_step t \<le> 1"
proof -
  have a: "0 \<le> t^3 * (10 - 15 * t + 6 * t^2)" if "0 < t" for t :: real
  proof -
    have "10 - 15 * t + 6 * t^2 = 6 * (t - 5/4)^2 + 5/8" by (simp add: power2_eq_square algebra_simps)
    then show ?thesis using that by simp
  qed
  have b: "t^3 * (10 - 15 * t + 6 * t^2) \<le> 1" if "t < 1" for t :: real
  proof -
    have "1 - t^3 * (10 - 15 * t + 6 * t^2) = (1 - t)^3 * (6 * (t + 1/4)^2 + 5/8)"
      by (simp add: power2_eq_square power3_eq_cube algebra_simps)
    moreover have "0 \<le> (1 - t)^3 * (6 * (t + 1/4)^2 + 5/8)" using that by simp
    ultimately show ?thesis by linarith
  qed
  show "0 \<le> ito_c2_step t" "ito_c2_step t \<le> 1" using a b by (simp_all add: ito_c2_step_def)
qed

lemma ito_c2_step_eq_1: "1 \<le> t \<Longrightarrow> ito_c2_step t = 1"
  and ito_c2_step_eq_0: "t \<le> 0 \<Longrightarrow> ito_c2_step t = 0 \<and> ito_c2_step' t = 0 \<and> ito_c2_step'' t = 0"
  by (simp_all add: ito_c2_step_def ito_c2_step'_def ito_c2_step''_def)

subsection \<open>Bump functions and extension\<close>

text \<open>For a compact @{term K} inside an open @{term V} there is a \<open>C\<^sup>2\<close>
  function on all of @{text \<real>} with values in @{text "[0,1]"}, equal to
  @{text 1} on an open neighbourhood @{term W} of @{term K}, and vanishing with
  its derivatives outside a compact @{term C} with @{text "W \<subseteq> C \<subseteq> V"}.\<close>

lemma ito_c2_step_ge_1: "1 \<le> t \<Longrightarrow> ito_c2_step t = 1 \<and> ito_c2_step' t = 0 \<and> ito_c2_step'' t = 0"
  by (simp add: ito_c2_step_def ito_c2_step'_def ito_c2_step''_def)

lemma continuous_on_ito_c2_step'_comp [continuous_intros]:
  "continuous_on A g \<Longrightarrow> continuous_on A (\<lambda>x. ito_c2_step' (g x))"
  by (rule continuous_on_compose2[of UNIV ito_c2_step'])
    (auto intro!: continuous_at_imp_continuous_on DERIV_isCont ito_c2_step'_has_derivative)

lemma continuous_on_ito_c2_step''_comp [continuous_intros]:
  "continuous_on A g \<Longrightarrow> continuous_on A (\<lambda>x. ito_c2_step'' (g x))"
  by (rule continuous_on_compose2[OF continuous_on_ito_c2_step'']) auto

lemma ito_c2_step_chain:
  fixes g g' g'' :: "real \<Rightarrow> real"
  assumes d1: "(g has_real_derivative g' y) (at y)" and d2: "(g' has_real_derivative g'' y) (at y)"
  shows "((\<lambda>y. ito_c2_step (g y)) has_real_derivative ito_c2_step' (g y) * g' y) (at y)"
    and "((\<lambda>y. ito_c2_step' (g y) * g' y) has_real_derivative
      ito_c2_step'' (g y) * (g' y)\<^sup>2 + ito_c2_step' (g y) * g'' y) (at y)"
proof -
  show "((\<lambda>y. ito_c2_step (g y)) has_real_derivative ito_c2_step' (g y) * g' y) (at y)"
    by (rule DERIV_chain2[OF ito_c2_step_has_derivative d1])
  have "((\<lambda>y. ito_c2_step' (g y)) has_real_derivative ito_c2_step'' (g y) * g' y) (at y)"
    by (rule DERIV_chain2[OF ito_c2_step'_has_derivative d1])
  from DERIV_mult[OF this d2]
  show "((\<lambda>y. ito_c2_step' (g y) * g' y) has_real_derivative
      ito_c2_step'' (g y) * (g' y)\<^sup>2 + ito_c2_step' (g y) * g'' y) (at y)"
    by (simp add: power2_eq_square algebra_simps)
qed

lemma ito_c2_bump:
  fixes K V :: "real set"
  assumes V: "open V" and K: "compact K" "K \<subseteq> V"
  obtains \<phi> \<phi>' \<phi>'' W C where "open W" "K \<subseteq> W" "compact C" "W \<subseteq> C" "C \<subseteq> V"
    "ito_c2_on UNIV \<phi> \<phi>' \<phi>''"
    "\<And>x. x \<in> W \<Longrightarrow> \<phi> x = 1 \<and> \<phi>' x = 0 \<and> \<phi>'' x = 0"
    "\<And>x. x \<notin> C \<Longrightarrow> \<phi> x = 0 \<and> \<phi>' x = 0 \<and> \<phi>'' x = 0"
    "\<And>x. 0 \<le> \<phi> x \<and> \<phi> x \<le> 1"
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
  define u where "u x y = (4 * (r x)\<^sup>2 - (y - x)\<^sup>2) / (3 * (r x)\<^sup>2)" for x y :: real
  define u' where "u' x y = - 2 * (y - x) / (3 * (r x)\<^sup>2)" for x y :: real
  define u'' where "u'' x = - 2 / (3 * (r x)\<^sup>2)" for x :: real
  define \<psi> where "\<psi> x y = ito_c2_step (u x y)" for x y
  define \<psi>' where "\<psi>' x y = ito_c2_step' (u x y) * u' x y" for x y
  define \<psi>'' where "\<psi>'' x y = ito_c2_step'' (u x y) * (u' x y)\<^sup>2 + ito_c2_step' (u x y) * u'' x" for x y
  define S where "S y = (\<Sum>x\<in>T. \<psi> x y)" for y
  define S' where "S' y = (\<Sum>x\<in>T. \<psi>' x y)" for y
  define S'' where "S'' y = (\<Sum>x\<in>T. \<psi>'' x y)" for y
  define \<phi> where "\<phi> y = ito_c2_step (S y)" for y
  define \<phi>' where "\<phi>' y = ito_c2_step' (S y) * S' y" for y
  define \<phi>'' where "\<phi>'' y = ito_c2_step'' (S y) * (S' y)\<^sup>2 + ito_c2_step' (S y) * S'' y" for y
  define W where "W = (\<Union>x\<in>T. ball x (r x))"
  define C where "C = (\<Union>x\<in>T. cball x (2 * r x))"
  have rT: "0 < r x" if "x \<in> T" for x using r(1) T(1) that by blast
  have du: "(u x has_real_derivative u' x y) (at y)" "(u' x has_real_derivative u'' x) (at y)"
    if "x \<in> T" for x y
    using rT[OF that] unfolding u_def[abs_def] u'_def[abs_def] u''_def
    by (auto intro!: derivative_eq_intros simp: field_simps power2_eq_square)
  have d\<psi>: "(\<psi> x has_real_derivative \<psi>' x y) (at y)" "(\<psi>' x has_real_derivative \<psi>'' x y) (at y)"
    if "x \<in> T" for x y
    unfolding \<psi>_def[abs_def] \<psi>'_def[abs_def] \<psi>''_def
    by (rule ito_c2_step_chain[where g="u x" and g'="u' x" and g''="\<lambda>_. u'' x", OF du[OF that]])+
  have dS: "(S has_real_derivative S' y) (at y)" "(S' has_real_derivative S'' y) (at y)" for y
    unfolding S_def[abs_def] S'_def[abs_def] S''_def
    by (rule DERIV_sum, rule d\<psi>, assumption)+
  have d\<phi>: "(\<phi> has_real_derivative \<phi>' y) (at y)" "(\<phi>' has_real_derivative \<phi>'' y) (at y)" for y
    unfolding \<phi>_def[abs_def] \<phi>'_def[abs_def] \<phi>''_def
    by (rule ito_c2_step_chain[where g=S and g'=S' and g''=S'', OF dS])+
  have cS: "continuous_on UNIV S" "continuous_on UNIV S'" "continuous_on UNIV S''"
  proof -
    show "continuous_on UNIV S" "continuous_on UNIV S'"
      by (auto intro!: continuous_at_imp_continuous_on DERIV_isCont dS)
    have "continuous_on UNIV (\<psi>'' x)" if "x \<in> T" for x
      unfolding \<psi>''_def[abs_def] u_def u'_def u''_def
      by (intro continuous_intros) (use rT[OF that] in auto)
    then show "continuous_on UNIV S''"
      unfolding S''_def[abs_def] by (intro continuous_on_sum) blast
  qed
  have c\<phi>: "continuous_on UNIV \<phi>''"
    unfolding \<phi>''_def[abs_def] by (intro continuous_intros cS)
  have \<psi>_nn: "0 \<le> \<psi> x y" for x y unfolding \<psi>_def by (rule ito_c2_step_bounds)
  show thesis
  proof (rule that[of W C \<phi> \<phi>' \<phi>''])
    show "open W" unfolding W_def by auto
    show "K \<subseteq> W" unfolding W_def by (rule T(3))
    show "compact C" unfolding C_def using T(2) by (auto intro!: compact_UN)
    show "W \<subseteq> C" unfolding W_def C_def using rT by (force simp: dist_real_def)
    show "C \<subseteq> V"
    proof -
      have "cball x (2 * r x) \<subseteq> cball x (3 * r x)" if "x \<in> T" for x
        using rT[OF that] by (intro subset_cball) simp
      then show ?thesis unfolding C_def using r(2) T(1) by blast
    qed
    show "ito_c2_on UNIV \<phi> \<phi>' \<phi>''" unfolding ito_c2_on_def using d\<phi> c\<phi> by blast
    show "0 \<le> \<phi> x \<and> \<phi> x \<le> 1" for x unfolding \<phi>_def using ito_c2_step_bounds by blast
    show "\<phi> x = 1 \<and> \<phi>' x = 0 \<and> \<phi>'' x = 0" if x: "x \<in> W" for x
    proof -
      obtain z where z: "z \<in> T" "dist z x < r z" using x unfolding W_def by auto
      have "\<bar>x - z\<bar> < \<bar>r z\<bar>" using z rT[OF z(1)] by (simp add: dist_real_def abs_minus_commute)
      then have "(x - z)\<^sup>2 < (r z)\<^sup>2" by (metis abs_le_square_iff not_le)
      then have "1 \<le> u z x" using rT[OF z(1)] by (simp add: u_def field_simps)
      then have "1 \<le> \<psi> z x" unfolding \<psi>_def by (simp add: ito_c2_step_eq_1)
      also have "\<psi> z x \<le> S x" unfolding S_def by (rule member_le_sum[OF z(1) _ T(2)]) (rule \<psi>_nn)
      finally show ?thesis unfolding \<phi>_def \<phi>'_def \<phi>''_def by (simp add: ito_c2_step_ge_1)
    qed
    show "\<phi> x = 0 \<and> \<phi>' x = 0 \<and> \<phi>'' x = 0" if x: "x \<notin> C" for x
    proof -
      have "\<psi> z x = 0" if z: "z \<in> T" for z
      proof -
        have "2 * r z < dist z x" using x z unfolding C_def by auto
        then have "\<bar>2 * r z\<bar> < \<bar>x - z\<bar>" using rT[OF z] by (simp add: dist_real_def abs_minus_commute)
        then have "(2 * r z)\<^sup>2 < (x - z)\<^sup>2" by (metis abs_le_square_iff not_le)
        then have "u z x \<le> 0" using rT[OF z] by (simp add: u_def field_simps power2_eq_square)
        then show ?thesis unfolding \<psi>_def by (simp add: ito_c2_step_eq_0)
      qed
      then have "S x = 0" unfolding S_def by simp
      then show ?thesis unfolding \<phi>_def \<phi>'_def \<phi>''_def by (simp add: ito_c2_step_eq_0)
    qed
  qed
qed

text \<open>Every function that is \<open>C\<^sup>2\<close> on an open set @{term V} agrees, together
  with its first two derivatives, near a compact @{text "K \<subseteq> V"} with a
  compactly supported \<open>C\<^sup>2\<close> function on all of @{text \<real>}.\<close>

theorem ito_c2_extension:
  fixes f f' f'' :: "real \<Rightarrow> real" and K V :: "real set"
  assumes V: "open V" and K: "compact K" "K \<subseteq> V" and f: "ito_c2_on V f f' f''"
  obtains g g' g'' W C where "open W" "K \<subseteq> W" "compact C" "W \<subseteq> C" "C \<subseteq> V"
    "ito_c2_on UNIV g g' g''"
    "\<And>x. x \<in> W \<Longrightarrow> g x = f x \<and> g' x = f' x \<and> g'' x = f'' x"
    "\<And>x. x \<notin> C \<Longrightarrow> g x = 0 \<and> g' x = 0 \<and> g'' x = 0"
proof -
  obtain \<phi> \<phi>' \<phi>'' W C where W: "open W" "K \<subseteq> W" "compact C" "W \<subseteq> C" "C \<subseteq> V"
    and \<phi>: "ito_c2_on UNIV \<phi> \<phi>' \<phi>''"
    and one: "\<And>x. x \<in> W \<Longrightarrow> \<phi> x = 1 \<and> \<phi>' x = 0 \<and> \<phi>'' x = 0"
    and zero: "\<And>x. x \<notin> C \<Longrightarrow> \<phi> x = 0 \<and> \<phi>' x = 0 \<and> \<phi>'' x = 0"
    and "\<And>x. 0 \<le> \<phi> x \<and> \<phi> x \<le> 1"
    by (rule ito_c2_bump[OF V K]) blast
  have d\<phi>: "\<And>y. (\<phi> has_real_derivative \<phi>' y) (at y)" "\<And>y. (\<phi>' has_real_derivative \<phi>'' y) (at y)"
    "continuous_on UNIV \<phi>''"
    using ito_c2_onD[OF \<phi>] by auto
  note df = ito_c2_onD[OF f]
  note c\<phi> = ito_c2_on_continuous_on[OF \<phi>] and cf = ito_c2_on_continuous_on[OF f]
  define g where "g y = (if y \<in> V then \<phi> y * f y else 0)" for y
  define g' where "g' y = (if y \<in> V then \<phi>' y * f y + \<phi> y * f' y else 0)" for y
  define g'' where "g'' y = (if y \<in> V then \<phi>'' y * f y + 2 * (\<phi>' y * f' y) + \<phi> y * f'' y else 0)" for y
  have C: "closed C" using W(3) by (rule compact_imp_closed)
  have out: "g y = 0 \<and> g' y = 0 \<and> g'' y = 0" if "y \<notin> C" for y
    using zero[OF that] by (simp add: g_def g'_def g''_def)
  have dg: "(g has_real_derivative g' y) (at y) \<and> (g' has_real_derivative g'' y) (at y)" for y
  proof (cases "y \<in> V")
    case True
    have p: "((\<lambda>y. \<phi> y * f y) has_real_derivative \<phi>' y * f y + \<phi> y * f' y) (at y)"
      using DERIV_mult[OF d\<phi>(1) df(1)[OF True]] by (simp add: algebra_simps)
    have e: "g' y = \<phi>' y * f y + \<phi> y * f' y" using True by (simp add: g'_def)
    have 1: "(g has_real_derivative g' y) (at y)"
      unfolding e by (rule has_field_derivative_transform_within_open[OF p V True]) (simp add: g_def)
    have "((\<lambda>y. \<phi>' y * f y + \<phi> y * f' y) has_real_derivative g'' y) (at y)"
      using DERIV_add[OF DERIV_mult[OF d\<phi>(2) df(1)[OF True]] DERIV_mult[OF d\<phi>(1) df(2)[OF True]]]
      by (simp add: g''_def True algebra_simps)
    then have 2: "(g' has_real_derivative g'' y) (at y)"
      by (rule has_field_derivative_transform_within_open[OF _ V True]) (simp_all add: g'_def)
    show ?thesis using 1 2 by blast
  next
    case False
    then have y: "y \<in> - C" using W(5) by blast
    have z: "((\<lambda>_. 0) has_real_derivative 0) (at y)" by (rule DERIV_const)
    have "(g has_real_derivative 0) (at y)"
      by (rule has_field_derivative_transform_within_open[OF z open_Compl[OF C] y]) (use out in simp)
    moreover have "(g' has_real_derivative 0) (at y)"
      by (rule has_field_derivative_transform_within_open[OF z open_Compl[OF C] y]) (use out in simp)
    ultimately have "(g has_real_derivative 0) (at y) \<and> (g' has_real_derivative 0) (at y)" ..
    then show ?thesis using out[of y] y by simp
  qed
  have cg: "continuous_on UNIV g''"
  proof -
    have "continuous_on V (\<lambda>y. \<phi>'' y * f y + 2 * (\<phi>' y * f' y) + \<phi> y * f'' y)"
      by (intro continuous_intros continuous_on_subset[OF d\<phi>(3)] continuous_on_subset[OF c\<phi>(1)]
          continuous_on_subset[OF c\<phi>(2)] cf df(3)) auto
    then have "continuous_on V g''" by (rule continuous_on_cong[THEN iffD1, rotated 2]) (simp_all add: g''_def)
    moreover have "continuous_on (- C) g''"
      by (rule continuous_on_cong[THEN iffD1, OF refl _ continuous_on_const[of _ 0]]) (use out in auto)
    ultimately have "continuous_on (V \<union> - C) g''" by (intro continuous_on_open_Un V open_Compl C)
    moreover have "V \<union> - C = UNIV" using W(5) by blast
    ultimately show ?thesis by simp
  qed
  show thesis
  proof (rule that[OF W])
    show "ito_c2_on UNIV g g' g''" unfolding ito_c2_on_def using dg cg by blast
    show "g x = f x \<and> g' x = f' x \<and> g'' x = f'' x" if "x \<in> W" for x
      using one[OF that] that W(4,5) by (auto simp: g_def g'_def g''_def)
  qed (rule out)
qed

corollary ito_c2_extension_bounded:
  assumes g: "ito_c2_on UNIV g g' g''" and C: "compact C"
    and out: "\<And>x. x \<notin> C \<Longrightarrow> g x = 0 \<and> g' x = 0 \<and> g'' x = 0"
  shows "\<exists>B. \<forall>x. \<bar>g x\<bar> \<le> B \<and> \<bar>g' x\<bar> \<le> B \<and> \<bar>g'' x\<bar> \<le> B"
proof -
  have c: "continuous_on C (\<lambda>x. \<bar>g x\<bar> + \<bar>g' x\<bar> + \<bar>g'' x\<bar>)"
  proof -
    note c = ito_c2_on_continuous_on[OF g] ito_c2_onD(3)[OF g]
    have "continuous_on UNIV (\<lambda>x. \<bar>g x\<bar> + \<bar>g' x\<bar> + \<bar>g'' x\<bar>)"
      by (intro continuous_intros c)
    then show ?thesis by (rule continuous_on_subset) simp
  qed
  obtain B where B: "\<And>x. x \<in> C \<Longrightarrow> norm (\<bar>g x\<bar> + \<bar>g' x\<bar> + \<bar>g'' x\<bar>) \<le> B"
    using compact_imp_bounded[OF compact_continuous_image[OF c C]] unfolding bounded_iff by blast
  show ?thesis
  proof (intro exI allI)
    fix x show "\<bar>g x\<bar> \<le> max B 0 \<and> \<bar>g' x\<bar> \<le> max B 0 \<and> \<bar>g'' x\<bar> \<le> max B 0"
      using B[of x] out[of x] by (cases "x \<in> C") auto
  qed
qed

section \<open>The generator of a scalar time-homogeneous SDE\<close>

definition ito_generator ::
  "(real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real" where
  "ito_generator b \<sigma> f' f'' x = b x * f' x + (\<sigma> x)\<^sup>2 * f'' x / 2"

lemma continuous_on_ito_generator [continuous_intros]:
  "continuous_on S b \<Longrightarrow> continuous_on S \<sigma> \<Longrightarrow> continuous_on S f' \<Longrightarrow> continuous_on S f'' \<Longrightarrow>
    continuous_on S (ito_generator b \<sigma> f' f'')"
  unfolding ito_generator_def by (intro continuous_intros) auto

text \<open>The Dynkin process of @{term f} along @{term Y} stopped at @{term \<tau>}, with
  the generator @{term Lf} supplied.\<close>

definition ito_dynkin_process ::
  "(real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> ('v \<Rightarrow> real) \<Rightarrow> ('v \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_dynkin_process Y \<tau> f Lf t w =
    f (Y (ito_stop \<tau> t w) w) - f (Y 0 w) - (LINT s:{0<..ito_stop \<tau> t w}|lborel. Lf (Y s w))"

section \<open>Drift integrals as Stieltjes integrators\<close>

lemma ito_density_cdf:
  fixes k :: "real \<Rightarrow> real"
  assumes T: "0 \<le> T" and k: "continuous_on {0..T} k" and nn: "\<And>u. u \<in> {0..T} \<Longrightarrow> 0 \<le> k u"
  defines "\<mu> \<equiv> density lborel (\<lambda>u. ennreal (indicat_real {0..T} u * k u))"
  shows "finite_borel_measure \<mu>" "interval_measure (cdf \<mu>) = \<mu>"
    and "mono (cdf \<mu>)" "continuous_on UNIV (cdf \<mu>)"
    and "\<And>a b. 0 \<le> a \<Longrightarrow> a \<le> b \<Longrightarrow> b \<le> T \<Longrightarrow> cdf \<mu> b - cdf \<mu> a = (LINT u:{a<..b}|lborel. k u)"
    and "\<And>g a b. continuous_on {0..T} g \<Longrightarrow> 0 \<le> a \<Longrightarrow> a \<le> b \<Longrightarrow> b \<le> T \<Longrightarrow>
      (LINT x:{a<..b}|\<mu>. g x) = (LINT x:{a<..b}|lborel. g x * k x)"
proof -
  let ?kk = "\<lambda>u. indicat_real {0..T} u * k u"
  have kkm [measurable]: "?kk \<in> borel_measurable borel"
    using borel_measurable_continuous_on_indicator[OF _ k] by simp
  have kk0: "\<And>u. 0 \<le> ?kk u" using nn by (auto simp: indicator_def)
  obtain B where B: "\<And>u. u \<in> {0..T} \<Longrightarrow> norm (k u) \<le> B"
    by (rule continuous_on_compact_bound[OF compact_Icc k]) blast
  have B': "\<And>u. u \<in> {0..T} \<Longrightarrow> k u \<le> B" using B by (fastforce simp: real_norm_def)
  have fin: "emeasure \<mu> UNIV < \<infinity>"
  proof -
    have "emeasure \<mu> UNIV = (\<integral>\<^sup>+u. ennreal (?kk u) \<partial>lborel)"
      by (simp add: \<mu>_def emeasure_density)
    also have "\<dots> \<le> (\<integral>\<^sup>+u. ennreal B * indicator {0..T} u \<partial>lborel)"
      by (intro nn_integral_mono) (use B' in \<open>auto simp: indicator_def intro!: ennreal_leI\<close>)
    also have "\<dots> < \<infinity>" proof -
      have "emeasure lborel {0..T} < \<infinity>" using T by (simp add: emeasure_lborel_Icc)
      then show ?thesis by (simp add: nn_integral_cmult_indicator ennreal_mult_less_top)
    qed
    finally show ?thesis .
  qed
  have fm: "finite_borel_measure \<mu>"
    by (intro finite_borel_measure.intro finite_borel_measure_axioms.intro finite_measureI) (use fin in \<open>simp_all add: \<mu>_def\<close>)
  then interpret M: finite_borel_measure \<mu> .
  show "finite_borel_measure \<mu>" by (rule fm)
  show mono: "mono (cdf \<mu>)" by (rule monoI) (rule M.cdf_nondecreasing)
  have iM: "finite_borel_measure (interval_measure (cdf \<mu>))"
    by (rule finite_borel_measure_interval_measure[OF M.cdf_nondecreasing M.cdf_is_right_cont M.cdf_lim_at_bot M.cdf_lim_at_top measure_nonneg])
  show "interval_measure (cdf \<mu>) = \<mu>"
    by (rule cdf_unique'[OF iM fm]) (rule cdf_interval_measure[OF M.cdf_nondecreasing M.cdf_is_right_cont M.cdf_lim_at_bot])
  show "continuous_on UNIV (cdf \<mu>)"
  proof (intro continuous_at_imp_continuous_on ballI)
    fix x :: real
    have "measure \<mu> {x} = 0"
    proof -
      have "emeasure \<mu> {x} = 0"
        by (simp add: \<mu>_def emeasure_density nn_integral_0_iff_AE) 
      then show ?thesis by (simp add: measure_def)
    qed
    then show "isCont (cdf \<mu>) x" by (simp add: M.isCont_cdf)
  qed
  have gint: "(LINT x:{a<..b}|\<mu>. g x) = (LINT x:{a<..b}|lborel. g x * k x)"
    if g: "continuous_on {0..T} g" and ab: "0 \<le> a" "a \<le> b" "b \<le> T" for g a b
  proof -
    have sub: "{a<..b} \<subseteq> {0..T}" using ab by auto
    have gm [measurable]: "(\<lambda>x. indicat_real {a<..b} x * g x) \<in> borel_measurable borel"
      using borel_measurable_continuous_on_indicator[OF _ continuous_on_subset[OF g sub]] by simp
    have "(LINT x:{a<..b}|\<mu>. g x) = (LINT x|\<mu>. indicat_real {a<..b} x * g x)"
      by (simp add: set_lebesgue_integral_def)
    also have "\<dots> = (LINT x|lborel. ?kk x * (indicat_real {a<..b} x * g x))"
      unfolding \<mu>_def by (rule integral_real_density) (use kk0 in \<open>auto intro!: AE_I2\<close>)
    also have "\<dots> = (LINT x:{a<..b}|lborel. g x * k x)"
      unfolding set_lebesgue_integral_def using sub
      by (intro Bochner_Integration.integral_cong) (auto simp: indicator_def)
    finally show ?thesis .
  qed
  show "\<And>g a b. continuous_on {0..T} g \<Longrightarrow> 0 \<le> a \<Longrightarrow> a \<le> b \<Longrightarrow> b \<le> T \<Longrightarrow>
      (LINT x:{a<..b}|\<mu>. g x) = (LINT x:{a<..b}|lborel. g x * k x)" by (rule gint)
  fix a b :: real assume ab: "0 \<le> a" "a \<le> b" "b \<le> T"
  have "cdf \<mu> b - cdf \<mu> a = measure \<mu> {a<..b}"
  proof (cases "a = b")
    case True then show ?thesis by simp
  next
    case False then show ?thesis using ab by (intro M.cdf_diff_eq) simp
  qed
  also have "\<dots> = (LINT x:{a<..b}|\<mu>. 1)"
    by (simp add: set_lebesgue_integral_def)
  also have "\<dots> = (LINT x:{a<..b}|lborel. 1 * k x)"
    by (rule gint[OF continuous_on_const ab])
  finally show "cdf \<mu> b - cdf \<mu> a = (LINT u:{a<..b}|lborel. k u)" by simp
qed

lemma ito_drift_stieltjes:
  fixes h g :: "real \<Rightarrow> real"
  assumes T: "0 \<le> T" and h: "continuous_on {0..T} h" and g: "continuous_on {0..T} g"
  defines "v \<equiv> \<lambda>s. LINT u:{0<..s}|lborel. h u"
  shows "continuous_on {0..T} v" "ito_bounded_variation v T"
    and "\<And>t. t \<in> {0..T} \<Longrightarrow> signed_stieltjes_integral T g v t = (LINT s:{0<..t}|lborel. g s * h s)"
proof -
  let ?hp = "\<lambda>u. max 0 (h u)" and ?hq = "\<lambda>u. max 0 (- h u)"
  let ?\<mu>p = "density lborel (\<lambda>u. ennreal (indicat_real {0..T} u * ?hp u))"
  let ?\<mu>q = "density lborel (\<lambda>u. ennreal (indicat_real {0..T} u * ?hq u))"
  have cp: "continuous_on {0..T} ?hp" and cq: "continuous_on {0..T} ?hq"
    by (intro continuous_intros h)+
  have nnp: "\<And>u. u \<in> {0..T} \<Longrightarrow> 0 \<le> ?hp u" and nnq: "\<And>u. u \<in> {0..T} \<Longrightarrow> 0 \<le> ?hq u" by simp_all
  note P = ito_density_cdf[OF T cp nnp, simplified] and Q = ito_density_cdf[OF T cq nnq, simplified]
  let ?p = "cdf ?\<mu>p" and ?q = "cdf ?\<mu>q"
  have hsplit: "\<And>u. h u = ?hp u - ?hq u" by (simp add: max_def)
  have intg: "set_integrable lborel {a<..b} f" if "continuous_on {0..T} f" "0 \<le> a" "b \<le> T" for a b :: real and f :: "real \<Rightarrow> real"
  proof -
    have "continuous_on {a..b} f" using that by (auto intro: continuous_on_subset)
    then show ?thesis
      by (rule set_integrable_subset[OF borel_integrable_atLeastAtMost']) auto
  qed
  have inc: "v b - v a = (LINT u:{a<..b}|lborel. h u)" if ab: "0 \<le> a" "a \<le> b" "b \<le> T" for a b
  proof -
    have "{0<..b} = {0<..a} \<union> {a<..b}" using ab by auto
    then have "v b = v a + (LINT u:{a<..b}|lborel. h u)"
      unfolding v_def using ab
      by (simp only:, intro set_integral_Un) (auto intro: intg[OF h])
    then show ?thesis by simp
  qed
  have dec1: "v b - v a = (?p b - ?p a) - (?q b - ?q a)" if ab: "0 \<le> a" "a \<le> b" "b \<le> T" for a b
  proof -
    have ip: "set_integrable lborel {a<..b} ?hp" and iq: "set_integrable lborel {a<..b} ?hq"
      using intg[OF cp ab(1) ab(3)] intg[OF cq ab(1) ab(3)] by blast+
    have "(LINT u:{a<..b}|lborel. h u) = (LINT u:{a<..b}|lborel. ?hp u) - (LINT u:{a<..b}|lborel. ?hq u)"
      using set_integral_diff(2)[OF ip iq]
      by (simp add: set_lebesgue_integral_def indicator_def max_def)
        (smt (verit, best) Bochner_Integration.integral_cong max_def)
    then show ?thesis using inc[OF ab] P(5)[OF ab] Q(5)[OF ab] by simp
  qed
  have dec: "v b - v a = (?p b - ?p a) - (?q b - ?q a)" if a: "a \<in> {0..T}" and b: "b \<in> {0..T}" for a b
    using dec1[of a b] dec1[of b a] a b by (cases "a \<le> b") auto
  have v0: "v 0 = 0" by (simp add: v_def set_lebesgue_integral_def)
  have vcont: "continuous_on {0..T} v"
  proof -
    have "continuous_on {0..T} (\<lambda>s. ?p s - ?q s + (v 0 - (?p 0 - ?q 0)))"
      by (intro continuous_intros continuous_on_subset[OF P(4)] continuous_on_subset[OF Q(4)]) auto
    then show ?thesis
      by (rule continuous_on_cong[THEN iffD1, rotated 2]) (use dec[of 0] T in \<open>auto simp: algebra_simps\<close>)
  qed
  show "continuous_on {0..T} v" by (rule vcont)
  have bv: "ito_bounded_variation v T"
    unfolding ito_bounded_variation_def
  proof (rule bdd_aboveI[where M = "(?p T - ?p 0) + (?q T - ?q 0)"])
    fix x assume "x \<in> ito_variation_sums v 0 T"
    then obtain N r where r: "mono_on {..N} r" "0 \<le> r 0" "r N \<le> T"
      and x: "x = (\<Sum>k<N. \<bar>v (r (Suc k)) - v (r k)\<bar>)" unfolding ito_variation_sums_def by auto
    have rk: "r k \<in> {0..T}" if "k \<le> N" for k
    proof -
      have "r 0 \<le> r k" "r k \<le> r N" using r(1) that by (auto simp: mono_on_def)
      then show ?thesis using r by auto
    qed
    have step: "\<bar>v (r (Suc k)) - v (r k)\<bar> \<le> (?p (r (Suc k)) - ?p (r k)) + (?q (r (Suc k)) - ?q (r k))"
      if k: "k < N" for k
    proof -
      have le: "r k \<le> r (Suc k)" using r(1) k by (auto simp: mono_on_def)
      have "?p (r k) \<le> ?p (r (Suc k))" "?q (r k) \<le> ?q (r (Suc k))"
        using le P(3) Q(3) by (auto simp: mono_def)
      then show ?thesis using dec[OF rk rk, of "Suc k" k] k by (auto simp: abs_le_iff algebra_simps)
    qed
    have "x \<le> (\<Sum>k<N. (?p (r (Suc k)) - ?p (r k)) + (?q (r (Suc k)) - ?q (r k)))"
      unfolding x by (intro sum_mono step) simp
    also have "\<dots> = (?p (r N) - ?p (r 0)) + (?q (r N) - ?q (r 0))"
      by (simp only: sum.distrib sum_lessThan_telescope[of "\<lambda>k. ?p (r k)"] sum_lessThan_telescope[of "\<lambda>k. ?q (r k)"])
    also have "\<dots> \<le> (?p T - ?p 0) + (?q T - ?q 0)"
      using r P(3) Q(3) by (auto simp: mono_def intro!: add_mono diff_mono)
    finally show "x \<le> (?p T - ?p 0) + (?q T - ?q 0)" .
  qed
  show "ito_bounded_variation v T" by (rule bv)
  fix t assume t: "t \<in> {0..T}"
  have "signed_stieltjes_integral T g v t - signed_stieltjes_integral T g v 0 =
      (LINT x:{0<..t}|interval_measure ?p. g x) - (LINT x:{0<..t}|interval_measure ?q. g x)"
    by (rule signed_stieltjes_integral_increment[OF T g P(3) P(4) Q(3) Q(4) dec]) (use t in auto)
  then show "signed_stieltjes_integral T g v t = (LINT s:{0<..t}|lborel. g s * h s)"
  proof -
    assume e: "signed_stieltjes_integral T g v t - signed_stieltjes_integral T g v 0 =
      (LINT x:{0<..t}|interval_measure ?p. g x) - (LINT x:{0<..t}|interval_measure ?q. g x)"
    have t0: "0 \<le> t" "t \<le> T" using t by auto
    have cgp: "continuous_on {0..T} (\<lambda>x. g x * ?hp x)" and cgq: "continuous_on {0..T} (\<lambda>x. g x * ?hq x)"
      by (intro continuous_intros g h)+
    have ip: "set_integrable lborel {0<..t} (\<lambda>x. g x * ?hp x)" and iq: "set_integrable lborel {0<..t} (\<lambda>x. g x * ?hq x)"
      using intg[OF cgp order_refl t0(2)] intg[OF cgq order_refl t0(2)] by blast+
    have "(LINT x:{0<..t}|lborel. g x * h x) =
        (LINT x:{0<..t}|lborel. g x * ?hp x) - (LINT x:{0<..t}|lborel. g x * ?hq x)"
    proof -
      have eqf: "\<And>x. g x * h x = g x * ?hp x - g x * ?hq x" by (auto simp: max_def algebra_simps)
      have "(LINT x:{0<..t}|lborel. g x * h x) = (LINT x:{0<..t}|lborel. g x * ?hp x - g x * ?hq x)"
        by (rule arg_cong[where f="\<lambda>F. set_lebesgue_integral lborel {0<..t} F"]) (rule ext, rule eqf)
      then show ?thesis using set_integral_diff(2)[OF ip iq] by simp
    qed
    then show ?thesis
      using e P(2) Q(2) P(6)[OF g order_refl t0] Q(6)[OF g order_refl t0] signed_stieltjes_integral_zero(2)[OF T]
      by simp
  qed
qed

context filtered_probability_space
begin

text \<open>An adapted process is a martingale as soon as, for each horizon, it agrees
  almost surely at every time up to the horizon with some martingale.\<close>

lemma martingale_from_horizon_versions:
  fixes D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes ad: "adapted F D borel"
    and ver: "\<And>T. 0 \<le> T \<Longrightarrow> \<exists>S. martingale M F 0 S \<and> (\<forall>t\<in>{0..T}. AE w in M. D t w = S t w)"
  shows "martingale M F 0 D"
proof -
  have m: "D t \<in> borel_measurable M" if "0 \<le> t" for t
    by (rule measurable_F_imp_M[OF adaptedD[OF ad that]])
  have i: "integrable M (D t)" if t: "0 \<le> t" for t
  proof -
    obtain S where S: "martingale M F 0 S" "\<And>u. u \<in> {0..t} \<Longrightarrow> AE w in M. D u w = S u w"
      using ver[OF t] by blast
    interpret S: martingale M F 0 S by (rule S(1))
    have "t \<in> {0..t}" using t by simp
    then have "AE w in M. S t w = D t w" using S(2)[of t] by (auto elim: eventually_mono)
    then show ?thesis by (rule integrable_cong_AE_imp[OF S.integrable[OF t] m[OF t]])
  qed
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF ad] i])
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    obtain S where S: "martingale M F 0 S" "\<And>u. u \<in> {0..t} \<Longrightarrow> AE w in M. D u w = S u w"
      using ver[OF t] by blast
    interpret S: martingale M F 0 S by (rule S(1))
    have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
    have e: "set_lebesgue_integral M B (D r) = set_lebesgue_integral M B (S r)" if r: "r \<in> {0..t}" for r
      using S(2)[OF r] BM r
      by (intro set_lebesgue_integral_cong_AE[OF _ m S.random_variable]) auto
    show "set_lebesgue_integral M B (D s) = set_lebesgue_integral M B (D t)"
      using e[of s] e[of t] s st S.set_integral_eq[OF B s st] by simp
  qed
qed

end

lemma ito_continuous_set_integrable:
  fixes f :: "real \<Rightarrow> 'b::{banach, second_countable_topology}"
  assumes "continuous_on {0..T} f" "0 \<le> a" "b \<le> T"
  shows "set_integrable lborel {a<..b} f"
proof -
  have "continuous_on {a..b} f" using assms by (auto intro: continuous_on_subset)
  then show ?thesis
    by (rule set_integrable_subset[OF borel_integrable_atLeastAtMost']) auto
qed

context filtered_probability_space
begin

lemma adapted_ito_augment_null:
  assumes null: "\<And>t. null_sets M \<subseteq> sets (F t)" and Y: "adapted (ito_augment M F) Y borel"
  shows "adapted F Y borel"
  unfolding adapted_def adapted_on_def
proof (intro ballI)
  fix t :: real assume t: "t \<in> {0..}"
  have sub: "subalgebra (F t) (ito_augment M F t)"
    unfolding subalgebra_def sets_ito_augment
    using null[of t] sets.sigma_sets_subset[of "sets (F t) \<union> null_sets M" "F t"] by (simp add: space_F)
  show "Y t \<in> borel_measurable (F t)"
    by (rule measurable_from_subalg[OF sub adaptedD[OF Y]]) (use t in simp)
qed

end

context relative_brownian_motion
begin

lemma ito_formula_strong_solution:
  fixes b' \<sigma>' g g' g'' :: "real \<Rightarrow> real" and \<xi> :: "'a \<Rightarrow> real" and Z :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes null: "\<And>t. null_sets M \<subseteq> sets (F t)"
    and T: "0 \<le> T" and Z: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z"
    and cb: "continuous_on UNIV b'" "continuous_on UNIV \<sigma>'"
    and g: "ito_c2_on UNIV g g' g''" and B: "\<And>x. \<bar>g' x\<bar> \<le> B"
  obtains S where "martingale M F 0 S" "progressive_process M F 0 S" "S 0 = 0"
    "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
    "AE w in M. \<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) -
      (LINT s:{0<..t}|lborel. ito_generator b' \<sigma>' g' g'' (Z s w)) = S t w"
proof -
  interpret H: brownian_horizon W F T by unfold_locales (rule T)
  obtain P J0 where \<xi>: "\<xi> \<in> borel_measurable (F 0)" and ad: "adapted_on {0..T} F Z borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
    and wit: "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>_. \<sigma>') Z P J0"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' (Z s w)) + J0 t w"
    using Z unfolding ito_strong_solution_on_def by blast
  note W = H.energy.ito_sde_integral_witnessD[OF wit]
  have P: "predictable_process M F 0 P" using wit unfolding ito_sde_integral_witness_def by blast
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
  \<comment> \<open>The drift along the continuous version\<close>
  define V where "V s w = (LINT u:{0<..s}|lborel. b' (Z1 u w))" for s w
  have Bad: "adapted F (\<lambda>s w. b' (Z1 s w)) borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume t: "t \<in> {0..}"
    show "(\<lambda>w. b' (Z1 t w)) \<in> borel_measurable (F t)"
      by (rule measurable_compose[OF adaptedD[OF Z1_ad] borel_measurable_continuous_onI[OF cb(1)]]) (use t in simp)
  qed
  have Bpred: "predictable_process M F 0 (\<lambda>s w. b' (Z1 s w))"
    by (rule continuous_adapted_predictable[OF Bad])
      (intro continuous_on_compose2[OF cb(1) Z1(2)] subset_UNIV)
  have Vad: "adapted_on {0..T} F V borel"
  proof -
    have "adapted F (ito_drift_prefix T (\<lambda>s w. b' (Z1 s w))) borel" by (rule ito_predictable_drift_adapted[OF T Bpred])
    show ?thesis unfolding adapted_on_def
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      then have "V t = ito_drift_prefix T (\<lambda>s w. b' (Z1 s w)) t"
        by (intro ext) (simp add: V_def ito_drift_prefix_def min_absorb1)
      then show "V t \<in> borel_measurable (F t)" using adaptedD[OF \<open>adapted F (ito_drift_prefix T (\<lambda>s w. b' (Z1 s w))) borel\<close>, of t] t by simp
    qed
  qed
  have Vpaths: "continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T" for w
  proof -
    have h: "continuous_on {0..T} (\<lambda>u. b' (Z1 u w))"
      by (rule continuous_on_subset[OF continuous_on_compose2[OF cb(1) Z1(2)[of w]]]) auto
    have g0: "continuous_on {0..T} (\<lambda>_::real. 0::real)" by simp
    show ?thesis
      using ito_drift_stieltjes(1,2)[OF T h g0] unfolding V_def by blast
  qed
  \<comment> \<open>The driver and the Itô formula\<close>
  obtain J K where J0: "J 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
    and Jprog: "progressive_process M F 0 J"
    and Jrep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> H.energy.ito_integral_at (case_prod P) t"
    and JD: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. ito_bracket.ito_path_energy M (\<lambda>t _. t) P (min t T) w < top \<and>
      K t w = enn2real (ito_bracket.ito_path_energy M (\<lambda>t _. t) P (min t T) w)"
    by (rule H.energy.ito_integral_process_bracket_exists[OF P W(2)]) blast
  interpret D: ito_driver M F J K by (rule JD)
  have Jwit: "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>_. \<sigma>') Z P J"
    unfolding ito_sde_integral_witness_def
    using P W(1,2) J0 Jprog D.X_continuous Jrep by blast
  have JJ0: "AE w in M. \<forall>t\<in>{0..T}. J0 t w = J t w"
    by (rule H.energy.ito_sde_integral_witness_unique[OF wit Jwit]) simp
  define Y where "Y s w = \<xi> w + V s w + J s w" for s w
  have ZY: "AE w in M. \<forall>t\<in>{0..T}. Z t w = Y t w \<and> Z1 t w = Z t w"
    using eq JJ0 Z1(3)
  proof eventually_elim
    fix w assume e: "\<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' (Z s w)) + J0 t w"
      and jj: "\<forall>t\<in>{0..T}. J0 t w = J t w" and z1: "\<forall>t. Z1 t w = Z (min t T) w"
    have z1': "Z1 t w = Z t w" if "t \<in> {0..T}" for t using z1 that by (simp add: min_absorb1)
    have V: "V t w = (LINT s:{0<..t}|lborel. b' (Z s w))" if t: "t \<in> {0..T}" for t
      unfolding V_def using z1' t by (intro set_lebesgue_integral_cong) auto
    show "\<forall>t\<in>{0..T}. Z t w = Y t w \<and> Z1 t w = Z t w"
      using e jj z1' V unfolding Y_def by auto
  qed
  have dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>_ x. g x) s has_real_derivative g' x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>_. g') s has_real_derivative g'' x) (at x)"
    using ito_c2_onD(1,2)[OF g] by simp_all
  have dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. (\<lambda>_ x. g x) u x) has_real_derivative (\<lambda>_ _. 0::real) s x) (at s)"
    by simp
  have ct: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ _. 0::real))" by simp
  have cx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ x. g' x))"
    unfolding case_prod_unfold
    by (intro continuous_on_compose2[OF ito_c2_on_continuous_on(2)[OF g] continuous_on_snd]) auto
  have cxx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod (\<lambda>_ x. g'' x))"
    unfolding case_prod_unfold
    by (intro continuous_on_compose2[OF ito_c2_onD(3)[OF g] continuous_on_snd]) auto
  have bound: "\<exists>B'\<ge>0. AE w in M. \<forall>s\<in>{0..T}. \<bar>(\<lambda>_ x. g' x) s (Y s w)\<bar> \<le> B'"
    by (rule exI[of _ "max B 0"], intro conjI AE_I2 ballI) (auto simp: le_max_iff_disj intro: B)
  have Vae: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
    using Vpaths by (intro AE_I2) blast
  obtain P2 I where P2: "predictable_process M F 0 P2" "AE w in M. \<forall>s\<in>{0..T}. P2 s w = g' (\<xi> w + V s w + J s w)"
    and L2: "(\<lambda>z. case_prod P2 z * case_prod P z) \<in> ito_L2_space H.energy.bracket_energy"
    and Ip: "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
      "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    and Irep0: "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at M F J K (case_prod P2) t"
    and Irep: "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> H.energy.ito_integral_at (\<lambda>z. case_prod P2 z * case_prod P z) t"
    and formula: "AE w in M. \<forall>t\<in>{0..T}. g (\<xi> w + V t w + J t w) - g (\<xi> w + V 0 w + J 0 w) =
        (LINT s:{0<..t}|lborel. 0) + signed_stieltjes_integral T (\<lambda>s. g' (\<xi> w + V s w + J s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|H.energy.bracket_kernel w. g'' (\<xi> w + V s w + J s w) * (P s w)^2) / 2"
    by (rule H.energy.scalar_ito_formula_finite_associate[where f="\<lambda>_ x. g x" and ft="\<lambda>_ _. 0" and fx="\<lambda>_. g'"
          and fxx="\<lambda>_. g''" and y=\<xi> and V=V and J=J and H=P, OF P W(2) JD Jrep clock \<xi> Vad Vae dt dx dxx ct cx cxx
          bound[unfolded Y_def]]) (blast+)
  interpret Ip: progressive_process M F 0 I by (rule Ip(1))
  have Iad: "adapted F I borel"
    unfolding adapted_def adapted_on_def by (intro ballI) (rule Ip.adapted, simp)
  have Imart: "martingale M F 0 I"
    by (rule H.energy.ito_integral_process_martingale(1)[OF L2 Iad Ip(3) Irep])
  have bg: "AE w in M. w \<in> driver.bracket_good" using driver.bracket_good_properties by blast
  have final: "AE w in M. \<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) -
      (LINT s:{0<..t}|lborel. ito_generator b' \<sigma>' g' g'' (Z s w)) = I t w"
    using formula ZY W(1) Vae D.X_continuous cont bg
  proof eventually_elim
    fix w
    assume fw: "\<forall>t\<in>{0..T}. g (\<xi> w + V t w + J t w) - g (\<xi> w + V 0 w + J 0 w) =
        (LINT s:{0<..t}|lborel. 0) + signed_stieltjes_integral T (\<lambda>s. g' (\<xi> w + V s w + J s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|H.energy.bracket_kernel w. g'' (\<xi> w + V s w + J s w) * (P s w)^2) / 2"
      and zy: "\<forall>t\<in>{0..T}. Z t w = Y t w \<and> Z1 t w = Z t w"
      and pw: "\<forall>s\<in>{0..T}. P s w = (\<lambda>_. \<sigma>') s (Z s w)"
      and vw: "continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
      and jc: "continuous_on {0..} (\<lambda>s. J s w)"
      and zc: "continuous_on {0..T} (\<lambda>t. Z t w)"
      and kg: "w \<in> driver.bracket_good"
    have cJ: "continuous_on {0..T} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF jc]) auto
    have cY: "continuous_on {0..T} (\<lambda>s. \<xi> w + V s w + J s w)" using vw cJ by (intro continuous_intros) auto
    have cg1: "continuous_on {0..T} (\<lambda>s. g' (\<xi> w + V s w + J s w))"
      by (rule continuous_on_compose2[OF ito_c2_on_continuous_on(2)[OF g] cY]) simp
    have cZ1: "continuous_on {0..T} (\<lambda>u. b' (Z1 u w))"
      by (rule continuous_on_subset[OF continuous_on_compose2[OF cb(1) Z1(2)[of w]]]) auto
    have cgZ: "continuous_on {0..T} (\<lambda>s. g' (Z s w))"
      by (rule continuous_on_compose2[OF ito_c2_on_continuous_on(2)[OF g] zc]) simp
    have cg2Z: "continuous_on {0..T} (\<lambda>s. g'' (Z s w))"
      by (rule continuous_on_compose2[OF ito_c2_onD(3)[OF g] zc]) simp
    have cbZ: "continuous_on {0..T} (\<lambda>s. b' (Z s w))" by (rule continuous_on_compose2[OF cb(1) zc]) simp
    have csZ: "continuous_on {0..T} (\<lambda>s. \<sigma>' (Z s w))" by (rule continuous_on_compose2[OF cb(2) zc]) simp
    have cZ: "continuous_on {0..T} (\<lambda>s. g' (Z s w) * b' (Z s w))" "continuous_on {0..T} (\<lambda>s. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2)"
      by (intro continuous_intros cgZ cg2Z cbZ csZ)+
    show "\<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ito_generator b' \<sigma>' g' g'' (Z s w)) = I t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      then have sub: "{0<..t} \<subseteq> {0..T}" by auto
      have Zt: "Z t w = \<xi> w + V t w + J t w" using zy t unfolding Y_def by simp
      have V0: "V 0 w = 0" by (simp add: V_def set_lebesgue_integral_def)
      have st: "signed_stieltjes_integral T (\<lambda>s. g' (\<xi> w + V s w + J s w)) (\<lambda>s. V s w) t =
          (LINT s:{0<..t}|lborel. g' (\<xi> w + V s w + J s w) * b' (Z1 s w))"
        using ito_drift_stieltjes(3)[OF T cZ1 cg1 t] by (simp add: V_def)
      have st2: "(LINT s:{0<..t}|lborel. g' (\<xi> w + V s w + J s w) * b' (Z1 s w)) = (LINT s:{0<..t}|lborel. g' (Z s w) * b' (Z s w))"
        by (rule set_lebesgue_integral_cong) (use sub zy in \<open>auto simp: Y_def\<close>)
      have br: "(LINT s:{0<..t}|H.energy.bracket_kernel w. g'' (\<xi> w + V s w + J s w) * (P s w)^2) =
          (LINT s:{0<..t}|lborel. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2)"
      proof -
        have "(LINT s:{0<..t}|H.energy.bracket_kernel w. g'' (\<xi> w + V s w + J s w) * (P s w)^2) =
            (LINT s:{0<..t}|density lborel (indicator {0<..T}). g'' (\<xi> w + V s w + J s w) * (P s w)^2)"
          by (simp add: H.brownian_path_kernel[OF kg])
        also have "\<dots> = (LINT s:{0<..t}|lborel. g'' (\<xi> w + V s w + J s w) * (P s w)^2)"
          by (rule set_lebesgue_integral_density_indicator_superset) (use t in auto)
        also have "\<dots> = (LINT s:{0<..t}|lborel. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2)"
          by (rule set_lebesgue_integral_cong) (use sub zy pw in \<open>auto simp: Y_def\<close>)
        finally show ?thesis .
      qed
      have gen: "(LINT s:{0<..t}|lborel. ito_generator b' \<sigma>' g' g'' (Z s w)) =
          (LINT s:{0<..t}|lborel. g' (Z s w) * b' (Z s w)) + (LINT s:{0<..t}|lborel. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2) / 2"
      proof -
        have i1: "set_integrable lborel {0<..t} (\<lambda>s. g' (Z s w) * b' (Z s w))"
          by (rule ito_continuous_set_integrable[OF cZ(1)]) (use t in auto)
        have i2: "set_integrable lborel {0<..t} (\<lambda>s. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2)"
          by (rule ito_continuous_set_integrable[OF cZ(2)]) (use t in auto)
        have i3: "set_integrable lborel {0<..t} (\<lambda>s. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2 / 2)"
          by (rule set_integrable_divide) (use i2 in blast)
        have "(LINT s:{0<..t}|lborel. ito_generator b' \<sigma>' g' g'' (Z s w)) =
            (LINT s:{0<..t}|lborel. g' (Z s w) * b' (Z s w) + g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2 / 2)"
          by (rule arg_cong[where f="\<lambda>F. set_lebesgue_integral lborel {0<..t} F"])
            (rule ext, simp add: ito_generator_def algebra_simps)
        also have "\<dots> = (LINT s:{0<..t}|lborel. g' (Z s w) * b' (Z s w)) +
            (LINT s:{0<..t}|lborel. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2 / 2)"
          by (rule set_integral_add(2)[OF i1 i3])
        also have "(LINT s:{0<..t}|lborel. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2 / 2) =
            (LINT s:{0<..t}|lborel. g'' (Z s w) * (\<sigma>' (Z s w))\<^sup>2) / 2"
          by (rule set_integral_divide_zero)
        finally show ?thesis .
      qed
      show "g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ito_generator b' \<sigma>' g' g'' (Z s w)) = I t w"
        using fw[rule_format, OF t] st st2 br gen Zt V0 J0(1) by (simp add: Y_def)
    qed
  qed
  show thesis by (rule that[OF Imart Ip(1) Ip(2) Ip(4) final])
qed

end


section \<open>Solutions of locally Lipschitz SDEs\<close>

text \<open>The pathwise properties of the solutions constructed by
  @{thm [source] relative_brownian_motion.ito_lsde_exists}, on the augmented
  filtration. The start @{term \<xi>} may be random.

  The pathwise part does not depend on the equation or on the dimension: it is the locale
  @{text ito_lsde_paths}, over any Euclidean state space. The scalar solutions
  (@{text ito_lsde_process}) and the vector ones (@{text ito_lsde_process_md}, in
  @{text Ito_Dynkin_Vector}) are instances. Dynkin's supermartingale and Ville's inequality
  are proved there from the martingale property of the Dynkin processes, for any continuous
  generator.\<close>

locale ito_lsde_paths = relative_brownian_motion W F
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure" +
  fixes G :: "'v::euclidean_space set" and \<xi> :: "'a \<Rightarrow> 'v"
    and Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and \<zeta> :: "'a \<Rightarrow> ennreal"
  assumes open_G: "open G"
    and progressive: "progressive_process M (ito_augment M F) 0 Y"
    and initial: "\<And>w. Y 0 w = \<xi> w" and initial_G: "\<And>w. \<xi> w \<in> G"
    and paths: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    and exit_before: "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    and lifetime: "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"

locale ito_lsde_process = relative_brownian_motion W F
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure" +
  fixes G :: "real set" and b \<sigma> :: "real \<Rightarrow> real" and \<xi> :: "'a \<Rightarrow> real"
    and Y :: "real \<Rightarrow> 'a \<Rightarrow> real" and \<zeta> :: "'a \<Rightarrow> ennreal"
  assumes open_G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and solution: "ito_lsde_solution M (ito_augment M F) X G \<xi> b \<sigma> Y \<zeta>"
    and progressive: "progressive_process M (ito_augment M F) 0 Y"
    and initial: "\<And>w. Y 0 w = \<xi> w" and initial_G: "\<And>w. \<xi> w \<in> G"
    and paths: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    and exit_before: "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    and lifetime: "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"

sublocale ito_lsde_process \<subseteq> paths?: ito_lsde_paths W F G \<xi> Y \<zeta>
  by (intro ito_lsde_paths.intro ito_lsde_paths_axioms.intro relative_brownian_motion_axioms
      open_G progressive initial initial_G paths exit_before lifetime)

context relative_brownian_motion
begin

lemma ito_lsde_process_exists:
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    and K: "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  obtains Y \<zeta> where "ito_lsde_process W F G b \<sigma> \<xi> Y \<zeta>"
    "ito_stopping_time M (ito_augment M F) \<zeta>"
proof -
  obtain Y \<zeta> where s: "ito_lsde_solution M (ito_augment M F) X G \<xi> b \<sigma> Y \<zeta>"
    "ito_stopping_time M (ito_augment M F) \<zeta>"
    "progressive_process M (ito_augment M F) 0 Y"
    "\<And>w. Y 0 w = \<xi> w"
    "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"
    by (rule ito_lsde_exists[OF G coeffs \<xi> K]) blast
  have "ito_lsde_process W F G b \<sigma> \<xi> Y \<zeta>"
    by (intro ito_lsde_process.intro relative_brownian_motion_axioms ito_lsde_process_axioms.intro
        G coeffs s(1,3,4,5,6,7)) (use K in blast)
  then show thesis using s(2) by (rule that)
qed

lemma ito_lsde_process_exists_deterministic:
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>" and x0: "x0 \<in> G"
  obtains Y \<zeta> where "ito_lsde_process W F G b \<sigma> (\<lambda>_. x0) Y \<zeta>"
    "ito_stopping_time M (ito_augment M F) \<zeta>"
proof -
  have m: "(\<lambda>_. x0) \<in> borel_measurable (ito_augment M F 0)" by simp
  show thesis
    by (rule ito_lsde_process_exists[OF G coeffs m compact_sing[of x0]]) (use x0 that in auto)
qed

end

text \<open>The indicator of an initial event times a supermartingale is a supermartingale.\<close>

lemma supermartingale_indicator_initial:
  fixes F :: "real \<Rightarrow> 'a measure" and X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "supermartingale M F 0 X" "A \<in> sets (F 0)"
  shows "supermartingale M F 0 (\<lambda>t w. indicator A w * X t w)"
  \<comment> \<open>Sketch. Adaptedness: product with an F 0 \<subseteq> F t measurable function. Integrability:
    bounded factor. Supermartingale inequality: for s \<le> t and B \<in> F s, A \<inter> B \<in> F s, so
    \<integral>_B 1_A X_t = \<integral>_(A\<inter>B) X_t \<le> \<integral>_(A\<inter>B) X_s = \<integral>_B 1_A X_s; use the set-integral
    characterisation of supermartingales (afp supermartingale_of_set_integral_ge, or its
    converse) as in dynkin_supermartingale.\<close>
proof -
  interpret S: supermartingale M F 0 X by fact
  interpret L: supermartingale_linorder M F 0 X by unfold_locales
  have A0: "\<And>s. 0 \<le> s \<Longrightarrow> A \<in> sets (F s)" using assms(2) S.sets_F_mono by blast
  have AM: "A \<in> sets M" using A0[of 0] S.sets_F_subset[of 0] by blast
  have ind: "\<And>s. 0 \<le> s \<Longrightarrow> indicator A \<in> borel_measurable (F s)"
    using A0 by (simp add: borel_measurable_indicator)
  show ?thesis
  proof (rule S.supermartingale_of_set_integral_ge)
    show "adapted_process M F 0 (\<lambda>t w. indicator A w * X t w)"
      by (unfold_locales) (intro borel_measurable_times ind S.adapted, simp_all)
    fix i :: real assume i: "0 \<le> i"
    show "integrable M (\<lambda>w. indicator A w * X i w)"
      using integrable_mult_indicator[OF AM S.integrable[OF i]] by (simp add: mult.commute)
  next
    fix B and i j :: real assume i: "0 \<le> i" and ij: "i \<le> j" and B: "B \<in> sets (F i)"
    have AB: "A \<inter> B \<in> sets (F i)" using A0[OF i] B by blast
    have eq: "\<And>k. set_lebesgue_integral M B (\<lambda>w. indicator A w * X k w) = set_lebesgue_integral M (A \<inter> B) (X k)"
      unfolding set_lebesgue_integral_def by (intro Bochner_Integration.integral_cong) (auto simp: indicator_def)
    show "set_lebesgue_integral M B (\<lambda>w. indicator A w * X j w) \<le> set_lebesgue_integral M B (\<lambda>w. indicator A w * X i w)"
      unfolding eq using L.set_integral_ge[OF AB i ij] by simp
  qed
qed

context ito_lsde_paths
begin

abbreviation "Fa \<equiv> ito_augment M F"

sublocale aug: relative_brownian_motion W "ito_augment M F"
  by (rule relative_brownian_motion_ito_augment)

lemma zeta_pos: "0 < \<zeta> w"
proof -
  obtain e where e: "0 < e" "cball (\<xi> w) e \<subseteq> G"
    using open_G initial_G[of w] unfolding open_contains_cball by blast
  have "cball (\<xi> w) (e / 2) \<subseteq> cball (\<xi> w) e" using e(1) by (intro subset_cball) simp
  then have U: "ball (\<xi> w) (e / 2) \<in> ito_lsde_inner G"
    using e unfolding ito_lsde_inner_def by auto
  show ?thesis
  proof (rule ccontr)
    assume "\<not> 0 < \<zeta> w"
    then have z: "\<zeta> w = 0" by (simp add: not_gr_zero)
    then have "ito_exit_time Y (ball (\<xi> w) (e / 2)) w < 0" using exit_before[OF _ U, of w] by simp
    then show False by simp
  qed
qed

lemma exit_le_zeta: "U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w \<le> \<zeta> w"
  unfolding lifetime[of w] by (rule SUP_upper)

lemma exit_less_zeta:
  assumes U: "U \<in> ito_lsde_inner G" and fin: "ito_exit_time Y U w < \<infinity>"
  shows "ito_exit_time Y U w < \<zeta> w"
proof (cases "\<zeta> w < \<infinity>")
  case True then show ?thesis by (rule exit_before[OF _ U])
next
  case False then show ?thesis using fin by (simp add: not_less top_unique)
qed

lemma cont_upto_exit:
  assumes U: "U \<in> ito_lsde_inner G" and a: "ennreal a \<le> ito_exit_time Y U w"
  shows "continuous_on {0..a} (\<lambda>t. Y t w)"
proof (rule continuous_on_subset[OF paths], safe)
  fix t assume t: "t \<in> {0..a}"
  then show "0 \<le> t" by simp
  have "ennreal t \<le> ennreal a" using t by (simp add: ennreal_leI)
  then have ta: "ennreal t \<le> ito_exit_time Y U w" using a by (rule order_trans)
  show "ennreal t < \<zeta> w"
  proof (cases "ito_exit_time Y U w < \<infinity>")
    case True
    show ?thesis by (rule le_less_trans[OF ta exit_less_zeta[OF U True]])
  next
    case False
    then have "\<zeta> w = \<infinity>" using exit_le_zeta[OF U, of w] by (simp add: not_less top_unique)
    then show ?thesis by simp
  qed
qed

lemma exit_zero: "\<xi> w \<notin> U \<Longrightarrow> ito_exit_time Y U w = 0"
  using ito_exit_time_le[of 0 Y w U] initial[of w] by simp

lemma stopped_initial: "\<xi> w \<notin> U \<Longrightarrow> Y (ito_stop (ito_exit_time Y U) t w) w = \<xi> w"
  by (simp add: exit_zero ito_stop_def initial)

lemma ito_stop_finite:
  assumes "\<tau> w = ennreal a" "0 \<le> a" "0 \<le> t"
  shows "ito_stop \<tau> t w = min t a"
  using assms by (simp add: ito_stop_def min_def ennreal_le_iff)

text \<open>Stopped at the exit from a relatively compact open subset, every path is
  continuous on @{text "[0,\<infinity>)"}.\<close>

lemma stopped_paths:
  assumes U: "U \<in> ito_lsde_inner G"
  shows "continuous_on {0..} (\<lambda>t. Y (ito_stop (ito_exit_time Y U) t w) w)"
proof (cases "ito_exit_time Y U w" rule: ennreal_cases)
  case (real a)
  have c: "continuous_on {0..a} (\<lambda>t. Y t w)" by (rule cont_upto_exit[OF U]) (simp add: real)
  have "continuous_on {0..} (\<lambda>t. Y (min t a) w)"
    by (rule continuous_on_compose2[OF c]) (auto intro!: continuous_intros simp: real)
  then show ?thesis
    by (rule continuous_on_cong[THEN iffD1, rotated 2]) (simp_all add: ito_stop_finite[where \<tau>="ito_exit_time Y U", OF real(2) real(1)])
next
  case top
  then have "\<zeta> w = \<infinity>" using exit_le_zeta[OF U, of w] by (simp add: top_unique)
  then have "continuous_on {0..} (\<lambda>t. Y t w)" using paths[of w] by (simp add: atLeast_def)
  then show ?thesis
    by (rule continuous_on_cong[THEN iffD1, rotated 2]) (simp_all add: top ito_stop_unreached)
qed

lemma stopped_in_closure:
  assumes U: "U \<in> ito_lsde_inner G" and \<xi>U: "\<xi> w \<in> U"
  shows "Y (ito_stop (ito_exit_time Y U) t w) w \<in> closure U"
proof -
  let ?\<tau> = "ito_exit_time Y U" and ?s = "ito_stop (ito_exit_time Y U) t w"
  show ?thesis
  proof (cases "ennreal ?s < ?\<tau> w")
    case True
    then show ?thesis using ito_exit_time_before[of ?s Y U w] closure_subset by auto
  next
    case False
    then have s: "ennreal ?s = ?\<tau> w" by (simp add: min_def split: if_split_asm)
    show ?thesis
    proof (cases "?s = 0")
      case True
      then show ?thesis using \<xi>U initial[of w] closure_subset by auto
    next
      case False
      then have s0: "0 < ?s" using ito_stop_nonneg[of ?\<tau> t w] by linarith
      have c: "continuous_on (closure {0..<?s}) (\<lambda>r. Y r w)"
        using cont_upto_exit[OF U, of ?s w] s s0 by simp
      have "(\<lambda>r. Y r w) ` {0..<?s} \<subseteq> closure U"
      proof (intro image_subsetI)
        fix r assume r: "r \<in> {0..<?s}"
        then have "ennreal r < ennreal ?s" using s0 by (intro ennreal_lessI) auto
        then have "ennreal r < ?\<tau> w" by (simp only: s)
        then have "Y r w \<in> U" using r by (intro ito_exit_time_before) simp_all
        then show "Y r w \<in> closure U" using closure_subset by blast
      qed
      then have "(\<lambda>r. Y r w) ` closure {0..<?s} \<subseteq> closure U"
        by (rule image_closure_subset[OF c closed_closure])
      then show ?thesis using s0 by auto
    qed
  qed
qed

lemma exit_attained:
  assumes U: "U \<in> ito_lsde_inner G" and fin: "ito_exit_time Y U w < \<infinity>"
  shows "Y (enn2real (ito_exit_time Y U w)) w \<notin> U"
proof (rule ccontr)
  let ?\<tau> = "ito_exit_time Y U w"
  let ?a = "enn2real ?\<tau>"
  assume Ya: "\<not> Y ?a w \<notin> U"
  then have Ya: "Y ?a w \<in> U" by simp
  have ea: "ennreal ?a = ?\<tau>" using fin by simp
  have lt: "?\<tau> < \<zeta> w" by (rule exit_less_zeta[OF U fin])
  have oU: "open U" using U unfolding ito_lsde_inner_def by blast
  obtain e where e: "0 < e" "ball (Y ?a w) e \<subseteq> U"
    using oU Ya open_contains_ball by blast
  let ?S = "{t. 0 \<le> t \<and> ennreal t < \<zeta> w}"
  have aS: "?a \<in> ?S" using lt ea by simp
  obtain d where d: "0 < d" "\<And>t. t \<in> ?S \<Longrightarrow> dist t ?a < d \<Longrightarrow> dist (Y t w) (Y ?a w) < e"
    using paths[of w, unfolded continuous_on_iff, rule_format, OF aS e(1)] by blast
  obtain z where z: "ennreal ?a < z" "z < \<zeta> w" using lt ea dense by auto
  have "z < \<infinity>" using order_less_le_trans[OF z(2) top_greatest] by (simp add: infinity_ennreal_def)
  then obtain c where c: "z = ennreal c" "0 \<le> c" by (cases z) auto
  have "ennreal ?a < ennreal c" using z(1) c(1) ea by simp
  then have ac: "?a < c" using c(2) by (simp add: ennreal_less_iff)
  let ?t0 = "min c (?a + d / 2)"
  have t0: "?a < ?t0" using ac d(1) by simp
  have t0z: "ennreal ?t0 < \<zeta> w"
  proof -
    have "ennreal ?t0 \<le> z" using c(1) by (simp add: ennreal_leI)
    then show ?thesis using z(2) by (rule le_less_trans)
  qed
  have key: "Y t w \<in> U" if t: "0 \<le> t" "t < ?t0" for t
  proof (cases "ennreal t < ?\<tau>")
    case True show ?thesis by (rule ito_exit_time_before[OF t(1) True])
  next
    case False
    then have "ennreal ?a \<le> ennreal t" using ea by (simp add: not_less)
    then have at: "?a \<le> t" using t(1) by (simp add: ennreal_le_iff)
    have tS: "t \<in> ?S" using t t0z by (auto intro: le_less_trans[OF ennreal_leI[of t ?t0]])
    have "dist t ?a < d" using at t by (simp add: dist_real_def)
    then have "dist (Y t w) (Y ?a w) < e" by (rule d(2)[OF tS])
    then show ?thesis using e(2) by (auto simp: dist_commute)
  qed
  have "ennreal ?t0 \<le> (INF t\<in>{t. 0 \<le> t \<and> Y t w \<notin> U}. ennreal t)"
  proof (rule INF_greatest)
    fix i assume "i \<in> {t. 0 \<le> t \<and> Y t w \<notin> U}"
    then have "0 \<le> i" "Y i w \<notin> U" by auto
    then have "?t0 \<le> i" using key[of i] by (meson not_less)
    then show "ennreal ?t0 \<le> ennreal i" by (rule ennreal_leI)
  qed
  then have "ennreal ?t0 \<le> ?\<tau>" by (simp only: ito_exit_time_INF[of Y U w])
  then have "ennreal ?t0 \<le> ennreal ?a" using ea by simp
  then have "?t0 \<le> ?a" by (simp add: ennreal_le_iff)
  then show False using t0 by simp
qed

lemma exit_le_iff_rat:
  assumes U: "U \<in> ito_lsde_inner G" and t: "0 \<le> t"
  shows "ito_exit_time Y U w \<le> ennreal t \<longleftrightarrow>
    (\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). infdist (Y q w) (- U) < inverse (real (Suc n)))"
proof -
  have oU: "open U" and cU: "compact (closure U)" using U unfolding ito_lsde_inner_def by blast+
  have ne: "- U \<noteq> {}"
  proof
    assume "- U = {}"
    then have "U = UNIV" by auto
    then show False using cU not_compact_UNIV by simp
  qed
  let ?g = "\<lambda>u. infdist (Y u w) (- U)"
  show ?thesis
  proof
    assume le: "ito_exit_time Y U w \<le> ennreal t"
    then have fin: "ito_exit_time Y U w < \<infinity>" by (simp add: order_le_less_trans)
    let ?a = "enn2real (ito_exit_time Y U w)"
    have ea: "ennreal ?a = ito_exit_time Y U w" using fin by simp
    have "ennreal ?a \<le> ennreal t" using le ea by simp
    then have at: "?a \<le> t" using t by (simp add: ennreal_le_iff)
    have out: "Y ?a w \<notin> U" by (rule exit_attained[OF U fin])
    have c: "continuous_on {0..?a} (\<lambda>s. Y s w)" by (rule cont_upto_exit[OF U]) (simp add: ea)
    have gc: "continuous_on {0..?a} ?g"
      by (rule continuous_on_infdist[OF c])
    have g0: "?g ?a = 0" using out by simp
    show "\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < inverse (real (Suc n))"
    proof
      fix n :: nat
      let ?e = "inverse (real (Suc n))"
      have e: "0 < ?e" by simp
      obtain d where d: "0 < d" "\<And>u. u \<in> {0..?a} \<Longrightarrow> dist u ?a < d \<Longrightarrow> dist (?g u) (?g ?a) < ?e"
        using gc e unfolding continuous_on_iff by (metis atLeastAtMost_iff order_refl enn2real_nonneg)
      show "\<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < ?e"
      proof (cases "?a = 0")
        case True
        then show ?thesis using g0 e t by (intro bexI[of _ 0]) auto
      next
        case False
        then have a0: "0 < ?a" by (simp add: order_less_le)
        have st: "max 0 (?a - d) < ?a" using a0 d(1) by simp
        obtain q where q: "q \<in> \<rat>" "max 0 (?a - d) < q" "q < ?a"
          using Rats_dense_in_real[OF st] by blast
        have qI: "q \<in> {0..?a}" using q by auto
        have "dist (?g q) (?g ?a) < ?e" using q by (intro d(2) qI) (auto simp: dist_real_def)
        then have "?g q < ?e" using g0 by (simp add: dist_real_def)
        then show ?thesis using q at by (intro bexI[of _ q]) auto
      qed
    qed
  next
    assume obs: "\<forall>n::nat. \<exists>q\<in>insert t (\<rat> \<inter> {0..t}). ?g q < inverse (real (Suc n))"
    show "ito_exit_time Y U w \<le> ennreal t"
    proof (rule ccontr)
      assume "\<not> ito_exit_time Y U w \<le> ennreal t"
      then have lt: "ennreal t < ito_exit_time Y U w" by simp
      have c: "continuous_on {0..t} (\<lambda>s. Y s w)" by (rule cont_upto_exit[OF U]) (use lt in simp)
      have gc: "continuous_on {0..t} ?g" by (rule continuous_on_infdist[OF c])
      obtain s0 where s0: "s0 \<in> {0..t}" "\<And>u. u \<in> {0..t} \<Longrightarrow> ?g s0 \<le> ?g u"
        using continuous_attains_inf[OF compact_Icc _ gc] t by auto
      have "Y s0 w \<in> U" using ito_exit_time_before[of s0 Y U w] s0(1) lt
        by (meson atLeastAtMost_iff ennreal_leI le_less_trans)
      then have "Y s0 w \<notin> - U" by simp
      then have "?g s0 \<noteq> 0" using in_closed_iff_infdist_zero[of "- U" "Y s0 w"] oU ne by auto
      then have "0 < ?g s0" using infdist_nonneg[of "Y s0 w" "- U"] by linarith
      then obtain n where n: "inverse (real (Suc n)) < ?g s0"
        using reals_Archimedean by blast
      obtain q where q: "q \<in> insert t (\<rat> \<inter> {0..t})" "?g q < inverse (real (Suc n))"
        using obs by blast
      have "q \<in> {0..t}" using q(1) t by auto
      then show False using s0(2) q(2) n by fastforce
    qed
  qed
qed

text \<open>Exit times from relatively compact open subsets are stopping times of the
  augmented filtration, although the paths are only continuous before the
  lifetime.\<close>

lemma exit_stopping_time:
  assumes U: "U \<in> ito_lsde_inner G"
  shows "ito_stopping_time M Fa (ito_exit_time Y U)"
  \<comment> \<open>Sketch (medium). For t \<ge> 0: {\<tau>_U \<le> t} = {\<exists>s\<in>{0..t}. Y s w \<notin> U}, because the
    infimum is attained (\<tau>_U < \<zeta> or \<zeta> = \<infinity>; use cont_upto_exit). Then imitate
    ito_hitting_time_le_iff_rat: \<le> t iff \<forall>n. \<exists>q\<in>insert t (\<rat>\<inter>{0..t}). infdist (Y q w) (-U) < 1/(n+1);
    the converse direction uses a convergent subsequence q_n \<rightarrow> s; if s \<ge> \<zeta> then \<tau>_U < \<zeta> \<le> t.
    Measurability from adaptedness of Y (progressive). Alternative: \<tau>_U = exit time of the
    continuous cut-off solution Z a.s. (solution conjunct 1 + ito_exit_time_agree), and
    Fa contains all null sets (null_sets_subset_ito_augment).\<close>
proof (unfold ito_stopping_time_def, intro allI impI)
  fix t :: real assume t: "0 \<le> t"
  let ?Q = "insert t (\<rat> \<inter> {0..t})"
  interpret P: progressive_process M Fa 0 Y by (rule progressive)
  have eq: "{w \<in> space M. ito_exit_time Y U w \<le> ennreal t} =
    (\<Inter>n::nat. \<Union>q\<in>?Q. {w \<in> space M. infdist (Y q w) (- U) < inverse (real (Suc n))})"
    by (auto simp: exit_le_iff_rat[OF U t])
  have piece: "{w \<in> space M. infdist (Y q w) (- U) < e} \<in> sets (Fa t)" if q: "q \<in> ?Q" for q e
  proof -
    have q0: "0 \<le> q" "q \<le> t" using q t by auto
    have Yq: "Y q \<in> measurable (Fa q) borel" by (rule P.adapted[OF q0(1)])
    have "(\<lambda>w. infdist (Y q w) (- U)) \<in> borel_measurable (Fa q)"
      by (rule measurable_compose[OF Yq borel_measurable_continuous_onI])
        (intro continuous_on_infdist continuous_on_id)
    then have "{w \<in> space (Fa q). infdist (Y q w) (- U) < e} \<in> sets (Fa q)" by measurable
    then show ?thesis unfolding aug.space_F by (meson aug.sets_F_mono[OF q0(2)] subsetD)
  qed
  show "{w \<in> space M. ito_exit_time Y U w \<le> ennreal t} \<in> sets (Fa t)" unfolding eq
    by (intro sets.countable_INT[OF image_subsetI] sets.countable_UN'[OF _ image_subsetI] piece)
      (auto intro: countable_subset[OF _ countable_rat])
qed

lemma stopped_adapted:
  assumes U: "U \<in> ito_lsde_inner G"
  shows "adapted Fa (\<lambda>t w. Y (ito_stop (ito_exit_time Y U) t w) w) borel"
  by (rule aug.progressive_ito_stop_adapted[OF exit_stopping_time[OF U] progressive])

section \<open>Dynkin's formula for the stopped solution\<close>

lemma dynkin_bounds:
  fixes f Lf :: "'v \<Rightarrow> real"
  assumes U: "U \<in> ito_lsde_inner G" and V: "closure U \<subseteq> V" and cf: "continuous_on V f"
    and cL: "continuous_on (closure U) Lf"
  obtains B where "0 \<le> B"
    "\<And>t w. \<xi> w \<in> U \<Longrightarrow> \<bar>f (Y (ito_stop (ito_exit_time Y U) t w) w)\<bar> \<le> B"
    "\<And>t s w. \<xi> w \<in> U \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> ito_stop (ito_exit_time Y U) t w \<Longrightarrow>
      \<bar>Lf (Y s w)\<bar> \<le> B"
proof -
  from U have cU: "compact (closure U)" unfolding ito_lsde_inner_def by blast
  have cK: "continuous_on (closure U) f" by (rule continuous_on_subset[OF cf V])
  obtain B1 where B1: "\<And>x. x \<in> closure U \<Longrightarrow> norm (f x) \<le> B1"
    using compact_imp_bounded[OF compact_continuous_image[OF cK cU]] unfolding bounded_iff by blast
  obtain B2 where B2: "\<And>x. x \<in> closure U \<Longrightarrow> norm (Lf x) \<le> B2"
    using compact_imp_bounded[OF compact_continuous_image[OF cL cU]] unfolding bounded_iff by blast
  show thesis
  proof (rule that[of "max (max B1 B2) 0"])
    show "0 \<le> max (max B1 B2) 0" by simp
    fix t w assume \<xi>: "\<xi> w \<in> U"
    show "\<bar>f (Y (ito_stop (ito_exit_time Y U) t w) w)\<bar> \<le> max (max B1 B2) 0"
      using B1[OF stopped_in_closure[OF U \<xi>, of t]] by simp
    fix s assume s: "0 \<le> s" "s \<le> ito_stop (ito_exit_time Y U) t w"
    have "ennreal s \<le> ennreal (ito_stop (ito_exit_time Y U) t w)" using s(2) by (rule ennreal_leI)
    also have "\<dots> \<le> ito_exit_time Y U w" by simp
    finally have "ito_stop (ito_exit_time Y U) s w = s"
      by (simp add: ito_stop_def min_def s(1))
    then have "Y s w \<in> closure U" using stopped_in_closure[OF U \<xi>, of s] by simp
    then show "\<bar>Lf (Y s w)\<bar> \<le> max (max B1 B2) 0"
      using B2 by fastforce
  qed
qed

lemma dynkin_adapted:
  fixes g \<phi> :: "'v \<Rightarrow> real"
  assumes U: "U \<in> ito_lsde_inner G" and g: "continuous_on UNIV g" and \<phi>: "continuous_on UNIV \<phi>"
  shows "adapted Fa (\<lambda>t w. g (Y (ito_stop (ito_exit_time Y U) t w) w) - g (Y 0 w) -
    (LINT s:{0<..ito_stop (ito_exit_time Y U) t w}|lborel. \<phi> (Y s w))) borel"
  unfolding adapted_def adapted_on_def
proof (intro ballI)
  fix t :: real assume t: "t \<in> {0..}"
  then have t0: "0 \<le> t" by simp
  let ?\<tau> = "ito_exit_time Y U"
  let ?Ys = "\<lambda>t w. Y (ito_stop ?\<tau> t w) w"
  have Ys: "adapted Fa ?Ys borel" by (rule stopped_adapted[OF U])
  have Ysp: "progressive_process M Fa 0 ?Ys"
    by (rule aug.ito_continuous_adapted_progressive[OF Ys]) (rule stopped_paths[OF U])
  interpret P: progressive_process M Fa 0 Y by (rule progressive)
  have m1: "(\<lambda>w. g (?Ys t w)) \<in> borel_measurable (Fa t)"
    by (rule measurable_compose[OF adaptedD[OF Ys] borel_measurable_continuous_onI[OF g]]) (use t in simp)
  have m2: "(\<lambda>w. g (Y 0 w)) \<in> borel_measurable (Fa t)"
  proof -
    have "Y 0 \<in> borel_measurable (Fa 0)" by (rule P.adapted) simp
    then have "Y 0 \<in> borel_measurable (Fa t)" by (rule aug.measurable_F_mono[OF t0])
    then show ?thesis by (rule measurable_compose[OF _ borel_measurable_continuous_onI[OF g]])
  qed
  have m3: "(\<lambda>w. LINT s:{0<..ito_stop ?\<tau> t w}|lborel. \<phi> (Y s w)) \<in> borel_measurable (Fa t)"
  proof -
    let ?B = "\<lambda>s w. \<phi> (?Ys s w)"
    have Bad: "adapted Fa ?B borel"
      unfolding adapted_def adapted_on_def
    proof (intro ballI)
      fix s :: real assume s: "s \<in> {0..}"
      show "?B s \<in> borel_measurable (Fa s)"
        by (rule measurable_compose[OF adaptedD[OF Ys] borel_measurable_continuous_onI[OF \<phi>]]) (use s in simp)
    qed
    have Bc: "continuous_on {0..} (\<lambda>s. ?B s w)" for w
      by (rule continuous_on_compose2[OF \<phi> stopped_paths[OF U, of w]]) simp
    have Bpred: "predictable_process M Fa 0 ?B"
      by (rule aug.continuous_adapted_predictable[OF Bad]) (rule Bc)
    let ?I = "ito_drift_prefix t ?B"
    have Iad: "adapted Fa ?I borel" by (rule aug.ito_predictable_drift_adapted[OF t0 Bpred])
    have Ic: "continuous_on {0..} (\<lambda>u. ?I u w)" for w
    proof -
      have "continuous_on {0..t} (\<lambda>s. LINT u:{0<..s}|lborel. ?B u w)"
        by (rule ito_drift_stieltjes(1)[OF t0 continuous_on_subset[OF Bc] continuous_on_const[of _ 0]]) auto
      then have "continuous_on {0..} (\<lambda>u. LINT s:{0<..min u t}|lborel. ?B s w)"
        by (rule continuous_on_compose2[OF _ continuous_on_min[OF continuous_on_id continuous_on_const]])
          (auto simp: t0)
      then show ?thesis by (simp add: ito_drift_prefix_def)
    qed
    have Ip: "progressive_process M Fa 0 ?I" by (rule aug.ito_continuous_adapted_progressive[OF Iad Ic])
    have "adapted Fa (\<lambda>s w. ?I (ito_stop ?\<tau> s w) w) borel"
      by (rule aug.progressive_ito_stop_adapted[OF exit_stopping_time[OF U] Ip])
    then have "(\<lambda>w. ?I (ito_stop ?\<tau> t w) w) \<in> borel_measurable (Fa t)" using adaptedD t by blast
    moreover have "?I (ito_stop ?\<tau> t w) w = (LINT s:{0<..ito_stop ?\<tau> t w}|lborel. \<phi> (Y s w))" for w
    proof -
      let ?\<sigma> = "ito_stop ?\<tau> t w"
      have s0n: "0 \<le> ?\<sigma>" by (rule ito_stop_nonneg)
      have e: "ennreal ?\<sigma> \<le> ennreal t" using t0 by simp
      have s1: "?\<sigma> \<le> t" by (rule iffD1[OF ennreal_le_iff[OF t0] e])
      have s0: "?\<sigma> \<le> t" "0 \<le> ?\<sigma>" using s1 s0n by simp_all
      have "ennreal ?\<sigma> \<le> ?\<tau> w" by simp
      have "?B s w = \<phi> (Y s w)" if "s \<in> {0<..?\<sigma>}" for s
      proof -
        have "ennreal s \<le> ennreal ?\<sigma>" using that by (intro ennreal_leI) simp
        also have "\<dots> \<le> ?\<tau> w" by simp
        finally have "ito_stop ?\<tau> s w = s" using that by (simp add: ito_stop_def min_def)
        then show ?thesis by simp
      qed
      have mm: "min ?\<sigma> t = ?\<sigma>" by (rule min_absorb1[OF s1])
      show ?thesis unfolding ito_drift_prefix_def mm
        by (rule set_lebesgue_integral_cong) (use \<open>\<And>s. s \<in> {0<..?\<sigma>} \<Longrightarrow> ?B s w = \<phi> (Y s w)\<close> in auto)
    qed
    ultimately show ?thesis by simp
  qed
  show "(\<lambda>w. g (?Ys t w) - g (Y 0 w) - (LINT s:{0<..ito_stop ?\<tau> t w}|lborel. \<phi> (Y s w))) \<in> borel_measurable (Fa t)"
    using m1 m2 m3 by measurable
qed

end

context ito_lsde_process
begin

theorem dynkin_martingale:
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "closure U \<subseteq> V" and f: "ito_c2_on V f f' f''"
  shows "martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f (ito_generator b \<sigma> f' f''))"
proof -
  let ?\<tau> = "ito_exit_time Y U" and ?C = "closure U"
  from U have cC: "compact ?C" and CG: "?C \<subseteq> G" unfolding ito_lsde_inner_def by blast+
  obtain g g' g'' W Cc where W: "open W" "?C \<subseteq> W" "compact Cc" "W \<subseteq> Cc" "Cc \<subseteq> V"
    and g: "ito_c2_on UNIV g g' g''"
    and gW: "\<And>x. x \<in> W \<Longrightarrow> g x = f x \<and> g' x = f' x \<and> g'' x = f'' x"
    and gout: "\<And>x. x \<notin> Cc \<Longrightarrow> g x = 0 \<and> g' x = 0 \<and> g'' x = 0"
    by (rule ito_c2_extension[OF V(1) cC V(2) f]) blast
  obtain B where B: "\<And>x. \<bar>g x\<bar> \<le> B" "\<And>x. \<bar>g' x\<bar> \<le> B" "\<And>x. \<bar>g'' x\<bar> \<le> B"
    using ito_c2_extension_bounded[OF g W(3) gout] by blast
  define b' where "b' = ito_lsde_cutoff ?C b \<sigma> b"
  define \<sigma>' where "\<sigma>' = ito_lsde_cutoff ?C b \<sigma> \<sigma>"
  note cut = ito_lsde_cutoff[OF coeffs cC CG]
  define L where "L = ito_lsde_cutoff_const ?C b \<sigma>"
  have lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
    unfolding b'_def \<sigma>'_def L_def using cut(1,2) by blast+
  have b'C: "\<And>x. x \<in> ?C \<Longrightarrow> b' x = b x" and \<sigma>'C: "\<And>x. x \<in> ?C \<Longrightarrow> \<sigma>' x = \<sigma> x"
    unfolding b'_def \<sigma>'_def using cut(3,4) by blast+
  have cb: "continuous_on UNIV b'" "continuous_on UNIV \<sigma>'" using lip by (blast intro: lipschitz_on_continuous_on)+
  have sol1: "\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> L-lipschitz_on UNIV \<sigma>' \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x) \<longrightarrow>
      (\<exists>Z. ito_strong_solution M Fa X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
    using solution unfolding ito_lsde_solution_def by blast
  obtain Z where Zs: "ito_strong_solution M Fa X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z"
    and ZA: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ?\<tau> w \<longrightarrow> Y t w = Z t w"
    using sol1[rule_format, OF U lip(1) lip(2)] b'C \<sigma>'C closure_subset by blast
  have null: "\<And>t. null_sets M \<subseteq> sets (Fa t)" by (rule null_sets_subset_ito_augment)
  let ?L = "ito_generator b' \<sigma>' g' g''"
  have cL: "continuous_on UNIV ?L"
    by (intro continuous_on_ito_generator cb ito_c2_on_continuous_on(2)[OF g] ito_c2_onD(3)[OF g])
  \<comment> \<open>The Dynkin process is the corresponding process for the extension.\<close>
  have stop_le: "ennreal s \<le> ?\<tau> w \<Longrightarrow> 0 \<le> s \<Longrightarrow> ito_stop ?\<tau> s w = s" for s w
    by (simp add: ito_stop_def min_def)
  have DDg: "ito_dynkin_process Y ?\<tau> f (ito_generator b \<sigma> f' f'') t w =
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
    have "(LINT s:{0<..?\<sigma>}|lborel. ito_generator b \<sigma> f' f'' (Y s w)) = (LINT s:{0<..?\<sigma>}|lborel. ?L (Y s w))"
    proof (rule set_lebesgue_integral_cong)
      show "{0<..?\<sigma>} \<in> sets lborel" by simp
    next
      show "\<forall>s. s \<in> {0<..?\<sigma>} \<longrightarrow> ito_generator b \<sigma> f' f'' (Y s w) = ?L (Y s w)"
      proof (intro allI impI)
      fix s assume s: "s \<in> {0<..?\<sigma>}"
      have yC: "Y s w \<in> ?C" by (rule inC) (use s in auto)
      have yW: "Y s w \<in> W" by (rule subsetD[OF W(2) yC])
      show "ito_generator b \<sigma> f' f'' (Y s w) = ?L (Y s w)"
        unfolding ito_generator_def using gW[OF yW] b'C[OF yC] \<sigma>'C[OF yC] by simp
      qed
    qed
    moreover have e1: "f (Y ?\<sigma> w) = g (Y ?\<sigma> w)" using gW[OF subsetD[OF W(2) s1]] by simp
    moreover have e0: "f (Y 0 w) = g (Y 0 w)" using gW[OF subsetD[OF W(2) s0]] by simp
    ultimately show ?thesis unfolding ito_dynkin_process_def by simp
  next
    case False
    then have "?\<tau> w = 0" using exit_zero by blast
    then have "ito_stop ?\<tau> t w = 0" by (simp add: ito_stop_def)
    then show ?thesis unfolding ito_dynkin_process_def by (simp add: set_lebesgue_integral_def)
  qed
  have Dad: "adapted Fa (ito_dynkin_process Y ?\<tau> f (ito_generator b \<sigma> f' f'')) borel"
    unfolding DDg[abs_def] using dynkin_adapted[OF U ito_c2_on_continuous_on(1)[OF g] cL] by (simp add: DDg[abs_def])
  show ?thesis
  proof (rule aug.martingale_from_horizon_versions[OF Dad])
    fix T :: real assume T: "0 \<le> T"
    have Zon: "ito_strong_solution_on M Fa X (\<lambda>t _. t) T \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z"
      by (rule ito_strong_solutionD[OF Zs T])
    obtain S where S: "martingale M Fa 0 S" "progressive_process M Fa 0 S" "S 0 = 0"
      "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
      "AE w in M. \<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ?L (Z s w)) = S t w"
      by (rule aug.ito_formula_strong_solution[OF null T Zon cb g B(2)])
    have St: "martingale M Fa 0 (\<lambda>t w. S (ito_stop ?\<tau> t w) w)"
      by (rule aug.martingale_ito_stop[OF exit_stopping_time[OF U] S(1,2,4)])
    show "\<exists>S'. martingale M Fa 0 S' \<and> (\<forall>t\<in>{0..T}. AE w in M. ito_dynkin_process Y ?\<tau> f (ito_generator b \<sigma> f' f'') t w = S' t w)"
    proof (rule exI[of _ "\<lambda>t w. S (ito_stop ?\<tau> t w) w"], rule conjI[OF St], intro ballI)
      fix t assume t: "t \<in> {0..T}"
      show "AE w in M. ito_dynkin_process Y ?\<tau> f (ito_generator b \<sigma> f' f'') t w = S (ito_stop ?\<tau> t w) w"
        using ZA S(5) 
      proof eventually_elim
        fix w assume za: "\<forall>t\<ge>0. ennreal t \<le> ?\<tau> w \<longrightarrow> Y t w = Z t w"
          and fo: "\<forall>t\<in>{0..T}. g (Z t w) - g (\<xi> w) - (LINT s:{0<..t}|lborel. ?L (Z s w)) = S t w"
        let ?\<sigma> = "ito_stop ?\<tau> t w"
        have \<sigma>0: "0 \<le> ?\<sigma>" by (rule ito_stop_nonneg)
        have t0: "0 \<le> t" using t by simp
        have e: "ennreal ?\<sigma> \<le> ennreal t" using t0 by simp
        have \<sigma>t: "?\<sigma> \<le> t" by (rule iffD1[OF ennreal_le_iff[OF t0] e])
        show "ito_dynkin_process Y ?\<tau> f (ito_generator b \<sigma> f' f'') t w = S ?\<sigma> w"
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

end

context ito_lsde_paths
begin

subsection \<open>Sign information along the stopped path\<close>

lemma Y_in_closure_upto:
  assumes U: "U \<in> ito_lsde_inner G" and \<xi>U: "\<xi> w \<in> U" and r: "0 \<le> r" "r \<le> ito_stop (ito_exit_time Y U) t w"
  shows "Y r w \<in> closure U"
proof -
  have "ennreal r \<le> ennreal (ito_stop (ito_exit_time Y U) t w)" using r(2) by (rule ennreal_leI)
  also have "\<dots> \<le> ito_exit_time Y U w" by simp
  finally have "ito_stop (ito_exit_time Y U) r w = r" by (simp add: ito_stop_def min_def r(1))
  then show ?thesis using stopped_in_closure[OF U \<xi>U, of r] by simp
qed

lemma closure_f_sign:
  fixes f :: "'v \<Rightarrow> real"
  assumes V: "closure U \<subseteq> V" and cf: "continuous_on V f"
    and nn: "\<And>x. x \<in> U \<Longrightarrow> 0 \<le> f x" and x: "x \<in> closure U"
  shows "0 \<le> f x"
proof -
  have cK: "continuous_on (closure U) (\<lambda>x. - f x)" by (intro continuous_intros continuous_on_subset[OF cf V])
  have "- f x \<le> 0" by (rule continuous_le_on_closure[OF cK x]) (use nn in simp)
  then show ?thesis by simp
qed

lemma generator_integral_decr:
  fixes Lf :: "'v \<Rightarrow> real"
  assumes U: "U \<in> ito_lsde_inner G" and cL0: "continuous_on (closure U) Lf"
    and gen: "\<And>x. x \<in> U \<Longrightarrow> Lf x \<le> 0"
    and s: "0 \<le> s" "s \<le> t"
  shows "(LINT r:{0<..ito_stop (ito_exit_time Y U) t w}|lborel. Lf (Y r w))
    \<le> (LINT r:{0<..ito_stop (ito_exit_time Y U) s w}|lborel. Lf (Y r w))"
proof (cases "\<xi> w \<in> U")
  case False
  then have "ito_exit_time Y U w = 0" by (rule exit_zero)
  then have "ito_stop (ito_exit_time Y U) t w = 0" "ito_stop (ito_exit_time Y U) s w = 0" by (simp_all add: ito_stop_def)
  then show ?thesis by (simp add: set_lebesgue_integral_def)
next
  case True
  let ?\<tau> = "ito_exit_time Y U" and ?L = "Lf"
  let ?a = "ito_stop ?\<tau> s w" and ?c = "ito_stop ?\<tau> t w"
  have ac: "?a \<le> ?c" using ito_stop_mono[of ?\<tau> w] s(2) by (auto simp: mono_def)
  have a0: "0 \<le> ?a" by simp
  have sign: "?L x \<le> 0" if "x \<in> closure U" for x
    by (rule continuous_le_on_closure[OF cL0 that gen])
  have "ennreal ?c \<le> ?\<tau> w" by simp
  then have cont: "continuous_on {0..?c} (\<lambda>r. Y r w)" by (rule cont_upto_exit[OF U])
  have cL: "continuous_on {0..?c} (\<lambda>r. ?L (Y r w))"
    by (rule continuous_on_compose2[OF cL0 cont]) (auto intro: Y_in_closure_upto[OF U True, of _ t])
  have i1: "set_integrable lborel {0<..?a} (\<lambda>r. ?L (Y r w))"
    by (rule ito_continuous_set_integrable[OF cL order_refl ac])
  have i2: "set_integrable lborel {?a<..?c} (\<lambda>r. ?L (Y r w))"
    by (rule ito_continuous_set_integrable[OF cL a0 order_refl])
  have "{0<..?c} = {0<..?a} \<union> {?a<..?c}" using ac a0 by (intro set_eqI) (simp only: greaterThanAtMost_iff Un_iff; linarith)
  moreover have "{0<..?a} \<inter> {?a<..?c} = {}" by auto
  ultimately have "(LINT r:{0<..?c}|lborel. ?L (Y r w)) =
    (LINT r:{0<..?a}|lborel. ?L (Y r w)) + (LINT r:{?a<..?c}|lborel. ?L (Y r w))"
    by (simp add: set_integral_Un[OF _ i1 i2])
  moreover have "(LINT r:{?a<..?c}|lborel. ?L (Y r w)) \<le> 0"
  proof -
    have "(LINT r:{?a<..?c}|lborel. ?L (Y r w)) \<le> (LINT r:{?a<..?c}|lborel. 0)"
      proof (rule set_integral_mono[OF i2])
        show "set_integrable lborel {?a<..?c} (\<lambda>_. 0::real)" by (simp add: set_integrable_def)
        fix r assume r: "r \<in> {?a<..?c}"
        have r2: "0 \<le> r" "r \<le> ?c" using r a0 unfolding greaterThanAtMost_iff by linarith+
        then have "Y r w \<in> closure U" by (rule Y_in_closure_upto[OF U True])
        then show "?L (Y r w) \<le> 0" by (rule sign)
      qed
    then show ?thesis by (simp add: set_lebesgue_integral_def)
  qed
  ultimately show ?thesis by simp
qed

section \<open>Non-negative supersolutions give supermartingales\<close>

theorem dynkin_supermartingale_gen:
  fixes f Lf :: "'v \<Rightarrow> real"
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "G \<subseteq> V" and cf: "continuous_on V f"
    and cL: "continuous_on (closure U) Lf"
    and nn: "\<And>x. x \<in> U \<Longrightarrow> 0 \<le> f x" and nn0: "\<And>w. 0 \<le> f (\<xi> w)"
    and gen: "\<And>x. x \<in> U \<Longrightarrow> Lf x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))"
    and mart: "martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f Lf)"
  shows "supermartingale M Fa 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
    and "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)"
    and "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
proof -
  let ?\<tau> = "ito_exit_time Y U"
  let ?X = "\<lambda>t w. f (Y (ito_stop ?\<tau> t w) w)"
  let ?D = "ito_dynkin_process Y ?\<tau> f Lf"
  have clG: "closure U \<subseteq> G" using U unfolding ito_lsde_inner_def by blast
  have clV: "closure U \<subseteq> V" using clG V(2) by blast
  have XV: "Y (ito_stop ?\<tau> t w) w \<in> V" for t w
  proof (cases "\<xi> w \<in> U")
    case True show ?thesis by (rule subsetD[OF clV stopped_in_closure[OF U True, of t]])
  next
    case False then show ?thesis using stopped_initial[OF False, of t] subsetD[OF V(2) initial_G[of w]] by simp
  qed
  have nnX: "0 \<le> ?X t w" for t w
  proof (cases "\<xi> w \<in> U")
    case True then show ?thesis using closure_f_sign[OF clV cf nn stopped_in_closure[OF U True, of t]] by simp
  next
    case False then show ?thesis using stopped_initial[OF False, of t] nn0[of w] by simp
  qed
  have contX: "continuous_on {0..} (\<lambda>t. ?X t w)" for w
    by (rule continuous_on_compose2[OF cf stopped_paths[OF U, of w]]) (use XV in auto)
  have Xad: "adapted Fa ?X borel"
  proof -
    let ?h = "\<lambda>x. if x \<in> V then f x else 0"
    have hm: "?h \<in> borel_measurable borel"
      by (rule borel_measurable_continuous_on_if[OF _ cf]) (use V(1) in \<open>auto intro: continuous_on_const\<close>)
    have eq: "?X t w = ?h (Y (ito_stop ?\<tau> t w) w)" for t w using XV by simp
    show ?thesis unfolding adapted_def adapted_on_def
    proof (intro ballI)
      fix t :: real assume t: "t \<in> {0..}"
      have "(\<lambda>w. ?h (Y (ito_stop ?\<tau> t w) w)) \<in> borel_measurable (Fa t)"
        by (rule measurable_compose[OF adaptedD[OF stopped_adapted[OF U]] hm]) (use t in simp)
      then show "?X t \<in> borel_measurable (Fa t)" using eq by simp
    qed
  qed
  obtain B where B: "0 \<le> B" "\<And>t w. \<xi> w \<in> U \<Longrightarrow> \<bar>?X t w\<bar> \<le> B"
  proof (rule dynkin_bounds[OF U clV cf cL])
    fix B assume "0 \<le> B" and "\<And>t w. \<xi> w \<in> U \<Longrightarrow> \<bar>f (Y (ito_stop ?\<tau> t w) w)\<bar> \<le> B"
    then show thesis by (intro that) simp_all
  qed
  have intX: "integrable M (?X t)" if t: "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[of M "\<lambda>w. B + \<bar>f (\<xi> w)\<bar>"])
    show "integrable M (\<lambda>w. B + \<bar>f (\<xi> w)\<bar>)" using int by (intro Bochner_Integration.integrable_add) simp_all
    show "?X t \<in> borel_measurable M" by (rule aug.measurable_F_imp_M[OF adaptedD[OF Xad]]) (use t in simp)
    show "AE w in M. norm (?X t w) \<le> norm (B + \<bar>f (\<xi> w)\<bar>)"
    proof (intro AE_I2)
      fix w
      show "norm (?X t w) \<le> norm (B + \<bar>f (\<xi> w)\<bar>)"
      proof (cases "\<xi> w \<in> U")
        case True then show ?thesis using B(2)[OF True, of t] B(1) by simp
      next
        case False then show ?thesis using stopped_initial[OF False, of t] B(1) by simp
      qed
    qed
  qed
  have Dm: "martingale M Fa 0 ?D" by (rule mart)
  interpret Dm: martingale M Fa 0 ?D by (rule Dm)
  have XD: "?X j w - ?X i w \<le> ?D j w - ?D i w" if ij: "0 \<le> i" "i \<le> j" for i j w
  proof -
    have "(LINT r:{0<..ito_stop ?\<tau> j w}|lborel. Lf (Y r w))
      \<le> (LINT r:{0<..ito_stop ?\<tau> i w}|lborel. Lf (Y r w))"
      by (rule generator_integral_decr[OF U cL gen ij])
    then show ?thesis unfolding ito_dynkin_process_def by simp
  qed
  show "supermartingale M Fa 0 ?X"
  proof (rule aug.afp.supermartingale_of_set_integral_ge)
    show "adapted_process M Fa 0 ?X" using Xad by (simp add: aug.adapted_iff_afp_adapted_process)
    show "\<And>i. 0 \<le> i \<Longrightarrow> integrable M (?X i)" by (rule intX)
    fix A i j assume i: "0 \<le> i" and ij: "i \<le> j" and A: "A \<in> sets (Fa i)"
    have j: "0 \<le> j" using i ij by simp
    have AM: "A \<in> sets M" using A aug.afp.sets_F_subset[OF i] by blast
    have sX: "\<And>k. 0 \<le> k \<Longrightarrow> set_integrable M A (?X k)"
      unfolding set_integrable_def by (rule integrable_mult_indicator[OF AM intX])
    have sD: "\<And>k. 0 \<le> k \<Longrightarrow> set_integrable M A (?D k)"
      unfolding set_integrable_def by (rule integrable_mult_indicator[OF AM Dm.integrable])
    have "(LINT w:A|M. (?X j w - ?X i w)) \<le> (LINT w:A|M. (?D j w - ?D i w))"
      by (rule set_integral_mono[OF set_integral_diff(1)[OF sX[OF j] sX[OF i]] set_integral_diff(1)[OF sD[OF j] sD[OF i]]])
        (use XD[OF i ij] in auto)
    moreover have "(LINT w:A|M. (?D j w - ?D i w)) = 0"
      using set_integral_diff(2)[OF sD[OF j] sD[OF i]] Dm.set_integral_eq[OF A i ij] by simp
    ultimately show "(LINT w:A|M. ?X j w) \<le> (LINT w:A|M. ?X i w)"
      using set_integral_diff(2)[OF sX[OF j] sX[OF i]] by simp
  qed
  show "\<And>t w. 0 \<le> ?X t w" by (rule nnX)
  show "\<And>w. continuous_on {0..} (\<lambda>t. ?X t w)" by (rule contX)
qed

section \<open>Ville's inequality along the solution\<close>

lemma stop_less_zeta:
  assumes U: "U \<in> ito_lsde_inner G"
  shows "ennreal (ito_stop (ito_exit_time Y U) t w) < \<zeta> w"
proof (cases "ito_exit_time Y U w < \<infinity>")
  case True
  have "ennreal (ito_stop (ito_exit_time Y U) t w) \<le> ito_exit_time Y U w" by simp
  also have "\<dots> < \<zeta> w" by (rule exit_less_zeta[OF U True])
  finally show ?thesis .
next
  case False
  then have "\<zeta> w = \<infinity>" using exit_le_zeta[OF U, of w] by (simp add: not_less top_unique)
  then show ?thesis by (simp add: min_less_iff_disj)
qed

lemma ville_lsde_strict_event_gen:
  fixes f Lf :: "'v \<Rightarrow> real"
  assumes V: "open V" "G \<subseteq> V" and cf: "continuous_on V f" and cL: "continuous_on G Lf"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> Lf x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and mart: "\<And>U. U \<in> ito_lsde_inner G \<Longrightarrow>
      martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f Lf)"
    and A: "A \<in> sets (Fa 0)"
  shows "{w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
proof -
  let ?U = "ito_lsde_exhaust G"
  let ?\<tau> = "\<lambda>n. ito_exit_time Y (?U n)"
  let ?X = "\<lambda>n t w. f (Y (ito_stop (?\<tau> n) t w) w)"
  let ?E = "\<lambda>n. {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. c < ?X n t w)}"
  let ?Eall = "{w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))}"
  have Uin: "\<And>n. ?U n \<in> ito_lsde_inner G" by (rule ito_lsde_exhaust_inner[OF open_G])
  have UG: "\<And>n. ?U n \<subseteq> G" using Uin closure_subset unfolding ito_lsde_inner_def by blast
  have clUG: "\<And>n. closure (?U n) \<subseteq> G" using Uin unfolding ito_lsde_inner_def by blast
  have nn0: "\<And>w. 0 \<le> f (\<xi> w)" using nn initial_G by blast
  have ville: "?E n \<in> sets M" "c * measure M (?E n) \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)" for n
  proof -
    have sm: "supermartingale M Fa 0 (?X n)" and nnX: "\<And>t w. 0 \<le> ?X n t w"
      and cX: "\<And>w. continuous_on {0..} (\<lambda>t. ?X n t w)"
      using dynkin_supermartingale_gen[OF Uin V cf continuous_on_subset[OF cL clUG[of n]] _ nn0 _ int mart[OF Uin]]
        nn gen UG by blast+
    have rc: "continuous (at_right t) (\<lambda>s. ?X n s w)" if t0: "0 \<le> t" for t w
    proof -
      have "continuous (at t within {0..}) (\<lambda>s. ?X n s w)"
        by (rule continuous_on_imp_continuous_within[OF cX order_refl]) (use t0 in simp)
      then have "continuous (at t within {t<..}) (\<lambda>s. ?X n s w)"
        by (rule continuous_within_subset) (use t0 in auto)
      then show ?thesis .
    qed
    have smA: "supermartingale M Fa 0 (\<lambda>t w. indicator A w * ?X n t w)"
      by (rule supermartingale_indicator_initial[OF sm A])
    have nnA: "\<And>t w. 0 \<le> t \<Longrightarrow> w \<in> space M \<Longrightarrow> 0 \<le> indicator A w * ?X n t w"
      using nnX by (simp add: indicator_def)
    have rcA: "\<And>w t. w \<in> space M \<Longrightarrow> 0 \<le> t \<Longrightarrow> continuous (at_right t) (\<lambda>s. indicator A w * ?X n s w)"
      by (intro continuous_intros rc)
    have eq: "{w\<in>space M. \<exists>t\<ge>0. c < indicator A w * ?X n t w} = ?E n"
      using c by (auto simp: indicator_def)
    note v = ville_continuous[OF smA c nnA rcA]
    show "?E n \<in> sets M" using v(3) eq by simp
    show "c * measure M (?E n) \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)" using v(4) eq by (simp add: initial)
  qed
  have fm: "finite_measure M" by intro_locales
  have zeta_SUP: "\<zeta> w = (\<Squnion>n. ?\<tau> n w)" for w
    unfolding lifetime[of w] by (rule ito_lsde_SUP_exhaust[OF open_G])
  have EU: "?Eall = (\<Union>n. ?E n)"
  proof (intro set_eqI iffI)
    fix w assume "w \<in> ?Eall"
    then obtain t where w: "w \<in> space M" and wA: "w \<in> A" and t: "0 \<le> t" "ennreal t < \<zeta> w" "c < f (Y t w)" by blast
    from t(2) have "ennreal t < (\<Squnion>n. ?\<tau> n w)" unfolding zeta_SUP .
    then obtain n where n: "ennreal t < ?\<tau> n w" unfolding less_SUP_iff by blast
    have "ito_stop (?\<tau> n) t w = t" by (rule ito_stop_unreached[where \<tau>="?\<tau> n", OF t(1) less_imp_le[OF n]])
    then show "w \<in> (\<Union>n. ?E n)" using w wA t(1,3) by (auto intro!: exI[of _ n] exI[of _ t])
  next
    fix w assume "w \<in> (\<Union>n. ?E n)"
    then obtain n t where w: "w \<in> space M" and wA: "w \<in> A" and t: "0 \<le> t" "c < ?X n t w" by blast
    show "w \<in> ?Eall"
      using w wA t(2) stop_less_zeta[OF Uin, of n t w] by (auto intro!: exI[of _ "ito_stop (?\<tau> n) t w"])
  qed
  have inc: "incseq ?E"
  proof (rule incseq_SucI, rule subsetI)
    fix n w assume "w \<in> ?E n"
    then obtain t where w: "w \<in> space M" and wA: "w \<in> A" and t: "0 \<le> t" "c < ?X n t w" by blast
    let ?t = "ito_stop (?\<tau> n) t w"
    have sub: "?U n \<subseteq> ?U (Suc n)" using incseq_ito_lsde_exhaust[of G] by (simp add: incseq_Suc_iff)
    have le: "?\<tau> n w \<le> ?\<tau> (Suc n) w" by (rule ito_exit_time_mono[OF sub])
    have "ennreal ?t \<le> ?\<tau> n w" by simp
    then have "ennreal ?t \<le> ?\<tau> (Suc n) w" by (rule order_trans[OF _ le])
    then have "ito_stop (?\<tau> (Suc n)) ?t w = ?t" by (rule ito_stop_unreached[where \<tau>="?\<tau> (Suc n)", OF ito_stop_nonneg])
    then show "w \<in> ?E (Suc n)" using w wA t(2) by (auto intro!: exI[of _ ?t])
  qed
  show "?Eall \<in> sets M" unfolding EU
    by (rule sets.countable_UN) (use ville(1) in auto)
  have lim: "(\<lambda>n. measure M (?E n)) \<longlonglongrightarrow> measure M (\<Union>n. ?E n)"
    by (rule finite_measure.finite_Lim_measure_incseq[OF fm _ inc]) (use ville(1) in auto)
  have "(\<lambda>n. c * measure M (?E n)) \<longlonglongrightarrow> c * measure M (\<Union>n. ?E n)"
    by (intro tendsto_intros lim)
  then show "c * measure M ?Eall \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)" unfolding EU
    by (rule LIMSEQ_le_const2) (use ville(2) in auto)
qed


theorem ville_lsde_event_gen:
  fixes f Lf :: "'v \<Rightarrow> real"
  assumes V: "open V" "G \<subseteq> V" and cf: "continuous_on V f" and cL: "continuous_on G Lf"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> Lf x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and mart: "\<And>U. U \<in> ito_lsde_inner G \<Longrightarrow>
      martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f Lf)"
    and A: "A \<in> sets (Fa 0)"
  shows "{w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
proof -
  let ?E = "\<lambda>d. {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> d < f (Y t w))}"
  let ?F = "{w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))}"
  let ?d = "\<lambda>k. c * (1 + - inverse (real (Suc (Suc k))))"
  let ?I = "\<integral>w. indicator A w * f (\<xi> w) \<partial>M"
  have fm: "finite_measure M" by intro_locales
  have st: "?E d \<in> sets M" "d * measure M (?E d) \<le> ?I" if "0 < d" for d
    using ville_lsde_strict_event_gen[OF V cf cL nn gen int that mart A] by blast+
  have inv: "inverse (real (Suc (Suc k))) \<le> 1 / 2" for k
  proof -
    have "(2::real) \<le> real (Suc (Suc k))" by simp
    then show ?thesis by (simp add: inverse_eq_divide divide_le_cancel frac_le)
  qed
  have invpos: "0 < inverse (real (Suc (Suc k)))" for k by simp
  have dpos: "0 < ?d k" for k using inv[of k] c by (intro mult_pos_pos) (auto simp: algebra_simps)
  have dlt: "?d k < c" for k using invpos[of k] c by (simp add: algebra_simps)
  have FE: "?F = (\<Inter>k. ?E (?d k))"
  proof (intro set_eqI iffI)
    fix w assume w: "w \<in> ?F"
    then show "w \<in> (\<Inter>k. ?E (?d k))" using dlt by auto
  next
    fix w assume w: "w \<in> (\<Inter>k. ?E (?d k))"
    then have ws: "w \<in> space M" and wA: "w \<in> A" by auto
    have "\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)" if c': "c' < c" for c'
    proof -
      obtain k where k: "c / (c - c') < real k" using reals_Archimedean2 by blast
      have "c / (c - c') < real (Suc (Suc k))" using k by simp
      then have "c < (c - c') * real (Suc (Suc k))" using c' by (simp add: divide_less_eq mult.commute)
      then have "c' < ?d k"
        using c' c by (simp add: algebra_simps inverse_eq_divide field_simps)
      moreover obtain t where "0 \<le> t" "ennreal t < \<zeta> w" "?d k < f (Y t w)" using w by blast
      ultimately show ?thesis by (auto intro!: exI[of _ t])
    qed
    then show "w \<in> ?F" using ws wA by blast
  qed
  have Fm: "?F \<in> sets M" unfolding FE
    by (rule sets.countable_INT) (use st(1)[OF dpos] in auto)
  have Fb: "c * measure M ?F \<le> ?I"
  proof -
    have lim0: "(\<lambda>k. c * (1 + - inverse (real (Suc k)))) \<longlonglongrightarrow> c" by (rule LIMSEQ_inverse_real_of_nat_add_minus_mult)
    then have "?d \<longlonglongrightarrow> c" by (rule LIMSEQ_Suc)
    then have lim: "(\<lambda>k. ?d k * measure M ?F) \<longlonglongrightarrow> c * measure M ?F" by (intro tendsto_intros)
    have each: "\<forall>k. ?d k * measure M ?F \<le> ?I"
    proof (intro allI)
      fix k
      have sk: "?F \<subseteq> ?E (?d k)" unfolding FE by blast
      have "measure M ?F \<le> measure M (?E (?d k))" by (rule finite_measure.finite_measure_mono[OF fm sk st(1)[OF dpos]])
      then have "?d k * measure M ?F \<le> ?d k * measure M (?E (?d k))" using dpos[of k] by (intro mult_left_mono) simp_all
      also have "\<dots> \<le> ?I" by (rule st(2)[OF dpos])
      finally show "?d k * measure M ?F \<le> ?I" .
    qed
    show ?thesis by (rule LIMSEQ_le_const2[OF lim]) (use each in auto)
  qed
  show "?E c \<in> sets M" "c * measure M (?E c) \<le> ?I" using st[OF c] by blast+
  show "?F \<in> sets M" by (rule Fm)
  show "c * measure M ?F \<le> ?I" by (rule Fb)
qed

text \<open>The unweighted bounds are the case @{term "A = space M"}.\<close>

lemma ville_lsde_space_weight: "space M \<in> sets (Fa 0)" "(\<integral>w. indicator (space M) w * g w \<partial>M) = (\<integral>w. g w \<partial>M)"
  for g :: "'a \<Rightarrow> real"
  by (metis sets.top space_ito_augment) (rule Bochner_Integration.integral_cong; simp)

lemma ville_lsde_strict_gen:
  fixes f Lf :: "'v \<Rightarrow> real"
  assumes V: "open V" "G \<subseteq> V" and cf: "continuous_on V f" and cL: "continuous_on G Lf"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> Lf x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and mart: "\<And>U. U \<in> ito_lsde_inner G \<Longrightarrow>
      martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f Lf)"
  shows "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
  using ville_lsde_strict_event_gen[OF V cf cL nn gen int c mart ville_lsde_space_weight(1)]
  by (simp_all add: ville_lsde_space_weight(2))

theorem ville_lsde_gen:
  fixes f Lf :: "'v \<Rightarrow> real"
  assumes V: "open V" "G \<subseteq> V" and cf: "continuous_on V f" and cL: "continuous_on G Lf"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> Lf x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and mart: "\<And>U. U \<in> ito_lsde_inner G \<Longrightarrow>
      martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f Lf)"
  shows "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
proof -
  let ?F = "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)}"
  let ?I = "\<integral>w. f (\<xi> w) \<partial>M"
  have fm: "finite_measure M" by intro_locales
  note e = ville_lsde_event_gen[OF V cf cL nn gen int c mart ville_lsde_space_weight(1)]
  have Fm: "?F \<in> sets M" and Fb: "c * measure M ?F \<le> ?I"
    using e(3,4) by (simp_all add: ville_lsde_space_weight(2))
  show "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<in> sets M"
    "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<le> ?I"
    using ville_lsde_strict_gen[OF V cf cL nn gen int c mart] by blast+
  show "?F \<in> sets M" by (rule Fm)
  show "c * measure M ?F \<le> ?I" by (rule Fb)
  have sub: "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<subseteq> ?F" by force
  have "measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> measure M ?F"
    by (rule finite_measure.finite_measure_mono[OF fm sub Fm])
  then have "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> c * measure M ?F"
    using c by (intro mult_left_mono) simp_all
  then show "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> ?I" using Fb by linarith
qed

end

subsection \<open>The scalar equation\<close>

context ito_lsde_process
begin

lemma generator_continuous_on:
  assumes V: "S \<subseteq> V" "S \<subseteq> G" and f: "ito_c2_on V f f' f''"
  shows "continuous_on S (ito_generator b \<sigma> f' f'')"
proof -
  have cb: "continuous_on G b" "continuous_on G \<sigma>" by (rule ito_lsde_coeffs_continuous_on[OF open_G coeffs])+
  have cf: "continuous_on V f'" "continuous_on V f''"
    using ito_c2_on_continuous_on(2)[OF f] ito_c2_onD(3)[OF f] by blast+
  show ?thesis
    by (intro continuous_on_ito_generator continuous_on_subset[OF cb(1) V(2)] continuous_on_subset[OF cb(2) V(2)]
        continuous_on_subset[OF cf(1) V(1)] continuous_on_subset[OF cf(2) V(1)])
qed

lemma dynkin_martingale_inner:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on V f f' f''" and U: "U \<in> ito_lsde_inner G"
  shows "martingale M Fa 0 (ito_dynkin_process Y (ito_exit_time Y U) f (ito_generator b \<sigma> f' f''))"
proof -
  have "closure U \<subseteq> V" using U V(2) unfolding ito_lsde_inner_def by blast
  then show ?thesis by (rule dynkin_martingale[OF U V(1) _ f])
qed

theorem dynkin_supermartingale:
  assumes U: "U \<in> ito_lsde_inner G" and V: "open V" "G \<subseteq> V" and f: "ito_c2_on V f f' f''"
    and nn: "\<And>x. x \<in> U \<Longrightarrow> 0 \<le> f x" and nn0: "\<And>w. 0 \<le> f (\<xi> w)"
    and gen: "\<And>x. x \<in> U \<Longrightarrow> ito_generator b \<sigma> f' f'' x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))"
  shows "supermartingale M Fa 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
    and "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)"
    and "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))"
proof -
  have clG: "closure U \<subseteq> G" using U unfolding ito_lsde_inner_def by blast
  have cL: "continuous_on (closure U) (ito_generator b \<sigma> f' f'')"
    by (rule generator_continuous_on[OF _ clG f]) (use clG V(2) in blast)
  note r = dynkin_supermartingale_gen[OF U V ito_c2_on_continuous_on(1)[OF f] cL nn nn0 gen int
      dynkin_martingale_inner[OF V f U]]
  show "supermartingale M Fa 0 (\<lambda>t w. f (Y (ito_stop (ito_exit_time Y U) t w) w))" by (rule r(1))
  show "\<And>t w. 0 \<le> f (Y (ito_stop (ito_exit_time Y U) t w) w)" by (rule r(2))
  show "\<And>w. continuous_on {0..} (\<lambda>t. f (Y (ito_stop (ito_exit_time Y U) t w) w))" by (rule r(3))
qed

theorem ville_lsde_event:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on V f f' f''"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> ito_generator b \<sigma> f' f'' x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
    and A: "A \<in> sets (Fa 0)"
  shows "{w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<in> sets M"
    and "c * measure M {w\<in>space M. w \<in> A \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w))} \<le> (\<integral>w. indicator A w * f (\<xi> w) \<partial>M)"
  using ville_lsde_event_gen[OF V ito_c2_on_continuous_on(1)[OF f] generator_continuous_on[OF V(2) order_refl f]
        nn gen int c dynkin_martingale_inner[OF V f] A] by blast+

theorem ville_lsde:
  assumes V: "open V" "G \<subseteq> V" and f: "ito_c2_on V f f' f''"
    and nn: "\<And>x. x \<in> G \<Longrightarrow> 0 \<le> f x"
    and gen: "\<And>x. x \<in> G \<Longrightarrow> ito_generator b \<sigma> f' f'' x \<le> 0"
    and int: "integrable M (\<lambda>w. f (\<xi> w))" and c: "0 < c"
  shows "{w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<in> sets M"
    and "c * measure M {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
    and "c * measure M {w\<in>space M. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c \<le> f (Y t w)} \<le> (\<integral>w. f (\<xi> w) \<partial>M)"
  using ville_lsde_gen[OF V ito_c2_on_continuous_on(1)[OF f] generator_continuous_on[OF V(2) order_refl f]
        nn gen int c dynkin_martingale_inner[OF V f]] by blast+

end

end
