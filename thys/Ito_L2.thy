theory Ito_L2
  imports Ito_Isometry "Lp.Lp"
begin

section \<open>Terminal integration in bracket-energy L2\<close>

abbreviation ito_L2_space where "ito_L2_space N \<equiv> space\<^sub>N (Lp_space 2 N)"

abbreviation ito_L2_dist where "ito_L2_dist N f g \<equiv> Norm (Lp_space 2 N) (f - g)"

lemma ito_L2_space_iff:
  "f \<in> ito_L2_space N \<longleftrightarrow> f \<in> borel_measurable N \<and> integrable N (\<lambda>x. (f x)^2)"
proof -
  have eq: "\<bar>r\<bar> powr (2::real) = r^2" for r :: real
    using powr_realpow'[of "\<bar>r\<bar>" 2] by simp
  show ?thesis using Lp_space[of 2 N] by (simp add: eq)
qed

lemma ito_L2_dist_sq:
  assumes "f \<in> ito_L2_space N" "g \<in> ito_L2_space N"
  shows "(ito_L2_dist N f g)^2 = integral\<^sup>L N (\<lambda>x. (f x - g x)^2)"
proof -
  have eq: "r powr (2::real) = r^2" if "0 \<le> r" for r :: real
    using powr_realpow'[OF that, of 2] by simp
  have "(f - g) \<in> ito_L2_space N" using assms by simp
  then have m: "(f - g) \<in> borel_measurable N" using ito_L2_space_iff by blast
  show ?thesis using Lp_Norm(2)[of 2 "f - g" N] m
    by (simp add: eq minus_fun_def)
qed

lemma ito_L2_bounded_mult:
  fixes c f :: "'a \<Rightarrow> real"
  assumes c: "c \<in> borel_measurable N" and B: "0 \<le> B" "AE z in N. \<bar>c z\<bar> \<le> B"
    and f: "f \<in> ito_L2_space N"
  shows "(\<lambda>z. c z * f z) \<in> ito_L2_space N"
proof -
  have fm: "f \<in> borel_measurable N" and fi: "integrable N (\<lambda>z. (f z)^2)"
    using f by (simp_all add: ito_L2_space_iff)
  have m: "(\<lambda>z. c z * f z) \<in> borel_measurable N" using c fm by measurable
  show ?thesis unfolding ito_L2_space_iff
  proof (intro conjI m, rule Bochner_Integration.integrable_bound)
    show "integrable N (\<lambda>z. B^2 * (f z)^2)" using fi by simp
    show "(\<lambda>z. (c z * f z)^2) \<in> borel_measurable N" by (rule borel_measurable_power[OF m])
    show "AE z in N. norm ((c z * f z)^2) \<le> norm (B^2 * (f z)^2)"
      using B(2) by eventually_elim
        (simp only: real_norm_def abs_of_nonneg[OF zero_le_power2]
          abs_of_nonneg[OF mult_nonneg_nonneg[OF zero_le_power2 zero_le_power2]] power_mult_distrib,
         rule mult_right_mono, simp_all add: power2_le_iff_abs_le abs_of_nonneg[OF B(1)])
  qed
qed

lemma ito_L2_dist_bounded_mult_le:
  fixes c f g :: "'a \<Rightarrow> real"
  assumes c: "c \<in> borel_measurable N" and B: "0 \<le> B" "AE z in N. \<bar>c z\<bar> \<le> B"
    and fg: "f \<in> ito_L2_space N" "g \<in> ito_L2_space N"
  shows "ito_L2_dist N (\<lambda>z. c z * f z) (\<lambda>z. c z * g z) \<le> B * ito_L2_dist N f g"
proof -
  let ?d = "\<lambda>z. (f z - g z)^2" and ?e = "\<lambda>z. (c z * f z - c z * g z)^2"
  note cf = ito_L2_bounded_mult[OF c B fg(1)] and cg = ito_L2_bounded_mult[OF c B fg(2)]
  have i: "integrable N ?d" using spaceN_diff[OF fg] by (simp add: ito_L2_space_iff minus_fun_def)
  have j: "integrable N ?e" using spaceN_diff[OF cf cg] by (simp add: ito_L2_space_iff minus_fun_def)
  have le: "integral\<^sup>L N ?e \<le> integral\<^sup>L N (\<lambda>z. B^2 * ?d z)"
  proof (rule integral_mono_AE[OF j])
    show "integrable N (\<lambda>z. B^2 * ?d z)" using i by simp
    show "AE z in N. ?e z \<le> B^2 * ?d z" using B(2) by eventually_elim
      (simp only: right_diff_distrib[symmetric] power_mult_distrib,
       rule mult_right_mono, simp_all add: power2_le_iff_abs_le abs_of_nonneg[OF B(1)])
  qed
  then have "(ito_L2_dist N (\<lambda>z. c z * f z) (\<lambda>z. c z * g z))^2 \<le> (B * ito_L2_dist N f g)^2"
    unfolding power_mult_distrib ito_L2_dist_sq[OF cf cg] ito_L2_dist_sq[OF fg] by simp
  then show ?thesis using B(1) by (simp add: power2_le_iff_abs_le abs_mult)
qed

lemma ito_L2_dist_zero_iff:
  assumes "f \<in> ito_L2_space N" "g \<in> ito_L2_space N"
  shows "ito_L2_dist N f g = 0 \<longleftrightarrow> (AE x in N. f x = g x)"
proof -
  have fg: "(f - g) \<in> ito_L2_space N" using assms by simp
  have m: "(f - g) \<in> borel_measurable N" using fg ito_L2_space_iff by blast
  have "ito_L2_dist N f g = 0 \<longleftrightarrow> f - g \<in> zero_space\<^sub>N (Lp_space 2 N)"
    using fg by (simp add: zero_spaceN_iff')
  also have "... \<longleftrightarrow> (AE x in N. f x = g x)"
    using m by (simp add: Lp_zero_space[of 2 N, simplified ennreal_numeral] minus_fun_def)
  finally show ?thesis .
qed

lemma ito_L2_dist_commute: "ito_L2_dist N f g = ito_L2_dist N g f"
  by (metis Norm_uminus minus_diff_eq)

lemma ito_L2_dist_triangle:
  assumes "f \<in> ito_L2_space N" "g \<in> ito_L2_space N"
  shows "ito_L2_dist N f h \<le> ito_L2_dist N f g + ito_L2_dist N g h"
proof -
  have "(f - g) \<in> ito_L2_space N" using assms by simp
  from Norm_triangular_ineq[OF this, of "g - h"] Lp(2)[of 2 N]
  show ?thesis by (simp add: ennreal_numeral)
qed

definition ito_L2_class where
  "ito_L2_class N f = {g \<in> ito_L2_space N. AE x in N. g x = f x}"

lemma ito_L2_class_eq_iff:
  assumes "f \<in> ito_L2_space N" "g \<in> ito_L2_space N"
  shows "ito_L2_class N f = ito_L2_class N g \<longleftrightarrow> (AE x in N. f x = g x)"
proof
  have "f \<in> ito_L2_class N f" using assms by (simp add: ito_L2_class_def)
  moreover assume "ito_L2_class N f = ito_L2_class N g"
  ultimately have "f \<in> ito_L2_class N g" by simp
  then show "AE x in N. f x = g x" by (simp add: ito_L2_class_def)
next
  assume ae: "AE x in N. f x = g x"
  have "(AE x in N. h x = f x) \<longleftrightarrow> (AE x in N. h x = g x)" for h
  proof
    assume "AE x in N. h x = f x"
    with ae show "AE x in N. h x = g x" by eventually_elim simp
  next
    assume "AE x in N. h x = g x"
    with ae show "AE x in N. h x = f x" by eventually_elim simp
  qed
  then show "ito_L2_class N f = ito_L2_class N g" by (auto simp: ito_L2_class_def)
qed

lemma ito_L2_dist_tendsto:
  assumes f: "\<And>n::nat. f n \<in> ito_L2_space N" and g: "\<And>n. g n \<in> ito_L2_space N"
    and F: "F \<in> ito_L2_space N" and G: "G \<in> ito_L2_space N"
    and l: "(\<lambda>n. ito_L2_dist N (f n) F) \<longlonglongrightarrow> 0" "(\<lambda>n. ito_L2_dist N (g n) G) \<longlonglongrightarrow> 0"
  shows "(\<lambda>n. ito_L2_dist N (f n) (g n)) \<longlonglongrightarrow> ito_L2_dist N F G"
proof -
  let ?d = "ito_L2_dist N"
  have tri: "?d a d \<le> ?d a b + ?d b c + ?d c d" if "a \<in> ito_L2_space N" "b \<in> ito_L2_space N" "c \<in> ito_L2_space N" for a b c d
    using ito_L2_dist_triangle[OF that(1,2), of d] ito_L2_dist_triangle[OF that(2,3), of d]
    by linarith
  let ?err = "\<lambda>n. ?d (f n) F + ?d (g n) G"
  have z: "?err \<longlonglongrightarrow> 0" using tendsto_add[OF l] by simp
  show ?thesis
  proof (rule tendsto_sandwich[where f="\<lambda>n. ?d F G - ?err n" and h="\<lambda>n. ?d F G + ?err n"])
    show "eventually (\<lambda>n. ?d F G - ?err n \<le> ?d (f n) (g n)) sequentially"
    proof (rule eventuallyI)
      fix n
      have "?d F G \<le> ?d F (f n) + ?d (f n) (g n) + ?d (g n) G"
        by (rule tri[OF F f g])
      then show "?d F G - ?err n \<le> ?d (f n) (g n)"
        unfolding ito_L2_dist_commute[of N F "f n"] by linarith
    qed
    show "eventually (\<lambda>n. ?d (f n) (g n) \<le> ?d F G + ?err n) sequentially"
    proof (rule eventuallyI)
      fix n
      have "?d (f n) (g n) \<le> ?d (f n) F + ?d F G + ?d G (g n)" by (rule tri[OF f F G])
      then show "?d (f n) (g n) \<le> ?d F G + ?err n"
        unfolding ito_L2_dist_commute[of N G "g n"] by linarith
    qed
    show "(\<lambda>n. ?d F G - ?err n) \<longlonglongrightarrow> ?d F G"
      using tendsto_diff[OF tendsto_const z, of "?d F G"] by simp
    show "(\<lambda>n. ?d F G + ?err n) \<longlonglongrightarrow> ?d F G"
      using tendsto_add[OF tendsto_const z, of "?d F G"] by simp
  qed
qed

lemma ito_L2_dist_linear_le:
  assumes "f \<in> ito_L2_space N" "g \<in> ito_L2_space N"
  shows "ito_L2_dist N (c *\<^sub>R f + d *\<^sub>R h) (c *\<^sub>R g + d *\<^sub>R k)
    \<le> \<bar>c\<bar> * ito_L2_dist N f g + \<bar>d\<bar> * ito_L2_dist N h k"
proof -
  have split: "(c *\<^sub>R f + d *\<^sub>R h) - (c *\<^sub>R g + d *\<^sub>R k) = c *\<^sub>R (f - g) + d *\<^sub>R (h - k)"
    by (simp add: scaleR_diff_right)
  have s: "c *\<^sub>R (f-g) \<in> ito_L2_space N" using assms by simp
  show ?thesis using Norm_triangular_ineq[OF s, of "d *\<^sub>R (h-k)"] Lp(2)[of 2 N]
    by (simp add: split Norm_cmult ennreal_numeral)
qed

lemma ito_L2_linear_tendsto:
  assumes f: "\<And>n::nat. f n \<in> ito_L2_space N" and F: "F \<in> ito_L2_space N"
    and l: "(\<lambda>n. ito_L2_dist N (f n) F) \<longlonglongrightarrow> 0" "(\<lambda>n. ito_L2_dist N (g n) G) \<longlonglongrightarrow> 0"
  shows "(\<lambda>n. ito_L2_dist N (c *\<^sub>R f n + d *\<^sub>R g n) (c *\<^sub>R F + d *\<^sub>R G)) \<longlonglongrightarrow> 0"
proof (rule tendsto_sandwich[where f="\<lambda>_. 0" and h="\<lambda>n. \<bar>c\<bar> * ito_L2_dist N (f n) F + \<bar>d\<bar> * ito_L2_dist N (g n) G"])
  show "eventually (\<lambda>n. 0 \<le> ito_L2_dist N (c *\<^sub>R f n + d *\<^sub>R g n) (c *\<^sub>R F + d *\<^sub>R G)) sequentially" by simp
  show "eventually (\<lambda>n. ito_L2_dist N (c *\<^sub>R f n + d *\<^sub>R g n) (c *\<^sub>R F + d *\<^sub>R G) \<le>
    \<bar>c\<bar> * ito_L2_dist N (f n) F + \<bar>d\<bar> * ito_L2_dist N (g n) G) sequentially"
    by (intro eventuallyI ito_L2_dist_linear_le f F)
  show "(\<lambda>_. 0) \<longlonglongrightarrow> (0::real)" by simp
  have "(\<lambda>n. \<bar>c\<bar> * ito_L2_dist N (f n) F + \<bar>d\<bar> * ito_L2_dist N (g n) G) \<longlonglongrightarrow> \<bar>c\<bar>*0 + \<bar>d\<bar>*0"
    by (intro tendsto_intros l)
  then show "(\<lambda>n. \<bar>c\<bar> * ito_L2_dist N (f n) F + \<bar>d\<bar> * ito_L2_dist N (g n) G) \<longlonglongrightarrow> 0" by simp
qed

lemma ito_L2_complete:
  assumes f: "\<And>n. f n \<in> ito_L2_space N" and c: "cauchy_in\<^sub>N (Lp_space 2 N) f"
  obtains F where "F \<in> ito_L2_space N" "(\<lambda>n. ito_L2_dist N (f n) F) \<longlonglongrightarrow> 0"
proof -
  let ?Q = "Lp_space 2 N"
  have c': "cauchy_ine\<^sub>N ?Q f" by (rule cauchy_ine_in[OF f, THEN iffD2, OF c])
  obtain F where F: "tendsto_ine\<^sub>N ?Q f F" using Lp_complete[of 2 N] c' unfolding complete\<^sub>N_def by blast
  then have z: "(\<lambda>n. eNorm ?Q (f n - F)) \<longlonglongrightarrow> 0" unfolding tendsto_ine\<^sub>N_def .
  have "eventually (\<lambda>n. eNorm ?Q (f n - F) < 1) sequentially"
    by (rule order_tendstoD(2)[OF z]) simp
  then obtain n where "eNorm ?Q (f n - F) < 1" unfolding eventually_sequentially by blast
  then have d: "f n - F \<in> ito_L2_space N" unfolding spaceN_iff by (auto intro: less_trans)
  have "f n - (f n - F) \<in> ito_L2_space N" by (rule spaceN_diff[OF f d])
  then have Fr: "F \<in> ito_L2_space N" by simp
  show thesis using that[OF Fr] tendsto_ine_in[OF f Fr, THEN iffD1, OF F] unfolding tendsto_in\<^sub>N_def by blast
qed

lemma (in finite_measure) measure_dense_algebra:
  assumes gen: "sets M = sigma_sets (space M) G" and G: "G \<subseteq> U"
    and U: "U \<subseteq> sets M" "{} \<in> U"
      "\<And>E. E \<in> U \<Longrightarrow> space M - E \<in> U"
      "\<And>E D. E \<in> U \<Longrightarrow> D \<in> U \<Longrightarrow> E \<union> D \<in> U"
    and E: "E \<in> sets M" and e: "0 < e"
  shows "\<exists>D\<in>U. measure M ((E - D) \<union> (D - E)) < e"
proof -
  let ?err = "\<lambda>E D. (E - D) \<union> (D - E)"
  have fin: "(\<Union>i\<in>I. D i) \<in> U" if "finite I" "\<And>i. i \<in> I \<Longrightarrow> D i \<in> U" for I D
    using that by (induction I) (auto intro: U(2,4))
  have m: "D \<in> sets M" if "D \<in> U" for D using that U(1) by blast
  have sub: "D \<subseteq> space M" if "D \<in> U" for D using sets.sets_into_space[OF m[OF that]] .
  show ?thesis using E e unfolding gen
  proof (induction arbitrary: e rule: sigma_sets.induct)
    case (Basic E e)
    from Basic.hyps have "E \<in> U" using G by blast
    with Basic.prems show ?case by (intro bexI[of _ E]) simp_all
  next
    case (Empty e)
    with U(2) show ?case by (intro bexI[of _ "{}"]) simp_all
  next
    case (Compl E e)
    from Compl.IH[OF Compl.prems] obtain D where D: "D \<in> U" "measure M (?err E D) < e" by blast
    have "E \<subseteq> space M" using Compl.hyps gen sets.space_closed[of M] by auto
    with sub[OF D(1)] have "?err (space M - E) (space M - D) = ?err E D" by blast
    with D U(3)[OF D(1)] show ?case by (intro bexI[of _ "space M - D"]) simp_all
  next
    case (Union E e)
    let ?P = "\<lambda>n. (\<Union>i<n::nat. E i)"
    let ?Q = "\<Union>i. E i"
    have Em [measurable]: "E i \<in> sets M" for i using Union.hyps gen by auto
    have Pm [measurable]: "?P n \<in> sets M" for n by simp
    have Qm [measurable]: "?Q \<in> sets M" by simp
    have eq: "(\<Union>n. ?P n) = ?Q" by (auto intro!: lessI)
    have inc: "incseq ?P" unfolding incseq_def by (auto intro: less_le_trans)
    have rng: "range ?P \<subseteq> sets M" using Pm by blast
    have lim: "(\<lambda>n. measure M (?P n)) \<longlonglongrightarrow> measure M ?Q"
      using finite_Lim_measure_incseq[OF rng inc] unfolding eq .
    have half: "0 < e / 2" using Union.prems by simp
    from LIMSEQ_D[OF lim half] obtain n where "\<forall>k\<ge>n. norm (measure M (?P k) - measure M ?Q) < e / 2" ..
    then have "norm (measure M (?P n) - measure M ?Q) < e / 2" by simp
    moreover have "measure M (?Q - ?P n) = measure M ?Q - measure M (?P n)"
      by (rule measure_Diff) auto
    ultimately have tail: "measure M (?Q - ?P n) < e/2" by (simp only: real_norm_def abs_less_iff, linarith)
    let ?d = "(e / 2) / real (Suc n)"
    have d: "0 < ?d" using Union.prems by simp
    obtain D where D: "D i \<in> U" "measure M (?err (E i) (D i)) < ?d" for i
      using Union.IH[OF d] by metis
    let ?V = "\<Union>i<n. D i"
    have V: "?V \<in> U" by (rule fin) (auto intro: D)
    have Vm: "?V \<in> sets M" using m[OF V] .
    have dm [measurable]: "D i \<in> sets M" for i using m[OF D(1)] .
    have errm: "?err (E i) (D i) \<in> sets M" for i by (intro sets.Un sets.Diff Em dm)
    have um: "(\<Union>i<n. ?err (E i) (D i)) \<in> sets M" using errm by simp
    have "?err ?Q ?V \<subseteq> (?Q - ?P n) \<union> (\<Union>i<n. ?err (E i) (D i))" by blast
    then have "measure M (?err ?Q ?V) \<le> measure M ((?Q - ?P n) \<union> (\<Union>i<n. ?err (E i) (D i)))"
      by (intro measure_mono_fmeasurable sets.Un sets.Diff Qm Vm Pm um) (simp_all add: fmeasurable_eq_sets)
    also have "\<dots> \<le> measure M (?Q - ?P n) + measure M (\<Union>i<n. ?err (E i) (D i))"
      by (intro measure_Un_le sets.Diff Qm Pm um)
    also have "\<dots> \<le> measure M (?Q - ?P n) + (\<Sum>i<n. measure M (?err (E i) (D i)))"
      by (intro add_left_mono finite_measure_subadditive_finite) (auto intro: errm)
    also have "\<dots> \<le> measure M (?Q - ?P n) + real n * ?d"
    proof (rule add_left_mono)
      have "(\<Sum>i<n. measure M (?err (E i) (D i))) \<le> (\<Sum>i<n. ?d)"
        by (rule sum_mono) (rule less_imp_le[OF D(2)])
      then show "(\<Sum>i<n. measure M (?err (E i) (D i))) \<le> real n * ?d" by simp
    qed
    also have "\<dots> < e"
    proof -
      have "real n * ?d \<le> real (Suc n) * ?d" using d by (intro mult_right_mono) auto
      also have "\<dots> = e/2" by (subst times_divide_eq_right, rule nonzero_mult_div_cancel_left, simp)
      finally show ?thesis using tail by linarith
    qed
    finally show ?case using V by blast
  qed
qed

context ito_horizon
begin

subsection \<open>Generators of the predictable trace\<close>

definition energy_rectangles where
  "energy_rectangles = insert {} {{s<..t} \<times> B | s t B. 0 \<le> s \<and> s < t \<and> t \<le> T \<and> B \<in> sets (F s)}"

lemma energy_rectanglesI:
  assumes "0 \<le> s" "s < t" "t \<le> T" "B \<in> sets (F s)"
  shows "{s<..t} \<times> B \<in> energy_rectangles"
  using assms unfolding energy_rectangles_def by blast

lemma energy_rectangles_carrier: "energy_rectangles \<subseteq> Pow energy_carrier"
  unfolding energy_rectangles_def using sets.space_closed[of "F _"]
  by (auto simp add: space_F)

lemma energy_carrier_in_rectangles: "energy_carrier \<in> energy_rectangles"
proof (cases "T = 0")
  case True
  have "{} \<in> energy_rectangles" unfolding energy_rectangles_def by simp
  with True show ?thesis by simp
next
  case False
  with horizon_nonnegative have "0 < T" by simp
  moreover have "space M \<in> sets (F 0)" using sets.top[of "F 0"] by (simp add: space_F)
  ultimately show ?thesis unfolding energy_rectangles_def by blast
qed

lemma sets_bracket_energy_rectangles:
  "sets bracket_energy = sigma_sets energy_carrier energy_rectangles"
proof -
  let ?G = "{{s<..t} \<times> B | B s t. B \<in> F s \<and> 0 \<le> s \<and> s < t} \<union> {{0} \<times> B | B. B \<in> F 0}"
  have sub: "?G \<subseteq> Pow ({0..} \<times> space M)"
    using sets.space_closed[of "F _"] by (auto simp add: space_F)
  have zero [simp]: "energy_carrier \<inter> ({0} \<times> B) = {}" for B by auto
  have trace: "(\<inter>) energy_carrier ` ?G = energy_rectangles"
  proof
    show "(\<inter>) energy_carrier ` ?G \<subseteq> energy_rectangles"
    proof
      fix Q assume "Q \<in> (\<inter>) energy_carrier ` ?G"
      then consider "Q = {}" | s t B where "Q = energy_carrier \<inter> ({s<..t} \<times> B)"
        "B \<in> sets (F s)" "0 \<le> s" "s < t" by auto
      then show "Q \<in> energy_rectangles"
      proof cases
        case 1 then show ?thesis by (simp add: energy_rectangles_def)
      next
        case (2 s t B)
        have "B \<subseteq> space M" using sets.sets_into_space[OF 2(2)] by (simp add: space_F)
        with 2 have eq: "Q = {s<..min t T} \<times> B" by auto
        show ?thesis
        proof (cases "s < min t T")
          case True
          from energy_rectanglesI[OF 2(3) True min.cobounded2 2(2)] show ?thesis unfolding eq .
        next
          case False
          with eq show ?thesis by (simp add: energy_rectangles_def)
        qed
      qed
    qed
    show "energy_rectangles \<subseteq> (\<inter>) energy_carrier ` ?G"
    proof
      fix Q assume "Q \<in> energy_rectangles"
      then consider "Q = {}" | s t B where "Q = {s<..t} \<times> B" "0 \<le> s" "s < t" "t \<le> T" "B \<in> sets (F s)"
        unfolding energy_rectangles_def by blast
      then show "Q \<in> (\<inter>) energy_carrier ` ?G"
      proof cases
        case 1
        have "{0::real} \<times> ({}::'a set) \<in> ?G" by blast
        with 1 show ?thesis by (intro image_eqI[of _ _ "{0::real} \<times> ({}::'a set)"]) auto
      next
        case (2 s t B)
        have "B \<subseteq> space M" using sets.sets_into_space[OF 2(5)] by (simp add: space_F)
        with 2 show ?thesis by (intro image_eqI[of _ _ "{s<..t} \<times> B"]) auto
      qed
    qed
  qed
  show ?thesis
    using restricted_sigma[OF energy_carrier_predictable[unfolded afp_predictable_sigma_sets] sub]
    unfolding sets_bracket_energy sets_restrict_space afp_predictable_sigma_sets trace .
qed

lemma energy_rectangles_Int_stable: "Int_stable energy_rectangles"
proof (rule Int_stableI)
  fix U V assume U: "U \<in> energy_rectangles" and V: "V \<in> energy_rectangles"
  show "U \<inter> V \<in> energy_rectangles"
  proof (cases "U = {} \<or> V = {}")
    case True then show ?thesis unfolding energy_rectangles_def by auto
  next
    case False
    with U V obtain s t p q B D where uv:
      "U = {s<..t} \<times> B" "V = {p<..q} \<times> D"
      "0 \<le> s" "s < t" "t \<le> T" "B \<in> sets (F s)"
      "0 \<le> p" "p < q" "q \<le> T" "D \<in> sets (F p)"
      unfolding energy_rectangles_def by blast
    let ?a = "max s p" and ?b = "min t q"
    have R: "U \<inter> V = {?a<..?b} \<times> (B \<inter> D)" using uv(1,2) by auto
    have "B \<in> sets (F ?a)" "D \<in> sets (F ?a)"
      by (rule subsetD[OF sets_F_mono[OF max.cobounded1] uv(6)], rule subsetD[OF sets_F_mono[OF max.cobounded2] uv(10)])
    then have e: "B \<inter> D \<in> sets (F ?a)" by simp
    show ?thesis
    proof (cases "?a < ?b")
      case True
      have a: "0 \<le> ?a" and b: "?b \<le> T" using uv(3,5) by auto
      show ?thesis unfolding R by (rule energy_rectanglesI[OF a True b e])
    next
      case False
      with R show ?thesis unfolding energy_rectangles_def by simp
    qed
  qed
qed

lemma bracket_energy_restrict_horizon:
  assumes S: "0 \<le> S" "S \<le> T"
  shows "ito_horizon.bracket_energy M F A S = restrict_space bracket_energy ({0<..S} \<times> space M)"
proof -
  interpret small: ito_horizon M F X A S by unfold_locales (rule S(1))
  let ?C = "{0<..S} \<times> space M"
  have subs: "?C \<subseteq> energy_carrier" using S by auto
  have C: "?C \<in> sets bracket_energy"
    unfolding sets_bracket_energy sets_restrict_space
    by (rule image_eqI[of _ _ "?C"], use subs small.energy_carrier_predictable in auto)
  have sets_eq: "sets (restrict_space bracket_energy ?C) = sets small.bracket_energy"
    unfolding sets_restrict_space sets_bracket_energy small.sets_bracket_energy
    by (simp add: image_image Int_assoc[symmetric] Int_absorb2[OF subs])
  show ?thesis
  proof (rule measure_eqI_generator_eq[where E=small.energy_rectangles and \<Omega>="?C" and A="\<lambda>_::nat. ?C"])
    show "Int_stable small.energy_rectangles" by (rule small.energy_rectangles_Int_stable)
    show "small.energy_rectangles \<subseteq> Pow ?C" by (rule small.energy_rectangles_carrier)
    show "sets small.bracket_energy = sigma_sets ?C small.energy_rectangles"
      by (rule small.sets_bracket_energy_rectangles)
    then show "sets (restrict_space bracket_energy ?C) = sigma_sets ?C small.energy_rectangles"
      using sets_eq by simp
    show "range (\<lambda>_::nat. ?C) \<subseteq> small.energy_rectangles"
      using small.energy_carrier_in_rectangles by simp
    show "(\<Union>i::nat. ?C) = ?C" by simp
    show "emeasure small.bracket_energy ?C \<noteq> \<infinity>" for i :: nat
      using finite_measure.emeasure_finite[OF small.finite_bracket_energy] by simp
    fix Q assume Q: "Q \<in> small.energy_rectangles"
    then have "Q \<subseteq> ?C" using small.energy_rectangles_carrier by blast
    then have "emeasure (restrict_space bracket_energy ?C) Q = emeasure bracket_energy Q"
      by (rule emeasure_restrict_space[rotated]) (use C subs in \<open>simp add: Int_absorb2\<close>)
    moreover have "emeasure small.bracket_energy Q = emeasure bracket_energy Q"
      using Q unfolding small.energy_rectangles_def
      by (auto simp: small.bracket_energy_rectangle bracket_energy_rectangle[OF _ _ order_trans[OF _ S(2)]] less_imp_le)
    ultimately show "emeasure small.bracket_energy Q = emeasure (restrict_space bracket_energy ?C) Q" by simp
  qed
qed

subsection \<open>Exact grid indicators\<close>

definition ito_energy_grid where
  "ito_energy_grid bs C \<longleftrightarrow>
    ito_partition 0 T bs \<and> ito_past_measurable F 0 bs C \<and> ito_finite_energy M A 0 bs C"

abbreviation ito_grid_input where
  "ito_grid_input bs C \<equiv> case_prod (ito_step 0 bs C)"

lemma ito_energy_grid_bounded:
  assumes "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
    "\<And>b w. b \<in> set bs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C b w\<bar> \<le> K b"
  shows "ito_energy_grid bs C"
  unfolding ito_energy_grid_def using assms(1,2)
  by (intro conjI bounded_ito_finite_energy[OF order_refl assms(1,2), where K=K] AE_I2 assms(3))

lemma ito_energy_grid_zero: "ito_energy_grid (if T = 0 then [] else [T]) (\<lambda>_ _. 0)"
  using horizon_nonnegative by (intro ito_energy_grid_bounded[where K="\<lambda>_. 0"]) auto

lemma ito_energy_grid_L2:
  assumes "ito_energy_grid bs C"
  shows "ito_grid_input bs C \<in> ito_L2_space bracket_energy"
    "ito_grid_sum X 0 bs C T \<in> ito_L2_space M"
proof -
  from assms have gr: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C" "ito_finite_energy M A 0 bs C"
    unfolding ito_energy_grid_def by blast+
  show "ito_grid_input bs C \<in> ito_L2_space bracket_energy"
    using measurable_ito_step_bracket_energy[OF order_refl gr(1,2)] ito_elementary_terminal_isometry(5)[OF gr]
    unfolding ito_L2_space_iff case_prod_unfold by blast
  show "ito_grid_sum X 0 bs C T \<in> ito_L2_space M"
    using borel_measurable_integrable[OF ito_elementary_terminal_isometry(1)[OF gr]]
      ito_elementary_terminal_isometry(3)[OF gr] unfolding ito_L2_space_iff by blast
qed

definition energy_grid_events where
  "energy_grid_events = {E \<in> sets bracket_energy. \<exists>bs C. ito_energy_grid bs C \<and>
    (\<forall>z\<in>energy_carrier. ito_grid_input bs C z = (indicator E z :: real))}"

lemma energy_grid_eventsI:
  assumes "E \<in> sets bracket_energy" "ito_energy_grid bs C"
    "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input bs C z = (indicator E z :: real)"
  shows "E \<in> energy_grid_events"
  using assms unfolding energy_grid_events_def by blast

lemma empty_in_energy_grid_events: "{} \<in> energy_grid_events"
  by (rule energy_grid_eventsI[OF _ ito_energy_grid_zero])
    (auto simp: case_prod_unfold split: if_splits)

lemma energy_rectangle_bounded_grid:
  assumes E: "E \<in> energy_rectangles"
  obtains bs C where "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
    "\<And>b w. b \<in> set bs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C b w\<bar> \<le> 1"
    "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input bs C z = indicator E z"
proof -
  from E consider "E = {}" | s t B where "E = {s<..t} \<times> B" "0 \<le> s" "s < t" "t \<le> T" "B \<in> sets (F s)"
    unfolding energy_rectangles_def by blast
  then show thesis
  proof cases
    case 1
    then show thesis
      by (intro that[of "if T = 0 then [] else [T]" "\<lambda>_ _. 0"])
        (use horizon_nonnegative in \<open>auto simp: case_prod_unfold split: if_splits\<close>)
  next
    case (2 s t B)
    let ?bs = "(if s = 0 then [] else [s]) @ [t] @ (if t = T then [] else [T])"
    let ?C = "\<lambda>b w. if b = t then indicator B w :: real else 0"
    have m: "indicator B \<in> borel_measurable (F s)" using 2(5) by measurable
    show thesis by (intro that[of ?bs ?C])
      (use 2 m in \<open>auto simp: indicator_def case_prod_unfold split: if_splits\<close>)
  qed
qed

lemma energy_rectangles_in_grid_events: "energy_rectangles \<subseteq> energy_grid_events"
proof
  fix E assume E: "E \<in> energy_rectangles"
  obtain bs C where g: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
    "\<And>b w. b \<in> set bs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C b w\<bar> \<le> 1"
    and eq: "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input bs C z = indicator E z"
    by (rule energy_rectangle_bounded_grid[OF E]) blast
  have "E \<in> sets bracket_energy" unfolding sets_bracket_energy_rectangles using E by (rule sigma_sets.Basic)
  then show "E \<in> energy_grid_events"
    by (rule energy_grid_eventsI[OF _ ito_energy_grid_bounded[OF g] eq])
qed

lemma ito_step_cell_map:
  assumes "ito_partition a T bs" "t \<in> {a<..T}"
  shows "ito_step a bs (\<lambda>b w. f (C b w) (D b w)) t w = f (ito_step a bs C t w) (ito_step a bs D t w)"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have gr: "ito_partition b T bs" by simp
  show ?case
  proof (cases "t \<le> b")
    case True
    with Cons.prems have "t \<in> {a<..b}" by simp
    then show ?thesis by (simp only: ito_step_head[OF gr])
  next
    case False
    with Cons.prems have "t \<in> {b<..T}" by simp
    with False Cons.IH[OF gr] show ?thesis by simp
  qed
qed simp

lemma ito_past_measurable_map:
  assumes "ito_past_measurable F a bs C" "ito_past_measurable F a bs D"
    "\<And>s b. C b \<in> borel_measurable (F s) \<Longrightarrow> D b \<in> borel_measurable (F s) \<Longrightarrow>
      (\<lambda>w. f (C b w) (D b w)) \<in> borel_measurable (F s)"
  shows "ito_past_measurable F a bs (\<lambda>b w. f (C b w) (D b w))"
  using assms by (induction bs arbitrary: a) auto

lemma energy_grid_events_compl:
  assumes "E \<in> energy_grid_events" shows "energy_carrier - E \<in> energy_grid_events"
proof -
  obtain bs C where E: "E \<in> sets bracket_energy" and gr: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
    and en: "ito_finite_energy M A 0 bs C" and eq: "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input bs C z = indicator E z"
    using assms unfolding energy_grid_events_def ito_energy_grid_def by blast
  let ?D = "\<lambda>b w. 1 - C b w"
  have cm: "energy_carrier - E \<in> sets bracket_energy" using E by (metis sets.compl_sets space_bracket_energy)
  have past: "ito_past_measurable F 0 bs ?D"
    by (rule ito_past_measurable_map[OF gr(2,2), where f="\<lambda>c d. 1 - c"]) measurable
  have g: "ito_energy_grid bs ?D"
  proof (rule ito_energy_grid_bounded[OF gr(1) past, where K="\<lambda>_. 1"])
    fix b w assume "b \<in> set bs" "w \<in> space M"
    then have z: "(b,w) \<in> energy_carrier" using ito_partition_bounds[OF gr(1)] by auto
    have "C b w = indicator E (b,w)" using eq[OF z] ito_step_endpoint[OF gr(1) \<open>b \<in> set bs\<close>, of C w]
      by simp
    then show "\<bar>?D b w\<bar> \<le> 1" by (simp add: indicator_def)
  qed
  show ?thesis
  proof (rule energy_grid_eventsI[OF cm g])
    fix z assume z: "z \<in> energy_carrier"
    have "fst z \<in> {0<..T}" using z by auto
    then show "ito_grid_input bs ?D z = (indicator (energy_carrier - E) z :: real)"
      using eq[OF z] z unfolding case_prod_unfold
      by (subst ito_step_cell_map[OF gr(1), where f="\<lambda>c d. 1 - c" and D=C]) (auto simp: indicator_def)
  qed
qed

lemma energy_grid_events_Int:
  assumes "E \<in> energy_grid_events" "D \<in> energy_grid_events"
  shows "E \<inter> D \<in> energy_grid_events"
proof -
  obtain ps C where E: "E \<in> sets bracket_energy" and p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C"
    and eqE: "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input ps C z = indicator E z"
    using assms(1) unfolding energy_grid_events_def ito_energy_grid_def by blast
  obtain qs B where D: "D \<in> sets bracket_energy" and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs B"
    and eqD: "\<And>z. z \<in> energy_carrier \<Longrightarrow> ito_grid_input qs B z = indicator D z"
    using assms(2) unfolding energy_grid_events_def ito_energy_grid_def by blast
  let ?bs = "sorted_list_of_set (set ps \<union> set qs)"
  let ?L = "ito_step 0 ps C" and ?R = "ito_step 0 qs B"
  let ?C = "\<lambda>b w. ?L b w * ?R b w"
  have bounds: "set ps \<subseteq> {0<..T}" "set qs \<subseteq> {0<..T}" using ito_partition_bounds[OF p(1)] ito_partition_bounds[OF q(1)] by auto
  note l = ito_refine_step[OF p finite_set bounds(2)]
  have sw: "sorted_list_of_set (set qs \<union> set ps) = ?bs" by (simp only: Un_commute)
  note r = ito_refine_step[OF q finite_set bounds(1), unfolded sw]
  have past: "ito_past_measurable F 0 ?bs ?C"
    by (rule ito_past_measurable_map[OF l(2) r(2), where f="(*)"]) measurable
  have eq: "?C (fst z) (snd z) = (indicator (E \<inter> D) z :: real)" if z: "z \<in> energy_carrier" for z
    using eqE[OF z] eqD[OF z] by (auto simp: case_prod_unfold indicator_def)
  have g: "ito_energy_grid ?bs ?C"
  proof (rule ito_energy_grid_bounded[OF l(1) past, where K="\<lambda>_. 1"])
    fix b w assume "b \<in> set ?bs" "w \<in> space M"
    then have "(b,w) \<in> energy_carrier" using ito_partition_bounds[OF l(1)] by auto
    from eq[OF this] show "\<bar>?C b w\<bar> \<le> 1" by (simp add: indicator_def)
  qed
  show ?thesis
  proof (rule energy_grid_eventsI[OF sets.Int[OF E D] g])
    fix z assume z: "z \<in> energy_carrier"
    then have "fst z \<in> {0<..T}" by auto
    with eq[OF z] show "ito_grid_input ?bs ?C z = (indicator (E \<inter> D) z :: real)"
      unfolding case_prod_unfold by (simp add: ito_step_cell_map[OF l(1), where f="(*)"] l(3) r(3))
  qed
qed

lemma energy_grid_events_Un:
  assumes E: "E \<in> energy_grid_events" and D: "D \<in> energy_grid_events"
  shows "E \<union> D \<in> energy_grid_events"
proof -
  have sub: "E \<subseteq> energy_carrier" "D \<subseteq> energy_carrier"
    using E D sets.space_closed[of bracket_energy] by (auto simp: energy_grid_events_def)
  then have "energy_carrier - ((energy_carrier - E) \<inter> (energy_carrier - D)) = E \<union> D" by blast
  with energy_grid_events_compl[OF energy_grid_events_Int[OF energy_grid_events_compl[OF E] energy_grid_events_compl[OF D]]]
  show ?thesis by simp
qed

subsection \<open>Approximation in energy\<close>

lemma energy_grid_events_dense:
  assumes "E \<in> sets bracket_energy" "0 < e"
  shows "\<exists>D\<in>energy_grid_events. measure bracket_energy ((E - D) \<union> (D - E)) < e"
proof (rule finite_measure.measure_dense_algebra[OF finite_bracket_energy _ energy_rectangles_in_grid_events _
    empty_in_energy_grid_events _ _ assms])
  show "sets bracket_energy = sigma_sets (space bracket_energy) energy_rectangles"
    unfolding space_bracket_energy by (rule sets_bracket_energy_rectangles)
  show "energy_grid_events \<subseteq> sets bracket_energy" unfolding energy_grid_events_def by blast
  show "space bracket_energy - E \<in> energy_grid_events" if "E \<in> energy_grid_events" for E
    unfolding space_bracket_energy by (rule energy_grid_events_compl[OF that])
  show "E \<union> D \<in> energy_grid_events" if "E \<in> energy_grid_events" "D \<in> energy_grid_events" for E D
    by (rule energy_grid_events_Un[OF that])
qed

lemma ito_energy_grid_linear:
  assumes "ito_energy_grid ps C" "ito_energy_grid qs D"
  obtains bs B where "ito_energy_grid bs B"
    "ito_grid_input bs B = c *\<^sub>R ito_grid_input ps C + d *\<^sub>R ito_grid_input qs D"
    "ito_grid_sum X 0 bs B T = c *\<^sub>R ito_grid_sum X 0 ps C T + d *\<^sub>R ito_grid_sum X 0 qs D T"
proof -
  from assms have p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
    unfolding ito_energy_grid_def by blast+
  note l = ito_elementary_linear(1)[OF p q] ito_elementary_linear(2-5)[OF p q, where c=c and d=d]
  show thesis by (rule that, use l in \<open>simp add: ito_energy_grid_def\<close>)
    (auto simp: fun_eq_iff case_prod_unfold scaleR_fun_def l(4,5))
qed

lemma ito_L2_indicator:
  assumes "finite_measure N" "E \<in> sets N"
  shows "indicator E \<in> ito_L2_space N"
proof -
  have sq: "(indicator E x :: real)^2 = indicator E x" for x by (simp add: indicator_def)
  have "integrable N (indicator E :: _ \<Rightarrow> real)"
    using assms by (simp add: integrable_indicator less_top[symmetric] finite_measure.emeasure_finite)
  with assms(2) show ?thesis by (simp add: ito_L2_space_iff sq borel_measurable_indicator)
qed

lemma ito_L2_indicator_dist_sq:
  assumes "finite_measure N" "E \<in> sets N" "D \<in> sets N"
  shows "(ito_L2_dist N (indicator E) (indicator D))^2 = measure N ((E-D) \<union> (D-E))"
proof -
  have sq: "((indicator E x :: real) - indicator D x)^2 = indicator ((E-D) \<union> (D-E)) x" for x
    by (simp add: indicator_def)
  have "((E-D) \<union> (D-E)) \<subseteq> space N" using assms sets.space_closed[of N] by blast
  with ito_L2_dist_sq[OF ito_L2_indicator[OF assms(1,2)] ito_L2_indicator[OF assms(1,3)]]
  show ?thesis by (simp add: sq Int_absorb2)
qed

lemma ito_grid_indicator_approx:
  assumes E: "E \<in> sets bracket_energy" and e: "0 < e"
  obtains bs C where "ito_energy_grid bs C" "ito_L2_dist bracket_energy (ito_grid_input bs C) (indicator E) < e"
proof -
  have e2: "0 < e^2" using e by simp
  obtain D where D: "D \<in> energy_grid_events" "measure bracket_energy ((E-D) \<union> (D-E)) < e^2"
    using energy_grid_events_dense[OF E e2] by blast
  obtain bs C where g: "ito_energy_grid bs C" and dm: "D \<in> sets bracket_energy"
    and eq: "\<And>z. z \<in> space bracket_energy \<Longrightarrow> ito_grid_input bs C z = indicator D z"
    using D(1) unfolding energy_grid_events_def space_bracket_energy by blast
  have "AE z in bracket_energy. ito_grid_input bs C z = indicator D z" by (rule AE_I2[OF eq])
  then have zero: "ito_L2_dist bracket_energy (ito_grid_input bs C) (indicator D) = 0"
    by (rule ito_L2_dist_zero_iff[OF ito_energy_grid_L2(1)[OF g] ito_L2_indicator[OF finite_bracket_energy dm], THEN iffD2])
  have lt: "ito_L2_dist bracket_energy (indicator E) (indicator D) < e"
    by (rule power2_less_imp_less, subst ito_L2_indicator_dist_sq[OF finite_bracket_energy E dm]) (use D(2) e in auto)
  have le: "ito_L2_dist bracket_energy (ito_grid_input bs C) (indicator E) \<le>
      ito_L2_dist bracket_energy (indicator E) (indicator D)"
    using ito_L2_dist_triangle[OF ito_energy_grid_L2(1)[OF g] ito_L2_indicator[OF finite_bracket_energy dm], of "indicator E"]
    unfolding zero add_0 by (simp only: ito_L2_dist_commute[of _ "indicator D" "indicator E"])
  show thesis by (rule that[OF g le_less_trans[OF le lt]])
qed

lemma ito_grid_simple_approx:
  assumes H: "simple_function bracket_energy H" "H \<in> ito_L2_space bracket_energy" and e: "0 < e"
  obtains bs C where "ito_energy_grid bs C" "ito_L2_dist bracket_energy (ito_grid_input bs C) H < e"
proof -
  let ?N = bracket_energy
  let ?fiber = "\<lambda>r. H -` {r} \<inter> space ?N"
  let ?f = "\<lambda>r. r *\<^sub>R (indicator (?fiber r) :: _ \<Rightarrow> real)"
  let ?P = "\<lambda>h. h \<in> ito_L2_space ?N \<and> (\<forall>e>0. \<exists>bs C. ito_energy_grid bs C \<and> ito_L2_dist ?N (ito_grid_input bs C) h < e)"
  have zero: "?P 0"
  proof (intro conjI allI impI)
    show "0 \<in> ito_L2_space ?N" by simp
    fix r :: real assume r: "0 < r"
    let ?bs = "if T = 0 then [] else [T]"
    have eq: "ito_grid_input ?bs (\<lambda>_ _. 0) = 0" by (auto simp: fun_eq_iff case_prod_unfold split: if_splits)
    show "\<exists>bs C. ito_energy_grid bs C \<and> ito_L2_dist ?N (ito_grid_input bs C) 0 < r"
      by (rule exI[of _ "?bs"], rule exI[of _ "\<lambda>_ _. 0"], rule conjI[OF ito_energy_grid_zero]) (simp add: eq r)
  qed
  have linear: "?P (c *\<^sub>R f + d *\<^sub>R g)" if pf: "?P f" and pg: "?P g" for c d f g
  proof (intro conjI allI impI)
    show "c *\<^sub>R f + d *\<^sub>R g \<in> ito_L2_space ?N" using pf pg by simp
    fix r :: real assume r: "0 < r"
    let ?k = "max (\<bar>c\<bar> + \<bar>d\<bar>) 1"
    let ?r = "(r/2) / ?k"
    have kp: "0 < ?k" and rp: "0 < ?r" using r by simp_all
    obtain ps C where p: "ito_energy_grid ps C" "ito_L2_dist ?N (ito_grid_input ps C) f < ?r" using pf rp by blast
    obtain qs D where q: "ito_energy_grid qs D" "ito_L2_dist ?N (ito_grid_input qs D) g < ?r" using pg rp by blast
    obtain bs B where b: "ito_energy_grid bs B"
      "ito_grid_input bs B = c *\<^sub>R ito_grid_input ps C + d *\<^sub>R ito_grid_input qs D"
      by (rule ito_energy_grid_linear[OF p(1) q(1)])
    have "ito_L2_dist ?N (ito_grid_input bs B) (c *\<^sub>R f + d *\<^sub>R g) \<le>
        \<bar>c\<bar> * ito_L2_dist ?N (ito_grid_input ps C) f + \<bar>d\<bar> * ito_L2_dist ?N (ito_grid_input qs D) g"
      unfolding b(2) using pf by (intro ito_L2_dist_linear_le ito_energy_grid_L2(1)[OF p(1)]) blast
    also have "\<dots> \<le> \<bar>c\<bar> * ?r + \<bar>d\<bar> * ?r"
      by (rule add_mono, rule mult_left_mono[OF less_imp_le[OF p(2)] abs_ge_zero],
        rule mult_left_mono[OF less_imp_le[OF q(2)] abs_ge_zero])
    also have "\<dots> \<le> ?k * ?r" unfolding distrib_right[symmetric]
      by (intro mult_right_mono max.cobounded1 less_imp_le[OF rp])
    also have "\<dots> = r/2" by (subst times_divide_eq_right, rule nonzero_mult_div_cancel_left) (use kp in auto)
    also have "\<dots> < r" using r by simp
    finally show "\<exists>bs C. ito_energy_grid bs C \<and> ito_L2_dist ?N (ito_grid_input bs C) (c *\<^sub>R f + d *\<^sub>R g) < r"
      using b(1) by blast
  qed
  have ind: "?P (indicator (?fiber r))" for r
  proof (intro conjI allI impI)
    have m: "?fiber r \<in> sets ?N" using simple_functionD(2)[OF H(1)] .
    show "indicator (?fiber r) \<in> ito_L2_space ?N" using ito_L2_indicator[OF finite_bracket_energy m] .
    fix a :: real assume a: "0 < a"
    show "\<exists>bs C. ito_energy_grid bs C \<and> ito_L2_dist ?N (ito_grid_input bs C) (indicator (?fiber r)) < a"
      by (rule ito_grid_indicator_approx[OF m a]) blast
  qed
  have fiber: "?P (?f r)" for r using linear[OF ind[of r] zero, of r 0] by simp
  have sums: "?P (\<Sum>r\<in>R. ?f r)" if "finite R" for R
    using that
  proof (induction R rule: finite_induct)
    case empty then show ?case unfolding sum.empty by (rule zero)
  next
    case (insert r R)
    have "?P (1 *\<^sub>R ?f r + 1 *\<^sub>R (\<Sum>r\<in>R. ?f r))" by (rule linear[OF fiber insert.IH])
    then show ?case unfolding sum.insert[OF insert.hyps] scaleR_one by assumption
  qed
  let ?s = "\<Sum>r\<in>H ` space ?N. ?f r"
  have P: "?P ?s" using sums[OF simple_functionD(1)[OF H(1)]] .
  have "?s z = H z" if z: "z \<in> space ?N" for z
  proof -
    have eq: "?f r z = (if r = H z then H z else 0)" for r using z by (simp add: scaleR_fun_def indicator_def)
    have "?s z = (\<Sum>r\<in>H ` space ?N. ?f r z)" by (rule fun_sum_apply)
    also have "\<dots> = (\<Sum>r\<in>H ` space ?N. if r = H z then H z else 0)"
      by (rule sum.cong[OF refl], rule eq)
    also have "\<dots> = H z" using imageI[OF z, of H] simple_functionD(1)[OF H(1)]
      by (subst sum.delta[of _ "H z"]) auto
    finally show ?thesis .
  qed
  then have "AE z in ?N. ?s z = H z" by (rule AE_I2)
  then have z: "ito_L2_dist ?N ?s H = 0" using ito_L2_dist_zero_iff[OF _ H(2), of ?s] P by blast
  obtain bs C where g: "ito_energy_grid bs C" "ito_L2_dist ?N (ito_grid_input bs C) ?s < e" using P e by blast
  have le: "ito_L2_dist ?N (ito_grid_input bs C) H \<le> ito_L2_dist ?N (ito_grid_input bs C) ?s"
    using P ito_L2_dist_triangle[OF ito_energy_grid_L2(1)[OF g(1)], of ?s H] z by simp
  show thesis by (rule that[OF g(1) le_less_trans[OF le g(2)]])
qed

lemma ito_elementary_dense:
  assumes H: "H \<in> ito_L2_space bracket_energy"
  obtains bs C where "\<And>n. ito_energy_grid (bs n) (C n)"
    "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
proof -
  let ?N = bracket_energy
  have [measurable]: "H \<in> borel_measurable ?N" using H ito_L2_space_iff by blast
  from borel_measurable_implies_sequence_metric[OF \<open>H \<in> borel_measurable ?N\<close>, of 0]
  obtain f where f: "\<forall>n. simple_function ?N (f n)"
    "\<forall>x\<in>space ?N. (\<lambda>n. f n x) \<longlonglongrightarrow> H x"
    "\<forall>n. \<forall>x\<in>space ?N. dist (f n x) 0 \<le> 2 * dist (H x) 0" by blast
  have sf: "simple_function ?N (f n)" for n by (rule spec[OF f(1)])
  have lim: "(\<lambda>n. f n x) \<longlonglongrightarrow> H x" if "x \<in> space ?N" for x
    by (rule bspec[OF f(2) that])
  have b: "\<bar>f n x\<bar> \<le> 2 * \<bar>H x\<bar>" if "x \<in> space ?N" for n x
    using bspec[OF spec[OF f(3)] that, of n] by (simp add: dist_real_def)
  let ?m = "\<lambda>x. 2 * \<bar>H x\<bar>"
  have ms: "?m \<in> ito_L2_space ?N"
  proof -
    have sq: "(?m x)^2 = 4 * (H x)^2" for x by (simp add: power_mult_distrib)
    show ?thesis using H by (auto simp: ito_L2_space_iff sq intro!: borel_measurable_times borel_measurable_abs)
  qed
  have fm: "f n \<in> borel_measurable ?N" for n by (rule borel_measurable_simple_function[OF sf])
  have ae: "AE x in ?N. (\<lambda>n. f n x) \<longlonglongrightarrow> H x" by (rule AE_I2[OF lim])
  have ba: "AE x in ?N. \<bar>f n x\<bar> \<le> ?m x" for n by (rule AE_I2[OF b])
  have fs: "f n \<in> ito_L2_space ?N" for n
    by (rule Lp_domination[OF fm ms]) (use ba[of n] in simp)
  have ms': "?m \<in> space\<^sub>N (Lp_space (ennreal 2) ?N)" using ms by (simp only: ennreal_numeral)
  have p: "(\<lambda>n. ito_L2_dist ?N (f n) H) \<longlonglongrightarrow> 0"
    using Lp_domination_limit(2)[OF \<open>H \<in> borel_measurable ?N\<close> fm ms' ae ba]
    unfolding tendsto_in\<^sub>N_def ennreal_numeral .
  have "\<exists>bs C. ito_energy_grid bs C \<and> ito_L2_dist ?N (ito_grid_input bs C) (f n) < inverse (real (Suc n))" for n
    by (rule ito_grid_simple_approx[OF sf fs, of "inverse (real (Suc n))"]) auto
  then obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and dist: "\<And>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) (f n) < inverse (real (Suc n))" by metis
  show thesis
  proof (rule that[OF g], rule tendsto_sandwich[where f="\<lambda>_. 0" and h="\<lambda>n. inverse (real (Suc n)) + ito_L2_dist ?N (f n) H"])
    show "(\<lambda>_. 0) \<longlonglongrightarrow> (0::real)" by simp
    show "(\<lambda>n. inverse (real (Suc n)) + ito_L2_dist ?N (f n) H) \<longlonglongrightarrow> 0"
      using tendsto_add[OF LIMSEQ_inverse_real_of_nat p] by simp
    show "eventually (\<lambda>n. 0 \<le> ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) sequentially" by simp
    show "eventually (\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H \<le>
        inverse (real (Suc n)) + ito_L2_dist ?N (f n) H) sequentially"
    proof (rule eventuallyI)
      fix n
      show "ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H \<le> inverse (real (Suc n)) + ito_L2_dist ?N (f n) H"
        by (rule order_trans[OF ito_L2_dist_triangle[OF ito_energy_grid_L2(1)[OF g[of n]] fs[of n]]
          add_right_mono[OF less_imp_le[OF dist[of n]]]])
    qed
  qed
qed

subsection \<open>Terminal limits and the quotient integral\<close>

lemma ito_energy_grid_distance:
  assumes "ito_energy_grid ps C" "ito_energy_grid qs D"
  shows "ito_L2_dist M (ito_grid_sum X 0 ps C T) (ito_grid_sum X 0 qs D T) =
    ito_L2_dist bracket_energy (ito_grid_input ps C) (ito_grid_input qs D)"
proof -
  from assms have p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
    unfolding ito_energy_grid_def by blast+
  have "(ito_L2_dist M (ito_grid_sum X 0 ps C T) (ito_grid_sum X 0 qs D T))^2 =
    (ito_L2_dist bracket_energy (ito_grid_input ps C) (ito_grid_input qs D))^2"
    by (subst ito_L2_dist_sq[OF ito_energy_grid_L2(2)[OF assms(1)] ito_energy_grid_L2(2)[OF assms(2)]],
      subst ito_L2_dist_sq[OF ito_energy_grid_L2(1)[OF assms(1)] ito_energy_grid_L2(1)[OF assms(2)]])
      (simp only: case_prod_unfold ito_elementary_distance_sq(2)[OF p q])
  then show ?thesis by simp
qed

definition ito_terminal_approx where
  "ito_terminal_approx H Y \<longleftrightarrow> Y \<in> ito_L2_space M \<and> (\<exists>bs C.
    (\<forall>n. ito_energy_grid (bs n) (C n)) \<and>
    (\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0 \<and>
    (\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0)"

lemma ito_terminal_approx_exists:
  assumes H: "H \<in> ito_L2_space bracket_energy"
  shows "\<exists>Y. ito_terminal_approx H Y"
proof -
  let ?N = bracket_energy
  obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and a: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_elementary_dense[OF H]) blast
  let ?u = "\<lambda>n. ito_grid_input (bs n) (C n)" and ?v = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n) T"
  have u: "?u n \<in> ito_L2_space ?N" for n by (rule ito_energy_grid_L2(1)[OF g])
  have v: "?v n \<in> ito_L2_space M" for n by (rule ito_energy_grid_L2(2)[OF g])
  have c: "cauchy_in\<^sub>N (Lp_space 2 M) ?v"
  proof (rule cauchy_in\<^sub>N_I)
    fix e::real assume "0 < e"
    then have "0 < e/2" by simp
    from LIMSEQ_D[OF a this] obtain k where k: "\<forall>n\<ge>k. norm (ito_L2_dist ?N (?u n) H - 0) < e/2" ..
    have "ito_L2_dist ?N (?u n) H < e/2" if "k \<le> n" for n using k that by simp
    then have b: "ito_L2_dist ?N (?u n) H < e/2" "ito_L2_dist ?N H (?u n) < e/2" if "k \<le> n" for n
      using that by (simp_all only: ito_L2_dist_commute)
    show "\<exists>k. \<forall>n\<ge>k. \<forall>m\<ge>k. ito_L2_dist M (?v n) (?v m) < e"
    proof (intro exI[of _ k] allI impI)
      fix n m assume h: "k \<le> n" "k \<le> m"
      show "ito_L2_dist M (?v n) (?v m) < e"
        using ito_L2_dist_triangle[OF u[of n] H, of "?u m"] b(1)[OF h(1)] b(2)[OF h(2)]
        unfolding ito_energy_grid_distance[OF g[of n] g[of m]] by linarith
    qed
  qed
  obtain Y where Y: "Y \<in> ito_L2_space M" "(\<lambda>n. ito_L2_dist M (?v n) Y) \<longlonglongrightarrow> 0"
    by (rule ito_L2_complete[OF v c])
  show ?thesis unfolding ito_terminal_approx_def
    by (intro exI[of _ Y] conjI Y exI[of _ bs] exI[of _ C] allI g a)
qed

lemma ito_terminal_approx_distance:
  assumes H: "H \<in> ito_L2_space bracket_energy" and J: "J \<in> ito_L2_space bracket_energy"
    and p: "ito_terminal_approx H Y" and q: "ito_terminal_approx J Z"
  shows "ito_L2_dist M Y Z = ito_L2_dist bracket_energy H J"
proof -
  let ?N = bracket_energy
  obtain bs C where Y: "Y \<in> ito_L2_space M" and g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and h: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    and y: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    using p unfolding ito_terminal_approx_def by blast
  obtain qs D where Z: "Z \<in> ito_L2_space M" and r: "\<And>n. ito_energy_grid (qs n) (D n)"
    and j: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (qs n) (D n)) J) \<longlonglongrightarrow> 0"
    and z: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (qs n) (D n) T) Z) \<longlonglongrightarrow> 0"
    using q unfolding ito_terminal_approx_def by blast
  note xy = ito_L2_dist_tendsto[OF ito_energy_grid_L2(1)[OF g] ito_energy_grid_L2(1)[OF r] H J h j]
  note zw = ito_L2_dist_tendsto[OF ito_energy_grid_L2(2)[OF g] ito_energy_grid_L2(2)[OF r] Y Z y z]
  show ?thesis by (rule LIMSEQ_unique[OF zw[unfolded ito_energy_grid_distance[OF g r]] xy])
qed

definition ito_terminal_integral where
  "ito_terminal_integral Q = {Y. \<exists>H\<in>Q. ito_terminal_approx H Y}"

lemma ito_terminal_integral_class:
  assumes H: "H \<in> ito_L2_space bracket_energy" and p: "ito_terminal_approx H Y"
  shows "ito_terminal_integral (ito_L2_class bracket_energy H) = ito_L2_class M Y"
proof -
  let ?N = bracket_energy
  have Y: "Y \<in> ito_L2_space M" using p unfolding ito_terminal_approx_def by blast
  show ?thesis
  proof (rule equalityI; rule subsetI)
    fix Z assume "Z \<in> ito_terminal_integral (ito_L2_class ?N H)"
    then obtain J where J: "J \<in> ito_L2_space ?N" "AE z in ?N. J z = H z" and q: "ito_terminal_approx J Z"
      unfolding ito_terminal_integral_def ito_L2_class_def by blast
    have Z: "Z \<in> ito_L2_space M" using q unfolding ito_terminal_approx_def by blast
    have "ito_L2_dist M Z Y = 0"
      using ito_terminal_approx_distance[OF J(1) H q p] ito_L2_dist_zero_iff[OF J(1) H] J(2) by simp
    then show "Z \<in> ito_L2_class M Y" using ito_L2_dist_zero_iff[OF Z Y] Z unfolding ito_L2_class_def by blast
  next
    fix Z assume "Z \<in> ito_L2_class M Y"
    then have Z: "Z \<in> ito_L2_space M" "AE w in M. Z w = Y w" unfolding ito_L2_class_def by blast+
    have zero: "ito_L2_dist M Y Z = 0"
      using ito_L2_dist_zero_iff[OF Z(1) Y] Z(2) ito_L2_dist_commute[of M Y Z] by simp
    obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
      and h: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
      and y: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
      using p unfolding ito_terminal_approx_def by blast
    let ?v = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n) T"
    have "(\<lambda>n. ito_L2_dist M (?v n) Z) \<longlonglongrightarrow> 0"
      by (rule ito_L2_dist_tendsto[OF ito_energy_grid_L2(2)[OF g] Z(1) Y Z(1) y, unfolded zero]) simp
    then have "ito_terminal_approx H Z" unfolding ito_terminal_approx_def using Z(1) g h by blast
    moreover have "H \<in> ito_L2_class ?N H" using H by (simp add: ito_L2_class_def)
    ultimately show "Z \<in> ito_terminal_integral (ito_L2_class ?N H)" unfolding ito_terminal_integral_def by blast
  qed
qed

lemma ito_terminal_integral_L2:
  assumes "H \<in> ito_L2_space bracket_energy"
  obtains Y where "Y \<in> ito_L2_space M" "ito_terminal_integral (ito_L2_class bracket_energy H) = ito_L2_class M Y"
  using ito_terminal_approx_exists[OF assms] ito_terminal_integral_class[OF assms]
  unfolding ito_terminal_approx_def by blast

lemma ito_terminal_integral_grid:
  assumes g: "ito_energy_grid bs C"
  shows "ito_terminal_integral (ito_L2_class bracket_energy (ito_grid_input bs C)) =
    ito_L2_class M (ito_grid_sum X 0 bs C T)"
proof (rule ito_terminal_integral_class[OF ito_energy_grid_L2(1)[OF g]])
  show "ito_terminal_approx (ito_grid_input bs C) (ito_grid_sum X 0 bs C T)"
    unfolding ito_terminal_approx_def
    by (intro conjI exI[of _ "\<lambda>_. bs"] exI[of _ "\<lambda>_. C"] allI g ito_energy_grid_L2(2)[OF g]) simp_all
qed

lemma ito_terminal_integral_rep:
  assumes H: "H \<in> ito_L2_space bracket_energy"
  shows "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy H) \<longleftrightarrow> ito_terminal_approx H Y"
proof
  let ?N = bracket_energy
  assume "Y \<in> ito_terminal_integral (ito_L2_class ?N H)"
  then obtain J where j: "J \<in> ito_L2_space ?N" "AE z in ?N. J z = H z" "ito_terminal_approx J Y"
    unfolding ito_terminal_integral_def ito_L2_class_def by blast
  have zero: "ito_L2_dist ?N J H = 0" by (rule ito_L2_dist_zero_iff[OF j(1) H, THEN iffD2, OF j(2)])
  obtain bs C where Y: "Y \<in> ito_L2_space M" and g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and h: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) J) \<longlonglongrightarrow> 0"
    and y: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    using j(3) unfolding ito_terminal_approx_def by blast
  have "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_L2_dist_tendsto[OF ito_energy_grid_L2(1)[OF g] H j(1) H h, unfolded zero]) simp
  then show "ito_terminal_approx H Y" unfolding ito_terminal_approx_def using Y g y by blast
next
  have "H \<in> ito_L2_class bracket_energy H" using H by (simp add: ito_L2_class_def)
  moreover assume "ito_terminal_approx H Y"
  ultimately show "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy H)" unfolding ito_terminal_integral_def by blast
qed

lemma ito_terminal_integral_isometry:
  assumes H: "H \<in> ito_L2_space bracket_energy" and J: "J \<in> ito_L2_space bracket_energy"
    and Y: "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy H)"
    and Z: "Z \<in> ito_terminal_integral (ito_L2_class bracket_energy J)"
  shows "ito_L2_dist M Y Z = ito_L2_dist bracket_energy H J"
  by (rule ito_terminal_approx_distance[OF H J ito_terminal_integral_rep[OF H, THEN iffD1, OF Y]
      ito_terminal_integral_rep[OF J, THEN iffD1, OF Z]])

lemma ito_terminal_integral_linear:
  assumes H: "H \<in> ito_L2_space bracket_energy" and J: "J \<in> ito_L2_space bracket_energy"
    and Y: "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy H)"
    and Z: "Z \<in> ito_terminal_integral (ito_L2_class bracket_energy J)"
  shows "ito_terminal_integral (ito_L2_class bracket_energy (c *\<^sub>R H + d *\<^sub>R J)) =
    ito_L2_class M (c *\<^sub>R Y + d *\<^sub>R Z)"
proof -
  let ?N = bracket_energy
  obtain bs C where Y: "Y \<in> ito_L2_space M" and g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and h: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    and y: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    using Y unfolding ito_terminal_integral_rep[OF H] ito_terminal_approx_def by blast
  obtain qs D where Z: "Z \<in> ito_L2_space M" and r: "\<And>n. ito_energy_grid (qs n) (D n)"
    and j: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (qs n) (D n)) J) \<longlonglongrightarrow> 0"
    and z: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (qs n) (D n) T) Z) \<longlonglongrightarrow> 0"
    using Z unfolding ito_terminal_integral_rep[OF J] ito_terminal_approx_def by blast
  have "\<exists>rs B. ito_energy_grid rs B \<and>
      ito_grid_input rs B = c *\<^sub>R ito_grid_input (bs n) (C n) + d *\<^sub>R ito_grid_input (qs n) (D n) \<and>
      ito_grid_sum X 0 rs B T = c *\<^sub>R ito_grid_sum X 0 (bs n) (C n) T + d *\<^sub>R ito_grid_sum X 0 (qs n) (D n) T" for n
    by (rule ito_energy_grid_linear[OF g[of n] r[of n]]) blast
  then obtain rs B where b: "\<And>n. ito_energy_grid (rs n) (B n)"
    and eq: "\<And>n. ito_grid_input (rs n) (B n) = c *\<^sub>R ito_grid_input (bs n) (C n) + d *\<^sub>R ito_grid_input (qs n) (D n)"
    "\<And>n. ito_grid_sum X 0 (rs n) (B n) T = c *\<^sub>R ito_grid_sum X 0 (bs n) (C n) T + d *\<^sub>R ito_grid_sum X 0 (qs n) (D n) T"
    by metis
  have i: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (rs n) (B n)) (c *\<^sub>R H + d *\<^sub>R J)) \<longlonglongrightarrow> 0"
    unfolding eq(1) by (rule ito_L2_linear_tendsto[OF ito_energy_grid_L2(1)[OF g] H h j])
  have o: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (rs n) (B n) T) (c *\<^sub>R Y + d *\<^sub>R Z)) \<longlonglongrightarrow> 0"
    unfolding eq(2) by (rule ito_L2_linear_tendsto[OF ito_energy_grid_L2(2)[OF g] Y y z])
  have "ito_terminal_approx (c *\<^sub>R H + d *\<^sub>R J) (c *\<^sub>R Y + d *\<^sub>R Z)"
    unfolding ito_terminal_approx_def
    by (intro conjI exI[of _ rs] exI[of _ B] allI b i o spaceN_add spaceN_cmult Y Z)
  then show ?thesis by (intro ito_terminal_integral_class spaceN_add spaceN_cmult H J)
qed

lemma ito_terminal_integral_zero:
  "ito_terminal_integral (ito_L2_class bracket_energy 0) = ito_L2_class M 0"
proof -
  let ?bs = "if T = 0 then [] else [T]"
  have i: "ito_grid_input ?bs (\<lambda>_ _. 0) = 0"
    by (auto simp: fun_eq_iff case_prod_unfold split: if_splits)
  have o: "ito_grid_sum X 0 ?bs (\<lambda>_ _. 0) T = 0"
    by (auto simp: fun_eq_iff split: if_splits)
  show ?thesis using ito_terminal_integral_grid[OF ito_energy_grid_zero] unfolding i o .
qed

lemma ito_terminal_integral_zero_horizon:
  assumes T: "T = 0" and H: "H \<in> ito_L2_space bracket_energy"
  shows "ito_terminal_integral (ito_L2_class bracket_energy H) = ito_L2_class M 0"
proof -
  have "AE z in bracket_energy. H z = (0 :: _ \<Rightarrow> real) z"
    by (rule AE_I2) (unfold space_bracket_energy, simp add: T)
  then have "ito_L2_class bracket_energy H = ito_L2_class bracket_energy 0"
    by (intro ito_L2_class_eq_iff[THEN iffD2] H) simp
  then show ?thesis using ito_terminal_integral_zero by simp
qed

lemma ito_terminal_integral_second_moment:
  assumes H: "H \<in> ito_L2_space bracket_energy"
    and Y: "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy H)"
  shows "integrable M (\<lambda>w. (Y w)^2)"
    "expectation (\<lambda>w. (Y w)^2) = integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
proof -
  have ys: "Y \<in> ito_L2_space M"
    using Y unfolding ito_terminal_integral_rep[OF H] ito_terminal_approx_def by blast
  then show "integrable M (\<lambda>w. (Y w)^2)" unfolding ito_L2_space_iff by blast
  have zm: "(0 :: 'a \<Rightarrow> real) \<in> ito_L2_space M" by simp
  have zn: "(0 :: real \<times> 'a \<Rightarrow> real) \<in> ito_L2_space bracket_energy" by simp
  have "(0 :: 'a \<Rightarrow> real) \<in> ito_terminal_integral (ito_L2_class bracket_energy 0)"
    unfolding ito_terminal_integral_zero using zm by (simp add: ito_L2_class_def)
  then have "ito_L2_dist M Y 0 = ito_L2_dist bracket_energy H 0"
    by (rule ito_terminal_integral_isometry[OF H zn Y])
  then have "(ito_L2_dist M Y 0)^2 = (ito_L2_dist bracket_energy H 0)^2" by simp
  then show "expectation (\<lambda>w. (Y w)^2) = integral\<^sup>L bracket_energy (\<lambda>z. (H z)^2)"
    unfolding ito_L2_dist_sq[OF ys zm] ito_L2_dist_sq[OF H zn] by (simp only: zero_fun_def diff_zero)
qed

lemma ito_terminal_integral_unique:
  assumes H: "H \<in> ito_L2_space bracket_energy"
    and range: "\<And>h. h \<in> ito_L2_space bracket_energy \<Longrightarrow> \<exists>y\<in>ito_L2_space M.
      K (ito_L2_class bracket_energy h) = ito_L2_class M y"
    and grids: "\<And>bs C. ito_energy_grid bs C \<Longrightarrow> K (ito_L2_class bracket_energy (ito_grid_input bs C)) =
      ito_L2_class M (ito_grid_sum X 0 bs C T)"
    and cont: "\<And>u h v y. (\<And>n::nat. u n \<in> ito_L2_space bracket_energy) \<Longrightarrow> h \<in> ito_L2_space bracket_energy \<Longrightarrow>
      (\<And>n. v n \<in> K (ito_L2_class bracket_energy (u n))) \<Longrightarrow> y \<in> K (ito_L2_class bracket_energy h) \<Longrightarrow>
      (\<lambda>n. ito_L2_dist bracket_energy (u n) h) \<longlonglongrightarrow> 0 \<Longrightarrow> (\<lambda>n. ito_L2_dist M (v n) y) \<longlonglongrightarrow> 0"
  shows "K (ito_L2_class bracket_energy H) = ito_terminal_integral (ito_L2_class bracket_energy H)"
proof -
  let ?N = bracket_energy
  obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and a: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_elementary_dense[OF H]) blast
  let ?u = "\<lambda>n. ito_grid_input (bs n) (C n)" and ?v = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n) T"
  obtain y where y: "y \<in> ito_L2_space M" "K (ito_L2_class ?N H) = ito_L2_class M y" using range[OF H] by blast
  have "?v n \<in> K (ito_L2_class ?N (?u n))" for n
    using grids[OF g[of n]] ito_energy_grid_L2(2)[OF g[of n]] by (simp add: ito_L2_class_def)
  moreover have "y \<in> K (ito_L2_class ?N H)" using y by (simp add: ito_L2_class_def)
  ultimately have "(\<lambda>n. ito_L2_dist M (?v n) y) \<longlonglongrightarrow> 0"
    by (rule cont[OF ito_energy_grid_L2(1)[OF g] H _ _ a])
  then have "ito_terminal_approx H y" unfolding ito_terminal_approx_def using y(1) a g by blast
  then show ?thesis using y(2) ito_terminal_integral_class[OF H] by simp
qed

subsection \<open>Deterministic restriction\<close>

lemma ito_L2_restrict_space:
  assumes U: "U \<in> sets N"
  shows "f \<in> ito_L2_space (restrict_space N U) \<longleftrightarrow>
      (\<lambda>x. indicator U x * f x) \<in> ito_L2_space N"
proof -
  have u: "U \<inter> space N \<in> sets N" using U by simp
  have sq: "indicator U x * (f x)^2 = (indicator U x * f x)^2" for x by (simp add: indicator_def)
  show ?thesis by (simp only: ito_L2_space_iff borel_measurable_restrict_space_iff[OF u]
      integrable_restrict_space[OF u] sq real_scaleR_def)
qed

lemma ito_L2_restrict_dist:
  assumes U: "U \<in> sets N" and f: "f \<in> ito_L2_space (restrict_space N U)"
    and g: "g \<in> ito_L2_space (restrict_space N U)"
  shows "ito_L2_dist (restrict_space N U) f g = ito_L2_dist N (\<lambda>x. indicator U x * f x) (\<lambda>x. indicator U x * g x)"
proof -
  have u: "U \<inter> space N \<in> sets N" using U by simp
  have sq: "indicator U x *\<^sub>R (f x - g x)^2 = (indicator U x * f x - indicator U x * g x)^2" for x
    by (simp add: indicator_def)
  have fs: "(\<lambda>x. indicator U x * f x) \<in> ito_L2_space N" using f ito_L2_restrict_space[OF U] by simp
  have gs: "(\<lambda>x. indicator U x * g x) \<in> ito_L2_space N" using g ito_L2_restrict_space[OF U] by simp
  have "(ito_L2_dist (restrict_space N U) f g)^2 = (ito_L2_dist N (\<lambda>x. indicator U x * f x) (\<lambda>x. indicator U x * g x))^2"
    by (simp only: ito_L2_dist_sq[OF f g] ito_L2_dist_sq[OF fs gs] integral_restrict_space[OF u] sq)
  then show ?thesis by simp
qed

lemma ito_L2_restrict_spaceI:
  assumes U: "U \<in> sets N" and f: "f \<in> ito_L2_space N"
  shows "f \<in> ito_L2_space (restrict_space N U)"
proof -
  have m: "f \<in> borel_measurable N" and i: "integrable N (\<lambda>x. (f x)^2)"
    using f unfolding ito_L2_space_iff by blast+
  have [measurable]: "(indicator U :: _ \<Rightarrow> real) \<in> borel_measurable N" using U by measurable
  have sq: "(indicator U x * f x)^2 = indicator U x * (f x)^2" for x by (simp add: indicator_def)
  show ?thesis
  proof (subst ito_L2_restrict_space[OF U], subst ito_L2_space_iff, intro conjI)
    show "(\<lambda>x. indicator U x * f x) \<in> borel_measurable N" using m by measurable
    show "integrable N (\<lambda>x. (indicator U x * f x)^2)"
      using integrable_mult_indicator[OF U i] unfolding sq real_scaleR_def .
  qed
qed

lemma ito_L2_restrict_dist_le:
  assumes U: "U \<in> sets N" and f: "f \<in> ito_L2_space N" and g: "g \<in> ito_L2_space N"
  shows "ito_L2_dist (restrict_space N U) f g \<le> ito_L2_dist N f g"
proof -
  have u: "U \<inter> space N \<in> sets N" using U by simp
  let ?h = "\<lambda>x. (f x - g x)^2"
  have i: "integrable N ?h" using spaceN_diff[OF f g] by (simp add: ito_L2_space_iff minus_fun_def)
  have i': "integrable N (\<lambda>x. indicator U x *\<^sub>R ?h x)"
    by (rule integrable_mult_indicator[OF U i])
  have "(ito_L2_dist (restrict_space N U) f g)^2 \<le> (ito_L2_dist N f g)^2"
    unfolding ito_L2_dist_sq[OF ito_L2_restrict_spaceI[OF U f] ito_L2_restrict_spaceI[OF U g]]
      ito_L2_dist_sq[OF f g] integral_restrict_space[OF u]
    by (rule integral_mono_AE[OF i' i], rule AE_I2) (simp add: indicator_def)
  then show ?thesis by (simp add: power2_le_iff_abs_le)
qed

lemma ito_partition_prefix:
  assumes gr: "ito_partition a T bs" and S: "S = a \<or> S \<in> set bs"
  shows "ito_partition a S (takeWhile (\<lambda>b. b \<le> S) bs)"
  using gr S
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have gr: "ito_partition b T bs" and ab: "a < b" by simp_all
  show ?case
  proof (cases "S = a")
    case True with ab show ?thesis by simp
  next
    case False
    with Cons.prems have S: "S = b \<or> S \<in> set bs" by auto
    then have "b \<le> S" using ito_partition_bounds[OF gr] by auto
    with Cons.IH[OF gr S] ab show ?thesis by simp
  qed
qed simp

lemma ito_prefix_past:
  assumes "ito_past_measurable F a bs C"
  shows "ito_past_measurable F a (takeWhile (\<lambda>b. b \<le> S) bs) C"
    "ito_past_measurable F a bs (\<lambda>b w. if b \<le> S then C b w else 0)"
  using assms by (induction bs arbitrary: a) (auto simp: split_beta split: if_splits)

lemma ito_grid_cut:
  fixes C :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes gr: "ito_partition a T bs" and sk: "S = a \<or> S \<in> set bs"
  defines "ps \<equiv> takeWhile (\<lambda>b. b \<le> S) bs"
    and "D \<equiv> \<lambda>b w. if b \<le> S then C b w else 0"
  shows "ito_step a ps C t w = (if t \<le> S then ito_step a bs C t w else 0)"
    "ito_step a bs D t w = ito_step a ps C t w"
    "ito_grid_sum X a bs D T w = ito_grid_sum X a ps C S w"
proof -
  have cut: "ito_step a (takeWhile (\<lambda>b. b \<le> S) bs) C t w = (if t \<le> S then ito_step a bs C t w else 0) \<and>
    ito_step a bs D t w = ito_step a (takeWhile (\<lambda>b. b \<le> S) bs) C t w \<and>
    ito_grid_sum X a bs D T w = ito_grid_sum X a (takeWhile (\<lambda>b. b \<le> S) bs) C S w"
    using gr sk
  proof (induction bs arbitrary: a)
    case (Cons b bs)
    then have gr: "ito_partition b T bs" and ab: "a < b" by simp_all
    show ?case
    proof (cases "S = a")
      case True
      with ab ito_partition_bounds[OF Cons.prems(1)] have zc: "\<And>u. u \<in> set (b # bs) \<Longrightarrow> D u w = 0" unfolding D_def by auto
      have z: "ito_step a bs (\<lambda>_ _. 0) t w = 0" "ito_grid_sum X a bs (\<lambda>_ _. 0) T w = 0" for a bs
        by (induction bs arbitrary: a) simp_all
      have "ito_step a (b # bs) D t w = ito_step a (b # bs) (\<lambda>_ _. 0) t w"
        by (rule ito_step_cong, rule zc)
      then have zs: "ito_step a (b # bs) D t w = 0" by (simp only: z(1))
      have "ito_grid_sum X a (b # bs) D T w = ito_grid_sum X a (b # bs) (\<lambda>_ _. 0) T w"
        by (rule ito_grid_sum_cong, rule zc)
      then have zi: "ito_grid_sum X a (b # bs) D T w = 0" by (simp only: z(2))
      have "ito_step a (b # bs) C t w = 0" if "t \<le> S" using True that by (intro ito_step_outside[OF Cons.prems(1)]) auto
      with zs zi True ab show ?thesis by simp
    next
      case False
      with Cons.prems have S: "S = b \<or> S \<in> set bs" by auto
      then have bS: "b \<le> S" using ito_partition_bounds[OF gr] by auto
      have bT: "b \<le> T" using ito_partition_bounds[OF gr] by simp
      have aS: "a \<le> S" and aT: "a \<le> T" using ab bS bT by linarith+
      show ?thesis using Cons.IH[OF gr S] bS bT aS aT
        by (auto simp: D_def min_absorb2)
    qed
  qed simp
  then show "ito_step a ps C t w = (if t \<le> S then ito_step a bs C t w else 0)"
    "ito_step a bs D t w = ito_step a ps C t w" "ito_grid_sum X a bs D T w = ito_grid_sum X a ps C S w"
    unfolding ps_def by auto
qed

lemma ito_prefix_finite_energy:
  assumes "ito_finite_energy M A a bs C"
  shows "ito_finite_energy M A a (takeWhile (\<lambda>b. b \<le> S) bs) C"
    "ito_finite_energy M A a bs (\<lambda>b w. if b \<le> S then C b w else 0)"
proof -
  have "ito_finite_energy M A a (takeWhile (\<lambda>b. b \<le> S) bs) C \<and>
      ito_finite_energy M A a bs (\<lambda>b w. if b \<le> S then C b w else 0)"
    using assms
  proof (induction bs arbitrary: a)
    case (Cons b bs)
    then show ?case by (cases "b \<le> S") auto
  qed simp
  then show "ito_finite_energy M A a (takeWhile (\<lambda>b. b \<le> S) bs) C"
    "ito_finite_energy M A a bs (\<lambda>b w. if b \<le> S then C b w else 0)" by auto
qed

lemma ito_grid_sum_prefix_stopped:
  assumes "ito_partition a T bs" "S = a \<or> S \<in> set bs"
  shows "ito_grid_sum X a (takeWhile (\<lambda>b. b \<le> S) bs) C S w = ito_grid_sum X a bs C S w"
  using assms
proof (induction bs arbitrary: a)
  case (Cons b bs)
  then have gr: "ito_partition b T bs" and ab: "a < b" by simp_all
  show ?case
  proof (cases "S = a")
    case True
    have zero: "ito_grid_sum X a (b # bs) C S w = 0"
      by (rule ito_grid_sum_before[OF Cons.prems(1)]) (use True in simp)
    from True ab zero show ?thesis by simp
  next
    case False
    with Cons.prems have S: "S = b \<or> S \<in> set bs" by auto
    then have "b \<le> S" using ito_partition_bounds[OF gr] by auto
    with Cons.IH[OF gr S] show ?thesis by simp
  qed
qed simp

lemma ito_energy_grid_horizon_cut:
  fixes C :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and rs ps :: "real list" and J D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "0 \<le> S" "S \<le> T" and g: "ito_energy_grid bs C"
  defines "rs \<equiv> sorted_list_of_set (set bs \<union> (if S = 0 then {} else {S}))"
    and "J \<equiv> ito_step 0 bs C"
    and "ps \<equiv> takeWhile (\<lambda>b. b \<le> S) rs"
    and "D \<equiv> \<lambda>b w. if b \<le> S then J b w else 0"
  shows "ito_horizon.ito_energy_grid M F A S ps J"
    "ito_energy_grid rs D"
    "z \<in> {0<..S} \<times> space M \<Longrightarrow> ito_grid_input ps J z = ito_grid_input bs C z"
    "z \<in> energy_carrier \<Longrightarrow> ito_grid_input rs D z = indicator ({0<..S} \<times> space M) z * ito_grid_input bs C z"
    "ito_grid_sum X 0 rs D T = ito_grid_sum X 0 ps J S"
    "ito_grid_sum X 0 ps J S = ito_grid_sum X 0 bs C S"
proof -
  interpret small: ito_horizon M F X A S by unfold_locales (rule S(1))
  let ?V = "if S = 0 then {} else {S}"
  have p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C" "ito_finite_energy M A 0 bs C"
    using g unfolding ito_energy_grid_def by blast+
  have fin: "finite ?V" by simp
  have incl: "?V \<subseteq> {0<..T}" using S by auto
  note ref = ito_refine_step[OF p(1,2) fin incl, folded rs_def J_def]
  have en: "ito_finite_energy M A 0 rs J"
    using ito_grid_energy_refine(2)[OF p(1,2) fin incl order_refl, folded rs_def J_def] p(3) by blast
  have sk: "S = 0 \<or> S \<in> set rs" unfolding rs_def using fin by auto
  have small: "ito_partition 0 S ps" unfolding ps_def by (rule ito_partition_prefix[OF ref(1) sk])
  show "small.ito_energy_grid ps J" unfolding small.ito_energy_grid_def ps_def
    using small[unfolded ps_def] ito_prefix_past(1)[OF ref(2), of S] ito_prefix_finite_energy(1)[OF en, of S] by blast
  show "ito_energy_grid rs D" unfolding ito_energy_grid_def D_def
    using ref(1) ito_prefix_past(2)[OF ref(2), of S] ito_prefix_finite_energy(2)[OF en, of S] by blast
  note cut = ito_grid_cut[OF ref(1) sk, of J, folded ps_def D_def]
  show "ito_grid_input ps J z = ito_grid_input bs C z" if "z \<in> {0<..S} \<times> space M"
    unfolding case_prod_unfold cut(1) ref(3) using that by (auto simp: J_def)
  show "ito_grid_input rs D z = indicator ({0<..S} \<times> space M) z * ito_grid_input bs C z" if "z \<in> energy_carrier"
    unfolding case_prod_unfold cut(2) cut(1) ref(3) using that by (auto simp: J_def indicator_def)
  show "ito_grid_sum X 0 rs D T = ito_grid_sum X 0 ps J S" by (rule ext, rule cut(3))
  show "ito_grid_sum X 0 ps J S = ito_grid_sum X 0 bs C S"
    by (rule ext) (simp only: ito_grid_sum_prefix_stopped[OF ref(1) sk, folded ps_def] ref(4))
qed

lemma ito_L2_dist_cong_AE_left:
  assumes "f \<in> ito_L2_space N" "g \<in> ito_L2_space N" and ae: "AE x in N. f x = g x"
  shows "ito_L2_dist N f h = ito_L2_dist N g h"
proof -
  have "ito_L2_dist N f g = 0" by (rule ito_L2_dist_zero_iff[OF assms(1,2), THEN iffD2, OF ae])
  moreover then have "ito_L2_dist N g f = 0" by (simp only: ito_L2_dist_commute)
  ultimately show ?thesis
    using ito_L2_dist_triangle[OF assms(1,2), of h] ito_L2_dist_triangle[OF assms(2,1), of h] by linarith
qed

lemma ito_terminal_integral_restrict_horizon:
  assumes S: "0 \<le> S" "S \<le> T" and H: "H \<in> ito_L2_space bracket_energy"
  shows "ito_horizon.ito_terminal_integral M F X A S
      (ito_L2_class (ito_horizon.bracket_energy M F A S) H) =
    ito_terminal_integral (ito_L2_class bracket_energy (\<lambda>z. indicator ({0<..S} \<times> space M) z * H z))"
proof -
  interpret small: ito_horizon M F X A S by unfold_locales (rule S(1))
  let ?N = bracket_energy and ?R = small.bracket_energy
  let ?U = "{0<..S} \<times> space M"
  let ?E = "\<lambda>h z. indicator ?U z * h z"
  have sub: "?U \<subseteq> energy_carrier" using S by auto
  have U: "?U \<in> sets ?N" unfolding sets_bracket_energy sets_restrict_space
    by (rule image_eqI[of _ _ "?U"]) (use sub small.energy_carrier_predictable in auto)
  note restrict = bracket_energy_restrict_horizon[OF S]
  have Hs: "H \<in> ito_L2_space ?R" unfolding restrict by (rule ito_L2_restrict_spaceI[OF U H])
  have He: "?E H \<in> ito_L2_space ?N" using Hs unfolding restrict ito_L2_restrict_space[OF U] .
  obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and a: "(\<lambda>n. ito_L2_dist ?N (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    by (rule ito_elementary_dense[OF H]) blast
  let ?V = "if S = 0 then {} else {S}"
  let ?rs = "\<lambda>n. sorted_list_of_set (set (bs n) \<union> ?V)"
  let ?J = "\<lambda>n. ito_step 0 (bs n) (C n)"
  let ?ps = "\<lambda>n. takeWhile (\<lambda>b. b \<le> S) (?rs n)"
  let ?D = "\<lambda>n b w. if b \<le> S then ?J n b w else 0"
  let ?orig = "\<lambda>n. ito_grid_input (bs n) (C n)"
  let ?prefix = "\<lambda>n. ito_grid_input (?ps n) (?J n)"
  let ?padded = "\<lambda>n. ito_grid_input (?rs n) (?D n)"
  let ?ys = "\<lambda>n. ito_grid_sum X 0 (?ps n) (?J n) S"
  let ?yt = "\<lambda>n. ito_grid_sum X 0 (?rs n) (?D n) T"
  note cut = ito_energy_grid_horizon_cut[OF S g]
  have orig: "?orig n \<in> ito_L2_space ?N" for n by (rule ito_energy_grid_L2(1)[OF g])
  have os: "?orig n \<in> ito_L2_space ?R" for n unfolding restrict by (rule ito_L2_restrict_spaceI[OF U orig])
  have ps: "?prefix n \<in> ito_L2_space ?R" for n by (rule small.ito_energy_grid_L2(1)[OF cut(1)])
  have pt: "?padded n \<in> ito_L2_space ?N" for n by (rule ito_energy_grid_L2(1)[OF cut(2)])
  have es: "?E (?orig n) \<in> ito_L2_space ?N" for n using os[of n] unfolding restrict ito_L2_restrict_space[OF U] .
  have ps_eq: "ito_L2_dist ?R (?prefix n) H = ito_L2_dist ?R (?orig n) H" for n
    by (rule ito_L2_dist_cong_AE_left[OF ps[of n] os[of n]], rule AE_I2)
      (unfold small.space_bracket_energy, rule cut(3))
  have pt_eq: "ito_L2_dist ?N (?padded n) (?E H) = ito_L2_dist ?N (?E (?orig n)) (?E H)" for n
    by (rule ito_L2_dist_cong_AE_left[OF pt[of n] es[of n]], rule AE_I2)
      (unfold space_bracket_energy, rule cut(4))
  have eq: "ito_L2_dist ?N (?padded n) (?E H) = ito_L2_dist ?R (?prefix n) H" for n
    unfolding pt_eq ps_eq using ito_L2_restrict_dist[OF U os[of n, unfolded restrict] Hs[unfolded restrict]]
      unfolding restrict by (rule sym)
  have l: "(\<lambda>n. ito_L2_dist ?R (?prefix n) H) \<longlonglongrightarrow> 0"
  proof (rule tendsto_sandwich[where f="\<lambda>_. 0" and h="\<lambda>n. ito_L2_dist ?N (?orig n) H"])
    show "eventually (\<lambda>n. 0 \<le> ito_L2_dist ?R (?prefix n) H) sequentially" by simp
    show "eventually (\<lambda>n. ito_L2_dist ?R (?prefix n) H \<le> ito_L2_dist ?N (?orig n) H) sequentially"
    proof (rule eventuallyI)
      fix n
      show "ito_L2_dist ?R (?prefix n) H \<le> ito_L2_dist ?N (?orig n) H"
        unfolding ps_eq[of n]
        unfolding restrict by (rule ito_L2_restrict_dist_le[OF U orig[of n] H])
    qed
    show "(\<lambda>_. 0) \<longlonglongrightarrow> (0::real)" by simp
    show "(\<lambda>n. ito_L2_dist ?N (?orig n) H) \<longlonglongrightarrow> 0" by (rule a)
  qed
  obtain Y where Y: "Y \<in> ito_L2_space M" and val: "small.ito_terminal_integral (ito_L2_class ?R H) = ito_L2_class M Y"
    by (rule small.ito_terminal_integral_L2[OF Hs])
  have yr: "Y \<in> small.ito_terminal_integral (ito_L2_class ?R H)" unfolding val using Y by (simp add: ito_L2_class_def)
  have ys: "?ys n \<in> small.ito_terminal_integral (ito_L2_class ?R (?prefix n))" for n
    unfolding small.ito_terminal_integral_grid[OF cut(1)[of n]]
    using small.ito_energy_grid_L2(2)[OF cut(1)[of n]] by (simp add: ito_L2_class_def)
  have "ito_L2_dist M (?yt n) Y = ito_L2_dist ?R (?prefix n) H" for n
    using small.ito_terminal_integral_isometry[OF ps[of n] Hs ys[of n] yr] cut(5)[of n] by simp
  with l have yl: "(\<lambda>n. ito_L2_dist M (?yt n) Y) \<longlonglongrightarrow> 0" by simp
  have xe: "(\<lambda>n. ito_L2_dist ?N (?padded n) (?E H)) \<longlonglongrightarrow> 0" unfolding eq by (rule l)
  have "ito_terminal_approx (?E H) Y" unfolding ito_terminal_approx_def
    by (intro conjI Y exI[of _ ?rs] exI[of _ ?D] allI cut(2) xe yl)
  then show ?thesis unfolding val using ito_terminal_integral_class[OF He] by blast
qed

end

subsection \<open>Linearity in the driver\<close>

text \<open>The bracket of the combined driver is supplied separately: it need not
  be a sum of the individual brackets. The three energies have a common
  measurable trace, but may assign different masses to the same event.\<close>

lemma ito_terminal_integral_driver_linear:
  assumes X: "ito_horizon M F X A T" and Y: "ito_horizon M F Y B T"
    and Z: "ito_horizon M F (\<lambda>t w. c * X t w + d * Y t w) D T"
    and H: "H \<in> ito_L2_space (ito_horizon.bracket_energy M F A T)"
      "H \<in> ito_L2_space (ito_horizon.bracket_energy M F B T)"
      "H \<in> ito_L2_space (ito_horizon.bracket_energy M F D T)"
    and U: "U \<in> ito_horizon.ito_terminal_integral M F X A T
      (ito_L2_class (ito_horizon.bracket_energy M F A T) H)"
    and V: "V \<in> ito_horizon.ito_terminal_integral M F Y B T
      (ito_L2_class (ito_horizon.bracket_energy M F B T) H)"
  shows "ito_horizon.ito_terminal_integral M F (\<lambda>t w. c * X t w + d * Y t w) D T
    (ito_L2_class (ito_horizon.bracket_energy M F D T) H) = ito_L2_class M (c *\<^sub>R U + d *\<^sub>R V)"
proof -
  interpret X: ito_horizon M F X A T by (rule X)
  interpret Y: ito_horizon M F Y B T by (rule Y)
  interpret Z: ito_horizon M F "\<lambda>t w. c * X t w + d * Y t w" D T by (rule Z)
  let ?A = X.bracket_energy and ?B = Y.bracket_energy and ?D = Z.bracket_energy
  let ?S = X.energy_carrier
  let ?IX = "\<lambda>h. X.ito_terminal_integral (ito_L2_class ?A h)"
  let ?IY = "\<lambda>h. Y.ito_terminal_integral (ito_L2_class ?B h)"
  let ?IZ = "\<lambda>h. Z.ito_terminal_integral (ito_L2_class ?D h)"
  let ?L = "\<lambda>h. h \<in> ito_L2_space ?A \<and> h \<in> ito_L2_space ?B \<and> h \<in> ito_L2_space ?D"
  let ?P = "\<lambda>h. ?L h \<and> (\<forall>u\<in>?IX h. \<forall>v\<in>?IY h. ?IZ h = ito_L2_class M (c *\<^sub>R u + d *\<^sub>R v))"
  have rep_space: "u \<in> ito_L2_space M"
    if "ito_horizon M F W K T" "h \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)"
      "u \<in> ito_horizon.ito_terminal_integral M F W K T
        (ito_L2_class (ito_horizon.bracket_energy M F K T) h)" for W K h u
  proof -
    interpret K: ito_horizon M F W K T by (rule that(1))
    show ?thesis using K.ito_terminal_integral_rep[OF that(2), THEN iffD1, OF that(3)]
      unfolding K.ito_terminal_approx_def by blast
  qed
  have rep_exists: "\<exists>u. u \<in> ito_horizon.ito_terminal_integral M F W K T
      (ito_L2_class (ito_horizon.bracket_energy M F K T) h)"
    if "ito_horizon M F W K T" "h \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)" for W K h
  proof -
    note h = that(2)
    interpret K: ito_horizon M F W K T by (rule that(1))
    obtain u where "u \<in> ito_L2_space M" and eq: "K.ito_terminal_integral (ito_L2_class K.bracket_energy h) = ito_L2_class M u"
      by (rule K.ito_terminal_integral_L2[OF h])
    then show ?thesis unfolding eq by (auto simp: ito_L2_class_def)
  qed
  have class_linear: "ito_L2_class M (c *\<^sub>R u + d *\<^sub>R v) = ito_L2_class M (c *\<^sub>R u' + d *\<^sub>R v')"
    if "u \<in> ito_L2_class M u'" "v \<in> ito_L2_class M v'" "u' \<in> ito_L2_space M" "v' \<in> ito_L2_space M"
    for u v u' v'
  proof -
    from that(1,2) have uv: "u \<in> ito_L2_space M" "v \<in> ito_L2_space M"
      and ae: "AE w in M. u w = u' w" "AE w in M. v w = v' w" by (auto simp: ito_L2_class_def)
    have l2: "c *\<^sub>R u + d *\<^sub>R v \<in> ito_L2_space M" "c *\<^sub>R u' + d *\<^sub>R v' \<in> ito_L2_space M"
      using uv that(3,4) by simp_all
    show ?thesis by (rule ito_L2_class_eq_iff[THEN iffD2, OF l2])
      (use ae in \<open>eventually_elim; simp add: scaleR_fun_def\<close>)
  qed
  have class_cong: "ito_L2_class N h = ito_L2_class N j"
    if "h \<in> ito_L2_space N" "j \<in> ito_L2_space N" "space N = ?S" "\<And>z. z \<in> ?S \<Longrightarrow> h z = j z" for N h j
    by (intro ito_L2_class_eq_iff[THEN iffD2] that AE_I2) (simp add: that(3,4))
  have cong: "?P j" if "?P h" "?L j" and eq: "\<And>z. z \<in> ?S \<Longrightarrow> h z = j z" for h j
  proof -
    have eqs: "ito_L2_class ?A h = ito_L2_class ?A j" "ito_L2_class ?B h = ito_L2_class ?B j"
      "ito_L2_class ?D h = ito_L2_class ?D j"
      by (intro class_cong eq; use that(1,2) in simp)+
    show ?thesis using that(1,2) unfolding eqs by blast
  qed
  have grid: "?P (X.ito_grid_input bs C)"
    if "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
      "\<And>b w. b \<in> set bs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C b w\<bar> \<le> 1" for bs C
  proof -
    have x: "X.ito_energy_grid bs C" and y: "Y.ito_energy_grid bs C" and z: "Z.ito_energy_grid bs C"
      by (intro X.ito_energy_grid_bounded[OF that(1,2), where K="\<lambda>_. 1"]
        Y.ito_energy_grid_bounded[OF that(1,2), where K="\<lambda>_. 1"]
        Z.ito_energy_grid_bounded[OF that(1,2), where K="\<lambda>_. 1"] that(3); assumption)+
    have eq: "ito_grid_sum (\<lambda>t w. c * X t w + d * Y t w) 0 bs C T =
        c *\<^sub>R ito_grid_sum X 0 bs C T + d *\<^sub>R ito_grid_sum Y 0 bs C T"
      by (rule ext) (simp add: ito_grid_sum_driver_linear scaleR_fun_def)
    let ?u = "ito_grid_sum X 0 bs C T" and ?v = "ito_grid_sum Y 0 bs C T"
    have l: "?L (X.ito_grid_input bs C)"
      by (intro conjI X.ito_energy_grid_L2(1)[OF x] Y.ito_energy_grid_L2(1)[OF y] Z.ito_energy_grid_L2(1)[OF z])
    show ?thesis unfolding X.ito_terminal_integral_grid[OF x] Y.ito_terminal_integral_grid[OF y]
        Z.ito_terminal_integral_grid[OF z] eq
    proof (rule conjI[OF l], intro ballI)
      fix u v assume "u \<in> ito_L2_class M ?u" "v \<in> ito_L2_class M ?v"
      then show "ito_L2_class M (c *\<^sub>R ?u + d *\<^sub>R ?v) = ito_L2_class M (c *\<^sub>R u + d *\<^sub>R v)"
        by (rule class_linear[OF _ _ X.ito_energy_grid_L2(2)[OF x] Y.ito_energy_grid_L2(2)[OF y], symmetric])
    qed
  qed
  have zero: "?P 0"
    unfolding X.ito_terminal_integral_zero Y.ito_terminal_integral_zero Z.ito_terminal_integral_zero
  proof (intro conjI ballI)
    show "0 \<in> ito_L2_space ?A" "0 \<in> ito_L2_space ?B" "0 \<in> ito_L2_space ?D" by simp_all
    fix u v assume u: "u \<in> ito_L2_class M 0" and v: "v \<in> ito_L2_class M 0"
    have "ito_L2_class M (c *\<^sub>R u + d *\<^sub>R v) = ito_L2_class M (c *\<^sub>R 0 + d *\<^sub>R 0)"
      by (rule class_linear[OF u v]) simp_all
    then show "ito_L2_class M 0 = ito_L2_class M (c *\<^sub>R u + d *\<^sub>R v)" by simp
  qed
  have linear: "?P (a *\<^sub>R h + b *\<^sub>R j)" if "?P h" "?P j" for a b h j
  proof -
    from that have h: "h \<in> ito_L2_space ?A" "h \<in> ito_L2_space ?B" "h \<in> ito_L2_space ?D"
      and j: "j \<in> ito_L2_space ?A" "j \<in> ito_L2_space ?B" "j \<in> ito_L2_space ?D" by blast+
    obtain u v p q where r: "u \<in> ?IX h" "v \<in> ?IY h" "p \<in> ?IX j" "q \<in> ?IY j"
      using rep_exists[OF X h(1)] rep_exists[OF Y h(2)] rep_exists[OF X j(1)] rep_exists[OF Y j(2)] by blast
    note uv = rep_space[OF X h(1) r(1)] rep_space[OF Y h(2) r(2)]
      rep_space[OF X j(1) r(3)] rep_space[OF Y j(2) r(4)]
    from that r have cls: "?IZ h = ito_L2_class M (c *\<^sub>R u + d *\<^sub>R v)"
      "?IZ j = ito_L2_class M (c *\<^sub>R p + d *\<^sub>R q)" by blast+
    have rz: "c *\<^sub>R u + d *\<^sub>R v \<in> ?IZ h" "c *\<^sub>R p + d *\<^sub>R q \<in> ?IZ j"
      unfolding cls using uv by (simp_all add: ito_L2_class_def)
    have eq: "a *\<^sub>R (c *\<^sub>R u + d *\<^sub>R v) + b *\<^sub>R (c *\<^sub>R p + d *\<^sub>R q) =
        c *\<^sub>R (a *\<^sub>R u + b *\<^sub>R p) + d *\<^sub>R (a *\<^sub>R v + b *\<^sub>R q)"
      by (rule ext) (simp add: scaleR_fun_def algebra_simps)
    have l: "?L (a *\<^sub>R h + b *\<^sub>R j)" using h j by simp
    have rs: "a *\<^sub>R u + b *\<^sub>R p \<in> ito_L2_space M" "a *\<^sub>R v + b *\<^sub>R q \<in> ito_L2_space M"
      using uv by simp_all
    show ?thesis unfolding X.ito_terminal_integral_linear[OF h(1) j(1) r(1,3)]
        Y.ito_terminal_integral_linear[OF h(2) j(2) r(2,4)] Z.ito_terminal_integral_linear[OF h(3) j(3) rz] eq
      by (intro conjI[OF l] ballI class_linear[OF _ _ rs, symmetric]) assumption+
  qed
  have sums: "?P (\<Sum>i\<in>I. f i)" if "finite I" "\<And>i. i \<in> I \<Longrightarrow> ?P (f i)" for I f
    using that
  proof (induction I rule: finite_induct)
    case empty show ?case unfolding sum.empty by (rule zero)
  next
    case (insert i I)
    have i: "?P (f i)" by (rule insert.prems) simp
    have I: "?P (\<Sum>i\<in>I. f i)" by (rule insert.IH, rule insert.prems) simp
    from linear[OF i I, of 1 1] show ?case unfolding sum.insert[OF insert.hyps] scaleR_one .
  qed
  have closed: "?P h" if f: "\<And>n::nat. ?P (f n)" and h: "?L h"
    and lim: "(\<lambda>n. ito_L2_dist ?A (f n) h) \<longlonglongrightarrow> 0"
      "(\<lambda>n. ito_L2_dist ?B (f n) h) \<longlonglongrightarrow> 0"
      "(\<lambda>n. ito_L2_dist ?D (f n) h) \<longlonglongrightarrow> 0" for f h
  proof (rule conjI[OF h], intro ballI)
    fix u v assume uv: "u \<in> ?IX h" "v \<in> ?IY h"
    have hs: "h \<in> ito_L2_space ?A" "h \<in> ito_L2_space ?B" "h \<in> ito_L2_space ?D" using h by blast+
    have fs: "f n \<in> ito_L2_space ?A" "f n \<in> ito_L2_space ?B" "f n \<in> ito_L2_space ?D" for n using f by blast+
    obtain un vn where r: "un n \<in> ?IX (f n)" "vn n \<in> ?IY (f n)" for n
      using rep_exists[OF X fs(1)] rep_exists[OF Y fs(2)] by metis
    obtain w where w: "w \<in> ito_L2_space M" and wcls: "?IZ h = ito_L2_class M w"
      by (rule Z.ito_terminal_integral_L2[OF hs(3)])
    have wr: "w \<in> ?IZ h" unfolding wcls using w by (simp add: ito_L2_class_def)
    note us = rep_space[OF X hs(1) uv(1)] and vs = rep_space[OF Y hs(2) uv(2)]
    have uns: "un n \<in> ito_L2_space M" and vns: "vn n \<in> ito_L2_space M" for n
      by (rule rep_space[OF X fs(1) r(1)], rule rep_space[OF Y fs(2) r(2)])
    let ?wn = "\<lambda>n. c *\<^sub>R un n + d *\<^sub>R vn n"
    let ?uv = "c *\<^sub>R u + d *\<^sub>R v"
    have wns: "?wn n \<in> ito_L2_space M" for n using uns vns by simp
    have uvs: "?uv \<in> ito_L2_space M" using us vs by simp
    have cls: "?IZ (f n) = ito_L2_class M (?wn n)" for n using f[of n] r[of n] by blast
    have wnr: "?wn n \<in> ?IZ (f n)" for n unfolding cls using wns by (simp add: ito_L2_class_def)
    have ul: "(\<lambda>n. ito_L2_dist M (un n) u) \<longlonglongrightarrow> 0"
      unfolding X.ito_terminal_integral_isometry[OF fs(1) hs(1) r(1) uv(1)] by (rule lim(1))
    have vl: "(\<lambda>n. ito_L2_dist M (vn n) v) \<longlonglongrightarrow> 0"
      unfolding Y.ito_terminal_integral_isometry[OF fs(2) hs(2) r(2) uv(2)] by (rule lim(2))
    have wl: "(\<lambda>n. ito_L2_dist M (?wn n) w) \<longlonglongrightarrow> 0"
      unfolding Z.ito_terminal_integral_isometry[OF fs(3) hs(3) wnr wr] by (rule lim(3))
    have uvl: "(\<lambda>n. ito_L2_dist M (?wn n) ?uv) \<longlonglongrightarrow> 0"
      by (rule ito_L2_linear_tendsto[OF uns us ul vl])
    have "(\<lambda>n. ito_L2_dist M (?wn n) (?wn n)) \<longlonglongrightarrow> ito_L2_dist M w ?uv"
      by (rule ito_L2_dist_tendsto[OF wns wns w uvs wl uvl])
    then have "ito_L2_dist M w ?uv = 0" by (simp add: LIMSEQ_const_iff)
    then show "?IZ h = ito_L2_class M ?uv" unfolding wcls
      by (intro ito_L2_class_eq_iff[THEN iffD2, OF w uvs] ito_L2_dist_zero_iff[THEN iffD1, OF w uvs])
  qed
  have dominated: "(\<lambda>n. ito_L2_dist N (f n) h) \<longlonglongrightarrow> 0"
    if h: "h \<in> ito_L2_space N" and f: "\<And>n::nat. f n \<in> borel_measurable N"
    and g: "g \<in> ito_L2_space N" and sp: "space N = ?S"
    and lim: "\<And>z. z \<in> ?S \<Longrightarrow> (\<lambda>n. f n z) \<longlonglongrightarrow> h z"
    and b: "\<And>n z. z \<in> ?S \<Longrightarrow> \<bar>f n z\<bar> \<le> g z" for N h f g
  proof -
    have hm: "h \<in> borel_measurable N" using h ito_L2_space_iff by blast
    have ae: "AE z in N. (\<lambda>n. f n z) \<longlonglongrightarrow> h z" by (rule AE_I2) (simp add: sp lim)
    have ba: "AE z in N. \<bar>f n z\<bar> \<le> g z" for n by (rule AE_I2) (simp add: sp b)
    show ?thesis using Lp_domination_limit(2)[OF hm f g[simplified ennreal_numeral[symmetric]] ae ba]
      unfolding tendsto_in\<^sub>N_def ennreal_numeral .
  qed
  have ind_L: "?L (indicator E)" if "E \<in> sets ?A" for E
    by (intro conjI X.ito_L2_indicator X.finite_bracket_energy Y.finite_bracket_energy Z.finite_bracket_energy)
      (use that in simp_all)
  have rectangles: "?P (indicator E)" if R: "E \<in> X.energy_rectangles" for E
  proof -
    obtain bs C where g: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
      "\<And>b w. b \<in> set bs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>C b w\<bar> \<le> 1"
      and eq: "\<And>z. z \<in> ?S \<Longrightarrow> X.ito_grid_input bs C z = indicator E z"
      by (rule X.energy_rectangle_bounded_grid[OF R]) blast
    have E: "E \<in> sets ?A" unfolding X.sets_bracket_energy_rectangles using R by (rule sigma_sets.Basic)
    have p: "?P (X.ito_grid_input bs C)" by (rule grid[OF g(1,2)], rule g(3))
    show ?thesis by (rule cong[OF p ind_L[OF E] eq])
  qed
  have indicators: "?P (indicator E)" if "E \<in> sets ?A" for E
    using X.energy_rectangles_Int_stable X.energy_rectangles_carrier that[unfolded X.sets_bracket_energy_rectangles]
  proof (induction rule: sigma_sets_induct_disjoint)
    case (basic E) then show ?case by (rule rectangles)
  next
    case empty
    have eq: "(indicator {} :: _ \<Rightarrow> real) = 0" by (rule ext) (simp add: indicator_def)
    show ?case unfolding eq by (rule zero)
  next
    case (compl E)
    let ?h = "1 *\<^sub>R indicator ?S + (-1) *\<^sub>R indicator E"
    have E: "E \<in> sets ?A" using compl.hyps unfolding X.sets_bracket_energy_rectangles .
    have diff: "?S - E \<in> sets ?A" using E by (intro sets.Diff) (simp only: X.space_bracket_energy[symmetric] sets.top)
    have p: "?P ?h" by (rule linear[OF rectangles[OF X.energy_carrier_in_rectangles] compl.IH])
    have eq: "?h z = (indicator (?S - E) z :: real)" if "z \<in> ?S" for z
      using that by (simp add: scaleR_fun_def indicator_def)
    show ?case by (rule cong[OF p ind_L[OF diff] eq])
  next
    case (union E)
    let ?E = "\<lambda>n. \<Union>i<n. E i"
    have E [measurable]: "E i \<in> sets ?A" for i using union.hyps unfolding X.sets_bracket_energy_rectangles by blast
    have E_Y [measurable]: "E i \<in> sets ?B" for i using E[of i] by simp
    have E_Z [measurable]: "E i \<in> sets ?D" for i using E[of i] by simp
    have eq: "indicator (?E n) = (\<Sum>i<n. indicator (E i) :: _ \<Rightarrow> real)" for n
    proof (rule ext)
      fix z
      have "disjoint_family_on E {..<n}" using union.hyps(1) by (auto simp: disjoint_family_on_def)
      from indicator_UN_disjoint[OF finite_lessThan this, of z]
      show "indicator (?E n) z = (\<Sum>i<n. indicator (E i)) z" by (simp add: fun_sum_apply)
    qed
    have P: "?P (indicator (?E n))" for n unfolding eq by (rule sums[OF finite_lessThan], rule union.IH)
    have lim: "(\<lambda>n. indicator (?E n) z) \<longlonglongrightarrow> (indicator (\<Union>i. E i) z :: real)" for z
    proof (rule tendsto_eventually)
      show "eventually (\<lambda>n. indicator (?E n) z = (indicator (\<Union>i. E i) z :: real)) sequentially"
      proof (cases "z \<in> (\<Union>i. E i)")
        case True
        then obtain i where zi: "z \<in> E i" by blast
        show ?thesis unfolding eventually_sequentially
        proof (intro exI[of _ "Suc i"] allI impI)
          fix n assume "Suc i \<le> n"
          then have "i < n" by simp
          with zi have "z \<in> ?E n" by blast
          with True show "indicator (?E n) z = (indicator (\<Union>i. E i) z :: real)" by (simp add: indicator_def)
        qed
      next
        case False
        then have "z \<notin> ?E n" for n by blast
        with False show ?thesis by (simp add: indicator_def)
      qed
    qed
    have ls: "?L (indicator (\<Union>i. E i))" by (intro ind_L sets.countable_UN') (use E in auto)
    have approx: "(\<lambda>n. ito_L2_dist N (indicator (?E n)) (indicator (\<Union>i. E i))) \<longlonglongrightarrow> 0"
      if fin: "finite_measure N" and Es: "\<And>i. E i \<in> sets N" and sp: "space N = ?S" for N
    proof (rule dominated[of _ N _ 1, OF _ _ _ sp])
      show "indicator (\<Union>i. E i) \<in> ito_L2_space N"
        by (intro X.ito_L2_indicator[OF fin] sets.countable_UN') (use Es in auto)
      show "(indicator (?E n) :: _ \<Rightarrow> real) \<in> borel_measurable N" for n
        by (intro borel_measurable_indicator sets.countable_UN') (use Es in auto)
      show "1 \<in> ito_L2_space N" using fin
        by (simp add: ito_L2_space_iff one_fun_def finite_measure.integrable_const)
      show "(\<lambda>n. indicator (?E n) z) \<longlonglongrightarrow> (indicator (\<Union>i. E i) z :: real)" for z
        by (rule lim)
      show "\<bar>indicator (?E n) z :: real\<bar> \<le> (1 :: _ \<Rightarrow> real) z" for n z
        by (simp add: indicator_def one_fun_def)
    qed
    show ?case by (rule closed[of "\<lambda>n. indicator (?E n)", OF P ls])
      (intro approx X.finite_bracket_energy Y.finite_bracket_energy Z.finite_bracket_energy E E_Y E_Z; simp)+
  qed
  have simple: "?P h" if sf: "simple_function ?A h" and h: "?L h" for h
  proof -
    let ?fiber = "\<lambda>r. h -` {r} \<inter> ?S"
    let ?f = "\<lambda>r. r *\<^sub>R (indicator (?fiber r) :: _ \<Rightarrow> real)"
    have fibers: "?P (?f r)" for r
      using linear[OF indicators[OF simple_functionD(2)[OF sf, of "{r}", unfolded X.space_bracket_energy]] zero, of r 0] by simp
    have fin: "finite (h ` ?S)" using simple_functionD(1)[OF sf] by simp
    have eq: "(\<Sum>r\<in>h ` ?S. ?f r) z = h z" if z: "z \<in> ?S" for z
    proof -
      have "(?f r) z = (if r = h z then h z else 0)" for r using z by (simp add: scaleR_fun_def indicator_def)
      then show ?thesis using z fin by (simp add: fun_sum_apply sum.delta)
    qed
    show ?thesis by (rule cong[OF sums[OF fin] h eq]) (rule fibers)
  qed
  have hm: "H \<in> borel_measurable ?A" using H(1) ito_L2_space_iff by blast
  obtain f where f: "\<forall>n. simple_function ?A (f n)"
    "\<forall>z\<in>space ?A. (\<lambda>n. f n z) \<longlonglongrightarrow> H z"
    "\<forall>n. \<forall>z\<in>space ?A. dist (f n z) 0 \<le> 2 * dist (H z) 0"
    using borel_measurable_implies_sequence_metric[OF hm, of 0] by blast
  have sf: "simple_function ?A (f n)" for n by (rule spec[OF f(1)])
  have lim: "(\<lambda>n. f n z) \<longlonglongrightarrow> H z" if "z \<in> ?S" for z
    by (rule bspec[OF f(2) that[folded X.space_bracket_energy]])
  have b: "dist (f n z) 0 \<le> 2 * dist (H z) 0" if "z \<in> ?S" for n z
    by (rule bspec[OF spec[OF f(3)] that[folded X.space_bracket_energy]])
  let ?g = "\<lambda>z. 2 * \<bar>H z\<bar>"
  have bd: "\<bar>f n z\<bar> \<le> ?g z" if "z \<in> ?S" for n z using b[OF that, of n] by (simp add: dist_real_def)
  have gs: "?g \<in> ito_L2_space N" if "H \<in> ito_L2_space N" for N
  proof -
    have sq: "(?g z)^2 = 4 * (H z)^2" for z by (simp add: power_mult_distrib)
    show ?thesis using that by (auto simp: ito_L2_space_iff sq intro!: borel_measurable_times borel_measurable_abs)
  qed
  have ms: "f n \<in> borel_measurable ?A" "f n \<in> borel_measurable ?B" "f n \<in> borel_measurable ?D" for n
    using borel_measurable_simple_function[OF sf[of n]] by (simp_all cong: measurable_cong_sets)
  have fs: "f n \<in> ito_L2_space N" if "H \<in> ito_L2_space N" "f n \<in> borel_measurable N" "space N = ?S" for N n
    by (rule Lp_domination[OF that(2) gs[OF that(1)]], rule AE_I2) (use bd that(3) in simp)
  have "?P H" by (intro closed[of f H] simple sf conjI H fs[OF H(1) ms(1)] fs[OF H(2) ms(2)] fs[OF H(3) ms(3)]
      dominated[OF H(1) ms(1) gs[OF H(1)] _ lim bd]
      dominated[OF H(2) ms(2) gs[OF H(2)] _ lim bd]
      dominated[OF H(3) ms(3) gs[OF H(3)] _ lim bd]) simp_all
  then show ?thesis using U V by blast
qed

end
