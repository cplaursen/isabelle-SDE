theory Ito_Formula
  imports Ito_Localization Ito_Finite_Variation
begin

section \<open>Quadratic variation and the Ito formula\<close>

subsection \<open>A second-moment bound for realized quadratic sums\<close>

context filtered_probability_space
begin

text \<open>The bound is uniform in the number and placement of grid points.
  Only the samples through \<open>N\<close> need to be bounded; the grid is frozen
  there when applying the discrete martingale identity.\<close>

lemma bounded_martingale_sampled_qvar_second_moment:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real" and t :: "nat \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y"
    and sq: "\<And>u. 0 \<le> u \<Longrightarrow> integrable M (\<lambda>w. (Y u w)^2)"
    and zero: "AE w in M. Y 0 w = 0"
    and t0: "t 0 = 0" and mono: "mono_on {..N} t"
    and bounded: "\<And>u. u \<in> {0..t N} \<Longrightarrow> AE w in M. \<bar>Y u w\<bar> \<le> K"
  shows "integrable M (\<lambda>w. (qvar (\<lambda>k. Y (t k)) N w)^2)"
    and "expectation (\<lambda>w. (qvar (\<lambda>k. Y (t k)) N w)^2)
        \<le> 10 * K^2 * expectation (\<lambda>w. (Y (t N) w)^2)"
proof -
  let ?s = "\<lambda>k. t (min k N)"
  let ?Z = "\<lambda>k. Y (?s k)"
  let ?Q = "qvar ?Z"
  let ?C = "\<lambda>k w. (?Z k w)^2 - ?Q k w"
  have smono: "mono ?s"
    by (intro monoI mono_onD[OF mono]) (simp_all add: min.mono)
  have s0: "0 \<le> ?s k" for k using monoD[OF smono, of 0 k] by (simp add: t0)
  have sN: "?s k \<le> t N" for k by (intro mono_onD[OF mono]) simp_all
  interpret Z: sq_int_martingale M "\<lambda>k. F (?s k)" ?Z
    by (rule sq_int_martingale_sampled[OF Y s0 smono sq])
  have Q_meas [measurable]: "?Q k \<in> borel_measurable M" for k
    by (rule borel_measurable_integrable[OF Z.qvar_integrable])
  have C_meas [measurable]: "?C k \<in> borel_measurable M" for k by measurable
  have Z_bound: "AE w in M. \<forall>k. (?Z k w)^2 \<le> K^2"
  proof (intro AE_all_countable[THEN iffD2] allI)
    fix k
    have "?s k \<in> {0..t N}" using s0[of k] sN[of k] by simp
    from bounded[OF this] show "AE w in M. (?Z k w)^2 \<le> K^2"
      by eventually_elim (rule sq_mono_abs)
  qed
  have Q_bound: "AE w in M. ?Q k w \<le> real k * (4 * K^2)" for k using Z_bound
  proof eventually_elim
    fix w assume b: "\<forall>i. (?Z i w)^2 \<le> K^2"
    have "?Q k w \<le> (\<Sum>i<k. 4 * K^2)" unfolding qvar_def
    proof (rule sum_mono)
      fix i assume "i \<in> {..<k}"
      have "(?Z (Suc i) w - ?Z i w)^2 \<le> 2 * (?Z (Suc i) w)^2 + 2 * (?Z i w)^2"
        by (rule sq_diff_le)
      also have "\<dots> \<le> 4 * K^2" using b[rule_format, of i] b[rule_format, of "Suc i"] by linarith
      finally show "(?Z (Suc i) w - ?Z i w)^2 \<le> 4 * K^2" .
    qed
    then show "?Q k w \<le> real k * (4 * K^2)" by simp
  qed
  have Q_sq: "integrable M (\<lambda>w. (?Q k w)^2)" for k
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. (real k * (4 * K^2))^2"])
    show "integrable M (\<lambda>_. (real k * (4 * K^2))^2)" by simp
    show "(\<lambda>w. (?Q k w)^2) \<in> borel_measurable M" by measurable
    show "AE w in M. norm ((?Q k w)^2) \<le> norm ((real k * (4 * K^2))^2)"
      using Q_bound[of k] by eventually_elim (simp add: power_mono qvar_nonneg)
  qed
  have C_sq: "integrable M (\<lambda>w. (?C k w)^2)" for k
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. (K^2 + real k * (4 * K^2))^2"])
    show "integrable M (\<lambda>_. (K^2 + real k * (4 * K^2))^2)" by simp
    show "(\<lambda>w. (?C k w)^2) \<in> borel_measurable M" by measurable
    show "AE w in M. norm ((?C k w)^2) \<le> norm ((K^2 + real k * (4 * K^2))^2)"
      using Z_bound Q_bound[of k]
    proof eventually_elim
      fix w assume b: "\<forall>i. (?Z i w)^2 \<le> K^2" and q: "?Q k w \<le> real k * (4 * K^2)"
      have "\<bar>?C k w\<bar> \<le> K^2 + real k * (4 * K^2)"
        using b[rule_format, of k] q qvar_nonneg[of ?Z k w] zero_le_power2[of "?Z k w"]
        by (simp add: abs_le_iff; linarith)
      then show "norm ((?C k w)^2) \<le> norm ((K^2 + real k * (4 * K^2))^2)"
        by (simp add: sq_mono_abs)
    qed
  qed
  interpret C: sq_int_martingale M "\<lambda>k. F (?s k)" ?C
  proof (intro sq_int_martingale.intro sq_int_martingale_axioms.intro)
    show "nat_sigma_finite_filtered_measure M (\<lambda>k. F (?s k))"
      by (rule nat_filtered_of_sampled[OF Y s0 smono])
    show "martingale M (\<lambda>k. F (?s k)) 0 ?C"
      using qvar_compensates_sampled[OF Y s0 smono sq] by (simp add: qvar_def)
    show "integrable M (\<lambda>w. (?C k w)^2)" for k by (rule C_sq)
  qed
  have Z0: "expectation (\<lambda>w. (?Z 0 w)^2) = 0"
  proof (rule integral_eq_zero_AE)
    show "AE w in M. (?Z 0 w)^2 = 0" using zero by eventually_elim (simp add: t0)
  qed
  have C0: "expectation (\<lambda>w. (?C 0 w)^2) = 0"
  proof (rule integral_eq_zero_AE)
    show "AE w in M. (?C 0 w)^2 = 0" using zero by eventually_elim (simp add: t0)
  qed
  have EQ: "expectation (?Q N) = expectation (\<lambda>w. (Y (t N) w)^2)"
    using Z.expectation_sq_qvar[of N, symmetric] by (simp only: Z0 add_0 min.idem)
  have C_incr: "?C (Suc k) w - ?C k w = 2 * ?Z k w * (?Z (Suc k) w - ?Z k w)" for k w
    by (simp add: qvar_Suc power2_diff power2_eq_square algebra_simps)
  have C_le: "expectation (\<lambda>w. (?C N w)^2) \<le> 4 * K^2 * expectation (?Q N)"
  proof -
    have "expectation (\<lambda>w. (?C N w)^2) = expectation (qvar ?C N)"
      using C.expectation_sq_qvar[of N] by (simp only: C0 add_0)
    also have "\<dots> \<le> expectation (\<lambda>w. 4 * K^2 * ?Q N w)"
    proof (rule integral_mono_AE[OF C.qvar_integrable integrable_mult_right[OF Z.qvar_integrable]])
      show "AE w in M. qvar ?C N w \<le> 4 * K^2 * ?Q N w" using Z_bound
      proof eventually_elim
        fix w assume b: "\<forall>k. (?Z k w)^2 \<le> K^2"
        show "qvar ?C N w \<le> 4 * K^2 * ?Q N w"
          unfolding qvar_def[of ?C N w] qvar_def[of ?Z N w] sum_distrib_left
        proof (rule sum_mono)
          fix k assume "k \<in> {..<N}"
          have "(2::real)^2 * (?Z k w)^2 \<le> 4 * K^2" using b[rule_format, of k] by simp
          then show "(?C (Suc k) w - ?C k w)^2 \<le> 4 * K^2 * (?Z (Suc k) w - ?Z k w)^2"
            unfolding C_incr power_mult_distrib by (intro mult_right_mono) simp_all
        qed
      qed
    qed
    also have "\<dots> = 4 * K^2 * expectation (?Q N)" by simp
    finally show ?thesis .
  qed
  have le: "expectation (\<lambda>w. (?Q N w)^2) \<le> 10 * K^2 * expectation (\<lambda>w. (Y (t N) w)^2)"
  proof -
    have "expectation (\<lambda>w. (?Q N w)^2) \<le>
        expectation (\<lambda>w. 2 * K^2 * (?Z N w)^2 + 2 * (?C N w)^2)"
    proof (rule integral_mono_AE[OF Q_sq])
      show "integrable M (\<lambda>w. 2 * K^2 * (?Z N w)^2 + 2 * (?C N w)^2)"
        by (intro Bochner_Integration.integrable_add integrable_mult_right Z.sq_integrable C_sq)
      show "AE w in M. (?Q N w)^2 \<le> 2 * K^2 * (?Z N w)^2 + 2 * (?C N w)^2"
        using Z_bound
      proof eventually_elim
        fix w assume b: "\<forall>k. (?Z k w)^2 \<le> K^2"
        have "(?Q N w)^2 = ((?Z N w)^2 - ?C N w)^2" by simp
        also have "\<dots> \<le> 2 * ((?Z N w)^2)^2 + 2 * (?C N w)^2" by (rule sq_diff_le)
        also have "\<dots> \<le> 2 * K^2 * (?Z N w)^2 + 2 * (?C N w)^2"
        proof -
          have "(?Z N w)^2 * (?Z N w)^2 \<le> K^2 * (?Z N w)^2"
            by (intro mult_right_mono b[rule_format]) simp
          then show ?thesis by (simp only: power2_eq_square[symmetric])
        qed
        finally show "(?Q N w)^2 \<le> 2 * K^2 * (?Z N w)^2 + 2 * (?C N w)^2" .
      qed
    qed
    also have "\<dots> = 2 * K^2 * expectation (\<lambda>w. (Y (t N) w)^2) + 2 * expectation (\<lambda>w. (?C N w)^2)"
      by (subst Bochner_Integration.integral_add[OF integrable_mult_right[OF Z.sq_integrable]
          integrable_mult_right[OF C_sq]]) simp
    also have "\<dots> \<le> 10 * K^2 * expectation (\<lambda>w. (Y (t N) w)^2)"
      using C_le[unfolded EQ] by (simp only: mult.assoc)
    finally show ?thesis .
  qed
  have grid_eq: "?Q N = qvar (\<lambda>k. Y (t k)) N"
    unfolding qvar_def by (intro ext sum.cong) (auto simp: min.absorb1)
  show "integrable M (\<lambda>w. (qvar (\<lambda>k. Y (t k)) N w)^2)" using Q_sq[of N] unfolding grid_eq .
  show "expectation (\<lambda>w. (qvar (\<lambda>k. Y (t k)) N w)^2)
        \<le> 10 * K^2 * expectation (\<lambda>w. (Y (t N) w)^2)" using le unfolding grid_eq .
qed

end

subsection \<open>Capped dyadic realized quadratic sums\<close>

definition capped_dyadic_qvar ::
  "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "capped_dyadic_qvar Y T n t = qvar (\<lambda>k. Y (min t (T * real k / 2^n))) (2^n)"

lemma capped_dyadic_qvar_zero_horizon [simp]: "capped_dyadic_qvar Y 0 n t w = 0"
  by (simp add: capped_dyadic_qvar_def qvar_def)

lemma capped_dyadic_qvar_cell:
  assumes T: "0 \<le> T" and k: "k < 2^n"
    and t: "T * real k / 2^n \<le> t" "t \<le> T * real (Suc k) / 2^n"
  shows "capped_dyadic_qvar Y T n t w =
    qvar (\<lambda>j. Y (T * real j / 2^n)) k w + (Y t w - Y (T * real k / 2^n) w)^2"
proof -
  let ?p = "\<lambda>j::nat. T * real j / 2^n"
  let ?N = "2^n :: nat"
  let ?f = "\<lambda>j. (Y (min t (?p (Suc j))) w - Y (min t (?p j)) w)^2"
  have mono: "mono ?p" using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have after: "?f j = 0" if "k < j" for j
  proof -
    have "t \<le> ?p j" "t \<le> ?p (Suc j)" using that by (intro order_trans[OF t(2) monoD[OF mono]], simp)+
    then show ?thesis by (simp only: min.absorb1 diff_self zero_power numeral_neq_zero)
  qed
  have before: "?f j = (Y (?p (Suc j)) w - Y (?p j) w)^2" if "j < k" for j
  proof -
    have "?p j \<le> t" "?p (Suc j) \<le> t" using that by (intro order_trans[OF monoD[OF mono] t(1)], simp)+
    then show ?thesis by (simp only: min.absorb2)
  qed
  have "(\<Sum>j<?N. ?f j) = (\<Sum>j<Suc k. ?f j)"
    by (rule sum.mono_neutral_right) (use k after in auto)
  also have "\<dots> = (\<Sum>j<k. ?f j) + (Y t w - Y (?p k) w)^2"
    by (simp only: sum.lessThan_Suc min.absorb1[OF t(2)] min.absorb2[OF t(1)])
  also have "(\<Sum>j<k. ?f j) = qvar (\<lambda>j. Y (?p j)) k w"
    unfolding qvar_def by (intro sum.cong refl before) simp
  finally show ?thesis unfolding capped_dyadic_qvar_def qvar_def[of "\<lambda>j. Y (min t (?p j))"] .
qed

lemma capped_dyadic_qvar_continuous:
  assumes T: "0 \<le> T" and cont: "continuous_on {0..T} (\<lambda>t. Y t w)"
  shows "continuous_on {0..T} (\<lambda>t. capped_dyadic_qvar Y T n t w)"
proof -
  have cap: "continuous_on {0..T} (\<lambda>t. Y (min t (T * real j / 2^n)) w)" for j :: nat
  proof -
    let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
    have "?c ` {0..T} \<subseteq> {0..T}" using T by auto
    then have "continuous_on (?c ` {0..T}) (\<lambda>t. Y t w)"
      by (rule continuous_on_subset[OF cont])
    then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. Y t w"]
      by (simp add: comp_def continuous_intros)
  qed
  show ?thesis unfolding capped_dyadic_qvar_def qvar_def
    by (intro continuous_intros cap)
qed

lemma dyadic_refinement_cell:
  fixes T :: real
  assumes T: "0 \<le> T" and mn: "m \<le> n" and k: "k < (2::nat)^n"
  defines "j \<equiv> k div 2^(n-m)"
  shows "j < 2^m"
    and "T * real j / 2^m \<le> T * real k / 2^n"
    and "T * real (Suc k) / 2^n \<le> T * real (Suc j) / 2^m"
proof -
  let ?r = "2^(n-m) :: nat"
  have pow: "(2::nat)^m * ?r = 2^n" using mn by (simp flip: power_add)
  have r: "0 < ?r" by simp
  have j: "j < 2^m" unfolding j_def using k by (simp add: div_less_iff_less_mult[OF r] pow)
  show "j < 2^m" by (rule j)
  have low: "?r * j \<le> k" using div_mult_mod_eq[of k ?r] unfolding j_def by (simp add: mult.commute)
  have high: "Suc k \<le> ?r * Suc j" using div_less_iff_less_mult[OF r, of k "Suc j"] unfolding j_def
    by (simp add: mult.commute)
  have same: "T * real (?r * l) / 2^n = T * real l / 2^m" for l
    using arg_cong[OF pow, of real] by (simp add: field_simps)
  have mono: "mono (\<lambda>k::nat. T * real k / 2^n)"
    using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  show "T * real j / 2^m \<le> T * real k / 2^n" using monoD[OF mono low] by (simp only: same)
  show "T * real (Suc k) / 2^n \<le> T * real (Suc j) / 2^m" using monoD[OF mono high] by (simp only: same)
qed

lemma capped_dyadic_square_telescope:
  fixes n :: nat
  assumes T: "0 \<le> T" and t: "0 \<le> t"
  defines "p \<equiv> \<lambda>k::nat. T * real k / 2^n"
  shows "(X (min t T) w)^2 - (X 0 w)^2 =
    2 * (\<Sum>k<2^n. X (p k) w * (X (min t (p (Suc k))) w - X (min t (p k)) w)) +
      capped_dyadic_qvar X T n t w"
proof -
  let ?x = "\<lambda>k. X (min t (p k)) w"
  have mono: "mono p" unfolding p_def using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have eq: "(?x (Suc k))^2 - (?x k)^2 =
    2 * (X (p k) w * (?x (Suc k) - ?x k)) + (?x (Suc k) - ?x k)^2" for k
  proof (cases "t < p k")
    case True
    then have "t \<le> p (Suc k)" using monoD[OF mono, of k "Suc k"] by simp
    with True show ?thesis by (simp add: min.absorb1)
  next
    case False
    then show ?thesis by (simp add: min.absorb2 power2_diff power2_eq_square algebra_simps)
  qed
  have "(\<Sum>k<2^n. (?x (Suc k))^2 - (?x k)^2) = (?x (2^n))^2 - (?x 0)^2"
    by (rule sum_lessThan_telescope[where f="\<lambda>k. (?x k)^2"])
  then show ?thesis unfolding eq sum.distrib sum_distrib_left[symmetric] capped_dyadic_qvar_def qvar_def
    by (simp add: p_def min.absorb2[OF t])
qed

context filtered_probability_space
begin

context
begin

private lemma martingale_min_time:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and b: "0 \<le> b"
  shows "martingale M F 0 (\<lambda>t. Y (min t b))"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  show ?thesis
  proof (rule afp.martingale_of_set_integral_eq)
    show "adapted_process M F 0 (\<lambda>t. Y (min t b))"
      unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
    proof (intro ballI)
      fix t :: real assume t: "t \<in> {0..}"
      show "Y (min t b) \<in> borel_measurable (F t)"
        by (rule measurable_F_mono[OF _ Y.adapted]) (use t b in auto)
    qed
    show "integrable M (Y (min t b))" if "0 \<le> t" for t
      by (rule Y.integrable) (use b that in simp)
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)"
    show "set_lebesgue_integral M B (Y (min s b)) = set_lebesgue_integral M B (Y (min t b))"
    proof (cases "s \<le> b")
      case True
      have "s \<le> min t b" using st True by simp
      from Y.set_integral_eq[OF B s this] True show ?thesis by (simp only: min.absorb1)
    next
      case False
      with st show ?thesis by (simp add: min_def)
    qed
  qed
qed

private lemma bounded_capped_weighted_cell:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and a: "0 \<le> a" and ab: "a \<le> b" and bT: "b \<le> T"
    and bound: "AE w in M. \<forall>u\<in>{0..T}. \<bar>Y u w\<bar> \<le> K"
  defines "J \<equiv> \<lambda>t w. Y a w * (Y (min t b) w - Y (min t a) w)"
  shows "martingale M F 0 J" and "0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (J t w)^2)"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  have b: "0 \<le> b" using a ab by simp
  have aT: "a \<le> T" using ab bT by simp
  have eq: "J t w = (if t < a then 0 else Y a w * (Y (min t b) w - Y a w))" for t w
    unfolding J_def using ab by (auto simp: min_def)
  have adapted: "J t \<in> borel_measurable (F t)" if t: "0 \<le> t" for t
  proof (cases "t < a")
    case True
    then show ?thesis using ab by (simp add: J_def min.absorb1)
  next
    case False
    have m [measurable]: "Y a \<in> borel_measurable (F t)" "Y (min t b) \<in> borel_measurable (F t)"
      by (rule measurable_F_mono[OF _ Y.adapted]; use False a b t in auto)+
    show ?thesis unfolding J_def using False by (simp add: min.absorb2, measurable)
  qed
  have m [measurable]: "J t \<in> borel_measurable M" if "0 \<le> t" for t
    by (rule measurable_F_imp_M[OF adapted[OF that]])
  have Jbound: "AE w in M. \<bar>J t w\<bar> \<le> K * (2*K)" if t: "0 \<le> t" for t
    using bound
  proof eventually_elim
    fix w assume p: "\<forall>u\<in>{0..T}. \<bar>Y u w\<bar> \<le> K"
    have A: "\<bar>Y a w\<bar> \<le> K" and B: "\<bar>Y (min t b) w\<bar> \<le> K" and C: "\<bar>Y (min t a) w\<bar> \<le> K"
      using p a aT b bT t by auto
    have K: "0 \<le> K" using A abs_ge_zero[of "Y a w"] by linarith
    have "\<bar>Y (min t b) w - Y (min t a) w\<bar> \<le> 2*K"
      using B C abs_triangle_ineq4[of "Y (min t b) w" "Y (min t a) w"] by linarith
    then show "\<bar>J t w\<bar> \<le> K * (2*K)"
      unfolding J_def abs_mult by (intro mult_mono A K abs_ge_zero)
  qed
  have sq: "integrable M (\<lambda>w. (J t w)^2)" if "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. (K * (2*K))^2"])
    show "integrable M (\<lambda>_. (K * (2*K))^2)" by simp
    show "(\<lambda>w. (J t w)^2) \<in> borel_measurable M" using that by measurable
    show "AE w in M. norm ((J t w)^2) \<le> norm ((K * (2*K))^2)"
      using Jbound[OF that] by eventually_elim (simp add: sq_mono_abs)
  qed
  show "integrable M (\<lambda>w. (J t w)^2)" if "0 \<le> t" by (rule sq[OF that])
  have int: "integrable M (J t)" if "0 \<le> t" for t
    by (rule square_integrable_imp_integrable[OF m[OF that] sq[OF that]])
  have sets_eq: "set_lebesgue_integral M B (J s) = set_lebesgue_integral M B (J t)"
    if s: "a \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)" for B s t
  proof -
    have s0: "0 \<le> s" and t0: "0 \<le> t" using a s st by auto
    interpret Z: martingale M F 0 "\<lambda>u. Y (min u b)" by (rule martingale_min_time[OF Y b])
    interpret C: sigma_finite_subalgebra M "F s" by (rule afp.sigma_finite_subalgebra_F[OF s0])
    let ?d = "\<lambda>w. Y (min t b) w - Y (min s b) w"
    have d: "integrable M ?d" using Z.integrable[OF s0] Z.integrable[OF t0] by simp
    have e: "(\<lambda>w. Y a w * ?d w) = (\<lambda>w. J t w - J s w)"
      using s st by (intro ext) (simp add: eq right_diff_distrib)
    have i: "integrable M (\<lambda>w. Y a w * ?d w)" unfolding e using int[OF s0] int[OF t0] by simp
    have past: "Y a \<in> borel_measurable (F s)" by (rule measurable_F_mono[OF s Y.adapted[OF a]])
    have zero: "AE w in M. cond_exp M (F s) (\<lambda>v. Y a v * ?d v) w = 0"
      using C.cond_exp_measurable_mult(2)[OF i d past] Z.cond_exp_diff_eq_zero[OF s0 st]
      by eventually_elim simp
    have z: "set_lebesgue_integral M B (cond_exp M (F s) (\<lambda>v. Y a v * ?d v)) = 0"
      unfolding set_lebesgue_integral_def
    proof (rule integral_eq_zero_AE)
      show "AE w in M. indicator B w *\<^sub>R cond_exp M (F s) (\<lambda>v. Y a v * ?d v) w = 0"
        using zero by eventually_elim simp
    qed
    have BM: "B \<in> sets M" using B subalgebra_F[of s] by (auto simp: subalgebra_def)
    have "set_lebesgue_integral M B (\<lambda>w. J t w - J s w) = 0"
      using C.cond_exp_set_integral[OF i B] z by (simp only: e)
    moreover have "set_integrable M B (J t)" "set_integrable M B (J s)"
      unfolding set_integrable_def by (intro integrable_mult_indicator BM int s0 t0)+
    ultimately show ?thesis by simp
  qed
  show "martingale M F 0 J"
  proof (rule afp.martingale_of_set_integral_eq[OF _ int])
    show "adapted_process M F 0 J"
      using adapted unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def by blast
    fix B s t assume s: "0 \<le> s" and st: "s \<le> t" and B: "B \<in> sets (F s)"
    show "set_lebesgue_integral M B (J s) = set_lebesgue_integral M B (J t)"
    proof (cases "a \<le> s")
      case True
      show ?thesis by (rule sets_eq[OF True st B])
    next
      case False
      have Js: "J s = (\<lambda>_. 0)" using False by (intro ext) (simp add: eq)
      have Ja: "J a = (\<lambda>_. 0)" using ab by (intro ext) (simp add: eq min.absorb1)
      show ?thesis
      proof (cases "a \<le> t")
        case True
        have "B \<in> sets (F a)" using B sets_F_mono[of s a] False by auto
        from sets_eq[OF order_refl True this] show ?thesis by (simp only: Js Ja)
      next
        case False
        then have "J t = (\<lambda>_. 0)" by (intro ext) (simp add: eq)
        then show ?thesis by (simp only: Js)
      qed
    qed
  qed
qed

text \<open>Capping both endpoints retains the square of the unfinished increment.
  Its compensator is a finite sum of past-weighted martingale increments,
  with no reference to a bracket or to stochastic integration.\<close>
lemma capped_dyadic_qvar_compensator:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real" and n :: nat
  assumes Y: "martingale M F 0 Y" and T: "0 \<le> T"
    and bound: "AE w in M. \<forall>u\<in>{0..T}. \<bar>Y u w\<bar> \<le> K"
  defines "C \<equiv> \<lambda>t w. (Y (min t T) w)^2 - capped_dyadic_qvar Y T n t w"
  shows "martingale M F 0 C"
    and "0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (C t w)^2)"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  let ?p = "\<lambda>k::nat. T * real k / 2^n"
  let ?N = "2^n :: nat"
  let ?J = "\<lambda>k t w. Y (?p k) w * (Y (min t (?p (Suc k))) w - Y (min t (?p k)) w)"
  have mono: "mono ?p" using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have nonneg: "0 \<le> ?p k" for k using T by simp
  have top [simp]: "?p ?N = T" by simp
  have J: "martingale M F 0 (?J k)" "0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (?J k t w)^2)"
    if k: "k < ?N" for k t
  proof -
    have "?p (Suc k) \<le> T" using monoD[OF mono, of "Suc k" ?N] k by simp
    note cell = bounded_capped_weighted_cell[OF Y nonneg monoD[OF mono le_SucI[OF order_refl]] this bound]
    show "martingale M F 0 (?J k)" by (rule cell(1))
    show "0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (?J k t w)^2)" by (rule cell(2))
  qed
  have C: "C t w = (Y 0 w)^2 + 2 * (\<Sum>k<?N. ?J k t w)" if t: "0 \<le> t" for t w
    using capped_dyadic_square_telescope[OF T t, where X=Y and n=n and w=w] unfolding C_def by linarith
  have sum: "martingale M F 0 (\<lambda>t w. \<Sum>k\<in>S. ?J k t w)" if "finite S" "S \<subseteq> {..<?N}" for S
    using that by (induction S rule: finite_induct) (auto simp del: of_nat_Suc intro!: afp.martingale_const martingale.add J(1))
  have Y0 [measurable]: "Y 0 \<in> borel_measurable (F 0)" "Y 0 \<in> borel_measurable M"
    by (rule Y.adapted, simp, rule Y.random_variable, simp)
  have Y0sq: "integrable M (\<lambda>w. ((Y 0 w)^2)^2)"
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. (K^2)^2"])
    show "integrable M (\<lambda>_. (K^2)^2)" by simp
    show "(\<lambda>w. ((Y 0 w)^2)^2) \<in> borel_measurable M" by measurable
    show "AE w in M. norm (((Y 0 w)^2)^2) \<le> norm ((K^2)^2)"
      using bound
    proof eventually_elim
      fix w assume "\<forall>u\<in>{0..T}. \<bar>Y u w\<bar> \<le> K"
      then have "(Y 0 w)^2 \<le> K^2" using T by (auto intro: sq_mono_abs)
      from power_mono[OF this zero_le_power2, of 2]
      show "norm (((Y 0 w)^2)^2) \<le> norm ((K^2)^2)" by simp
    qed
  qed
  have const: "martingale M F 0 (\<lambda>_ w. (Y 0 w)^2)"
    by (rule afp.martingale_const_fun, rule square_integrable_imp_integrable[OF _ Y0sq])
      (intro borel_measurable_power Y0)+
  have R: "martingale M F 0 (\<lambda>t w. (Y 0 w)^2 + 2 * (\<Sum>k<?N. ?J k t w))"
    using martingale.add[OF const martingale.scaleR_const[OF sum[OF finite_lessThan subset_refl], of 2]] by simp
  interpret R: martingale M F 0 "\<lambda>t w. (Y 0 w)^2 + 2 * (\<Sum>k<?N. ?J k t w)" by (rule R)
  have C_adapted: "adapted F C borel"
  unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then have t: "0 \<le> t" by simp
    have "C t = (\<lambda>w. (Y 0 w)^2 + 2 * (\<Sum>k<?N. ?J k t w))" by (intro ext C[OF t])
    then show "C t \<in> borel_measurable (F t)" using R.adapted[OF t] by simp
  qed
  show "martingale M F 0 C" by (rule martingale_fixed_time_AE_cong[OF R C_adapted]) (simp add: C)
  fix t :: real assume t: "0 \<le> t"
  have l2: "?J k t \<in> ito_L2_space M" if "k \<in> {..<?N}" for k
    using that J(2)[OF _ t, of k] borel_measurable_integrable[OF martingale.integrable[OF J(1) t], of k] by (auto simp: ito_L2_space_iff)
  have sum_apply: "(\<Sum>k\<in>S. ?J k t) w = (\<Sum>k\<in>S. ?J k t w)" if "finite S" for S w
    using that by (induction S rule: finite_induct) simp_all
  have l2sum: "(\<lambda>w. \<Sum>k<?N. ?J k t w) \<in> ito_L2_space M"
  proof -
    have "(\<Sum>k<?N. ?J k t) \<in> ito_L2_space M" by (rule spaceN_sum[OF l2])
    moreover have "(\<Sum>k<?N. ?J k t) = (\<lambda>w. \<Sum>k<?N. ?J k t w)"
      by (intro ext sum_apply finite_lessThan)
    ultimately show ?thesis by simp
  qed
  have base: "(\<lambda>w. (Y 0 w)^2) \<in> ito_L2_space M"
    unfolding ito_L2_space_iff by (intro conjI Y0sq borel_measurable_power Y0)
  have "(\<lambda>w. (Y 0 w)^2 + 2 * (\<Sum>k<?N. ?J k t w)) \<in> ito_L2_space M"
    using spaceN_add[OF base spaceN_cmult[OF l2sum, of 2]]
    by (simp add: plus_fun_def scaleR_fun_def)
  then show "integrable M (\<lambda>w. (C t w)^2)" by (simp add: C[OF t] ito_L2_space_iff)
qed

private lemma capped_dyadic_qvar_difference_increment:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real" and T :: real
  assumes T: "0 \<le> T" and mn: "m \<le> n" and k: "k < (2::nat)^n"
  defines "D \<equiv> \<lambda>t w. capped_dyadic_qvar Y T m t w - capped_dyadic_qvar Y T n t w"
  shows "D (T * real (Suc k) / 2^n) w - D (T * real k / 2^n) w =
    2 * (Y (T * real k / 2^n) w - Y (T * real (k div 2^(n-m)) / 2^m) w) *
      (Y (T * real (Suc k) / 2^n) w - Y (T * real k / 2^n) w)"
proof -
  let ?j = "k div 2^(n-m)"
  let ?p = "\<lambda>l::nat. \<lambda>j::nat. T * real j / 2^l"
  note ref = dyadic_refinement_cell[OF T mn k]
  have mono: "mono (?p l)" for l using T
    by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have st: "?p n k \<le> ?p n (Suc k)" by (rule monoD[OF mono le_SucI[OF order_refl]])
  note cell = capped_dyadic_qvar_cell[OF T]
  note left = cell[OF ref(1,2) order_trans[OF st ref(3)]] cell[OF k order_refl st]
  note right = cell[OF ref(1) order_trans[OF ref(2) st] ref(3)] cell[OF k st order_refl]
  show ?thesis unfolding D_def left right
    by (simp add: power2_diff power2_eq_square algebra_simps)
qed

private lemma bounded_dyadic_left_modulus:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and T: "0 \<le> T" and K: "0 \<le> K"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> K"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains W where "\<And>m. W m \<in> borel_measurable M" "\<And>m w. 0 \<le> W m w"
    "\<And>m. integrable M (\<lambda>w. ((W m w)^2)^2)"
    "(\<lambda>m. expectation (\<lambda>w. ((W m w)^2)^2)) \<longlonglongrightarrow> 0"
    "\<And>m n k. m \<le> n \<Longrightarrow> k < 2^n \<Longrightarrow> AE w in M.
      \<bar>Y (T * real k / 2^n) w - Y (T * real (k div 2^(n-m)) / 2^m) w\<bar> \<le> W m w"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  let ?p = "\<lambda>l::nat. \<lambda>j::nat. T * real j / 2^l"
  let ?h = "\<lambda>m n k w. \<bar>Y (?p n k) w - Y (?p m (k div 2^(n-m))) w\<bar>"
  let ?I = "\<lambda>m. {(n, k::nat). m \<le> n \<and> k < 2^n}"
  let ?E = "\<lambda>m w. SUP (n,k)\<in>?I m. ennreal (min (2*K) (?h m n k w))"
  let ?W = "\<lambda>m w. enn2real (?E m w)"
  have p0: "0 \<le> ?p l j" for l j using T by simp
  have pT: "?p l j \<le> T" if "j \<le> 2^l" for l j
  proof -
    have "?p l j \<le> ?p l (2^l)" by (intro divide_right_mono mult_left_mono) (use that T in simp_all)
    then show ?thesis by simp
  qed
  have p_range: "?p n k \<in> {0..T}" "?p m (k div 2^(n-m)) \<in> {0..T}"
    if "m \<le> n" "k < 2^n" for m n k
    using that dyadic_refinement_cell(1)[OF T that] by (auto intro: p0 pT less_imp_le)
  have E_le: "?E m w \<le> ennreal (2*K)" for m w
    by (intro SUP_least) (auto intro: ennreal_leI)
  have E_finite: "?E m w < top" for m w by (rule le_less_trans[OF E_le]) simp
  have E_meas: "?E m \<in> borel_measurable M" for m
  proof (rule borel_measurable_SUP)
    show "countable (?I m)" by simp
    fix z assume "z \<in> ?I m"
    obtain n k where z: "z = (n,k)" by (cases z)
    show "(\<lambda>w. case z of (n,k) \<Rightarrow> ennreal (min (2*K) (?h m n k w))) \<in> borel_measurable M"
      unfolding z using Y.random_variable[OF p0] by measurable
  qed
  have W_meas [measurable]: "?W m \<in> borel_measurable M" for m using E_meas by measurable
  have W_le: "?W m w \<le> 2*K" for m w by (rule enn2real_leI[OF _ E_le]) (use K in simp)
  have dominates: "AE w in M. ?h m n k w \<le> ?W m w" if "m \<le> n" "k < 2^n" for m n k
    using bound
  proof eventually_elim
    fix w assume bounds: "\<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> K"
    have "\<bar>Y (?p n k) w\<bar> \<le> K" "\<bar>Y (?p m (k div 2^(n-m))) w\<bar> \<le> K"
      using bounds p_range[OF that] by blast+
    with abs_triangle_ineq4[of "Y (?p n k) w" "Y (?p m (k div 2^(n-m))) w"]
    have h: "?h m n k w \<le> 2*K" by linarith
    have "ennreal (min (2*K) (?h m n k w)) \<le> ?E m w"
      using that by (intro SUP_upper2[where i="(n,k)"]) auto
    from enn2real_mono[OF this E_finite] show "?h m n k w \<le> ?W m w" by (simp add: min.absorb2[OF h])
  qed
  have plim: "AE w in M. (\<lambda>m. ?W m w) \<longlonglongrightarrow> 0" using cont
  proof eventually_elim
    fix w assume c: "continuous_on {0..T} (\<lambda>t. Y t w)"
    have uc: "uniformly_continuous_on {0..T} (\<lambda>t. Y t w)"
      by (rule compact_uniformly_continuous[OF c compact_Icc])
    show "(\<lambda>m. ?W m w) \<longlonglongrightarrow> 0"
    proof (rule LIMSEQ_I)
      fix e :: real assume e: "0 < e"
      have half: "0 < e/2" using e by simp
      obtain d where d: "0 < d" and mod:
        "\<And>s t. s \<in> {0..T} \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> dist t s < d \<Longrightarrow> dist (Y t w) (Y s w) < e/2"
        using uniformly_continuous_onE[OF uc half] by blast
      have "(\<lambda>m. T / (2::real)^m) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
      from LIMSEQ_D[OF this d] obtain M0 where tail: "\<And>m. M0 \<le> m \<Longrightarrow> T / (2::real)^m < d"
        using T by (auto simp: abs_of_nonneg)
      show "\<exists>M0. \<forall>m\<ge>M0. norm (?W m w - 0) < e"
      proof (intro exI[of _ M0] allI impI)
        fix m assume "M0 \<le> m"
        have "?E m w \<le> ennreal (e/2)"
        proof (rule SUP_least)
          fix z assume "z \<in> ?I m"
          then obtain n k where z: "z = (n,k)" and nk: "m \<le> n" "k < 2^n" by auto
          let ?j = "k div 2^(n-m)"
          note ref = dyadic_refinement_cell[OF T nk]
          have mono: "?p n k \<le> ?p n (Suc k)" by (intro divide_right_mono mult_left_mono) (use T in simp_all)
          have mesh: "?p m (Suc ?j) - ?p m ?j = T / 2^m"
            by (simp add: diff_divide_distrib[symmetric] algebra_simps)
          have "dist (?p n k) (?p m ?j) \<le> T / 2^m"
            using ref(2,3) mono unfolding mesh[symmetric] by (simp add: dist_real_def abs_of_nonneg)
          then have "dist (?p n k) (?p m ?j) < d" using tail[OF \<open>M0 \<le> m\<close>] by linarith
          from mod[OF p_range(2,1)[OF nk] this] show
            "(case z of (n,k) \<Rightarrow> ennreal (min (2*K) (?h m n k w))) \<le> ennreal (e/2)"
            unfolding z case_prod_conv dist_real_def by (meson ennreal_leI min.cobounded2 order_trans less_imp_le)
        qed
        from enn2real_leI[OF _ this] e show "norm (?W m w - 0) < e" by simp
      qed
    qed
  qed
  have bound4: "norm (((?W m w)^2)^2) \<le> ((2*K)^2)^2" for m w
    by (simp only: real_norm_def abs_of_nonneg[OF zero_le_power2])
      (intro power_mono W_le enn2real_nonneg zero_le_power2)
  have i: "integrable M (\<lambda>w. ((?W m w)^2)^2)" for m
    by (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. ((2*K)^2)^2"])
      (simp, intro borel_measurable_power W_meas, simp only: real_norm_def abs_of_nonneg[OF zero_le_power2], intro AE_I2 power_mono W_le enn2real_nonneg zero_le_power2)
  have lim: "(\<lambda>m. expectation (\<lambda>w. ((?W m w)^2)^2)) \<longlonglongrightarrow> expectation (\<lambda>_. 0)"
  proof (rule integral_dominated_convergence[where w="\<lambda>_. ((2*K)^2)^2"])
    show "(\<lambda>w. ((?W m w)^2)^2) \<in> borel_measurable M" for m by (intro borel_measurable_power W_meas)
    show "(\<lambda>_. 0::real) \<in> borel_measurable M" "integrable M (\<lambda>_. ((2*K)^2)^2)" by simp_all
    show "AE w in M. (\<lambda>m. ((?W m w)^2)^2) \<longlonglongrightarrow> 0"
      using plim by eventually_elim (auto intro!: tendsto_intros)
    show "AE w in M. norm (((?W m w)^2)^2) \<le> ((2*K)^2)^2" for m by (intro AE_I2 bound4)
  qed
  show thesis by (rule that[OF W_meas enn2real_nonneg i _ dominates]) (use lim in simp)
qed

private lemma nonnegative_square_integrable_product:
  fixes f g :: "'a \<Rightarrow> real"
  assumes f: "f \<in> borel_measurable M" "integrable M (\<lambda>w. (f w)^2)" "\<And>w. 0 \<le> f w"
    and g: "g \<in> borel_measurable M" "integrable M (\<lambda>w. (g w)^2)" "\<And>w. 0 \<le> g w"
  shows "integrable M (\<lambda>w. f w * g w)"
    and "expectation (\<lambda>w. f w * g w) \<le>
      sqrt (expectation (\<lambda>w. (f w)^2)) * sqrt (expectation (\<lambda>w. (g w)^2))"
proof -
  have p: "(2::real) > 0" "1/2 + 1/2 = (1::real)" by simp_all
  have pow: "x powr 2 = x^2" if "0 \<le> x" for x :: real
    using powr_realpow'[OF that, where n=2] by simp
  have fp: "(\<lambda>w. \<bar>f w\<bar> powr 2) = (\<lambda>w. (f w)^2)"
    and gp: "(\<lambda>w. \<bar>g w\<bar> powr 2) = (\<lambda>w. (g w)^2)"
    by (simp_all add: abs_of_nonneg f(3) g(3) pow)
  note H = Holder_inequality[OF p(1,1,2) f(1) g(1), unfolded fp gp, OF f(2) g(2)]
  show "integrable M (\<lambda>w. f w * g w)" by (rule H(1))
  show "expectation (\<lambda>w. f w * g w) \<le>
      sqrt (expectation (\<lambda>w. (f w)^2)) * sqrt (expectation (\<lambda>w. (g w)^2))"
    using H(2) by (simp add: abs_of_nonneg f(3) g(3) mult_nonneg_nonneg powr_half_sqrt integral_nonneg)
qed

text \<open>The dominating random variables are measurable and square integrable.
  Their squared means tend to zero uniformly over all pairs of sufficiently
  fine grids, not just when one resolution is fixed.\<close>
lemma bounded_martingale_capped_dyadic_qvar_Cauchy:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and T: "0 \<le> T" and K: "0 \<le> K"
    and zero: "AE w in M. Y 0 w = 0"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> K"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains D :: "nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>m n. D m n \<in> ito_L2_space M" "\<And>m n w. 0 \<le> D m n w"
    "AE w in M. \<forall>m n. \<forall>t\<in>{0..T}. \<bar>capped_dyadic_qvar Y T m t w - capped_dyadic_qvar Y T n t w\<bar> \<le> D m n w"
    "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. expectation (\<lambda>w. (D m n w)^2) < e"
proof (cases "T = 0")
  case True
  show thesis by (rule that[of "\<lambda>_ _ _. 0"]) (simp_all add: True ito_L2_space_iff)
next
  case False
  then have Tpos: "0 < T" using T by simp
  interpret Y: martingale M F 0 Y by (rule Y)
  let ?p = "\<lambda>l::nat. \<lambda>j::nat. T * real j / 2^l"
  let ?Q = "capped_dyadic_qvar Y T"
  let ?Z = "\<lambda>t. Y (min t T)"
  have Z: "martingale M F 0 ?Z" by (rule martingale_min_time[OF Y T])
  have Zsq: "integrable M (\<lambda>w. (?Z t w)^2)" if t: "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. K^2"])
    show "integrable M (\<lambda>_. K^2)" by simp
    show "(\<lambda>w. (?Z t w)^2) \<in> borel_measurable M"
      by (rule borel_measurable_power, rule Y.random_variable) (use T t in simp)
    have "min t T \<in> {0..T}" using T t by simp
    then show "AE w in M. norm ((?Z t w)^2) \<le> norm (K^2)"
      using bound[THEN AE_mp, of "\<lambda>w. \<bar>?Z t w\<bar> \<le> K"]
      by (auto intro!: AE_I2 elim!: eventually_mono simp: sq_mono_abs)
  qed
  have Z0: "AE w in M. ?Z 0 w = 0" using zero by (simp add: min.absorb1[OF T])
  have p_mono: "mono (?p n)" for n using T
    by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have p0: "0 \<le> ?p n k" for n k using T by simp
  have top [simp]: "?p n (2^n) = T" for n by simp
  let ?B = "10 * K^2 * expectation (\<lambda>w. (Y T w)^2)"
  have Qsq: "integrable M (\<lambda>w. (?Q n T w)^2)"
    and Qle: "expectation (\<lambda>w. (?Q n T w)^2) \<le> ?B" for n
  proof -
    have Z_bound: "AE w in M. \<bar>?Z u w\<bar> \<le> K" if "u \<in> {0..?p n (2^n)}" for u
      using bound by eventually_elim (use that in auto)
    have p_mono_on: "mono_on {..2^n} (?p n)" by (intro mono_onI monoD[OF p_mono])
    note q = bounded_martingale_sampled_qvar_second_moment[OF Z Zsq Z0 _ p_mono_on Z_bound]
    show "integrable M (\<lambda>w. (?Q n T w)^2)" using q(1) unfolding capped_dyadic_qvar_def by (simp add: min.commute)
    show "expectation (\<lambda>w. (?Q n T w)^2) \<le> ?B" using q(2) unfolding capped_dyadic_qvar_def by (simp add: min.commute)
  qed
  have capped_sample [measurable]: "Y (min T (?p n k)) \<in> borel_measurable M" for n k
    by (rule Y.random_variable) (use T p0 in simp)
  have Q_meas: "?Q n T \<in> borel_measurable M" for n unfolding capped_dyadic_qvar_def qvar_def
    by measurable
  obtain W where W: "\<And>m. W m \<in> borel_measurable M" "\<And>m w. 0 \<le> W m w"
    "\<And>m. integrable M (\<lambda>w. ((W m w)^2)^2)"
    "(\<lambda>m. expectation (\<lambda>w. ((W m w)^2)^2)) \<longlonglongrightarrow> 0"
    "\<And>m n k. m \<le> n \<Longrightarrow> k < 2^n \<Longrightarrow> AE w in M.
      \<bar>Y (?p n k) w - Y (?p m (k div 2^(n-m))) w\<bar> \<le> W m w"
    by (rule bounded_dyadic_left_modulus[OF Y T K bound cont]) blast
  let ?r = "\<lambda>m. 16 * sqrt (expectation (\<lambda>w. ((W m w)^2)^2)) * sqrt ?B"
  have "?r \<longlonglongrightarrow> 16 * sqrt 0 * sqrt ?B"
    by (intro tendsto_mult tendsto_const tendsto_real_sqrt W(4))
  then have r_lim: "?r \<longlonglongrightarrow> 0" by simp
  have pair: "\<exists>d. d \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> d w) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Q m t w - ?Q n t w\<bar> \<le> d w) \<and>
      expectation (\<lambda>w. (d w)^2) \<le> ?r m" if mn: "m \<le> n" for m n
  proof -
    let ?L = "\<lambda>t w. ?Q m t w - ?Q n t w"
    let ?C = "\<lambda>l t w. (?Z t w)^2 - ?Q l t w"
    let ?N = "2^n :: nat"
    let ?q = "\<lambda>k. Y (?p n k)"
    have L_eq: "?L = (\<lambda>t w. ?C n t w - ?C m t w)" by simp
    note C = capped_dyadic_qvar_compensator[OF Y T bound]
    have L: "martingale M F 0 ?L" using martingale.diff[OF C(1) C(1), of n m] by (simp flip: L_eq)
    have C_L2: "?C l t \<in> ito_L2_space M" if "0 \<le> t" for l t
      unfolding ito_L2_space_iff
      by (intro conjI C(2)[OF that] borel_measurable_integrable[OF martingale.integrable[OF C(1) that]])
    have Lsq: "integrable M (\<lambda>w. (?L t w)^2)" if "0 \<le> t" for t
      using spaceN_diff[OF C_L2[OF that, of n] C_L2[OF that, of m]]
      by (simp add: ito_L2_space_iff minus_fun_def)
    have Lcont: "AE w in M. continuous_on {0..T} (\<lambda>t. ?L t w)"
      using cont by eventually_elim (intro continuous_intros capped_dyadic_qvar_continuous[OF T])
    interpret d: horizon_sq_int_martingale M F ?L T
      by (intro horizon_sq_int_martingale.intro[OF L] horizon_sq_int_martingale_axioms.intro
          Tpos prob_space_axioms Lsq)
    interpret S: sq_int_martingale M "\<lambda>k. F (?p n k)" "\<lambda>k. ?L (?p n k)"
      by (rule sq_int_martingale_sampled[OF L p0 p_mono Lsq])
    have L0: "?L 0 w = 0" for w unfolding capped_dyadic_qvar_def qvar_def using T
      by (simp add: min.absorb1[OF p0])
    have E0: "expectation (\<lambda>w. (?L 0 w)^2) = 0" by (simp only: L0 zero_power numeral_neq_zero integral_zero)
    have cap: "min T (?p n k) = ?p n k" if "k \<le> ?N" for k
      using monoD[OF p_mono[of n] that] by simp
    have Q_terminal: "?Q n T w = qvar ?q ?N w" for w
      unfolding capped_dyadic_qvar_def qvar_def
    proof (intro sum.cong refl)
      fix k assume "k \<in> {..<?N}"
      then have "k \<le> ?N" "Suc k \<le> ?N" by simp_all
      then show "(Y (min T (?p n (Suc k))) w - Y (min T (?p n k)) w)^2 = (?q (Suc k) w - ?q k w)^2"
        by (simp only: cap)
    qed
    let ?P = "\<lambda>w. (W m w)^2 * ?Q n T w"
    have Wsq_meas: "(\<lambda>w. (W m w)^2) \<in> borel_measurable M" by (rule borel_measurable_power[OF W(1)])
    note cs = nonnegative_square_integrable_product[OF Wsq_meas W(3) zero_le_power2 Q_meas Qsq]
    have Q0: "0 \<le> ?Q n T w" for w unfolding capped_dyadic_qvar_def by (rule qvar_nonneg)
    have Pi: "integrable M ?P" by (rule cs(1)[OF Q0])
    have energy: "expectation (\<lambda>w. (?L T w)^2) \<le> 4 * expectation ?P"
    proof -
      have "expectation (\<lambda>w. (?L T w)^2) = expectation (qvar (\<lambda>k. ?L (?p n k)) ?N)"
        using S.expectation_sq_qvar[of ?N] by (simp add: E0)
      also have "\<dots> \<le> expectation (\<lambda>w. 4 * ?P w)"
      proof (rule integral_mono_AE[OF S.qvar_integrable integrable_mult_right[OF Pi]])
        have "AE w in M. \<forall>k<?N. \<bar>?q k w - Y (?p m (k div 2^(n-m))) w\<bar> \<le> W m w"
        proof (intro AE_all_countable[THEN iffD2] allI)
          fix k :: nat
          show "AE w in M. k < ?N \<longrightarrow> \<bar>?q k w - Y (?p m (k div 2^(n-m))) w\<bar> \<le> W m w"
            by (cases "k < ?N") (simp_all add: W(5)[OF mn])
        qed
        then show "AE w in M. qvar (\<lambda>k. ?L (?p n k)) ?N w \<le> 4 * ?P w"
        proof eventually_elim
          fix w assume h: "\<forall>k<?N. \<bar>?q k w - Y (?p m (k div 2^(n-m))) w\<bar> \<le> W m w"
          show "qvar (\<lambda>k. ?L (?p n k)) ?N w \<le> 4 * ?P w"
            unfolding Q_terminal qvar_def mult.assoc[symmetric] sum_distrib_left
          proof (rule sum_mono)
            fix k assume "k \<in> {..<?N}"
            then have k: "k < ?N" by simp
            have "(?q k w - Y (?p m (k div 2^(n-m))) w)^2 \<le> (W m w)^2"
              by (rule sq_mono_abs) (use h k in blast)
            then show "(?L (?p n (Suc k)) w - ?L (?p n k) w)^2 \<le> 4 * (W m w)^2 * (?q (Suc k) w - ?q k w)^2"
              unfolding capped_dyadic_qvar_difference_increment[OF T mn k] power_mult_distrib
              by (intro mult_right_mono mult_left_mono zero_le_power2) simp_all
          qed
        qed
      qed
      finally show ?thesis by simp
    qed
    have doob: "expectation (\<lambda>w. (d.Dsup w)^2) \<le> 4 * expectation (\<lambda>w. (?L T w)^2)"
    proof -
      have "ennreal (expectation (\<lambda>w. (d.Dsup w)^2)) = (\<integral>\<^sup>+w. (d.esup w)^2 \<partial>M)"
        unfolding nn_integral_eq_integral[OF d.Dsup_sq_integrable AE_I2[OF zero_le_power2], symmetric]
        by (rule nn_integral_cong_AE) (use d.Dsup_eq_AE in
          \<open>eventually_elim, simp add: ennreal_power[symmetric] d.Dsup_nonneg\<close>)
      also have "\<dots> \<le> ennreal (4 * expectation (\<lambda>w. (?L T w)^2))" by (rule d.esup_sq_nn_integral_le)
      finally show ?thesis by (simp add: integral_nonneg)
    qed
    have "expectation (\<lambda>w. (d.Dsup w)^2) \<le> 16 * expectation ?P" using doob energy by linarith
    also have "\<dots> \<le> 16 * sqrt (expectation (\<lambda>w. ((W m w)^2)^2)) * sqrt (expectation (\<lambda>w. (?Q n T w)^2))"
      using mult_left_mono[OF cs(2)[OF Q0], of 16] by (simp add: mult.assoc)
    also have "\<dots> \<le> ?r m" by (intro mult_left_mono real_sqrt_le_mono Qle) (simp add: integral_nonneg)
    finally have est: "expectation (\<lambda>w. (d.Dsup w)^2) \<le> ?r m" .
    show ?thesis by (intro exI[of _ d.Dsup] conjI allI d.Dsup_nonneg est)
      (use d.Dsup_sq_integrable d.Dsup_dominates[OF Lcont] in \<open>auto simp: ito_L2_space_iff elim!: eventually_mono\<close>)
  qed
  let ?P = "\<lambda>m n d. d \<in> ito_L2_space M \<and> (\<forall>w. 0 \<le> d w) \<and>
    (AE w in M. \<forall>t\<in>{0..T}. \<bar>?Q m t w - ?Q n t w\<bar> \<le> d w) \<and>
    expectation (\<lambda>w. (d w)^2) \<le> ?r (min m n)"
  have exists: "\<exists>d. ?P m n d" for m n
  proof (cases "m \<le> n")
    case True
    then show ?thesis using pair[OF True] by (simp add: min.absorb1)
  next
    case False
    then have nm: "n \<le> m" by simp
    show ?thesis using pair[OF nm] min.absorb2[OF nm] by (simp add: abs_minus_commute)
  qed
  let ?D = "\<lambda>m n. SOME d. ?P m n d"
  have D: "?P m n (?D m n)" for m n by (rule someI_ex[OF exists])
  show thesis
  proof (rule that[of ?D])
    show "?D m n \<in> ito_L2_space M" "0 \<le> ?D m n w" for m n w using D[of m n] by blast+
    show "AE w in M. \<forall>m n. \<forall>t\<in>{0..T}. \<bar>?Q m t w - ?Q n t w\<bar> \<le> ?D m n w"
      by (intro AE_all_countable[THEN iffD2] allI) (use D in blast)
    fix e :: real assume "0 < e"
    from LIMSEQ_D[OF r_lim this] obtain N where N: "\<And>m. N \<le> m \<Longrightarrow> ?r m < e" by auto
    have "expectation (\<lambda>w. (?D m n w)^2) < e" if "N \<le> m" "N \<le> n" for m n
    proof -
      have "expectation (\<lambda>w. (?D m n w)^2) \<le> ?r (min m n)" using D[of m n] by blast
      also have "?r (min m n) < e" by (rule N) (use that in simp)
      finally show ?thesis .
    qed
    then show "\<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. expectation (\<lambda>w. (?D m n w)^2) < e" by blast
  qed
qed

subsection \<open>A bracket for the bounded frozen martingale\<close>

lemma capped_dyadic_qvar_adapted:
  assumes Y: "martingale M F 0 Y" and T: "0 \<le> T" and t: "0 \<le> t"
  shows "capped_dyadic_qvar Y T n t \<in> borel_measurable (F t)"
proof -
  have [measurable]: "Y (min t (T * real k / 2^n)) \<in> borel_measurable (F t)" for k :: nat
    by (rule measurable_F_mono[OF _ adapted_process.adapted[OF martingale.axioms(2)[OF Y]]]) (use t T in auto)
  show ?thesis unfolding capped_dyadic_qvar_def qvar_def by measurable
qed

private lemma capped_dyadic_qvar_freeze:
  assumes T: "0 \<le> T" and t: "T \<le> t"
  shows "capped_dyadic_qvar Y T n t = capped_dyadic_qvar Y T n T"
proof -
  let ?p = "\<lambda>k::nat. T * real k / 2^n"
  have pT: "?p k \<le> T" if "k \<le> 2^n" for k
  proof -
    have "?p k \<le> ?p (2^n)" by (intro divide_right_mono mult_left_mono) (use T that in simp_all)
    then show ?thesis by simp
  qed
  have cap: "min t (?p k) = min T (?p k)" if "k \<le> 2^n" for k
    using pT[OF that] order_trans[OF pT[OF that] t] by (simp only: min.absorb2)
  show ?thesis unfolding capped_dyadic_qvar_def qvar_def
    by (intro ext sum.cong refl) (auto simp only: lessThan_iff cap less_imp_le Suc_leI)
qed

private lemma fast_uniform_dyadic_qvar_limit:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and T: "0 \<le> T" and K: "0 \<le> K"
    and zero: "AE w in M. Y 0 w = 0"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> K"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains D r where
    "\<And>m n. D m n \<in> ito_L2_space M" "\<And>m n w. 0 \<le> D m n w"
    "AE w in M. \<forall>m n. \<forall>t\<in>{0..T}. \<bar>capped_dyadic_qvar Y T m t w - capped_dyadic_qvar Y T n t w\<bar> \<le> D m n w"
    "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. expectation (\<lambda>w. (D m n w)^2) < e"
    "strict_mono r"
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar Y T (r j) t w)
      (\<lambda>t. lim (\<lambda>j. capped_dyadic_qvar Y T (r j) t w)) sequentially"
proof -
  let ?Q = "capped_dyadic_qvar Y T"
  obtain D where D: "\<And>m n. D m n \<in> ito_L2_space M" "\<And>m n w. 0 \<le> D m n w"
    "AE w in M. \<forall>m n. \<forall>t\<in>{0..T}. \<bar>?Q m t w - ?Q n t w\<bar> \<le> D m n w"
    "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. expectation (\<lambda>w. (D m n w)^2) < e"
    by (rule bounded_martingale_capped_dyadic_qvar_Cauchy[OF Y T K zero bound cont]) blast
  let ?a = "\<lambda>j::nat. (1/2::real)^j"
  have "\<forall>j. \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. expectation (\<lambda>w. (D m n w)^2) < (?a j)^2"
    by (intro allI D(4)) simp
  from choice[OF this] obtain N where N: "\<And>j m n. N j \<le> m \<Longrightarrow> N j \<le> n \<Longrightarrow>
    expectation (\<lambda>w. (D m n w)^2) < (?a j)^2" by blast
  define r where "r = rec_nat (N 0) (\<lambda>j v. max (Suc v) (N (Suc j)))"
  have rN: "N j \<le> r j" for j by (cases j) (simp_all add: r_def)
  have step: "r j < r (Suc j)" for j unfolding r_def by simp
  then have r: "strict_mono r" by (simp add: strict_mono_Suc_iff)
  let ?d = "\<lambda>j. D (r (Suc j)) (r j)"
  have di: "integrable M (?d j)" for j
    using D(1) unfolding ito_L2_space_iff by (blast intro: square_integrable_imp_integrable)
  have mean: "expectation (?d j) \<le> ?a j" for j
  proof -
    have "(expectation (?d j))^2 \<le> expectation (\<lambda>w. (?d j w)^2)"
      using expectation_abs_square_le[OF D(1), of "r (Suc j)" "r j"] by (simp add: abs_of_nonneg D(2))
    also have "\<dots> \<le> (?a j)^2" by (rule less_imp_le, rule N[OF _ rN]) (rule order_trans[OF rN less_imp_le[OF step]])
    finally show ?thesis by (simp add: power2_le_iff_abs_le)
  qed
  have "summable (\<lambda>j. expectation (?d j))"
    by (rule summable_comparison_test'[where g="?a" and N=0]) (use mean D(2) in \<open>simp_all add: integral_nonneg summable_geometric\<close>)
  from ae_summable_nonnegative[OF di D(2) this] D(3) have ul:
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. ?Q (r j) t w) (\<lambda>t. lim (\<lambda>j. ?Q (r j) t w)) sequentially"
    by eventually_elim (blast intro: uniform_limit_of_summable_increments)
  show thesis by (rule that[OF D r ul])
qed

private lemma square_integrable_Fatou:
  fixes f :: "'a \<Rightarrow> real" and g :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes f: "f \<in> borel_measurable M" and g: "\<And>j. g j \<in> ito_L2_space M"
    and ae: "AE w in M. ennreal ((f w)^2) \<le> liminf (\<lambda>j. ennreal ((g j w)^2))"
    and b: "eventually (\<lambda>j. expectation (\<lambda>w. (g j w)^2) \<le> b) sequentially"
    and b0: "0 \<le> b"
  shows "f \<in> ito_L2_space M" and "expectation (\<lambda>w. (f w)^2) \<le> b"
proof -
  have gM [measurable]: "g j \<in> borel_measurable M" and gi: "integrable M (\<lambda>w. (g j w)^2)" for j
    using g[of j] by (auto simp: ito_L2_space_iff)
  have "(\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) \<le> (\<integral>\<^sup>+w. liminf (\<lambda>j. ennreal ((g j w)^2)) \<partial>M)"
    by (rule nn_integral_mono_AE[OF ae])
  also have "\<dots> \<le> liminf (\<lambda>j. \<integral>\<^sup>+w. ennreal ((g j w)^2) \<partial>M)"
    by (rule nn_integral_liminf) measurable
  also have "\<dots> \<le> ennreal b"
    unfolding nn_integral_eq_integral[OF gi AE_I2[OF zero_le_power2]]
    by (rule Liminf_le) (simp, rule eventually_mono[OF b], rule ennreal_leI)
  finally have le: "(\<integral>\<^sup>+w. ennreal ((f w)^2) \<partial>M) \<le> ennreal b" .
  have i: "integrable M (\<lambda>w. (f w)^2)"
    by (rule integrableI_nonneg) (use f le in \<open>measurable, simp, meson ennreal_less_top le_less_trans\<close>)
  then show "f \<in> ito_L2_space M" using f by (simp add: ito_L2_space_iff)
  show "expectation (\<lambda>w. (f w)^2) \<le> b"
    using le unfolding nn_integral_eq_integral[OF i AE_I2[OF zero_le_power2]] by (simp add: b0)
qed

private lemma capped_dyadic_qvar_bound:
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}" and b: "\<And>u. u \<in> {0..T} \<Longrightarrow> \<bar>Y u w\<bar> \<le> K"
  shows "capped_dyadic_qvar Y T n t w \<le> 4 * real (2^n :: nat) * K^2"
proof -
  let ?p = "\<lambda>k::nat. min t (T * real k / 2^n)"
  have p: "?p k \<in> {0..T}" for k using t T by auto
  have d: "(Y (?p (Suc k)) w - Y (?p k) w)^2 \<le> (2*K)^2" for k
  proof (rule sq_mono_abs)
    have "\<bar>Y (?p (Suc k)) w - Y (?p k) w\<bar> \<le> \<bar>Y (?p (Suc k)) w\<bar> + \<bar>Y (?p k) w\<bar>"
      by (rule abs_triangle_ineq4)
    also have "\<dots> \<le> 2*K" using add_mono[OF b[OF p[of "Suc k"]] b[OF p[of k]]] by linarith
    finally show "\<bar>Y (?p (Suc k)) w - Y (?p k) w\<bar> \<le> 2*K" .
  qed
  have "(\<Sum>k<2^n. (Y (?p (Suc k)) w - Y (?p k) w)^2) \<le> (\<Sum>k<(2^n :: nat). (2*K)^2)"
    by (intro sum_mono d)
  then show ?thesis unfolding capped_dyadic_qvar_def qvar_def
    by (simp add: power_mult_distrib ac_simps)
qed


text \<open>The bracket is for the martingale frozen at \<open>T\<close>. The measurable
  errors represent the uniform distances on one full event; no claim of
  measurability of the uncountable path supremum is needed off that event.\<close>
lemma bounded_martingale_capped_dyadic_bracket:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "martingale M F 0 Y" and T: "0 \<le> T" and K: "0 \<le> K"
    and zero: "AE w in M. Y 0 w = 0"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> K"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains A and S :: "nat \<Rightarrow> 'a \<Rightarrow> real" and r :: "nat \<Rightarrow> nat" where
    "ito_driver M F (\<lambda>t. Y (min t T)) A"
    "AE w in M. \<forall>t\<ge>T. A t w = A T w"
    "\<And>n. S n \<in> ito_L2_space M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar Y T n t w - A t w\<bar>)"
    "(\<lambda>n. expectation (\<lambda>w. (S n w)^2)) \<longlonglongrightarrow> 0"
    "strict_mono r"
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar Y T (r j) t w) (\<lambda>t. A t w) sequentially"
proof -
  let ?Q = "capped_dyadic_qvar Y T"
  let ?Z = "\<lambda>t. Y (min t T)"
  have Z: "martingale M F 0 ?Z" by (rule martingale_min_time[OF Y T])
  interpret Z: martingale M F 0 ?Z by (rule Z)
  have Zsq: "integrable M (\<lambda>w. (?Z t w)^2)" if t: "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. K^2"])
    show "integrable M (\<lambda>_. K^2)" by simp
    show "(\<lambda>w. (?Z t w)^2) \<in> borel_measurable M"
      by (rule borel_measurable_power, rule Z.random_variable[OF t])
    show "AE w in M. norm ((?Z t w)^2) \<le> norm (K^2)"
      using bound by eventually_elim (use T t in \<open>auto intro: sq_mono_abs\<close>)
  qed
  have Zcont: "AE w in M. continuous_on {0..} (\<lambda>t. ?Z t w)"
    using cont
  proof eventually_elim
    fix w assume c: "continuous_on {0..T} (\<lambda>t. Y t w)"
    show "continuous_on {0..} (\<lambda>t. ?Z t w)"
      by (rule continuous_on_compose2[OF c]) (intro continuous_intros, use T in auto)
  qed
  note C = capped_dyadic_qvar_compensator(1)[OF Y T bound]
  show thesis
  proof (cases "T = 0")
    case True
    have A: "ito_driver M F ?Z (\<lambda>_ _. 0)"
    proof (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro)
      show "predictable_process M F 0 (\<lambda>(_::real) (_::'a). (0::real))"
        by (rule afp.predictable_process_const') simp
      show "martingale M F 0 (\<lambda>t w. (?Z t w)^2 - 0)" using C[of 0] True by simp
    qed (use Z Zsq Zcont in auto)
    show thesis by (rule that[OF A, of "\<lambda>_ _. 0" id])
      (simp_all add: True ito_L2_space_iff uniform_limit_iff strict_mono_def)
  next
    case False
    then have Tpos: "0 < T" using T by simp
    interpret G: horizon_sq_int_martingale M F ?Z T
      by (intro horizon_sq_int_martingale.intro[OF Z] horizon_sq_int_martingale_axioms.intro
          Tpos prob_space_axioms Zsq)
    let ?p = "G.dy"
    let ?k = "\<lambda>n t. nat \<lfloor>t * 2^n / T\<rfloor>"
    have p: "?p n k \<in> {0..T}" if "k \<le> 2^n" for n k using G.dy_nonneg G.dy_le_u[OF that] by simp
    have floor_idx: "?k n t \<le> 2^n" if "t \<in> {0..T}" for n t
      using that G.dy_floor_idx[of t n] by simp
    obtain D r where D: "\<And>m n. D m n \<in> ito_L2_space M" "\<And>m n w. 0 \<le> D m n w"
      "AE w in M. \<forall>m n. \<forall>t\<in>{0..T}. \<bar>?Q m t w - ?Q n t w\<bar> \<le> D m n w"
      "\<And>e. 0 < e \<Longrightarrow> \<exists>N. \<forall>m\<ge>N. \<forall>n\<ge>N. expectation (\<lambda>w. (D m n w)^2) < e"
      and r: "strict_mono r"
      and ul: "AE w in M. uniform_limit {0..T} (\<lambda>j t. ?Q (r j) t w)
        (\<lambda>t. lim (\<lambda>j. ?Q (r j) t w)) sequentially"
      by (rule fast_uniform_dyadic_qvar_limit[OF Y T K zero bound cont]) blast
    let ?B = "\<lambda>t w. lim (\<lambda>j. ?Q (r j) t w)"
    have QF: "?Q n t \<in> borel_measurable (F t)" if "0 \<le> t" for n t
      by (rule capped_dyadic_qvar_adapted[OF Y T that])
    have BF: "?B t \<in> borel_measurable (F t)" if "0 \<le> t" for t
      by (intro borel_measurable_lim_metric QF that)
    have QM [measurable]: "?Q n t \<in> borel_measurable M" if "0 \<le> t" for n t
      by (rule measurable_F_imp_M[OF QF[OF that]])
    have BM [measurable]: "?B t \<in> borel_measurable M" if "0 \<le> t" for t
      by (rule measurable_F_imp_M[OF BF[OF that]])
    have B0: "?B 0 w = 0" for w
      unfolding capped_dyadic_qvar_def qvar_def using T by (simp add: min.absorb1)
    have Qmin: "?Q n (min t T) = ?Q n t" for n t
    proof (cases "t \<le> T")
      case True then show ?thesis by (simp only: min.absorb1)
    next
      case False
      then have t: "T \<le> t" by simp
      show ?thesis by (simp only: min.absorb2[OF t] capped_dyadic_qvar_freeze[OF T t])
    qed
    have Bmin: "?B (min t T) = ?B t" for t by (simp only: Qmin)
    have Blim: "AE w in M. \<forall>t\<in>{0..T}. (\<lambda>j. ?Q (r j) t w) \<longlonglongrightarrow> ?B t w"
      using ul
    proof eventually_elim
      fix w assume u: "uniform_limit {0..T} (\<lambda>j t. ?Q (r j) t w) (\<lambda>t. ?B t w) sequentially"
      show "\<forall>t\<in>{0..T}. (\<lambda>j. ?Q (r j) t w) \<longlonglongrightarrow> ?B t w"
      proof
        fix t assume "t \<in> {0..T}"
        then have "{t} \<subseteq> {0..T}" by simp
        from uniform_limit_on_subset[OF u this] show "(\<lambda>j. ?Q (r j) t w) \<longlonglongrightarrow> ?B t w" by simp
      qed
    qed
    have Bcont: "AE w in M. continuous_on {0..T} (\<lambda>t. ?B t w)"
      using ul cont
    proof eventually_elim
      fix w assume u: "uniform_limit {0..T} (\<lambda>j t. ?Q (r j) t w) (\<lambda>t. ?B t w) sequentially"
        and c: "continuous_on {0..T} (\<lambda>t. Y t w)"
      show "continuous_on {0..T} (\<lambda>t. ?B t w)"
        by (rule uniform_limit_theorem[OF _ u]) (simp_all add: capped_dyadic_qvar_continuous[where Y=Y and w=w, OF T c])
    qed
    then have Bcont_all: "AE w in M. continuous_on {0..} (\<lambda>t. ?B t w)"
    proof eventually_elim
      fix w assume c: "continuous_on {0..T} (\<lambda>t. ?B t w)"
      have cmin: "continuous_on {0..} (\<lambda>t. ?B (min t T) w)"
        by (rule continuous_on_compose2[OF c]) (intro continuous_intros, use T in auto)
      have eq: "(\<lambda>t. ?B (min t T) w) = (\<lambda>t. ?B t w)" by (intro ext fun_cong[OF Bmin])
      show "continuous_on {0..} (\<lambda>t. ?B t w)" by (rule arg_cong[where f="continuous_on {0..}", OF eq, THEN iffD1, OF cmin])
    qed
    have Qterm: "?Q n T w = qvar (\<lambda>k. Y (?p n k)) (2^n) w" for n w
    proof -
      have cap: "min T (?p n k) = ?p n k" if "k \<le> 2^n" for k
        by (rule min.absorb2[OF G.dy_le_u[OF that]])
      show ?thesis unfolding capped_dyadic_qvar_def G.dy_def[symmetric] qvar_def
        by (intro sum.cong refl) (auto simp only: lessThan_iff cap less_imp_le Suc_leI)
    qed
    let ?R = "\<lambda>n t. qvar (\<lambda>k. Y (?p n k)) (?k n t)"
    have Rmono: "?R n s w \<le> ?R n t w" if "s \<le> t" for n s t w
      by (intro qvar_mono nat_mono floor_mono divide_right_mono mult_right_mono) (use T that in simp_all)
    have cell: "?Q n t w - ?R n t w = (Y t w - Y (?p n (?k n t)) w)^2"
      if t: "t \<in> {0..T}" for n t w
    proof -
      let ?j = "?k n t"
      have l: "?p n ?j \<le> t" and c: "t - T / 2^n \<le> ?p n ?j"
        using G.dy_floor_le[of t n] G.dy_floor_close[of t n] t by simp_all
      have mesh: "?p n (Suc ?j) - ?p n ?j = T / 2^n"
        unfolding G.dy_def by (simp add: diff_divide_distrib[symmetric] algebra_simps)
      show ?thesis
      proof (cases "?j < 2^n")
        case True
        have "t \<le> ?p n (Suc ?j)" using c mesh by linarith
        from capped_dyadic_qvar_cell[OF T True l[unfolded G.dy_def] this[unfolded G.dy_def], of Y w]
        show ?thesis unfolding G.dy_def by simp
      next
        case False
        then have j: "?j = 2^n" using floor_idx[OF t, of n] by simp
        have "t = T" using l t by (simp add: j)
        show ?thesis unfolding j by (simp only: \<open>t = T\<close> Qterm G.dy_top diff_self zero_power numeral_neq_zero)
      qed
    qed
    have Bmono: "AE w in M. \<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?B s w \<le> ?B t w"
      using Blim cont
    proof eventually_elim
      fix w assume lim: "\<forall>t\<in>{0..T}. (\<lambda>j. ?Q (r j) t w) \<longlonglongrightarrow> ?B t w"
        and c: "continuous_on {0..T} (\<lambda>t. Y t w)"
      have diff: "uniform_limit {0..T} (\<lambda>n t. ?Q n t w - ?R n t w) (\<lambda>_. 0) sequentially"
      proof (rule uniform_limitI)
        fix e :: real assume e: "0 < e"
        have uc: "uniformly_continuous_on {0..T} (\<lambda>t. Y t w)"
          by (rule compact_uniformly_continuous[OF c compact_Icc])
        have "0 < sqrt e" using e by simp
        obtain d where d: "0 < d"
          and near: "\<And>u v. u \<in> {0..T} \<Longrightarrow> v \<in> {0..T} \<Longrightarrow> dist v u < d \<Longrightarrow> dist (Y v w) (Y u w) < sqrt e"
        proof (rule uniformly_continuous_onE[OF uc \<open>0 < sqrt e\<close>])
          fix d assume "0 < d" and near: "\<And>u v. u \<in> {0..T} \<Longrightarrow> v \<in> {0..T} \<Longrightarrow> dist v u < d \<Longrightarrow> dist (Y v w) (Y u w) < sqrt e"
          show thesis by (rule that[OF \<open>0 < d\<close> near])
        qed
        have "(\<lambda>n. T / (2::real)^n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
        from tendstoD[OF this d] show "\<forall>\<^sub>F n in sequentially. \<forall>t\<in>{0..T}. dist (?Q n t w - ?R n t w) 0 < e"
        proof eventually_elim
          fix n assume n: "dist (T / (2::real)^n) 0 < d"
          show "\<forall>t\<in>{0..T}. dist (?Q n t w - ?R n t w) 0 < e"
          proof
            fix t assume t: "t \<in> {0..T}"
            have l: "?p n (?k n t) \<le> t" and close: "t - T/2^n \<le> ?p n (?k n t)"
              using G.dy_floor_le[of t n] G.dy_floor_close[of t n] t by simp_all
            have "dist t (?p n (?k n t)) < d"
              using n close by (simp add: dist_real_def abs_of_nonneg T l)
            from near[OF p[OF floor_idx[OF t]] t this] show "dist (?Q n t w - ?R n t w) 0 < e"
            proof -
              assume h: "dist (Y t w) (Y (?p n (?k n t)) w) < sqrt e"
              have "(dist (Y t w) (Y (?p n (?k n t)) w))^2 < (sqrt e)^2"
                by (intro power_strict_mono h) simp_all
              with e show ?thesis unfolding cell[OF t] dist_real_def by (simp add: abs_of_nonneg)
            qed
          qed
        qed
      qed
      have Rlim: "(\<lambda>j. ?R (r j) t w) \<longlonglongrightarrow> ?B t w" if t: "t \<in> {0..T}" for t
      proof -
        have a: "(\<lambda>n. ?Q n t w - ?R n t w) \<longlonglongrightarrow> 0"
          using uniform_limit_on_subset[OF diff, of "{t}"] t by simp
        have b: "(\<lambda>j. ?Q (r j) t w - ?R (r j) t w) \<longlonglongrightarrow> 0"
          using LIMSEQ_subseq_LIMSEQ[OF a r] by (simp add: comp_def)
        from tendsto_diff[OF lim[rule_format, OF t] b] show ?thesis by simp
      qed
      show "\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?B s w \<le> ?B t w"
      proof (intro allI impI)
        fix s t :: real
        assume s: "0 \<le> s" and st: "s \<le> t"
        have "?B (min s T) w \<le> ?B (min t T) w"
          by (intro tendsto_le[OF _ Rlim Rlim] always_eventually allI Rmono) (use T s st in auto)
        then show "?B s w \<le> ?B t w" by (simp only: fun_cong[OF Bmin])
      qed
    qed
    have Bsq: "?B T \<in> ito_L2_space M"
    proof (rule square_integrable_Fatou[where g="\<lambda>j. ?Q (r j) T" and
        b="10 * K^2 * expectation (\<lambda>w. (Y T w)^2)"])
      have Z0: "AE w in M. ?Z 0 w = 0" using zero T by (simp add: min.absorb1)
      have grid: "mono_on {..2^n} (?p n)" for n by (intro mono_onI G.dy_mono)
      have bounded: "AE w in M. \<bar>?Z u w\<bar> \<le> K" if "u \<in> {0..?p n (2^n)}" for n u
        using bound by eventually_elim (use that in auto)
      note q = bounded_martingale_sampled_qvar_second_moment[OF Z Zsq Z0 _ grid bounded]
      have eq: "?Q n T = qvar (\<lambda>k. ?Z (?p n k)) (2^n)" for n
        unfolding capped_dyadic_qvar_def G.dy_def by (simp add: min.commute)
      show "?B T \<in> borel_measurable M" by (rule BM[OF T])
      show "?Q (r j) T \<in> ito_L2_space M" for j
        unfolding ito_L2_space_iff using QM[OF T] q(1)[of "r j"] by (simp add: eq G.dy_def)
      show "\<forall>\<^sub>F j in sequentially. expectation (\<lambda>w. (?Q (r j) T w)^2) \<le>
        10 * K^2 * expectation (\<lambda>w. (Y T w)^2)"
        using q(2) by (intro always_eventually allI) (simp add: eq G.dy_def)
      show "0 \<le> 10 * K^2 * expectation (\<lambda>w. (Y T w)^2)"
        by (intro mult_nonneg_nonneg integral_nonneg) simp_all
      show "AE w in M. ennreal ((?B T w)^2) \<le> liminf (\<lambda>j. ennreal ((?Q (r j) T w)^2))"
        using Blim
      proof eventually_elim
        fix w assume lim: "\<forall>t\<in>{0..T}. (\<lambda>j. ?Q (r j) t w) \<longlonglongrightarrow> ?B t w"
        have "(\<lambda>j. ennreal ((?Q (r j) T w)^2)) \<longlonglongrightarrow> ennreal ((?B T w)^2)"
          by (intro tendsto_ennrealI tendsto_power lim[rule_format]) (use T in simp)
        then show "ennreal ((?B T w)^2) \<le> liminf (\<lambda>j. ennreal ((?Q (r j) T w)^2))"
          by (simp add: tendsto_iff_Liminf_eq_Limsup)
      qed
    qed
    have Bi: "integrable M (?B t)" if t: "0 \<le> t" for t
    proof -
      have "integrable M (?B T)" using Bsq unfolding ito_L2_space_iff
        by (blast intro: square_integrable_imp_integrable)
      moreover have "AE w in M. norm (?B t w) \<le> norm (?B T w)"
        using Bmono
      proof eventually_elim
        fix w assume m: "\<forall>s u. 0 \<le> s \<longrightarrow> s \<le> u \<longrightarrow> ?B s w \<le> ?B u w"
        have "0 \<le> ?B (min t T) w" "?B (min t T) w \<le> ?B T w" using m T t B0 by auto
        then show "norm (?B t w) \<le> norm (?B T w)" by (simp add: fun_cong[OF Bmin] abs_of_nonneg)
      qed
      ultimately show ?thesis by (rule Bochner_Integration.integrable_bound[OF _ BM[OF t]])
    qed
    let ?I = "{(l,k::nat). k \<le> 2^l}"
    let ?h = "\<lambda>n t w. \<bar>?Q n t w - ?B t w\<bar>"
    let ?S = "\<lambda>n w. enn2real (SUP (l,k)\<in>?I. ennreal (?h n (?p l k) w))"
    have SM [measurable]: "?S n \<in> borel_measurable M" for n
    proof (intro borel_measurable_enn2real borel_measurable_SUP)
      show "countable ?I" by simp
      fix z assume "z \<in> ?I"
      then obtain l k where z: "z = (l,k)" by (cases z) auto
      show "(\<lambda>w. case z of (l,k) \<Rightarrow> ennreal (?h n (?p l k) w)) \<in> borel_measurable M"
        unfolding z using G.dy_nonneg by measurable
    qed
    have S0: "0 \<le> ?S n w" for n w by simp
    have Ssup: "AE w in M. \<forall>n. (\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
      using Bcont cont
    proof eventually_elim
      fix w assume bc: "continuous_on {0..T} (\<lambda>t. ?B t w)" and yc: "continuous_on {0..T} (\<lambda>t. Y t w)"
      show "\<forall>n. (\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
      proof
        fix n
        have c: "continuous_on {0..T} (\<lambda>t. ?h n t w)"
          by (intro continuous_intros bc capped_dyadic_qvar_continuous[where Y=Y and w=w, OF T yc])
        have nonempty: "{0..T} \<noteq> {}" using T by simp
        from continuous_attains_sup[OF compact_Icc nonempty c]
        obtain t where t: "t \<in> {0..T}" and max: "\<And>u. u \<in> {0..T} \<Longrightarrow> ?h n u w \<le> ?h n t w"
          by blast
        let ?E = "SUP (l,k)\<in>?I. ennreal (?h n (?p l k) w)"
        have E: "?E \<le> ennreal (?h n t w)"
          by (rule SUP_least) (auto intro: ennreal_leI max p)
        have h_lim: "(\<lambda>l. ?h n (?p l (?k l t)) w) \<longlonglongrightarrow> ?h n t w"
          using c t p[OF floor_idx[OF t]] G.dy_floor_tendsto[of t]
          unfolding continuous_on_sequentially comp_def by simp
        have "ennreal (?h n (?p l (?k l t)) w) \<le> ?E" for l
          by (rule SUP_upper2[where i="(l, ?k l t)"]) (use floor_idx[OF t] in simp_all)
        then have "ennreal (?h n t w) \<le> ?E"
          by (intro LIMSEQ_le_const2[OF tendsto_ennrealI[OF h_lim]]) blast
        with E have E_eq: "?E = ennreal (?h n t w)" by (rule antisym)
        have S: "?S n w = ?h n t w" unfolding E_eq by simp
        show "(\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
          by (intro conjI ballI bexI[where x=t]; (rule max[folded S] | rule S | rule t))
      qed
    qed
    have Ssq: "?S n \<in> ito_L2_space M" for n
    proof (unfold ito_L2_space_iff, intro conjI SM)
      let ?b = "4 * real (2^n :: nat) * K^2"
      have const: "(\<lambda>(_::'a). ?b) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
      have "(\<lambda>w. ?b + ?B T w) \<in> ito_L2_space M"
        using spaceN_add[OF const Bsq] by (simp only: plus_fun_def)
      then have i: "integrable M (\<lambda>w. (?b + ?B T w)^2)" by (simp add: ito_L2_space_iff)
      show "integrable M (\<lambda>w. (?S n w)^2)"
      proof (rule Bochner_Integration.integrable_bound[OF i])
        show "(\<lambda>w. (?S n w)^2) \<in> borel_measurable M" by measurable
        show "AE w in M. norm ((?S n w)^2) \<le> norm ((?b + ?B T w)^2)"
          using Ssup bound Bmono
        proof eventually_elim
          fix w assume S: "\<forall>n. (\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
            and bY: "\<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> K"
            and m: "\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?B s w \<le> ?B t w"
          have B: "0 \<le> ?B t w" "?B t w \<le> ?B T w" if "t \<in> {0..T}" for t
            using m that B0 by auto
          have Q: "0 \<le> ?Q n t w" for t unfolding capped_dyadic_qvar_def by (rule qvar_nonneg)
          have le: "?h n t w \<le> ?b + ?B T w" if "t \<in> {0..T}" for t
            using capped_dyadic_qvar_bound[OF T that, of Y w K n] bY B[OF that] Q[of t] by (auto simp: abs_le_iff)
          from spec[OF S, of n, THEN conjunct2] obtain t where t: "t \<in> {0..T}" and hit: "?S n w = ?h n t w" by (elim bexE)
          have "?S n w \<le> ?b + ?B T w" unfolding hit by (rule le[OF t])
          then show "norm ((?S n w)^2) \<le> norm ((?b + ?B T w)^2)"
            by (simp only: real_norm_def abs_of_nonneg[OF zero_le_power2]) (intro power_mono S0)
        qed
      qed
    qed
    have Sliminf: "AE w in M. ennreal ((?S n w)^2) \<le> liminf (\<lambda>j. ennreal ((D n (r j) w)^2))" for n
      using Ssup Blim D(3)
    proof eventually_elim
      fix w assume S: "\<forall>n. (\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
        and lim: "\<forall>t\<in>{0..T}. (\<lambda>j. ?Q (r j) t w) \<longlonglongrightarrow> ?B t w"
        and d: "\<forall>m n. \<forall>t\<in>{0..T}. \<bar>?Q m t w - ?Q n t w\<bar> \<le> D m n w"
      let ?L = "liminf (\<lambda>j. ennreal ((D n (r j) w)^2))"
      have le: "ennreal ((?h n t w)^2) \<le> ?L" if "t \<in> {0..T}" for t
      proof -
        have "(\<lambda>j. ennreal (\<bar>?Q n t w - ?Q (r j) t w\<bar>^2)) \<longlonglongrightarrow> ennreal ((?h n t w)^2)"
          by (intro tendsto_ennrealI tendsto_power tendsto_rabs tendsto_diff tendsto_const lim[rule_format] that)
        then have "ennreal ((?h n t w)^2) = liminf (\<lambda>j. ennreal (\<bar>?Q n t w - ?Q (r j) t w\<bar>^2))"
          by (simp add: tendsto_iff_Liminf_eq_Limsup)
        also have "\<dots> \<le> ?L"
          by (intro Liminf_mono always_eventually allI ennreal_leI power_mono d[rule_format] that abs_ge_zero)
        finally show ?thesis .
      qed
      from spec[OF S, of n, THEN conjunct2] obtain t where t: "t \<in> {0..T}" and hit: "?S n w = ?h n t w" by (elim bexE)
      show "ennreal ((?S n w)^2) \<le> ?L" unfolding hit by (rule le[OF t])
    qed
    have Smean2: "(\<lambda>n. expectation (\<lambda>w. (?S n w)^2)) \<longlonglongrightarrow> 0"
    proof (rule LIMSEQ_I)
      fix e :: real assume e: "0 < e"
      then obtain N where tail: "\<And>m n. N \<le> m \<Longrightarrow> N \<le> n \<Longrightarrow> expectation (\<lambda>w. (D m n w)^2) < e/2"
        using D(4)[of "e/2"] by auto
      show "\<exists>N. \<forall>n\<ge>N. norm (expectation (\<lambda>w. (?S n w)^2) - 0) < e"
      proof (intro exI[of _ N] allI impI)
        fix n assume n: "N \<le> n"
        have "eventually (\<lambda>j. expectation (\<lambda>w. (D n (r j) w)^2) \<le> e/2) sequentially"
          unfolding eventually_sequentially using tail[OF n] seq_suble[OF r] by (intro exI[of _ N]) (auto intro: order_trans less_imp_le)
        from square_integrable_Fatou(2)[OF SM[of n] D(1) Sliminf[of n] this] e
        show "norm (expectation (\<lambda>w. (?S n w)^2) - 0) < e" by (simp add: integral_nonneg)
      qed
    qed
    have Si: "integrable M (?S n)" for n using Ssq[of n] unfolding ito_L2_space_iff
      by (blast intro: square_integrable_imp_integrable)
    have Smean: "(\<lambda>n. expectation (?S n)) \<longlonglongrightarrow> 0"
    proof (rule tendsto_sandwich[OF _ _ tendsto_const])
      show "eventually (\<lambda>n. 0 \<le> expectation (?S n)) sequentially" by (simp add: integral_nonneg)
      show "eventually (\<lambda>n. expectation (?S n) \<le> sqrt (expectation (\<lambda>w. (?S n w)^2))) sequentially"
        using expectation_abs_square_le[OF Ssq, simplified abs_of_nonneg[OF S0]]
        by (intro always_eventually allI) (simp add: real_le_rsqrt)
      show "(\<lambda>n. sqrt (expectation (\<lambda>w. (?S n w)^2))) \<longlonglongrightarrow> 0"
        using tendsto_real_sqrt[OF Smean2] by simp
    qed
    let ?C = "\<lambda>t w. (?Z t w)^2 - ?B t w"
    let ?Cn = "\<lambda>n t w. (?Z t w)^2 - ?Q n t w"
    have ZF [measurable]: "?Z t \<in> borel_measurable (F t)" if "0 \<le> t" for t
      by (rule adapted_process.adapted[OF martingale.axioms(2)[OF Z] that])
    have Ci: "integrable M (?C t)" if "0 \<le> t" for t using that Zsq Bi by simp
    have setlim: "(\<lambda>n. set_lebesgue_integral M H (?Cn n t)) \<longlonglongrightarrow> set_lebesgue_integral M H (?C t)"
      if t: "0 \<le> t" and H: "H \<in> sets M" for t H
    proof (rule tendstoI)
      fix e :: real assume e: "0 < e"
      have cap: "min t T \<in> {0..T}" using T t by simp
      have err: "AE w in M. norm ((?Cn n t w - ?C t w) * indicator H w) \<le> ?S n w" for n
        using Ssup
      proof eventually_elim
        fix w assume s: "\<forall>n. (\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
        have "?h n t w \<le> ?S n w" using spec[OF s, of n, THEN conjunct1, rule_format, OF cap]
          by (simp only: fun_cong[OF Bmin] fun_cong[OF Qmin])
        then show "norm ((?Cn n t w - ?C t w) * indicator H w) \<le> ?S n w"
          by (cases "w \<in> H") (simp_all add: indicator_def abs_minus_commute S0)
      qed
      have le: "dist (set_lebesgue_integral M H (?Cn n t)) (set_lebesgue_integral M H (?C t)) \<le> expectation (?S n)" for n
      proof -
        have i: "set_integrable M H (?Cn n t)" "set_integrable M H (?C t)"
          unfolding set_integrable_def by (intro integrable_mult_indicator[OF H] martingale.integrable[OF C[of n] t] Ci[OF t])+
        let ?f = "\<lambda>w. (?Cn n t w - ?C t w) * indicator H w"
        have "dist (set_lebesgue_integral M H (?Cn n t)) (set_lebesgue_integral M H (?C t)) = norm (expectation ?f)"
          unfolding dist_norm using set_integral_diff(2)[OF i] by (simp add: set_lebesgue_integral_def mult.commute)
        also have "\<dots> \<le> expectation (\<lambda>w. norm (?f w))" by (rule integral_norm_bound)
        also have "\<dots> \<le> expectation (?S n)"
          by (rule integral_mono_AE[OF _ Si err], rule integrable_norm)
            (use set_integral_diff(1)[OF i] in \<open>simp only: set_integrable_def real_scaleR_def mult.commute\<close>)
        finally show ?thesis .
      qed
      show "eventually (\<lambda>n. dist (set_lebesgue_integral M H (?Cn n t)) (set_lebesgue_integral M H (?C t)) < e) sequentially"
        using tendstoD[OF Smean e] by eventually_elim (use le in \<open>auto simp: dist_real_def intro: le_less_trans\<close>)
    qed
    have CB: "martingale M F 0 ?C"
    proof (rule afp.martingale_of_set_integral_eq[OF _ Ci])
      show "adapted_process M F 0 ?C"
        unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
        by (intro ballI) (auto intro!: borel_measurable_diff borel_measurable_power BF ZF)
      fix H s t assume s: "0 \<le> s" and st: "s \<le> t" and H: "H \<in> sets (F s)"
      have HM: "H \<in> sets M" using H subalgebra_F[of s] by (auto simp: subalgebra_def)
      have eq: "set_lebesgue_integral M H (?Cn n s) = set_lebesgue_integral M H (?Cn n t)" for n
        by (rule martingale.set_integral_eq[OF C H s st])
      show "set_lebesgue_integral M H (?C s) = set_lebesgue_integral M H (?C t)"
        by (rule LIMSEQ_unique[OF setlim[OF s HM]]) (use setlim[OF order_trans[OF s st] HM] in \<open>simp only: eq\<close>)
    qed
    have ad: "adapted F ?B borel" unfolding adapted_def adapted_on_def using BF by simp
    obtain A where A: "predictable_process M F 0 A" and eq: "AE w in M. \<forall>t\<ge>0. A t w = ?B t w"
      by (rule AE_continuous_adapted_predictable_version[OF ad Bcont_all]) blast
    interpret A: predictable_process M F 0 A by (rule A)
    have AF: "A t \<in> borel_measurable (F t)" if "0 \<le> t" for t
      by (rule A.adapted[OF that])
    have AI: "integrable M (A t)" if "0 \<le> t" for t
      by (rule integrable_cong_AE_imp[OF Bi[OF that] measurable_F_imp_M[OF AF[OF that]]])
        (use eq in \<open>eventually_elim, use that in auto\<close>)
    have AA: "adapted F (\<lambda>t w. (?Z t w)^2 - A t w) borel"
      unfolding adapted_def adapted_on_def by (intro ballI) (auto intro!: borel_measurable_diff borel_measurable_power AF ZF)
    have comp: "martingale M F 0 (\<lambda>t w. (?Z t w)^2 - A t w)"
      by (rule martingale_fixed_time_AE_cong[OF CB AA]) (use eq in \<open>eventually_elim, auto\<close>)
    have paths: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
      using eq Bcont_all Bmono by eventually_elim (auto simp: B0 intro: continuous_on_cong[THEN iffD1])
    have driver: "ito_driver M F ?Z A"
      by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro Z Zsq Zcont A paths AI comp)
    have freeze: "AE w in M. \<forall>t\<ge>T. A t w = A T w"
      using eq
    proof eventually_elim
      fix w assume h: "\<forall>t\<ge>0. A t w = ?B t w"
      show "\<forall>t\<ge>T. A t w = A T w"
      proof (intro allI impI)
        fix t :: real assume t: "T \<le> t"
        have "?B t w = ?B T w" by (simp only: capped_dyadic_qvar_freeze[OF T t])
        then show "A t w = A T w" using h T order_trans[OF T t] by simp
      qed
    qed
    have sup: "AE w in M. \<forall>n. ?S n w = (SUP t\<in>{0..T}. \<bar>?Q n t w - A t w\<bar>)"
      using eq Ssup
    proof eventually_elim
      fix w assume eq: "\<forall>t\<ge>0. A t w = ?B t w" and s: "\<forall>n. (\<forall>t\<in>{0..T}. ?h n t w \<le> ?S n w) \<and> (\<exists>t\<in>{0..T}. ?S n w = ?h n t w)"
      show "\<forall>n. ?S n w = (SUP t\<in>{0..T}. \<bar>?Q n t w - A t w\<bar>)"
      proof
        fix n
        let ?hA = "\<lambda>t. \<bar>?Q n t w - A t w\<bar>"
        have le: "?hA t \<le> ?S n w" if "t \<in> {0..T}" for t using that eq s by force
        have bd: "bdd_above (?hA ` {0..T})" by (rule bdd_aboveI2[OF le])
        from spec[OF s, of n, THEN conjunct2] obtain t where t: "t \<in> {0..T}" and hit: "?S n w = ?h n t w" by (elim bexE)
        have Aeq: "A t w = ?B t w" using t eq by simp
        have lower: "?S n w \<le> (SUP t\<in>{0..T}. ?hA t)"
          using cSUP_upper[OF t bd] by (simp only: hit Aeq)
        show "?S n w = (SUP t\<in>{0..T}. ?hA t)"
          by (intro antisym[OF lower] cSUP_least[OF _ le]) (use T in simp)
      qed
    qed
    have uniform: "AE w in M. uniform_limit {0..T} (\<lambda>j t. ?Q (r j) t w) (\<lambda>t. A t w) sequentially"
      using eq ul by eventually_elim (auto simp: uniform_limit_iff intro: eventually_mono)
    show thesis by (rule that[OF driver freeze Ssq S0 sup Smean2 r uniform])
  qed
qed

end

end

subsection \<open>Uniqueness of a supplied bracket\<close>

context ito_driver
begin

context
begin

private lemma bounded_variation_martingale_zero:
  fixes Y V :: "real \<Rightarrow> 'a \<Rightarrow> real" and K T :: real
  assumes Y: "martingale M F 0 Y" and K: "0 \<le> K" and T: "0 \<le> T"
    and paths: "AE w in M. Y 0 w = 0 \<and> V 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Y t w) \<and>
      (\<forall>t\<ge>0. V t w \<le> K) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> \<bar>Y t w - Y s w\<bar> \<le> V t w - V s w)"
  shows "AE w in M. Y T w = 0"
proof (cases "T = 0")
  case True
  show ?thesis using paths by eventually_elim (simp add: True)
next
  case False
  then have Tpos: "0 < T" using T by simp
  interpret Y: martingale M F 0 Y by (rule Y)
  have slice [measurable]: "Y t \<in> borel_measurable M" if "0 \<le> t" for t
    by (rule Y.random_variable[OF that])
  have sq: "integrable M (\<lambda>w. (Y t w)^2)" if t: "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[where f="\<lambda>_. K^2"])
    show "integrable M (\<lambda>_. K^2)" by simp
    show "(\<lambda>w. (Y t w)^2) \<in> borel_measurable M" using t by measurable
    show "AE w in M. norm ((Y t w)^2) \<le> norm (K^2)" using paths
    proof eventually_elim
      fix w assume p: "Y 0 w = 0 \<and> V 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Y t w) \<and>
        (\<forall>t\<ge>0. V t w \<le> K) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> \<bar>Y t w - Y s w\<bar> \<le> V t w - V s w)"
      have inc: "\<bar>Y t w - Y 0 w\<bar> \<le> V t w - V 0 w" using p t by blast
      have "\<bar>Y t w\<bar> \<le> K" using inc p t by auto
      from power_mono[OF this abs_ge_zero, of 2]
      show "norm ((Y t w)^2) \<le> norm (K^2)" by simp
    qed
  qed
  interpret d: horizon_sq_int_martingale M F Y T
    by (intro horizon_sq_int_martingale.intro[OF Y] horizon_sq_int_martingale_axioms.intro
        Tpos prob_space_axioms sq)
  let ?p = d.dy
  let ?N = "\<lambda>m. 2^m :: nat"
  let ?inc = "\<lambda>m k w. Y (?p m (Suc k)) w - Y (?p m k) w"
  let ?Q = "\<lambda>m w. \<Sum>k<?N m. (?inc m k w)^2"
  have p0 [simp]: "?p m 0 = 0" for m by (simp add: d.dy_def)
  have grid: "AE w in M. (\<forall>m. ?Q m w \<le> K^2) \<and> (\<lambda>m. ?Q m w) \<longlonglongrightarrow> 0" using paths
  proof eventually_elim
    fix w assume p: "Y 0 w = 0 \<and> V 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Y t w) \<and>
      (\<forall>t\<ge>0. V t w \<le> K) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> \<bar>Y t w - Y s w\<bar> \<le> V t w - V s w)"
    let ?v = "\<lambda>m k. V (?p m k) w"
    have zero: "?v m 0 = 0" for m using p by simp
    have inc: "\<bar>?inc m k w\<bar> \<le> ?v m (Suc k) - ?v m k" for m k
      using p d.dy_nonneg d.dy_mono by (meson le_SucI order_refl)
    have v_nonneg: "0 \<le> ?v m k" for m k
    proof -
      have "\<bar>Y (?p m k) w - Y 0 w\<bar> \<le> ?v m k - V 0 w" using p d.dy_nonneg[of m k] by blast
      with p show ?thesis by simp
    qed
    have grid_bound: "?Q m w \<le> h * K"
      if h: "0 \<le> h" and small: "\<And>k. k < ?N m \<Longrightarrow> \<bar>?inc m k w\<bar> \<le> h" for m h
    proof -
      have "?Q m w \<le> (\<Sum>k<?N m. h * \<bar>?inc m k w\<bar>)"
      proof (rule sum_mono)
        fix k assume "k \<in> {..<?N m}"
        then have "\<bar>?inc m k w\<bar> * \<bar>?inc m k w\<bar> \<le> h * \<bar>?inc m k w\<bar>"
          by (intro mult_right_mono small) auto
        then show "(?inc m k w)^2 \<le> h * \<bar>?inc m k w\<bar>"
          by (simp flip: power2_eq_square)
      qed
      also have "(\<Sum>k<?N m. h * \<bar>?inc m k w\<bar>) \<le> (\<Sum>k<?N m. h * (?v m (Suc k) - ?v m k))"
        by (intro sum_mono mult_left_mono inc h)
      also have "\<dots> = h * (?v m (?N m) - ?v m 0)"
        unfolding sum_distrib_left[symmetric] by (subst sum_lessThan_telescope[where f="?v m"]) (rule refl)
      also have "\<dots> = h * V T w" by (simp only: d.dy_top zero diff_zero)
      also have "\<dots> \<le> h * K" using p T by (intro mult_left_mono h) blast
      finally show ?thesis .
    qed
    have "?Q m w \<le> K * K" for m
    proof (rule grid_bound[OF K])
      fix k assume k: "k < ?N m"
      have "?v m (Suc k) \<le> K" using p d.dy_nonneg by blast
      with inc[of m k] v_nonneg[of m k] show "\<bar>?inc m k w\<bar> \<le> K" by linarith
    qed
    then have bound: "\<forall>m. ?Q m w \<le> K^2" by (simp add: power2_eq_square)
    have mesh: "dist (?p m (Suc k)) (?p m k) = T / 2^m" for m k
      using d.dy_mono[of k "Suc k" m] T
      by (simp add: dist_real_def abs_of_nonneg d.dy_def diff_divide_distrib[symmetric] algebra_simps)
    have mesh_lim: "(\<lambda>m. T / (2::real)^m) \<longlonglongrightarrow> 0"
      by (rule LIMSEQ_divide_realpow_zero) simp
    have uc: "uniformly_continuous_on {0..T} (\<lambda>t. Y t w)"
      by (rule compact_uniformly_continuous[OF _ compact_Icc], rule continuous_on_subset[where s="{0..}"])
        (use p in auto)
    have lim: "(\<lambda>m. ?Q m w) \<longlonglongrightarrow> 0"
    proof (rule LIMSEQ_I)
      fix e :: real assume e: "0 < e"
      let ?h = "e / (K + 1)"
      have h: "0 < ?h" using e K by simp
      obtain delta where delta: "0 < delta" and mod:
        "\<And>s t. s \<in> {0..T} \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> dist t s < delta \<Longrightarrow> dist (Y t w) (Y s w) < ?h"
        using uniformly_continuous_onE[OF uc h] by blast
      obtain n where n: "\<forall>m\<ge>n. T / (2::real)^m < delta"
        using LIMSEQ_D[OF mesh_lim delta] T by (auto simp: abs_of_nonneg)
      have "norm (?Q m w - 0) < e" if m: "n \<le> m" for m
      proof -
        have "?Q m w \<le> ?h * K"
        proof (rule grid_bound[OF less_imp_le[OF h]])
          fix k assume "k < ?N m"
          then have "?p m k \<in> {0..T}" "?p m (Suc k) \<in> {0..T}"
            by (auto intro: d.dy_nonneg d.dy_le_u)
          moreover have "dist (?p m (Suc k)) (?p m k) < delta" using n m by (simp add: mesh)
          ultimately show "\<bar>?inc m k w\<bar> \<le> ?h" by (metis mod dist_real_def less_imp_le)
        qed
        also have "?h * K < ?h * (K + 1)" using h by (intro mult_strict_left_mono) simp_all
        also have "?h * (K + 1) = e" using K by simp
        finally show ?thesis by (simp add: abs_of_nonneg sum_nonneg)
      qed
      then show "\<exists>n. \<forall>m\<ge>n. norm (?Q m w - 0) < e" by blast
    qed
    show "(\<forall>m. ?Q m w \<le> K^2) \<and> (\<lambda>m. ?Q m w) \<longlonglongrightarrow> 0" by (intro conjI bound lim)
  qed
  have q_meas [measurable]: "?Q m \<in> borel_measurable M" for m using d.dy_nonneg by measurable
  have zero: "expectation (\<lambda>w. (Y 0 w)^2) = 0"
  proof (rule integral_nonneg_eq_0_iff_AE[OF sq[of 0], THEN iffD2])
    show "0 \<le> (0::real)" by simp
    show "AE w in M. 0 \<le> (Y 0 w)^2" by simp
    show "AE w in M. (Y 0 w)^2 = 0" using paths by eventually_elim simp
  qed
  have eq: "expectation (\<lambda>w. (Y T w)^2) = expectation (?Q m)" for m
    using expectation_sq_sampled[where t="?p m" and n="?N m", OF Y d.dy_nonneg monoI[OF d.dy_mono] sq]
    by (simp add: zero)
  have lim: "(\<lambda>m. expectation (?Q m)) \<longlonglongrightarrow> expectation (\<lambda>_. 0)"
  proof (rule integral_dominated_convergence[where w="\<lambda>_. K^2"])
    show "?Q m \<in> borel_measurable M" for m by (rule q_meas)
    show "(\<lambda>_. 0::real) \<in> borel_measurable M" by simp
    show "integrable M (\<lambda>_. K^2)" by simp
    show "AE w in M. (\<lambda>m. ?Q m w) \<longlonglongrightarrow> 0" using grid by eventually_elim blast
    show "AE w in M. norm (?Q m w) \<le> K^2" for m
      using grid by eventually_elim (simp add: abs_of_nonneg sum_nonneg)
  qed
  have "expectation (\<lambda>w. (Y T w)^2) = 0"
    by (rule LIMSEQ_unique[where X="\<lambda>m. expectation (?Q m)"])
      (simp flip: eq, use lim in simp)
  then have "AE w in M. (Y T w)^2 = 0"
    by (rule integral_nonneg_eq_0_iff_AE[OF sq[OF T], THEN iffD1, rotated]) simp
  then show ?thesis by simp
qed

text \<open>The difference of the compensators is a martingale. Stop it using
  the sum of the brackets, which bounds the absolute increments of the
  difference and needs no unstopped square moment.\<close>

lemma supplied_bracket_unique:
  assumes B: "ito_driver M F X B"
  shows "AE w in M. \<forall>t\<ge>0. A t w = B t w"
proof -
  interpret b: ito_driver M F X B by (rule B)
  let ?D = "\<lambda>t w. A t w - B t w"
  let ?C = "\<lambda>t w. A t w + B t w"
  have diff: "(x - b) - (x - a) = a - b" for x a b :: real by simp
  have D: "martingale M F 0 ?D"
    using martingale.diff[OF b.compensated_martingale compensated_martingale] by (simp only: diff)
  interpret D: predictable_process M F 0 ?D
    by (rule predictable_process.diff_predictable[OF A_predictable b.A_predictable])
  have D_cont: "AE w in M. continuous_on {0..} (\<lambda>t. ?D t w)" using A_paths b.A_paths
    by eventually_elim (auto intro!: continuous_intros)
  have C_paths: "AE w in M. ?C 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?C t w) \<and> mono_on {0..} (\<lambda>t. ?C t w)"
    using A_paths b.A_paths
    by eventually_elim (auto intro!: continuous_intros mono_onI add_mono)
  let ?top = "\<lambda>(n::nat) (w::'a). \<top>::ennreal"
  have obs_meas: "(\<lambda>w. ennreal (?C q w)) \<in> borel_measurable (F q)" if "q \<in> \<rat>" "0 \<le> q" for q
    using bracket.bracket_evaluation_measurable[OF that(2)] b.bracket.bracket_evaluation_measurable[OF that(2)]
    by measurable
  obtain \<tau> where stop: "\<And>n. ito_stopping_time M F (\<tau> n)" and exhaust:
    "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?C (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
    by (rule ito_raw_monitor_exhaustion[where d="\<lambda>q w. ennreal (?C q w)" and \<rho>="?top" and \<sigma>="?top",
          OF obs_meas C_paths]) (auto intro: ito_stopping_time_const)
  have stopped_zero: "AE w in M. ?D (ito_stop (\<tau> n) T w) w = 0" if T: "0 \<le> T" for n T
  proof -
    let ?S = "ito_stop (\<tau> n)"
    let ?Y = "\<lambda>t w. ?D (?S t w) w"
    let ?V = "\<lambda>t w. ?C (?S t w) w"
    let ?K = "real (Suc n)"
    have Y: "martingale M F 0 ?Y"
      by (rule martingale_ito_stop[OF stop D D.progressive_process_axioms D_cont])
    have paths: "AE w in M. ?Y 0 w = 0 \<and> ?V 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?Y t w) \<and>
      (\<forall>t\<ge>0. ?V t w \<le> ?K) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> \<bar>?Y t w - ?Y s w\<bar> \<le> ?V t w - ?V s w)"
      using A_paths b.A_paths D_cont exhaust
    proof eventually_elim
      fix w assume a: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
        and b: "B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B s w \<le> B t w)"
        and c: "continuous_on {0..} (\<lambda>t. ?D t w)"
        and e: "(\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
          (\<forall>n t. 0 \<le> t \<longrightarrow> ?C (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
      have inc: "\<bar>?Y t w - ?Y s w\<bar> \<le> ?V t w - ?V s w" if st: "s \<le> t" for s t
      proof -
        have "?S s w \<le> ?S t w" by (rule monoD[OF ito_stop_mono st])
        with ito_stop_nonneg[of "\<tau> n" s w] a b have "A (?S s w) w \<le> A (?S t w) w" "B (?S s w) w \<le> B (?S t w) w"
          by blast+
        then show ?thesis by (simp add: abs_le_iff; linarith)
      qed
      show "?Y 0 w = 0 \<and> ?V 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?Y t w) \<and>
        (\<forall>t\<ge>0. ?V t w \<le> ?K) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> \<bar>?Y t w - ?Y s w\<bar> \<le> ?V t w - ?V s w)"
        using a b continuous_on_ito_stop[where Y="?D" and \<tau>="\<tau> n", OF c] e inc by auto
    qed
    show ?thesis by (rule bounded_variation_martingale_zero[OF Y _ T paths]) simp
  qed
  have fixed: "AE w in M. A T w = B T w" if T: "0 \<le> T" for T
  proof -
    have "AE w in M. \<forall>n. ?D (ito_stop (\<tau> n) T w) w = 0"
      by (intro AE_all_countable[THEN iffD2] allI stopped_zero[OF T])
    then show ?thesis using exhaust
    proof eventually_elim
      fix w assume z: "\<forall>n. ?D (ito_stop (\<tau> n) T w) w = 0" and e:
        "(\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w) \<and>
          (\<forall>n t. 0 \<le> t \<longrightarrow> ?C (ito_stop (\<tau> n) t w) w \<le> real (Suc n))"
      obtain n where "ennreal T < \<tau> n w" using e T by blast
      then have "ito_stop (\<tau> n) T w = T" by (intro ito_stop_unreached[OF T] less_imp_le)
      with z show "A T w = B T w" by (metis right_minus_eq)
    qed
  qed
  obtain Q where Q: "countable Q" "Q \<subseteq> ({0..} :: real set)" "{0..} \<subseteq> closure Q"
    by (rule separable) blast
  have eqQ: "AE w in M. \<forall>t\<in>Q. A t w = B t w"
    by (intro AE_ball_countable[THEN iffD2, OF Q(1)] ballI fixed) (use Q(2) in auto)
  show ?thesis using A_paths b.A_paths eqQ
  proof eventually_elim
    fix w assume a: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
      and b: "B 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B s w \<le> B t w)"
      and eq: "\<forall>t\<in>Q. A t w = B t w"
    show "\<forall>t\<ge>0. A t w = B t w"
    proof (intro allI impI)
      fix t :: real assume "0 \<le> t"
      then have t: "t \<in> {0..}" by simp
      from subsetD[OF Q(3) t, unfolded closure_sequential]
      obtain q where q: "\<forall>n. q n \<in> Q" "q \<longlonglongrightarrow> t" by blast
      have qs: "(\<forall>n. q n \<in> {0..}) \<and> q \<longlonglongrightarrow> t" using q Q(2) by blast
      note lim = continuous_on_sequentially[THEN iffD1, rule_format, unfolded comp_def, OF _ t qs]
      have al: "(\<lambda>n. A (q n) w) \<longlonglongrightarrow> A t w" by (rule lim) (use a in simp)
      have bl: "(\<lambda>n. B (q n) w) \<longlonglongrightarrow> B t w" by (rule lim) (use b in simp)
      have seq: "(\<lambda>n. A (q n) w) = (\<lambda>n. B (q n) w)" using eq q by auto
      show "A t w = B t w" by (rule LIMSEQ_unique[OF al bl[folded seq]])
    qed
  qed
qed

end

end

subsection \<open>Compatible bracket clocks of the bounded stages\<close>

context filtered_probability_space
begin

lemma ito_driver_martingale_cong:
  assumes U: "ito_driver M F U B" and V: "martingale M F 0 V"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = V t w"
  shows "ito_driver M F V B"
proof -
  interpret U: ito_driver M F U B by (rule U)
  interpret V: martingale M F 0 V by (rule V)
  interpret B: predictable_process M F 0 B by (rule U.A_predictable)
  have sq: "integrable M (\<lambda>w. (V t w)^2)" if t: "0 \<le> t" for t
    by (rule integrable_cong_AE_imp[OF U.X_square_integrable[OF t]
        borel_measurable_power[OF V.random_variable[OF t]]])
      (use eq in \<open>eventually_elim, simp add: t\<close>)
  have cont: "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
    using U.X_continuous eq by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. U t w"], auto)
  have Va: "adapted F V borel" and Ba: "adapted F B borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF V.adapted_process_axioms],
        rule adapted_iff_afp_adapted_process[THEN iffD2, OF B.adapted_process_axioms])
  have comp: "martingale M F 0 (\<lambda>t w. (V t w)^2 - B t w)"
  proof (rule martingale_fixed_time_AE_cong[OF U.compensated_martingale])
    show "adapted F (\<lambda>t w. (V t w)^2 - B t w) borel"
      using adapted_real_diff[OF adapted_real_mult[OF Va Va] Ba] by (simp only: power2_eq_square)
    show "AE w in M. (U t w)^2 - B t w = (V t w)^2 - B t w" if "0 \<le> t" for t
      using eq by eventually_elim (simp add: that)
  qed
  show ?thesis by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro
      V sq cont U.A_predictable U.A_paths U.A_integrable comp)
qed

lemma stopped_bracket_compare:
  assumes V: "ito_driver M F V B" and U: "ito_driver M F U C"
    and stop: "ito_stopping_time M F \<tau>"
    and eq: "AE w in M. \<forall>t\<ge>0. U t w = V (ito_stop \<tau> t w) w"
  shows "AE w in M. \<forall>t\<ge>0. C t w = B (ito_stop \<tau> t w) w"
proof -
  obtain W D where W: "ito_driver M F W D"
    and samples: "AE w in M. \<forall>t\<ge>0. W t w = V (ito_stop \<tau> t w) w \<and> D t w = B (ito_stop \<tau> t w) w"
    by (rule ito_driver.ito_stopped_driver[OF V stop]) blast
  have "ito_driver M F U D"
    by (rule ito_driver_martingale_cong[OF W ito_driver.X_martingale[OF U]])
      (use eq samples in \<open>eventually_elim, simp\<close>)
  from ito_driver.supplied_bracket_unique[OF U this] samples show ?thesis
    by eventually_elim simp
qed

lemma martingale_bounded_bracket_stages:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "martingale M F 0 X" and c: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains \<tau> U B where
    "\<And>j. ito_stopping_time M F (\<tau> j)"
    "\<And>w. mono (\<lambda>j. \<tau> j w)"
    "\<And>j. ito_driver M F (U j) (B j)"
    "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j)) \<and>
      (\<forall>j k t. j \<le> k \<longrightarrow> 0 \<le> t \<longrightarrow> B j t w = B k (ito_stop (\<tau> j) t w) w)"
proof -
  obtain \<tau> U where stop: "\<And>j. ito_stopping_time M F (\<tau> j)" and mono: "\<And>w. mono (\<lambda>j. \<tau> j w)"
    and M: "\<And>j. martingale M F 0 (U j)"
    and freeze: "\<And>j t w. 0 \<le> t \<Longrightarrow> U j (min t (real (Suc j))) w = U j t w"
    and ae: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j. continuous_on {0..} (\<lambda>t. U j t w) \<and> U j 0 w = 0 \<and>
        (\<forall>t\<ge>0. U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
          \<bar>U j t w\<bar> \<le> real (Suc j)))"
    by (rule martingale_bounded_stop_exhaustion[OF X c]) blast
  have "\<exists>B. ito_driver M F (U j) B" for j
  proof -
    let ?T = "real (Suc j)"
    have T: "0 \<le> ?T" by simp
    have zero: "AE w in M. U j 0 w = 0" using ae by eventually_elim blast
    have bd: "AE w in M. \<forall>t\<in>{0..?T}. \<bar>U j t w\<bar> \<le> ?T"
      using ae
    proof eventually_elim
      fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
        (\<forall>j. continuous_on {0..} (\<lambda>t. U j t w) \<and> U j 0 w = 0 \<and>
          (\<forall>t\<ge>0. U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
            \<bar>U j t w\<bar> \<le> real (Suc j)))"
      show "\<forall>t\<in>{0..?T}. \<bar>U j t w\<bar> \<le> ?T"
      proof
        fix t assume t: "t \<in> {0..?T}"
        then have "0 \<le> t" by simp
        from h[THEN conjunct2, rule_format, of j, THEN conjunct2, THEN conjunct2, rule_format, OF this]
        show "\<bar>U j t w\<bar> \<le> ?T" by (rule conjunct2)
      qed
    qed
    have c: "AE w in M. continuous_on {0..} (\<lambda>t. U j t w)" using ae by eventually_elim blast
    have cont: "AE w in M. continuous_on {0..?T} (\<lambda>t. U j t w)"
      using c by eventually_elim (erule continuous_on_subset, auto)
    obtain B where "ito_driver M F (\<lambda>t. U j (min t ?T)) B"
      by (rule bounded_martingale_capped_dyadic_bracket[OF M T T zero bd cont]) blast
    then have "ito_driver M F (U j) B"
      by (rule ito_driver_martingale_cong[OF _ M]) (intro AE_I2 allI impI freeze)
    then show ?thesis by blast
  qed
  then obtain B where B: "\<And>j. ito_driver M F (U j) (B j)" by metis
  have compare: "AE w in M. \<forall>t\<ge>0. B j t w = B k (ito_stop (\<tau> j) t w) w" if jk: "j \<le> k" for j k
  proof (rule stopped_bracket_compare[OF B B stop])
    show "AE w in M. \<forall>t\<ge>0. U j t w = U k (ito_stop (\<tau> j) t w) w"
      using ae
    proof eventually_elim
      fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
        (\<forall>j. continuous_on {0..} (\<lambda>t. U j t w) \<and> U j 0 w = 0 \<and>
          (\<forall>t\<ge>0. U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
            \<bar>U j t w\<bar> \<le> real (Suc j)))"
      have stops: "\<tau> j w \<le> \<tau> k w" by (rule monoD[OF mono jk])
      show "\<forall>t\<ge>0. U j t w = U k (ito_stop (\<tau> j) t w) w"
        using h by (simp add: ito_stop_compose_le[where \<tau>="\<tau> j" and \<rho>="\<tau> k", OF stops])
    qed
  qed
  have cmp: "AE w in M. \<forall>j k t. j \<le> k \<longrightarrow> 0 \<le> t \<longrightarrow> B j t w = B k (ito_stop (\<tau> j) t w) w"
    by (intro AE_all_countable[THEN iffD2] allI) (use compare in auto)
  have good: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j)) \<and>
      (\<forall>j k t. j \<le> k \<longrightarrow> 0 \<le> t \<longrightarrow> B j t w = B k (ito_stop (\<tau> j) t w) w)"
    using ae cmp by eventually_elim blast
  show thesis by (rule that[OF stop mono _ good]) (rule B)
qed

end

subsection \<open>Predictable pasting of the clocks\<close>

context filtered_probability_space
begin

lemma martingale_pasted_bracket:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "martingale M F 0 X" and c: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains \<tau> U B A where
    "\<And>j. ito_stopping_time M F (\<tau> j)"
    "\<And>w. mono (\<lambda>j. \<tau> j w)"
    "\<And>j. ito_driver M F (U j) (B j)"
    "predictable_process M F 0 A"
    "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j) \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
proof -
  obtain \<tau> U B where stop: "\<And>j. ito_stopping_time M F (\<tau> j)" and mono: "\<And>w. mono (\<lambda>j. \<tau> j w)"
    and B: "\<And>j. ito_driver M F (U j) (B j)"
    and ae: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j)) \<and>
      (\<forall>j k t. j \<le> k \<longrightarrow> 0 \<le> t \<longrightarrow> B j t w = B k (ito_stop (\<tau> j) t w) w)"
    by (rule martingale_bounded_bracket_stages[OF X c]) blast
  let ?A = "\<lambda>t w. lim (\<lambda>j. B j t w)"
  have "(\<lambda>p. ?A (fst p) (snd p)) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    by (rule borel_measurable_lim_metric) (use predictable_process.predictable[OF ito_driver.A_predictable[OF B]]
      in \<open>simp add: case_prod_unfold\<close>)
  then have pred: "predictable_process M F 0 ?A" by unfold_locales (simp add: case_prod_beta)
  have Bpaths: "AE w in M. \<forall>j. B j 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B j t w) \<and>
    (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B j s w \<le> B j t w)"
    by (intro AE_all_countable[THEN iffD2] allI ito_driver.A_paths[OF B])
  have joint: "AE w in M. (?A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?A s w \<le> ?A t w)) \<and>
      ((\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j) \<and> B j t w = ?A (ito_stop (\<tau> j) t w) w))"
    using ae Bpaths
  proof eventually_elim
    fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j)) \<and>
      (\<forall>j k t. j \<le> k \<longrightarrow> 0 \<le> t \<longrightarrow> B j t w = B k (ito_stop (\<tau> j) t w) w)"
      and b: "\<forall>j. B j 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. B j t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> B j s w \<le> B j t w)"
    have cover: "\<exists>k\<ge>j. ennreal T < \<tau> k w" if T: "0 \<le> T" for j T
    proof -
      obtain i where i: "ennreal T < \<tau> i w" using h[THEN conjunct1, rule_format, OF T] by blast
      have "\<tau> i w \<le> \<tau> (max i j) w" by (rule monoD[OF mono]) simp
      with i show ?thesis by (intro exI[of _ "max i j"]) simp
    qed
    have compare: "B j t w = B k (ito_stop (\<tau> j) t w) w" if "j \<le> k" "0 \<le> t" for j k t
      using h[THEN conjunct2, THEN conjunct2] that by blast
    have compact: "?A t w = B j t w" if j: "ennreal T < \<tau> j w" and t: "t \<in> {0..T}" for j t T
    proof (rule limI, rule tendsto_eventually, unfold eventually_sequentially, intro exI[of _ j] allI impI)
      fix k assume k: "j \<le> k"
      have "ennreal t \<le> \<tau> j w" by (rule order_trans[OF ennreal_leI less_imp_le[OF j]]) (use t in simp)
      then have hit: "ito_stop (\<tau> j) t w = t" by (rule ito_stop_unreached[rotated]) (use t in simp)
      from compare[OF k, of t] t show "B k t w = B j t w" by (simp add: hit)
    qed
    have A0: "?A 0 w = 0" by (rule limI) (simp add: b)
    have inc: "?A s w \<le> ?A t w" if st: "0 \<le> s" "s \<le> t" for s t
    proof -
      obtain j where j: "ennreal t < \<tau> j w" using cover[of t 0] st by (meson order_trans)
      have s: "s \<in> {0..t}" and t: "t \<in> {0..t}" using st by auto
      show ?thesis unfolding compact[OF j s] compact[OF j t]
        using b[rule_format, of j] st by blast
    qed
    have cont: "continuous_on {0..} (\<lambda>t. ?A t w)"
    proof (rule continuous_onI)
      fix t e :: real assume e: "0 < e" and t: "t \<in> {0..}"
      obtain j where j: "ennreal (t+1) < \<tau> j w" using cover[of "t+1" 0] t by auto
      have bc: "continuous_on {0..t+1} (\<lambda>r. B j r w)"
        by (rule continuous_on_subset[OF b[rule_format, of j, THEN conjunct2, THEN conjunct1]]) (use b in auto)
      have hc: "continuous_on {0..t+1} (\<lambda>r. ?A r w)"
        by (rule continuous_on_cong[THEN iffD2, OF refl _ bc]) (rule compact[OF j])
      have t': "t \<in> {0..t+1}" using t by simp
      from continuous_onE[OF hc t' e] obtain d where d: "0 < d" and near:
        "\<And>s. s \<in> {0..t+1} \<Longrightarrow> dist s t \<le> d \<Longrightarrow> dist (?A s w) (?A t w) < e" by metis
      show "\<exists>d>0. \<forall>s\<in>{0..}. dist s t < d \<longrightarrow> dist (?A s w) (?A t w) \<le> e"
      proof (intro exI[of _ "min 1 d"] conjI ballI impI)
        show "0 < min 1 d" using d by simp
        fix s assume s: "s \<in> {0..}" and near': "dist s t < min 1 d"
        have "s \<in> {0..t+1}" using s near' by (auto simp: dist_real_def abs_less_iff)
        from near[OF this] near' show "dist (?A s w) (?A t w) \<le> e" by simp
      qed
    qed
    have sample: "B j t w = ?A (ito_stop (\<tau> j) t w) w" if t: "0 \<le> t" for j t
    proof -
      obtain k where k: "j \<le> k" "ennreal t < \<tau> k w" using cover[OF t, of j] by blast
      have r: "ito_stop (\<tau> j) t w \<in> {0..t}" by (simp add: ito_stop_le[OF t])
      from compact[OF k(2) r] compare[OF k(1) t] show ?thesis by simp
    qed
    show "(?A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?A s w \<le> ?A t w)) \<and>
      ((\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j) \<and> B j t w = ?A (ito_stop (\<tau> j) t w) w))"
      using h[THEN conjunct1] h[THEN conjunct2, THEN conjunct1]
      by (intro conjI A0 cont allI impI inc sample; blast)
  qed
  note joint' = AE_conj_iff[THEN iffD1, OF joint]
  show thesis by (rule that[OF stop mono _ pred joint'[THEN conjunct1] joint'[THEN conjunct2]]) (rule B)
qed

end

subsection \<open>Integrability and true compensation\<close>

context filtered_probability_space
begin

lemma centered_bracket_from_stages:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes Y: "martingale M F 0 Y"
    and sq: "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (Y t w)^2)"
    and c: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and z: "\<And>w. Y 0 w = 0"
    and mono: "\<And>w. mono (\<lambda>j. \<tau> j w)"
    and B: "\<And>j. ito_driver M F (U j) (B j)"
    and pred: "predictable_process M F 0 A"
    and path: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    and stage: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = Y (ito_stop (\<tau> j) t w) w \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
  shows "ito_driver M F Y A"
    and "\<And>t. 0 \<le> t \<Longrightarrow> expectation (A t) = expectation (\<lambda>w. (Y t w)^2)"
proof -
  interpret Y: martingale M F 0 Y by (rule Y)
  interpret A: predictable_process M F 0 A by (rule pred)
  have Af: "A t \<in> borel_measurable (F t)" if "0 \<le> t" for t by (rule A.adapted[OF that])
  have Am: "A t \<in> borel_measurable M" if "0 \<le> t" for t by (rule measurable_F_imp_M[OF Af[OF that]])
  have Ym: "Y t \<in> borel_measurable M" if "0 \<le> t" for t by (rule Y.random_variable[OF that])
  have Um: "U j t \<in> borel_measurable M" if "0 \<le> t" for j t
    by (rule borel_measurable_integrable[OF martingale.integrable[OF ito_driver.X_martingale[OF B] that]])
  have Bm: "B j t \<in> borel_measurable M" if "0 \<le> t" for j t
    by (rule borel_measurable_integrable[OF ito_driver.A_integrable[OF B that]])
  let ?Q = "\<lambda>j t w. (U j t w)^2"
  let ?C = "\<lambda>j t w. ?Q j t w - B j t w"
  let ?L = "\<lambda>t w. (Y t w)^2 - A t w"
  have eq0: "AE w in M. ?C j 0 w = 0" for j
    using stage path by eventually_elim (simp add: z)
  have moments: "expectation (B j T) = expectation (?Q j T)" if T: "0 \<le> T" for j T
  proof -
    have I: "integrable M (?C j T)" "integrable M (?C j 0)"
      by (rule martingale.integrable[OF ito_driver.compensated_martingale[OF B]], (rule T | simp))+
    have "space M \<in> sets (F 0)" using sets.top[of "F 0"] space_F[of 0] by simp
    from martingale.set_integral_eq[OF ito_driver.compensated_martingale[OF B[of j]] this order_refl T] I
    have "expectation (?C j 0) = expectation (?C j T)" by (simp only: set_integral_space[OF I(1)] set_integral_space[OF I(2)])
    then have "expectation (?C j T) = 0" by (simp only: integral_eq_zero_AE[OF eq0])
    then show ?thesis
      by (simp add: Bochner_Integration.integral_diff[OF ito_driver.X_square_integrable[OF B T] ito_driver.A_integrable[OF B T]])
  qed
  have eventual: "AE w in M. eventually (\<lambda>j. U j T w = Y T w \<and> B j T w = A T w) sequentially"
    if T: "0 \<le> T" for T
    using stage
  proof eventually_elim
    fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = Y (ito_stop (\<tau> j) t w) w \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
    obtain j where j: "ennreal T < \<tau> j w" using h[THEN conjunct1, rule_format, OF T] by blast
    show "eventually (\<lambda>k. U k T w = Y T w \<and> B k T w = A T w) sequentially"
    proof (unfold eventually_sequentially, intro exI[of _ j] allI impI)
      fix k assume "j \<le> k"
      from monoD[OF mono this, of w] j have "ennreal T \<le> \<tau> k w" by simp
      with h[THEN conjunct2, rule_format, OF T, of k] show "U k T w = Y T w \<and> B k T w = A T w"
        by (simp only: ito_stop_unreached[OF T])
    qed
  qed
  have stop_le: "ito_stop (\<tau> j) T w \<le> ito_stop (\<tau> k) T w" if "j \<le> k" for j k T w
  proof -
    have "ennreal (ito_stop (\<tau> j) T w) \<le> ennreal (ito_stop (\<tau> k) T w)"
      unfolding ennreal_ito_stop by (rule min.mono[OF order_refl monoD[OF mono that]])
    then show ?thesis by (simp only: ennreal_le_iff[OF ito_stop_nonneg])
  qed
  have order: "AE w in M. mono (\<lambda>j. B j T w) \<and> (\<forall>j. 0 \<le> B j T w \<and> B j T w \<le> A T w)"
    if T: "0 \<le> T" for T
    using stage path
  proof eventually_elim
    fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = Y (ito_stop (\<tau> j) t w) w \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
      and a: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    have a0: "A 0 w = 0" by (rule a[THEN conjunct1])
    note ainc = a[THEN conjunct2, THEN conjunct2, rule_format]
    have apos: "0 \<le> A r w" if "0 \<le> r" for r using ainc[OF order_refl that] a0 by simp
    have b: "B j T w = A (ito_stop (\<tau> j) T w) w" for j
      by (rule h[THEN conjunct2, rule_format, OF T, THEN conjunct2])
    show "mono (\<lambda>j. B j T w) \<and> (\<forall>j. 0 \<le> B j T w \<and> B j T w \<le> A T w)"
      unfolding b by (intro conjI monoI allI ainc stop_le ito_stop_nonneg ito_stop_le[OF T] apos)
  qed
  have env: "\<exists>D. integrable M (\<lambda>w. (D w)^2) \<and> (AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w)"
    if T: "0 \<le> T" for T
  proof -
    have pos: "0 < T+1" using T by simp
    have P: "prob_space M" by unfold_locales
    interpret d: horizon_sq_int_martingale M F Y "T+1"
      by (intro horizon_sq_int_martingale.intro[OF Y.martingale_axioms]
          horizon_sq_int_martingale_axioms.intro pos P sq)
    have "AE w in M. continuous_on {0..T+1} (\<lambda>t. Y t w)"
      using c by eventually_elim (auto intro: continuous_on_subset)
    from d.Dsup_dominates[OF this] have "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> d.Dsup w"
      by eventually_elim auto
    then show ?thesis using d.Dsup_sq_integrable by blast
  qed
  have envelope: "AE w in M. norm (?Q j T w) \<le> (D w)^2"
    if T: "0 \<le> T" and D: "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w" for j T D
    using stage D
  proof eventually_elim
    fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = Y (ito_stop (\<tau> j) t w) w \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
      and d: "\<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w"
    have r: "ito_stop (\<tau> j) T w \<in> {0..T}" by (simp add: ito_stop_le[OF T])
    from d[rule_format, OF r] h[THEN conjunct2, rule_format, OF T, THEN conjunct1, of j]
    show "norm (?Q j T w) \<le> (D w)^2" by (auto intro: sq_mono_abs)
  qed
  have AI: "integrable M (A T)" and EA: "expectation (A T) = expectation (\<lambda>w. (Y T w)^2)" if T: "0 \<le> T" for T
  proof -
    obtain D where D: "integrable M (\<lambda>w. (D w)^2)" "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w"
      using env[OF T] by blast
    have lim: "AE w in M. (\<lambda>j. ?Q j T w) \<longlonglongrightarrow> (Y T w)^2"
      using eventual[OF T] by eventually_elim (intro tendsto_eventually, elim eventually_mono, simp)
    have "(\<lambda>j. expectation (?Q j T)) \<longlonglongrightarrow> expectation (\<lambda>w. (Y T w)^2)"
      by (rule integral_dominated_convergence[OF _ _ D(1) lim envelope[OF T D(2)]]) (rule borel_measurable_power[OF Ym[OF T]] | rule borel_measurable_power[OF Um[OF T]])+
    then have el: "(\<lambda>j. expectation (B j T)) \<longlonglongrightarrow> expectation (\<lambda>w. (Y T w)^2)"
      by (simp only: moments[OF T])
    have limB: "AE w in M. (\<lambda>j. B j T w) \<longlonglongrightarrow> A T w"
      using eventual[OF T] by eventually_elim (intro tendsto_eventually, elim eventually_mono, simp)
    have inc: "AE w in M. mono (\<lambda>j. B j T w)" and pos: "AE w in M. 0 \<le> B j T w" for j
      using order[OF T] by (eventually_elim; blast)+
    show "integrable M (A T)" "expectation (A T) = expectation (\<lambda>w. (Y T w)^2)"
      by (rule integral_monotone_convergence_nonneg[OF ito_driver.A_integrable[OF B T] inc pos limB el Am[OF T]])+
  qed
  show "expectation (A T) = expectation (\<lambda>w. (Y T w)^2)" if "0 \<le> T" for T by (rule EA[OF that])
  have Ci: "integrable M (?L T)" if "0 \<le> T" for T by (rule Bochner_Integration.integrable_diff[OF sq[OF that] AI[OF that]])
  have setlim: "(\<lambda>j. set_lebesgue_integral M H (?C j T)) \<longlonglongrightarrow> set_lebesgue_integral M H (?L T)"
    if T: "0 \<le> T" and H: "H \<in> sets M" for H T
  proof -
    obtain D where D: "integrable M (\<lambda>w. (D w)^2)" "AE w in M. \<forall>t\<in>{0..T}. \<bar>Y t w\<bar> \<le> D w"
      using env[OF T] by blast
    show ?thesis unfolding set_lebesgue_integral_def
    proof (rule integral_dominated_convergence[where w="\<lambda>w. (D w)^2 + \<bar>A T w\<bar>"])
      show "integrable M (\<lambda>w. (D w)^2 + \<bar>A T w\<bar>)" using D(1) AI[OF T] by simp
      show "(\<lambda>w. indicator H w *\<^sub>R ?L T w) \<in> borel_measurable M"
        and "(\<lambda>w. indicator H w *\<^sub>R ?C j T w) \<in> borel_measurable M" for j
        by (intro borel_measurable_scaleR borel_measurable_indicator H borel_measurable_diff borel_measurable_power Ym[OF T] Am[OF T] Um[OF T] Bm[OF T])+
      show "AE w in M. (\<lambda>j. indicator H w *\<^sub>R ?C j T w) \<longlonglongrightarrow> indicator H w *\<^sub>R ?L T w"
        using eventual[OF T] by eventually_elim (intro tendsto_eventually, elim eventually_mono, simp)
      show "AE w in M. norm (indicator H w *\<^sub>R ?C j T w) \<le> (D w)^2 + \<bar>A T w\<bar>" for j
        using order[OF T] envelope[OF T D(2), of j]
      proof eventually_elim
        fix w assume a: "mono (\<lambda>j. B j T w) \<and> (\<forall>j. 0 \<le> B j T w \<and> B j T w \<le> A T w)"
          and u: "norm (?Q j T w) \<le> (D w)^2"
        have "\<bar>B j T w\<bar> \<le> \<bar>A T w\<bar>" using a[THEN conjunct2, rule_format, of j]
          by (simp add: abs_of_nonneg order_trans[OF _ abs_ge_self])
        with u have "\<bar>?C j T w\<bar> \<le> (D w)^2 + \<bar>A T w\<bar>"
          using abs_triangle_ineq4[of "?Q j T w" "B j T w"] by simp
        then show "norm (indicator H w *\<^sub>R ?C j T w) \<le> (D w)^2 + \<bar>A T w\<bar>" by (simp add: indicator_def)
      qed
    qed
  qed
  have comp: "martingale M F 0 ?L"
  proof (rule afp.martingale_of_set_integral_eq[OF _ Ci])
    show "adapted_process M F 0 ?L"
      unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
      by (intro ballI borel_measurable_diff borel_measurable_power Af Y.adapted) simp_all
    fix H s t assume s: "0 \<le> s" and st: "s \<le> t" and H: "H \<in> sets (F s)"
    have HM: "H \<in> sets M" using H subalgebra_F[of s] by (auto simp: subalgebra_def)
    have eq: "set_lebesgue_integral M H (?C j s) = set_lebesgue_integral M H (?C j t)" for j
      by (rule martingale.set_integral_eq[OF ito_driver.compensated_martingale[OF B] H s st])
    show "set_lebesgue_integral M H (?L s) = set_lebesgue_integral M H (?L t)"
      by (rule LIMSEQ_unique[OF setlim[OF s HM]]) (use setlim[OF order_trans[OF s st] HM] in \<open>simp only: eq\<close>)
  qed
  show "ito_driver M F Y A"
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro Y sq c pred path AI comp)
qed

lemma ito_driver_uncenter:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "martingale M F 0 X" and sq: "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (X t w)^2)"
    and c: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and centered: "ito_driver M F (\<lambda>t w. X t w - X 0 w) A"
  shows "ito_driver M F X A"
proof -
  let ?Y = "\<lambda>t w. X t w - X 0 w"
  interpret X: martingale M F 0 X by (rule X)
  interpret A: ito_driver M F ?Y A by (rule centered)
  interpret Y: martingale M F 0 ?Y by (rule A.X_martingale)
  have zero: "0 \<le> (0::real)" by simp
  let ?P = "\<lambda>t w. X 0 w * ?Y t w"
  have Pi: "integrable M (?P t)" if "0 \<le> t" for t
    by (rule integrable_real_product_of_squares[OF X.random_variable[OF zero] Y.random_variable[OF that]
          sq[OF zero] A.X_square_integrable[OF that]])
  have P: "martingale M F 0 ?P"
  proof (rule afp.martingale_of_set_integral_eq[OF _ Pi])
    show "adapted_process M F 0 ?P"
      unfolding adapted_iff_afp_adapted_process[symmetric] adapted_def adapted_on_def
      by (intro ballI borel_measurable_times Y.adapted measurable_F_mono[OF _ X.adapted[OF zero]]) simp_all
    fix H s t assume s: "0 \<le> s" and st: "s \<le> t" and H: "H \<in> sets (F s)"
    have t: "0 \<le> t" by (rule order_trans[OF s st])
    have HM: "H \<in> sets M" using H subalgebra_F[of s] by (auto simp: subalgebra_def)
    let ?h = "\<lambda>w. indicator H w * X 0 w"
    have h: "?h \<in> borel_measurable (F s)"
      by (intro borel_measurable_times borel_measurable_indicator H measurable_F_mono[OF s X.adapted[OF zero]])
    have seti: "set_integrable M H (?P r)" if "0 \<le> r" for r
      unfolding set_integrable_def by (rule integrable_mult_indicator[OF HM Pi[OF that]])
    have diff: "?h w * (?Y t w - ?Y s w) = indicator H w *\<^sub>R (?P t w - ?P s w)" for w
      by (simp add: algebra_simps)
    have "integrable M (\<lambda>w. ?h w * (?Y t w - ?Y s w))"
      unfolding diff using set_integral_diff(1)[OF seti[OF t] seti[OF s]] by (simp only: set_integrable_def)
    from A.weighted_increment_zero(2)[OF s st h this] show
      "set_lebesgue_integral M H (?P s) = set_lebesgue_integral M H (?P t)"
      unfolding diff using set_integral_diff(2)[OF seti[OF t] seti[OF s]]
      by (simp add: set_lebesgue_integral_def)
  qed
  have xSq: "martingale M F 0 (\<lambda>_ w. (X 0 w)^2)"
    by (intro afp.martingale_const_fun sq zero borel_measurable_power X.adapted)
  have double: "martingale M F 0 (\<lambda>t w. 2 * ?P t w)"
    using martingale.scaleR_const[OF P, of 2] by (simp only: real_scaleR_def)
  have id: "((?Y t w)^2 - A t w) + 2 * ?P t w + (X 0 w)^2 = (X t w)^2 - A t w" for t w
    by (simp add: power2_eq_square algebra_simps)
  have comp: "martingale M F 0 (\<lambda>t w. (X t w)^2 - A t w)"
    using martingale.add[OF martingale.add[OF A.compensated_martingale double] xSq]
    by (simp only: id)
  show ?thesis by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro
    X sq c A.A_predictable A.A_paths A.A_integrable comp)
qed

lemma continuous_square_integrable_martingale_bracket_stages:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes X: "martingale M F 0 X" and sq: "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (X t w)^2)"
    and c: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains A \<tau> U B where
    "ito_driver M F X A"
    "\<And>t. 0 \<le> t \<Longrightarrow> expectation (A t) = expectation (\<lambda>w. (X t w - X 0 w)^2)"
    "\<And>j. ito_stopping_time M F (\<tau> j)"
    "\<And>w. mono (\<lambda>j. \<tau> j w)"
    "\<And>j. ito_driver M F (U j) (B j)"
    "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j) \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
proof -
  obtain \<tau> U B A where stop: "\<And>j. ito_stopping_time M F (\<tau> j)" and mono: "\<And>w. mono (\<lambda>j. \<tau> j w)"
    and B: "\<And>j. ito_driver M F (U j) (B j)" and pred: "predictable_process M F 0 A"
    and path: "AE w in M. A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
    and stage: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j) \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
    by (rule martingale_pasted_bracket[OF X c]) blast
  interpret X: martingale M F 0 X by (rule X)
  let ?Y = "\<lambda>t w. X t w - X 0 w"
  have Y: "martingale M F 0 ?Y" by (rule martingale_centered[OF X])
  have X2: "X t \<in> ito_L2_space M" if "0 \<le> t" for t
    by (simp only: ito_L2_space_iff sq[OF that] X.random_variable[OF that] conjI)
  have Y2: "integrable M (\<lambda>w. (?Y t w)^2)" if "0 \<le> t" for t
    using spaceN_diff[OF X2[OF that] X2[of 0]] by (simp add: ito_L2_space_iff minus_fun_def)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)" using c by eventually_elim (intro continuous_intros)
  have Y0: "\<And>w. ?Y 0 w = 0" by simp
  have samples: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
    (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = ?Y (ito_stop (\<tau> j) t w) w \<and> B j t w = A (ito_stop (\<tau> j) t w) w)"
    using stage by eventually_elim blast
  note centered = centered_bracket_from_stages[OF Y Y2 Yc Y0 mono _ pred path samples]
  have driver: "ito_driver M F X A" by (rule ito_driver_uncenter[OF X sq c centered(1)]) (assumption | rule B)+
  have moment: "expectation (A t) = expectation (\<lambda>w. (X t w - X 0 w)^2)" if t: "0 \<le> t" for t
    by (rule centered(2)) (assumption | rule B | rule t)+
  show thesis by (rule that[OF driver moment stop mono _ stage]) (assumption | rule B)+
qed

text \<open>No bracket, completion or right-continuity is assumed. The clock is
  unique up to indistinguishability by \<open>supplied_bracket_unique\<close>.\<close>
lemma continuous_square_integrable_martingale_bracket:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes "martingale M F 0 X" "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (X t w)^2)"
    "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
  obtains A where "ito_driver M F X A"
    "\<And>t. 0 \<le> t \<Longrightarrow> expectation (A t) = expectation (\<lambda>w. (X t w - X 0 w)^2)"
proof -
  obtain A where A: "ito_driver M F X A"
    and moment: "\<And>t. 0 \<le> t \<Longrightarrow> expectation (A t) = expectation (\<lambda>w. (X t w - X 0 w)^2)"
    by (rule continuous_square_integrable_martingale_bracket_stages[OF assms]) (assumption | (rule that, assumption+))+
  show thesis by (rule that[OF A moment]) assumption
qed


end

subsection \<open>Compact uniform convergence in probability\<close>

lemma capped_dyadic_qvar_centered_cong:
  fixes X U :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes t: "t \<in> {0..T}" and eq: "\<And>s. s \<in> {0..T} \<Longrightarrow> U s w = X s w - x"
  shows "capped_dyadic_qvar X T n t w = capped_dyadic_qvar U T n t w"
proof -
  have p: "min t (T * real k / 2^n) \<in> {0..T}" for k :: nat using t by auto
  have cancel: "(a - x) - (b - x) = a - b" for a b :: real by simp
  show ?thesis unfolding capped_dyadic_qvar_def qvar_def
    by (simp only: eq[OF p] cancel)
qed

context ito_driver
begin

text \<open>The measurable errors are defined using only dyadic points of the
  requested compact interval. Their agreement with the path supremum is
  simultaneous for every resolution; no claim is made on exceptional paths.\<close>
lemma capped_dyadic_qvar_uniform_in_probability:
  assumes T: "0 \<le> T"
  obtains S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. S n \<in> borel_measurable M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
    "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
proof (cases "T = 0")
  case True
  show thesis
  proof (rule that[of "\<lambda>_ _. 0"])
    show "AE w in M. \<forall>n. 0 = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
      using A_paths by eventually_elim (simp add: True)
  qed simp_all
next
  case False
  then have pos: "0 < T" using T by simp
  interpret G: horizon_sq_int_martingale M F X T
    by (intro horizon_sq_int_martingale.intro[OF X_martingale]
        horizon_sq_int_martingale_axioms.intro pos prob_space_axioms X_square_integrable)
  interpret A: predictable_process M F 0 A by (rule A_predictable)
  let ?I = "{(l,k::nat). k \<le> 2^l}"
  let ?h = "\<lambda>n t w. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>"
  let ?S = "\<lambda>n w. enn2real (SUP (l,k)\<in>?I. ennreal (?h n (G.dy l k) w))"
  have p: "G.dy l k \<in> {0..T}" if "k \<le> 2^l" for l k
    using G.dy_nonneg G.dy_le_u[OF that] by simp
  have Sm: "?S n \<in> borel_measurable M" for n
  proof (intro borel_measurable_enn2real borel_measurable_SUP)
    show "countable ?I" by simp
    fix z assume "z \<in> ?I"
    then obtain l k where z: "z = (l,k)" by (cases z) auto
    have t: "0 \<le> G.dy l k" by (rule G.dy_nonneg)
    show "(\<lambda>w. case z of (l,k) \<Rightarrow> ennreal (?h n (G.dy l k) w)) \<in> borel_measurable M"
      unfolding z case_prod_conv using measurable_F_imp_M[OF capped_dyadic_qvar_adapted[OF X_martingale T t, of n]]
        measurable_F_imp_M[OF A.adapted[OF t]] by measurable
  qed
  have S0: "0 \<le> ?S n w" for n w by simp
  have seq: "AE w in M. \<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
    using A_paths X_continuous
  proof eventually_elim
    fix w assume a: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
      and xc: "continuous_on {0..} (\<lambda>t. X t w)"
    have ac: "continuous_on {0..T} (\<lambda>t. A t w)" by (rule continuous_on_subset[OF a[THEN conjunct2, THEN conjunct1]]) auto
    have xc': "continuous_on {0..T} (\<lambda>t. X t w)" by (rule continuous_on_subset[OF xc]) auto
    show "\<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
    proof
      fix n
      have c: "continuous_on {0..T} (\<lambda>t. ?h n t w)"
        by (intro continuous_intros ac capped_dyadic_qvar_continuous[where Y=X and w=w, OF T xc'])
      have ne: "{0..T} \<noteq> {}" using T by simp
      from continuous_attains_sup[OF compact_Icc ne c]
      obtain t where t: "t \<in> {0..T}" and max: "\<And>u. u \<in> {0..T} \<Longrightarrow> ?h n u w \<le> ?h n t w" by blast
      let ?E = "SUP (l,k)\<in>?I. ennreal (?h n (G.dy l k) w)"
      have upper: "?E \<le> ennreal (?h n t w)" by (rule SUP_least) (auto intro: ennreal_leI max p)
      let ?k = "\<lambda>l. nat \<lfloor>t * 2^l / T\<rfloor>"
      have idx: "?k l \<le> 2^l" for l using G.dy_floor_idx[of t l] t by simp
      have lim: "(\<lambda>l. ?h n (G.dy l (?k l)) w) \<longlonglongrightarrow> ?h n t w"
        using c t p[OF idx] G.dy_floor_tendsto[of t] unfolding continuous_on_sequentially comp_def by simp
      have "ennreal (?h n (G.dy l (?k l)) w) \<le> ?E" for l
        by (rule SUP_upper2[where i="(l, ?k l)"]) (use idx in simp_all)
      then have "ennreal (?h n t w) \<le> ?E"
        by (intro LIMSEQ_le_const2[OF tendsto_ennrealI[OF lim]]) blast
      then have "?E = ennreal (?h n t w)" by (rule antisym[OF upper])
      moreover have "(SUP u\<in>{0..T}. ?h n u w) = ?h n t w"
        by (rule cSup_eq_maximum) (use t max in auto)
      ultimately show "?S n w = (SUP u\<in>{0..T}. ?h n u w)" by simp
    qed
  qed
  obtain B \<tau> U C where B: "ito_driver M F X B"
    and stop: "\<And>j. ito_stopping_time M F (\<tau> j)" and mono: "\<And>w. mono (\<lambda>j. \<tau> j w)"
    and stage: "\<And>j. ito_driver M F (U j) (C j)"
    and h: "AE w in M. (\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
      (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
        \<bar>U j t w\<bar> \<le> real (Suc j) \<and> C j t w = B (ito_stop (\<tau> j) t w) w)"
    by (rule continuous_square_integrable_martingale_bracket_stages[OF X_martingale _ X_continuous])
      ((rule X_square_integrable, assumption) | (rule that, assumption+))+
  have eqB: "AE w in M. \<forall>t\<ge>0. A t w = B t w" by (rule supplied_bracket_unique[OF B])
  let ?L = "\<lambda>j. {w\<in>space M. \<tau> j w \<le> ennreal T}"
  have L: "?L j \<in> sets M" for j
    using ito_stopping_timeD[OF stop T, of j] subalgebra_F[of T] by (auto simp: subalgebra_def)
  have stop_tail: "(\<lambda>j. measure M (?L j)) \<longlonglongrightarrow> 0"
  proof -
    have dec: "decseq ?L" by (rule decseq_SucI) (auto intro: order_trans[OF monoD[OF mono le_SucI[OF order_refl]]])
    have ran: "range ?L \<subseteq> sets M" using L by blast
    have "AE w in M. \<not> (\<forall>j. \<tau> j w \<le> ennreal T)" using h
      by eventually_elim (use T in \<open>auto simp: not_le\<close>)
    then have zero: "emeasure M {w\<in>space M. \<forall>j. \<tau> j w \<le> ennreal T} = 0" by (rule emeasure_eq_0_AE)
    have "(\<Inter>j. ?L j) = {w\<in>space M. \<forall>j. \<tau> j w \<le> ennreal T}" by auto
    then have "emeasure M (\<Inter>j. ?L j) = 0" by (simp only: zero)
    then have "measure M (\<Inter>j. ?L j) = 0" by (simp add: measure_def)
    then show ?thesis using finite_Lim_measure_decseq[OF ran dec] by simp
  qed
  let ?E = "\<lambda>e n. {w\<in>space M. e < ?S n w}"
  have stage_tail: "\<exists>R. (\<lambda>n. measure M {w\<in>space M. e < R n w}) \<longlonglongrightarrow> 0 \<and>
      (\<forall>n. measure M (?E e n) \<le> measure M (?L j) + measure M {w\<in>space M. e < R n w})"
    if e: "0 < e" for e j
  proof -
    let ?K = "real (Suc j)"
    have K: "0 \<le> ?K" by simp
    have z: "AE w in M. U j 0 w = 0" using h by eventually_elim simp
    have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>U j t w\<bar> \<le> ?K"
      using h
    proof eventually_elim
      fix w assume h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
        (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
          \<bar>U j t w\<bar> \<le> real (Suc j) \<and> C j t w = B (ito_stop (\<tau> j) t w) w)"
      show "\<forall>t\<in>{0..T}. \<bar>U j t w\<bar> \<le> ?K"
      proof
        fix t assume "t \<in> {0..T}"
        then have "0 \<le> t" by simp
        from h[THEN conjunct2, rule_format, OF this, of j]
        show "\<bar>U j t w\<bar> \<le> ?K" by (rule conjunct2[THEN conjunct1])
      qed
    qed
    have cont: "AE w in M. continuous_on {0..T} (\<lambda>t. U j t w)"
      using ito_driver.X_continuous[OF stage, of j] by eventually_elim (auto intro: continuous_on_subset)
    obtain D R where D: "ito_driver M F (\<lambda>t. U j (min t T)) D" and R: "\<And>n. R n \<in> ito_L2_space M"
      and sup: "AE w in M. \<forall>n. R n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar (U j) T n t w - D t w\<bar>)"
      and lim: "(\<lambda>n. expectation (\<lambda>w. (R n w)^2)) \<longlonglongrightarrow> 0"
      by (rule bounded_martingale_capped_dyadic_bracket[OF ito_driver.X_martingale[OF stage] T K z bd cont]) blast
    have cap: "ito_stop (\<lambda>_. ennreal T) t w = min t T" if "0 \<le> t" for t w
      using T that by (simp add: ito_stop_def min_def ennreal_le_iff)
    have "AE w in M. \<forall>t\<ge>0. D t w = C j (ito_stop (\<lambda>_. ennreal T) t w) w"
      by (rule stopped_bracket_compare[OF stage D ito_stopping_time_const]) (simp add: cap)
    then have DC: "AE w in M. \<forall>t\<in>{0..T}. D t w = C j t w"
      by eventually_elim (simp add: cap min.absorb1)
    let ?EJ = "\<lambda>n. {w\<in>space M. e < R n w}"
    have Rm: "R n \<in> borel_measurable M" and Rsq: "integrable M (\<lambda>w. (R n w)^2)" for n
      using R[of n] by (simp_all add: ito_L2_space_iff)
    have EJm: "?EJ n \<in> sets M" for n using Rm[of n] by measurable
    have m: "measure M (?EJ n) \<le> expectation (\<lambda>w. (R n w)^2) / e^2" for n
    proof -
      let ?H = "{w\<in>space M. e^2 \<le> (R n w)^2}"
      have HM: "?H \<in> sets M" using Rm[of n] by measurable
      have "?EJ n \<subseteq> ?H" using e by (auto intro!: power_mono)
      then have "measure M (?EJ n) \<le> measure M ?H" by (rule finite_measure_mono[OF _ HM])
      also have "measure M ?H \<le> expectation (\<lambda>w. (R n w)^2) / e^2"
        by (rule integral_Markov_inequality_measure[OF Rsq HM]) (use e in simp_all)
      finally show ?thesis .
    qed
    have lim': "(\<lambda>n. expectation (\<lambda>w. (R n w)^2) / e^2) \<longlonglongrightarrow> 0"
      using tendsto_divide[OF lim tendsto_const, of "e^2"] e by simp
    have tail: "(\<lambda>n. measure M (?EJ n)) \<longlonglongrightarrow> 0"
      by (rule tendsto_sandwich[OF _ _ tendsto_const lim'])
        (intro always_eventually allI measure_nonneg m)+
    have sub: "AE w in M. w \<in> ?E e n \<longrightarrow> w \<in> ?L j \<union> ?EJ n" for n
      using seq sup eqB DC h
    proof eventually_elim
      fix w assume se: "\<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
        and re: "\<forall>n. R n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar (U j) T n t w - D t w\<bar>)"
        and ab: "\<forall>t\<ge>0. A t w = B t w" and dc: "\<forall>t\<in>{0..T}. D t w = C j t w"
        and h: "(\<forall>T\<ge>0. \<exists>j. ennreal T < \<tau> j w) \<and>
          (\<forall>j t. 0 \<le> t \<longrightarrow> U j t w = X (ito_stop (\<tau> j) t w) w - X 0 w \<and>
            \<bar>U j t w\<bar> \<le> real (Suc j) \<and> C j t w = B (ito_stop (\<tau> j) t w) w)"
      show "w \<in> ?E e n \<longrightarrow> w \<in> ?L j \<union> ?EJ n"
      proof
        assume w: "w \<in> ?E e n"
        show "w \<in> ?L j \<union> ?EJ n"
        proof (cases "\<tau> j w \<le> ennreal T")
          case True
          with w show ?thesis by simp
        next
          case False
          have agree: "U j r w = X r w - X 0 w \<and> D r w = A r w" if r: "r \<in> {0..T}" for r
          proof -
            have rT: "ennreal r \<le> ennreal T" by (rule ennreal_leI) (use r in simp)
            have Tj: "ennreal T \<le> \<tau> j w" using False by simp
            have le: "ennreal r \<le> \<tau> j w" by (rule order_trans[OF rT Tj])
            have rr: "0 \<le> r" using r by simp
            have stop: "ito_stop (\<tau> j) r w = r" by (rule ito_stop_unreached) (rule rr, rule le)
            show ?thesis using h[THEN conjunct2, rule_format, OF rr, of j] dc r ab
              by (simp add: stop)
          qed
          have err: "?h n t w = \<bar>capped_dyadic_qvar (U j) T n t w - D t w\<bar>" if t: "t \<in> {0..T}" for t
          proof -
            have "capped_dyadic_qvar X T n t w = capped_dyadic_qvar (U j) T n t w"
              by (rule capped_dyadic_qvar_centered_cong[OF t, where x="X 0 w"]) (rule agree[THEN conjunct1])
            then show ?thesis using agree[OF t, THEN conjunct2] by simp
          qed
          have "?S n w = R n w" unfolding se[rule_format, of n] re[rule_format, of n]
            by (intro arg_cong[where f=Sup] image_cong refl err)
          with w show ?thesis by simp
        qed
      qed
    qed
    have "measure M (?E e n) \<le> measure M (?L j) + measure M (?EJ n)" for n
    proof -
      have "measure M (?E e n) \<le> measure M (?L j \<union> ?EJ n)"
        by (rule finite_measure_mono_AE[OF sub sets.Un[OF L EJm]])
      also have "\<dots> \<le> measure M (?L j) + measure M (?EJ n)"
        by (rule measure_subadditive[OF L EJm]) simp_all
      finally show ?thesis .
    qed
    with tail show ?thesis by blast
  qed
  have limit: "(\<lambda>n. measure M (?E e n)) \<longlonglongrightarrow> 0" if e: "0 < e" for e
  proof (rule LIMSEQ_I)
    fix d :: real assume d: "0 < d"
    obtain j where j: "measure M (?L j) < d/2" using LIMSEQ_D[OF stop_tail half_gt_zero[OF d]] by force
    obtain R where R: "(\<lambda>n. measure M {w\<in>space M. e < R n w}) \<longlonglongrightarrow> 0"
      and bd: "\<And>n. measure M (?E e n) \<le> measure M (?L j) + measure M {w\<in>space M. e < R n w}"
      using stage_tail[OF e, of j] by blast
    obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> measure M {w\<in>space M. e < R n w} < d/2"
      using LIMSEQ_D[OF R half_gt_zero[OF d]] by force
    show "\<exists>N. \<forall>n\<ge>N. norm (measure M (?E e n) - 0) < d"
    proof (intro exI[of _ N] allI impI)
      fix n assume n: "N \<le> n"
      have "measure M (?E e n) < d" using bd[of n] j N[OF n] by linarith
      then show "norm (measure M (?E e n) - 0) < d" by simp
    qed
  qed
  show thesis by (rule that[OF Sm S0 seq limit]) assumption
qed

end

subsection \<open>Signed path weights in quadratic variation\<close>

text \<open>Both ends are capped, so the squared increment of the unfinished
  cell is retained and future cells contribute zero. The weight need not
  be nonnegative.\<close>

definition capped_dyadic_weighted_qvar ::
  "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "capped_dyadic_weighted_qvar J T G n t w =
    (let p = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. G (p k) w * (J (p (Suc k)) w - J (p k) w)^2)"

lemma capped_dyadic_weighted_qvar_zero [simp]:
  "capped_dyadic_weighted_qvar J 0 G n t w = 0"
  "0 \<le> T \<Longrightarrow> capped_dyadic_weighted_qvar J T G n 0 w = 0"
  by (simp_all add: capped_dyadic_weighted_qvar_def min.absorb1)

text \<open>The mixed and pure drift terms both contain a drift increment.
  Summing its absolute value costs at most the whole path variation,
  including the unfinished cell and repeated capped observations.\<close>
lemma capped_dyadic_weighted_qvar_finite_variation_bound:
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}"
    and bv: "ito_bounded_variation (\<lambda>s. V s w) T"
    and G: "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>G s w\<bar> \<le> B"
    and J: "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s \<le> T / 2^n \<Longrightarrow>
      \<bar>J u w - J s w\<bar> \<le> dJ"
    and V: "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s \<le> T / 2^n \<Longrightarrow>
      \<bar>V u w - V s w\<bar> \<le> dV"
  shows "\<bar>capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
      capped_dyadic_weighted_qvar J T G n t w\<bar>
    \<le> B * (dV + 2*dJ) * Sup (ito_variation_sums (\<lambda>s. V s w) 0 T)"
proof -
  let ?N = "2^n :: nat"
  let ?p = "\<lambda>k::nat. T * real k / 2^n"
  let ?c = "\<lambda>k. min t (?p k)"
  let ?j = "\<lambda>k. J (?c (Suc k)) w - J (?c k) w"
  let ?v = "\<lambda>k. V (?c (Suc k)) w - V (?c k) w"
  let ?g = "\<lambda>k. G (?c k) w"
  let ?a = "\<lambda>k. ?g k * (?v k * (?v k + 2 * ?j k))"
  have p: "mono ?p" using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have c: "mono ?c" by (intro monoI min.mono order_refl monoD[OF p])
  have cv: "?c k \<in> {0..T}" for k using t T by auto
  have step: "dist (?c (Suc k)) (?c k) \<le> T / 2^n" for k
  proof -
    have len: "?p (Suc k) - ?p k = T / 2^n"
      by (simp add: diff_divide_distrib[symmetric] algebra_simps)
    have nonneg: "0 \<le> ?c (Suc k) - ?c k" using monoD[OF c, of k "Suc k"] by simp
    have "?c (Suc k) - ?c k \<le> ?p (Suc k) - ?p k"
      using monoD[OF p, of k "Suc k"] by (auto simp: min_def)
    then show ?thesis by (simp only: dist_real_def abs_of_nonneg[OF nonneg] len)
  qed
  have B: "0 \<le> B" using G[OF cv, of 0] by linarith
  have osc: "\<bar>?v k + 2 * ?j k\<bar> \<le> dV + 2*dJ" for k
  proof -
    have j: "\<bar>?j k\<bar> \<le> dJ" by (rule J[OF cv cv step])
    have v: "\<bar>?v k\<bar> \<le> dV" by (rule V[OF cv cv step])
    have "\<bar>?v k + 2 * ?j k\<bar> \<le> \<bar>?v k\<bar> + \<bar>2 * ?j k\<bar>" by (rule abs_triangle_ineq)
    also have "\<dots> \<le> dV + 2*dJ"
      by (simp only: abs_mult abs_of_pos[OF zero_less_numeral], intro add_mono mult_left_mono v j, simp)
    finally show ?thesis .
  qed
  have var: "(\<Sum>k<?N. \<bar>?v k\<bar>) \<le> Sup (ito_variation_sums (\<lambda>s. V s w) 0 T)"
  proof (rule cSup_upper)
    have "mono_on {..?N} ?c" by (rule mono_onI) (erule monoD[OF c])
    with cv[of 0] cv[of ?N] show "(\<Sum>k<?N. \<bar>?v k\<bar>) \<in> ito_variation_sums (\<lambda>s. V s w) 0 T"
      unfolding ito_variation_sums_def
      by (intro CollectI exI[of _ ?N] exI[of _ ?c]) auto
    show "bdd_above (ito_variation_sums (\<lambda>s. V s w) 0 T)" using bv unfolding ito_bounded_variation_def .
  qed
  have cell: "?g k * ((y w + V (?c (Suc k)) w + J (?c (Suc k)) w) -
      (y w + V (?c k) w + J (?c k) w))^2 - ?g k * (?j k)^2 = ?a k" for k
    by (simp add: power2_eq_square algebra_simps)
  have "\<bar>(\<Sum>k<?N. ?a k)\<bar> \<le> (\<Sum>k<?N. \<bar>?a k\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>k<?N. B * (dV + 2*dJ) * \<bar>?v k\<bar>)"
  proof (intro sum_mono)
    fix k assume "k \<in> {..<?N}"
    have "\<bar>?g k\<bar> * \<bar>?v k + 2 * ?j k\<bar> \<le> B * (dV + 2*dJ)"
      by (intro mult_mono G[OF cv] osc B abs_ge_zero)
    then have "(\<bar>?g k\<bar> * \<bar>?v k + 2 * ?j k\<bar>) * \<bar>?v k\<bar> \<le> B * (dV + 2*dJ) * \<bar>?v k\<bar>"
      by (rule mult_right_mono[OF _ abs_ge_zero])
    then show "\<bar>?a k\<bar> \<le> B * (dV + 2*dJ) * \<bar>?v k\<bar>"
      by (simp only: abs_mult ac_simps)
  qed
  also have "\<dots> \<le> B * (dV + 2*dJ) * Sup (ito_variation_sums (\<lambda>s. V s w) 0 T)"
    unfolding sum_distrib_left[symmetric]
    by (intro mult_left_mono[OF var] mult_nonneg_nonneg B order_trans[OF abs_ge_zero osc[of 0]])
  finally show ?thesis unfolding capped_dyadic_weighted_qvar_def Let_def
    by (simp only: sum_subtractf[symmetric] cell)
qed

lemma capped_dyadic_weighted_qvar_finite_variation_error:
  assumes T: "0 \<le> T" and J: "continuous_on {0..T} (\<lambda>s. J s w)"
    and V: "continuous_on {0..T} (\<lambda>s. V s w)" "ito_bounded_variation (\<lambda>s. V s w) T"
    and G: "continuous_on {0..T} (\<lambda>s. G s w)"
  shows "uniform_limit {0..T} (\<lambda>n t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
    capped_dyadic_weighted_qvar J T G n t w) (\<lambda>_. 0) sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  obtain B where B: "0 \<le> B" "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>G s w\<bar> \<le> B"
    using continuous_on_compact_bound[OF compact_Icc G] by (auto simp: real_norm_def)
  let ?L = "Sup (ito_variation_sums (\<lambda>s. V s w) 0 T)"
  let ?d = "(e / 3) / ((B+1) * (\<bar>?L\<bar>+1))"
  have pos: "0 < (B+1) * (\<bar>?L\<bar>+1)" using B(1) by simp
  have d: "0 < ?d" using e pos by simp
  have d3: "0 < ?d + 2*?d" using d by (intro add_pos_pos mult_pos_pos) simp_all
  have bound: "B * (?d + 2*?d) * ?L < e"
  proof -
    have L: "?L \<le> \<bar>?L\<bar>+1" by (rule order_trans[OF abs_ge_self]) simp
    have "B * (?d + 2*?d) * ?L \<le> B * (?d + 2*?d) * (\<bar>?L\<bar>+1)"
      by (intro mult_left_mono L mult_nonneg_nonneg B(1) less_imp_le[OF d3])
    also have "\<dots> < (B+1) * (?d + 2*?d) * (\<bar>?L\<bar>+1)"
      by (intro mult_strict_right_mono d3) simp_all
    also have "\<dots> = (?d + 2*?d) * ((B+1) * (\<bar>?L\<bar>+1))" by (simp only: ac_simps)
    also have "\<dots> = e"
    proof -
      have scale: "?d + 2*?d = e / ((B+1) * (\<bar>?L\<bar>+1))"
        by (simp only: times_divide_eq_right add_divide_distrib[symmetric]; simp)
      show "(?d + 2*?d) * ((B+1) * (\<bar>?L\<bar>+1)) = e"
        unfolding scale by (subst times_divide_eq_left, rule nonzero_mult_div_cancel_right)
          (rule less_imp_neq[OF pos, symmetric])
    qed
    finally show ?thesis .
  qed
  have mod: "\<exists>h>0. \<forall>s\<in>{0..T}. \<forall>u\<in>{0..T}. dist u s < h \<longrightarrow> dist (f u) (f s) < ?d"
    if "continuous_on {0..T} f" for f :: "real \<Rightarrow> real"
    by (rule compact_uniformly_continuous[OF that compact_Icc, unfolded uniformly_continuous_on_def, rule_format, OF d])
  obtain hJ hV where h: "0 < hJ" "0 < hV"
    and j: "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s < hJ \<Longrightarrow> dist (J u w) (J s w) < ?d"
    and v: "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s < hV \<Longrightarrow> dist (V u w) (V s w) < ?d"
    using mod[OF J] mod[OF V(1)] by blast
  have hmin: "0 < min hJ hV" using h by simp
  have "(\<lambda>n. T / (2::real)^n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
  from tendstoD[OF this hmin] have "\<forall>\<^sub>F n in sequentially. T / 2^n < min hJ hV"
    using T by (auto elim!: eventually_mono simp: dist_real_def abs_of_nonneg)
  then show "\<forall>\<^sub>F n in sequentially. \<forall>t\<in>{0..T}. dist
    (capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
      capped_dyadic_weighted_qvar J T G n t w) 0 < e"
  proof eventually_elim
    fix n assume mesh: "T / 2^n < min hJ hV"
    have inc: "dist (J u w) (J s w) \<le> ?d" "dist (V u w) (V s w) \<le> ?d"
      if "s \<in> {0..T}" "u \<in> {0..T}" "dist u s \<le> T / 2^n" for s u
    proof -
      have "dist u s < min hJ hV" using that(3) mesh by (rule le_less_trans)
      then show "dist (J u w) (J s w) \<le> ?d" "dist (V u w) (V s w) \<le> ?d"
        by (intro less_imp_le j[OF that(1,2)] v[OF that(1,2)]; simp)+
    qed
    show "\<forall>t\<in>{0..T}. dist
      (capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
        capped_dyadic_weighted_qvar J T G n t w) 0 < e"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      show "dist (capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
          capped_dyadic_weighted_qvar J T G n t w) 0 < e"
        unfolding dist_real_def diff_zero
      proof (rule le_less_trans[OF _ bound])
        show "\<bar>capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
            capped_dyadic_weighted_qvar J T G n t w\<bar> \<le> B * (?d + 2*?d) * ?L"
          by (rule capped_dyadic_weighted_qvar_finite_variation_bound[where V=V and G=G and w=w, OF T t V(2) B(2)])
            (use inc in \<open>simp_all only: dist_real_def\<close>)
      qed
    qed
  qed
qed

context
begin

private lemma capped_dyadic_qvar_prefix:
  assumes T: "0 \<le> T" and k: "k \<le> 2^n"
  shows "capped_dyadic_qvar J T n (min t (T * real k / 2^n)) w =
    (\<Sum>i<k. (J (min t (T * real (Suc i) / 2^n)) w - J (min t (T * real i / 2^n)) w)^2)"
proof -
  let ?p = "\<lambda>i::nat. T * real i / 2^n"
  let ?c = "\<lambda>i. min (min t (?p k)) (?p i)"
  let ?d = "\<lambda>i. (J (?c (Suc i)) w - J (?c i) w)^2"
  have mono: "mono ?p" using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have before: "?c i = min t (?p i)" if "i \<le> k" for i
    using monoD[OF mono that] by (simp add: min.assoc min.absorb2)
  have after: "?c i = min t (?p k)" if "k \<le> i" for i
    using monoD[OF mono that] by (simp add: min.assoc min.absorb1)
  have "(\<Sum>i<2^n. ?d i) = (\<Sum>i<k. ?d i)"
  proof (rule sum.mono_neutral_right)
    show "finite {..<2^n::nat}" by simp
    show "{..<k} \<subseteq> {..<2^n}" using k by auto
    show "\<forall>i\<in>{..<2^n}-{..<k}. ?d i = 0"
    proof (intro ballI)
      fix i assume "i \<in> {..<2^n}-{..<k}"
      then have ki: "k \<le> i" by simp
      show "?d i = 0" by (simp only: after[OF ki] after[OF le_SucI[OF ki]] diff_self zero_power numeral_neq_zero)
    qed
  qed
  then show ?thesis unfolding capped_dyadic_qvar_def qvar_def
  proof (rule trans)
    show "(\<Sum>i<k. ?d i) = (\<Sum>i<k. (J (min t (?p (Suc i))) w - J (min t (?p i)) w)^2)"
    proof (rule sum.cong[OF refl])
      fix i assume "i \<in> {..<k}"
      then have b: "i \<le> k" "Suc i \<le> k" by auto
      show "?d i = (J (min t (?p (Suc i))) w - J (min t (?p i)) w)^2"
        by (simp only: before[OF b(1)] before[OF b(2)])
    qed
  qed
qed

private lemma capped_dyadic_weighted_qvar_coarsen:
  fixes T :: real
  assumes T: "0 \<le> T" and t: "0 \<le> t" and mn: "m \<le> n"
  defines "p \<equiv> \<lambda>l i. min t (T * real i / 2^l)"
  assumes osc: "\<And>i. i < 2^n \<Longrightarrow> \<bar>G (p n i) w - G (p m (i div 2^(n-m))) w\<bar> \<le> d"
  shows "\<bar>capped_dyadic_weighted_qvar J T G n t w -
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. capped_dyadic_qvar J T n s w) m t\<bar>
     \<le> d * capped_dyadic_qvar J T n t w"
proof -
  let ?r = "2^(n-m) :: nat"
  let ?N = "2^m :: nat"
  let ?q = "\<lambda>i. (J (p n (Suc i)) w - J (p n i) w)^2"
  let ?a = "\<lambda>i. G (p n i) w"
  let ?b = "\<lambda>i. G (p m (i div ?r)) w"
  let ?Q = "\<lambda>s. capped_dyadic_qvar J T n s w"
  have pow: "?N * ?r = (2::nat)^n" using mn by (simp flip: power_add)
  have powR: "(2::real)^n = 2^m * 2^(n-m)" using arg_cong[OF pow, of real] by simp
  have same: "p n (j * ?r) = p m j" for j
    unfolding p_def powR by (simp add: field_simps)
  have seg: "(\<Sum>i=j*?r..<j*?r+?r. ?q i) = ?Q (p m (Suc j)) - ?Q (p m j)" if j: "j < ?N" for j
  proof -
    have bound: "Suc j * ?r \<le> 2^n" unfolding pow[symmetric]
      by (rule mult_right_mono) (use j in auto)
    have bound': "j * ?r \<le> 2^n" using bound by simp
    have eq: "?Q (p n k) = (\<Sum>i<k. ?q i)" if "k \<le> 2^n" for k
      unfolding p_def by (rule capped_dyadic_qvar_prefix[OF T that])
    show ?thesis unfolding same[symmetric] eq[OF bound] eq[OF bound']
      using sum.atLeastLessThan_concat[of 0 "j*?r" "Suc j * ?r" ?q]
      by (simp add: atLeast0LessThan add.commute; linarith)
  qed
  have coarse: "(\<Sum>i<2^n. ?b i * ?q i) =
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) ?Q m t"
  proof -
    have "(\<Sum>i<2^n. ?b i * ?q i) = (\<Sum>j<?N. \<Sum>i=j*?r..<j*?r+?r. ?b i * ?q i)"
      by (rule sum.nat_group[of "\<lambda>i. ?b i * ?q i" ?r ?N, unfolded pow, symmetric])
    also have "\<dots> = (\<Sum>j<?N. G (p m j) w * (?Q (p m (Suc j)) - ?Q (p m j)))"
    proof (rule sum.cong[OF refl])
      fix j assume j: "j \<in> {..<?N}"
      have div: "i div ?r = j" if "i \<in> {j*?r..<j*?r+?r}" for i
      proof -
        have "i div ?r < Suc j" "\<not> i div ?r < j"
          using that by (simp_all add: div_less_iff_less_mult add.commute)
        then show ?thesis by simp
      qed
      have "(\<Sum>i=j*?r..<j*?r+?r. ?b i * ?q i) = (\<Sum>i=j*?r..<j*?r+?r. G (p m j) w * ?q i)"
        by (rule sum.cong[OF refl]) (simp add: div)
      also have "\<dots> = G (p m j) w * (?Q (p m (Suc j)) - ?Q (p m j))"
        by (simp only: sum_distrib_left[symmetric] seg[OF j[unfolded lessThan_iff]])
      finally show "(\<Sum>i=j*?r..<j*?r+?r. ?b i * ?q i) = G (p m j) w * (?Q (p m (Suc j)) - ?Q (p m j))" .
    qed
    finally show ?thesis by (simp only: capped_dyadic_stieltjes_sum_def Let_def max.absorb2[OF t] p_def)
  qed
  have "\<bar>(\<Sum>i<2^n. (?a i - ?b i) * ?q i)\<bar> \<le> (\<Sum>i<2^n. \<bar>(?a i - ?b i) * ?q i\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<2^n. d * ?q i)"
    by (intro sum_mono) (auto simp: abs_mult intro: mult_right_mono osc)
  also have "\<dots> = d * ?Q t" unfolding capped_dyadic_qvar_def qvar_def p_def
    by (simp only: sum_distrib_left)
  finally show ?thesis unfolding coarse[symmetric] capped_dyadic_weighted_qvar_def Let_def p_def
    by (simp only: left_diff_distrib sum_subtractf)
qed

private lemma capped_dyadic_stieltjes_clock_error:
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}"
    and B: "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>g s\<bar> \<le> B"
    and d: "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>Q s - K s\<bar> \<le> d"
  shows "dist (capped_dyadic_stieltjes_sum T g Q m t) (capped_dyadic_stieltjes_sum T g K m t)
    \<le> real (2^m :: nat) * (B * (2*d))"
proof -
  let ?p = "\<lambda>i::nat. min t (T * real i / 2^m)"
  let ?e = "\<lambda>i. Q (?p i) - K (?p i)"
  have p: "?p i \<in> {0..T}" for i using t T by auto
  have cap: "max 0 t = t" using t by simp
  have eq: "g (?p i) * (Q (?p (Suc i)) - Q (?p i)) - g (?p i) * (K (?p (Suc i)) - K (?p i)) =
    g (?p i) * (?e (Suc i) - ?e i)" for i by (simp add: algebra_simps)
  have bound: "\<bar>?e (Suc i) - ?e i\<bar> \<le> 2*d" for i
    using abs_triangle_ineq4[of "?e (Suc i)" "?e i"] d[OF p, of "Suc i"] d[OF p, of i] by linarith
  have "\<bar>(\<Sum>i<2^m. g (?p i) * (?e (Suc i) - ?e i))\<bar> \<le> (\<Sum>i<2^m. \<bar>g (?p i) * (?e (Suc i) - ?e i)\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<2^m::nat. B * (2*d))"
  proof (rule sum_mono)
    fix i :: nat assume "i \<in> {..<2^m}"
    have B0: "0 \<le> B" using B[OF p, of i] by linarith
    show "\<bar>g (?p i) * (?e (Suc i) - ?e i)\<bar> \<le> B * (2*d)"
      unfolding abs_mult by (rule mult_mono[OF B[OF p] bound]) (simp_all add: B0)
  qed
  finally show ?thesis unfolding dist_real_def capped_dyadic_stieltjes_sum_def Let_def cap
    by (simp only: sum_subtractf[symmetric] eq; simp)
qed

text \<open>Uniform approximation of an increasing limit by capped quadratic
  sums suffices; the approximating sums themselves need not be increasing.
  A fine-grid block equals the difference of two capped prefix sums, even
  when its last active cell is unfinished.\<close>

lemma capped_dyadic_weighted_qvar_uniform_limit:
  assumes T: "0 \<le> T" and G: "continuous_on {0..T} (\<lambda>s. G s w)"
    and mono: "mono_on {0..T} K" and r: "strict_mono r"
    and Q: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar J T (r j) t w) K sequentially"
    and I: "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) K) I sequentially"
  shows "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w) I sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  let ?Q = "\<lambda>j t. capped_dyadic_qvar J T (r j) t w"
  let ?S = "capped_dyadic_stieltjes_sum T (\<lambda>s. G s w)"
  let ?B = "\<bar>K T\<bar> + 1"
  let ?a = "e / (3 * ?B)"
  have a: "0 < ?a" using e by simp
  obtain B where B: "0 \<le> B" "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>G s w\<bar> \<le> B"
    using continuous_on_compact_bound[OF compact_Icc G] by (auto simp: real_norm_def)
  obtain d where d: "0 < d" and osc:
    "\<And>x y. x \<in> {0..T} \<Longrightarrow> y \<in> {0..T} \<Longrightarrow> dist y x < d \<Longrightarrow> dist (G y w) (G x w) < ?a"
    using uniformly_continuous_onE[OF compact_uniformly_continuous[OF G compact_Icc] a] by blast
  have "(\<lambda>m. T / (2::real)^m) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
  from tendstoD[OF this d] have mesh: "\<forall>\<^sub>F m in sequentially. T / 2^m < d"
    using T by (auto elim!: eventually_mono simp: dist_real_def abs_of_nonneg)
  have half: "0 < e/3" using e by simp
  have "\<forall>\<^sub>F m in sequentially. T / 2^m < d \<and> (\<forall>t\<in>{0..T}. dist (?S K m t) (I t) < e/3)"
    by (rule eventually_conj[OF mesh uniform_limitD[OF I half]])
  from eventually_happens'[OF sequentially_bot this] obtain m where m: "T / 2^m < d"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> dist (?S K m t) (I t) < e/3" by auto
  let ?D = "real (2^m :: nat)"
  let ?C = "?D * ((B+1) * 2)"
  let ?h = "(e/3) / ?C"
  let ?c = "min 1 ?h"
  have C: "0 < ?C" using B(1) by simp
  have h: "0 < ?h" using C e by simp
  then have c: "0 < ?c" by simp
  have mn: "\<forall>\<^sub>F j in sequentially. m \<le> r j"
    by (intro eventually_subseq[OF r]) (auto simp: eventually_sequentially)
  from mn uniform_limitD[OF Q c]
  show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. dist (capped_dyadic_weighted_qvar J T G (r j) t w) (I t) < e"
  proof eventually_elim
    fix j assume mn: "m \<le> r j" and err: "\<forall>t\<in>{0..T}. dist (?Q j t) (K t) < ?c"
    show "\<forall>t\<in>{0..T}. dist (capped_dyadic_weighted_qvar J T G (r j) t w) (I t) < e"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      let ?p = "\<lambda>l i::nat. min t (T * real i / 2^l)"
      have p: "?p l i \<in> {0..T}" for l i using t T by auto
      have wosc: "\<bar>G (?p (r j) i) w - G (?p m (i div 2^(r j-m))) w\<bar> \<le> ?a" if i: "i < 2^(r j)" for i
      proof -
        let ?x = "T * real (i div 2^(r j-m)) / 2^m"
        let ?y = "T * real i / 2^(r j)"
        let ?z = "T * real (Suc (i div 2^(r j-m))) / 2^m"
        note ref = dyadic_refinement_cell[OF T mn i]
        have fine_step: "?y \<le> T * real (Suc i) / 2^(r j)"
          by (intro divide_right_mono mult_left_mono) (use T in simp_all)
        have ref: "?x \<le> ?y" "?y \<le> ?z" by (rule ref(2), rule order_trans[OF fine_step ref(3)])
        have "?z - ?x = T / 2^m" by (simp add: diff_divide_distrib[symmetric] algebra_simps)
        with ref m(1) have "dist (min t ?y) (min t ?x) < d"
          by (auto simp: min_def dist_real_def abs_less_iff; linarith)
        from osc[OF p[where l=m and i="i div 2^(r j-m)"] p[where l="r j" and i=i] this]
        show ?thesis by (simp add: dist_real_def less_imp_le)
      qed
      have "K t \<le> K T" by (rule mono_onD[OF mono t]) (use t T in auto)
      with err[rule_format, OF t] abs_ge_self[of "K T"]
      have mass: "?Q j t \<le> ?B"
        by (simp add: dist_real_def abs_less_iff; linarith)
      have first: "dist (capped_dyadic_weighted_qvar J T G (r j) t w) (?S (?Q j) m t) \<le> e/3"
      proof -
        have "dist (capped_dyadic_weighted_qvar J T G (r j) t w) (?S (?Q j) m t) \<le> ?a * ?Q j t"
          unfolding dist_real_def by (rule capped_dyadic_weighted_qvar_coarsen[OF T _ mn]) (use t wosc in auto)
        also have "\<dots> \<le> ?a * ?B" by (rule mult_left_mono[OF mass less_imp_le[OF a]])
        also have "\<dots> = e/3" by (simp add: field_simps)
        finally show ?thesis .
      qed
      have second: "dist (?S (?Q j) m t) (?S K m t) \<le> e/3"
      proof -
        have eb: "\<bar>?Q j s - K s\<bar> \<le> ?h" if "s \<in> {0..T}" for s
          using err[rule_format, OF that] by (auto simp: dist_real_def)
        have "dist (?S (?Q j) m t) (?S K m t) \<le> ?D * (B * (2*?h))"
          by (rule capped_dyadic_stieltjes_clock_error[OF T t B(2) eb])
        also have "\<dots> \<le> ?D * ((B+1) * (2*?h))"
        proof -
          have "0 \<le> 2*?h" using h by linarith
          then show ?thesis by (intro mult_left_mono mult_right_mono) simp_all
        qed
        also have "\<dots> = ?h * ?C" by (simp only: ac_simps)
        also have "\<dots> = e/3"
        proof -
          have cancel: "(y / x) * x = y" if "x \<noteq> 0" for x y :: real using that by (simp add: field_simps)
          show ?thesis by (rule cancel[OF less_imp_neq[OF C, symmetric]])
        qed
        finally show ?thesis .
      qed
      show "dist (capped_dyadic_weighted_qvar J T G (r j) t w) (I t) < e"
        using first second m(2)[OF t]
          dist_triangle[of "capped_dyadic_weighted_qvar J T G (r j) t w" "I t" "?S (?Q j) m t"]
          dist_triangle[of "?S (?Q j) m t" "I t" "?S K m t"] by linarith
    qed
  qed
qed

end

context ito_driver
begin

lemma capped_dyadic_qvar_uniform_AE_subsequence:
  assumes T: "0 \<le> T"
  obtains r where "strict_mono r"
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
proof -
  obtain S where Sm [measurable]: "\<And>n. S n \<in> borel_measurable M" and S:
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
    and tail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
    by (rule capped_dyadic_qvar_uniform_in_probability[OF T]) blast
  let ?a = "\<lambda>j::nat. (1/2::real)^j"
  let ?E = "\<lambda>j n. {w\<in>space M. ?a j < S n w}"
  have Em: "?E j n \<in> sets M" for j n by measurable
  have choose: "\<exists>n>b. measure M (?E j n) \<le> ?a j" for j b :: nat
  proof -
    have "eventually (\<lambda>n. measure M (?E j n) < ?a j) sequentially"
      by (rule order_tendstoD(2)[OF tail]) simp_all
    then obtain N where "\<forall>n\<ge>N. measure M (?E j n) < ?a j"
      unfolding eventually_sequentially by blast
    then have "measure M (?E j (max N (Suc b))) < ?a j" by simp
    then show ?thesis by (intro exI[of _ "max N (Suc b)"] conjI less_imp_le) simp_all
  qed
  have "\<exists>r. \<forall>j. measure M (?E j (r j)) \<le> ?a j \<and> r j < r (Suc j)"
    by (rule dependent_nat_choice[where P="\<lambda>j n. measure M (?E j n) \<le> ?a j"]) (use choose in blast)+
  then obtain r where m: "\<And>j. measure M (?E j (r j)) \<le> ?a j" and r: "strict_mono r"
    by (auto simp: strict_mono_Suc_iff)
  have summable: "summable (\<lambda>j. measure M (?E j (r j)))"
    by (rule summable_comparison_test'[where g="?a" and N=0]) (simp_all add: summable_geometric m)
  have ev: "AE w in M. eventually (\<lambda>j. w \<in> space M - ?E j (r j)) sequentially"
    by (rule borel_cantelli_AE1[OF Em _ summable]) (simp add: emeasure_eq_measure)
  have a0: "?a \<longlonglongrightarrow> 0" by (rule LIMSEQ_power_zero) simp
  show thesis
  proof (rule that[OF r])
    from ev S X_continuous A_paths
    show "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
    proof eventually_elim
      fix w assume ev: "eventually (\<lambda>j. w \<in> space M - ?E j (r j)) sequentially"
        and S: "\<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
        and Xc: "continuous_on {0..} (\<lambda>t. X t w)"
        and A: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
      have c: "continuous_on {0..T} (\<lambda>t. X t w)" "continuous_on {0..T} (\<lambda>t. A t w)"
        using Xc A by (auto intro: continuous_on_subset)
      have bd: "\<bar>capped_dyadic_qvar X T n t w - A t w\<bar> \<le> S n w" if "t \<in> {0..T}" for n t
        unfolding S[rule_format]
        by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded compact_continuous_image compact_Icc
            continuous_intros capped_dyadic_qvar_continuous[where Y=X and w=w, OF T c(1)] c(2))
      show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
      proof (rule uniform_limitI)
        fix e :: real assume e: "0 < e"
        from ev order_tendstoD(2)[OF a0 e] show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          dist (capped_dyadic_qvar X T (r j) t w) (A t w) < e"
          by eventually_elim (auto simp: dist_real_def intro: le_less_trans[OF bd] order_trans)
      qed
    qed
  qed
qed

text \<open>The unweighted subsequence transfers to any almost surely continuous
  path weight, including a weight depending on the integral driver. No
  measurability or deterministic bound for the weight is needed here: the
  convergence assertion is on a full-measure event, path by path.\<close>
lemma capped_dyadic_weighted_qvar_AE:
  assumes T: "0 \<le> T" and r: "strict_mono r"
    and Q: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
    and G: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)"
  shows "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar X T G (r j) t w)
    (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. G s w) sequentially"
proof -
  interpret K: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF bracket.ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  from Q G bracket.bracket_good_properties[THEN conjunct2, THEN conjunct1] show ?thesis
  proof eventually_elim
    fix w assume Q: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
      and G: "continuous_on {0..T} (\<lambda>s. G s w)" and good: "w \<in> bracket.bracket_good"
    let ?K = "K.bracket_clock w"
    let ?L = "interval_measure ?K"
    let ?N = "K.bracket_kernel w"
    let ?g = "\<lambda>s. G s w"
    have K: "mono ?K" "continuous_on UNIV ?K"
      by (rule monoI, rule K.bracket_clock_mono, assumption, rule K.continuous_bracket_clock)
    have path: "?K s = A s w" if "s \<in> {0..T}" for s
      using good that by (simp add: K.bracket_clock_def min.absorb2 max.absorb2)
    have incr: "A v w - A u w = (?K v - ?K u) - ((0::real) - 0)"
      if "u \<in> {0..T}" "v \<in> {0..T}" for u v using path[OF that(1)] path[OF that(2)] by simp
    have integral: "(LINT s:{0<..t}|?L. ?g s) = (LINT s:{0<..t}|?N. ?g s)" if t: "t \<in> {0..T}" for t
    proof -
      let ?I = "{0<..t}"
      let ?f = "\<lambda>s. indicator ?I s *\<^sub>R ?g s"
      have "continuous_on ?I ?g" by (rule continuous_on_subset[OF G]) (use t in auto)
      then have fm: "?f \<in> borel_measurable ?L"
        using borel_measurable_continuous_on_indicator[of ?I ?g]
        by (simp add: measurable_cong_sets[of ?L borel])
      have dens: "?N = density ?L (\<lambda>s. ennreal (indicator {0<..T} s))"
        by (simp only: K.bracket_kernel_def ennreal_indicator)
      have "integral\<^sup>L ?N ?f = integral\<^sup>L ?L (\<lambda>s. indicator {0<..T} s *\<^sub>R ?f s)"
        unfolding dens by (rule integral_density[OF fm]) simp_all
      also have "\<dots> = integral\<^sup>L ?L ?f"
        by (rule Bochner_Integration.integral_cong[OF refl]) (use t in \<open>auto simp: indicator_def\<close>)
      finally show ?thesis unfolding set_lebesgue_integral_def by (rule sym)
    qed
    have zero: "(LINT s:{0<..t}|interval_measure (\<lambda>_. 0). ?g s) = 0" for t :: real
    proof -
      let ?Z = "interval_measure (\<lambda>_::real. 0)"
      have "{0<..t} \<in> null_sets ?Z"
        by (simp add: null_sets_def emeasure_interval_measure_Ioc_eq continuous_const)
      note outside = AE_not_in[OF this]
      show ?thesis unfolding set_lebesgue_integral_def
      proof (rule integral_eq_zero_AE)
        show "AE s in ?Z. indicator {0<..t} s *\<^sub>R ?g s = 0"
          using outside by eventually_elim (simp add: indicator_def)
      qed
    qed
    have IU: "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T ?g (\<lambda>s. A s w))
      (\<lambda>t. LINT s:{0<..t}|?L. ?g s) sequentially"
      using capped_dyadic_stieltjes_sum_uniform_signed[where q="\<lambda>_. 0", OF T G K _ _ incr]
      by (simp add: mono_def zero continuous_const)
    have I: "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T ?g (\<lambda>s. A s w))
      (\<lambda>t. LINT s:{0<..t}|?N. ?g s) sequentially"
      by (rule uniform_limit_cong'[THEN iffD1, OF _ integral IU]) simp
    have mono: "mono_on {0..T} (\<lambda>s. A s w)"
    proof (rule mono_onI)
      fix s t assume s: "s \<in> {0..T}" and t: "t \<in> {0..T}" and st: "s \<le> t"
      show "A s w \<le> A t w" unfolding path[OF s, symmetric] path[OF t, symmetric]
        by (rule K.bracket_clock_mono[OF st])
    qed
    show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar X T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|?N. ?g s) sequentially"
      by (rule capped_dyadic_weighted_qvar_uniform_limit[where G=G and w=w and J=X, OF T G mono r Q I])
  qed
qed

end

subsection \<open>Capped left sums for the stochastic integral\<close>

lemma capped_dyadic_stieltjes_sum_left_samples:
  fixes n :: nat
  assumes T: "0 \<le> T" and t: "0 \<le> t"
  defines "p \<equiv> \<lambda>k::nat. T * real k / 2^n"
  shows "capped_dyadic_stieltjes_sum T g v n t =
    (\<Sum>k<2^n. g (p k) * (v (min t (p (Suc k))) - v (min t (p k))))"
proof -
  have mono: "mono p" unfolding p_def using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have eq: "g (min t (p k)) * (v (min t (p (Suc k))) - v (min t (p k))) =
    g (p k) * (v (min t (p (Suc k))) - v (min t (p k)))" for k
  proof (cases "t < p k")
    case True
    then have "t \<le> p (Suc k)" using monoD[OF mono, of k "Suc k"] by simp
    with True show ?thesis by (simp add: min.absorb1)
  next
    case False
    then show ?thesis by (simp add: min.absorb2)
  qed
  show ?thesis unfolding capped_dyadic_stieltjes_sum_def Let_def max.absorb2[OF t] p_def
    by (simp only: eq[unfolded p_def])
qed

context ito_horizon
begin

context
begin

private lemma ito_indexed_grid:
  assumes k: "k \<le> N" and inc: "\<And>j. j < N \<Longrightarrow> p j < p (Suc j)"
  shows "ito_partition (p k) (p N) (map p [Suc k..<Suc N])"
    and "(\<And>j. j < N \<Longrightarrow> R (p j) (p (Suc j))) \<Longrightarrow>
      ito_on_cells R (p k) (map p [Suc k..<Suc N])"
    and "ito_grid_sum X (p k) (map p [Suc k..<Suc N]) C t w =
      (\<Sum>j=k..<N. C (p (Suc j)) w * (X (min t (p (Suc j))) w - X (min t (p j)) w))"
  using k
proof (induction k rule: inc_induct)
  case base
  show "ito_partition (p N) (p N) (map p [Suc N..<Suc N])"
    and "(\<And>i. i < N \<Longrightarrow> R (p i) (p (Suc i))) \<Longrightarrow> ito_on_cells R (p N) (map p [Suc N..<Suc N])"
    and "ito_grid_sum X (p N) (map p [Suc N..<Suc N]) C t w =
      (\<Sum>i=N..<N. C (p (Suc i)) w * (X (min t (p (Suc i))) w - X (min t (p i)) w))"
    by simp_all
next
  case (step j)
  have list: "[Suc j..<Suc N] = Suc j # [Suc (Suc j)..<Suc N]"
    using step.hyps by (subst upt_rec) simp
  from step show "ito_partition (p j) (p N) (map p [Suc j..<Suc N])"
    and "(\<And>i. i < N \<Longrightarrow> R (p i) (p (Suc i))) \<Longrightarrow> ito_on_cells R (p j) (map p [Suc j..<Suc N])"
    and "ito_grid_sum X (p j) (map p [Suc j..<Suc N]) C t w =
      (\<Sum>i=j..<N. C (p (Suc i)) w * (X (min t (p (Suc i))) w - X (min t (p i)) w))"
    unfolding list by (simp_all add: sum.atLeast_Suc_lessThan inc)
qed

private lemma ito_indexed_step_cell:
  assumes k: "k \<le> j" and j: "j < N" and inc: "strict_mono p"
    and t: "t \<in> {p j<..p (Suc j)}"
  shows "ito_step (p k) (map p [Suc k..<Suc N]) C t w = C (p (Suc j)) w"
  using k
proof (induction k rule: inc_induct)
  case base
  have "ito_partition (p (Suc j)) (p N) (map p [Suc (Suc j)..<Suc N])"
    by (rule ito_indexed_grid(1)) (use j inc in \<open>auto intro: strict_monoD\<close>)
  from ito_step_outside[OF this, of t C w] t j show ?case
    by (subst upt_rec) simp
next
  case (step k)
  have "p (Suc k) \<le> p j" by (rule monoD[OF strict_mono_mono[OF inc]]) (use step.hyps in simp)
  with t j step show ?case by (subst upt_rec) auto
qed

private lemma ito_indexed_grid_cell_cover:
  fixes p :: "nat \<Rightarrow> real"
  assumes "k \<le> N" "p k < t" "t \<le> p N"
  obtains j where "k \<le> j" "j < N" "t \<in> {p j<..p (Suc j)}"
proof -
  have "\<exists>j\<in>{k..<N}. t \<in> {p j<..p (Suc j)}" using assms
  proof (induction k rule: inc_induct)
    case (step k)
    show ?case
    proof (cases "t \<le> p (Suc k)")
      case True
      with step.hyps step.prems show ?thesis by (intro bexI[of _ k]) simp_all
    next
      case False
      then have "p (Suc k) < t" by simp
      from step.IH[OF this step.prems(2)] show ?thesis
        by (auto intro: Suc_leD)
    qed
  qed simp
  then show thesis by (auto intro: that)
qed

private lemma bounded_adapted_dyadic_grid_approximation_pos:
  assumes pos: "0 < T" and G: "adapted_on {0..T} F G borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> K"
    and H: "case_prod P \<in> borel_measurable bracket_energy"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
  obtains bs C where
    "\<And>n. ito_energy_grid (bs n) (C n)"
    "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) (case_prod P)) \<longlonglongrightarrow> 0"
    "\<And>n t w. t \<in> {0..T} \<Longrightarrow> ito_grid_sum X 0 (bs n) (C n) t w =
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t"
proof -
  let ?N = "\<lambda>n::nat. (2^n::nat)"
  let ?p = "\<lambda>n::nat. \<lambda>j::nat. T * real j / 2^n"
  let ?h = "\<lambda>n::nat. T / 2^n"
  let ?bs = "\<lambda>n. map (?p n) [1..<Suc (?N n)]"
  let ?C = "\<lambda>n b. G (b - ?h n)"
  let ?G = "\<lambda>n. ito_grid_input (?bs n) (?C n)"
  have inc: "strict_mono (?p n)" for n
    by (intro strict_monoI divide_strict_right_mono mult_strict_left_mono) (use pos in simp_all)
  have inc_Suc: "?p n j < ?p n (Suc j)" for n j by (rule strict_monoD[OF inc]) simp
  have mesh: "?p n (Suc j) - ?p n j = ?h n" for n j
    by (simp add: diff_divide_distrib[symmetric] algebra_simps)
  have prev: "?p n (Suc j) - ?h n = ?p n j" for n j using mesh[of j n] by linarith
  have rng: "?p n j \<in> {0..T}" if "j \<le> ?N n" for n j
  proof -
    have "?p n j \<le> ?p n (?N n)" by (rule monoD[OF strict_mono_mono[OF inc] that])
    with pos show ?thesis by simp
  qed
  have part: "ito_partition 0 T (?bs n)" for n
    using ito_indexed_grid(1)[of 0 "?N n" "?p n"] inc_Suc[of _ n] by simp
  have past: "ito_past_measurable F 0 (?bs n) (?C n)" for n
  proof -
    have "?C n (?p n (Suc j)) \<in> borel_measurable (F (?p n j))" if "j < ?N n" for j
      unfolding prev by (rule adapted_onD[OF G], rule rng, rule less_imp_le[OF that])
    from ito_indexed_grid(2)[of 0 "?N n" "?p n" "\<lambda>s b. ?C n b \<in> borel_measurable (F s)", OF _ inc_Suc this]
    show ?thesis by simp
  qed
  have cb: "AE w in M. \<bar>?C n b w\<bar> \<le> K" if "b \<in> set (?bs n)" for n b
  proof -
    from that obtain i where i: "i \<in> set [1..<Suc (?N n)]" "b = ?p n i"
      by (auto simp only: set_map image_iff)
    have ii: "1 \<le> i" "i < Suc (?N n)" using i(1) by (simp_all only: set_upt atLeastLessThan_iff)
    obtain j where ij: "i = Suc j" using ii(1) by (metis not0_implies_Suc not_one_le_zero)
    have j: "j < ?N n" "b = ?p n (Suc j)" using ii(2) i(2) unfolding ij by simp_all
    show ?thesis unfolding j(2) prev using bound
      by eventually_elim (use rng[OF less_imp_le[OF j(1)]] in blast)
  qed
  have g: "ito_energy_grid (?bs n) (?C n)" for n
    unfolding ito_energy_grid_def using part past bounded_ito_finite_energy[OF order_refl part past cb] by blast
  note Gm[measurable] = ito_energy_grid_L2(1)[OF g, unfolded ito_L2_space_iff, THEN conjunct1]
  have cell: "\<exists>j<?N n. t \<in> {?p n j<..?p n (Suc j)} \<and> ?G n (t,w) = G (?p n j) w"
    if t: "t \<in> {0<..T}" for n t w
  proof -
    obtain j where j: "j < ?N n" "t \<in> {?p n j<..?p n (Suc j)}"
      by (rule ito_indexed_grid_cell_cover[of 0 "?N n" "?p n" t]) (use t in auto)
    have "?G n (t,w) = G (?p n j) w"
      using ito_indexed_step_cell[OF zero_le j(1) inc j(2), of "?C n" w, unfolded prev] by simp
    with j show ?thesis by blast
  qed
  have path: "(\<lambda>n. ?G n (t,w)) \<longlonglongrightarrow> P t w"
    if t: "t \<in> {0<..T}" and cont: "continuous_on {0..T} (\<lambda>u. G u w)" and eq: "P t w = G t w" for t w
  proof -
    obtain j where j: "j n < ?N n" "t \<in> {?p n (j n)<..?p n (Suc (j n))}"
      "?G n (t,w) = G (?p n (j n)) w" for n using cell[OF t, of _ w] by metis
    have h0: "?h \<longlonglongrightarrow> 0"
      using tendsto_mult[OF tendsto_const LIMSEQ_inverse_realpow_zero[of "2::real"], of T]
      by (simp add: divide_inverse)
    have "(\<lambda>n. ?p n (j n)) \<longlonglongrightarrow> t"
    proof (rule tendsto_sandwich[OF _ _ _ tendsto_const])
      show "\<forall>\<^sub>F n in sequentially. t - ?h n \<le> ?p n (j n)"
      proof (intro always_eventually allI)
        fix n
        have "t \<le> ?p n (Suc (j n))" using j(2)[of n] by simp
        with mesh[of "j n" n] show "t - ?h n \<le> ?p n (j n)" by linarith
      qed
      show "\<forall>\<^sub>F n in sequentially. ?p n (j n) \<le> t"
        by (intro always_eventually allI less_imp_le) (use j(2) in auto)
      show "(\<lambda>n. t - ?h n) \<longlonglongrightarrow> t" using tendsto_diff[OF tendsto_const h0, of t] by simp
    qed
    moreover have "\<forall>n. ?p n (j n) \<in> {0..T}" using rng[OF less_imp_le[OF j(1)]] by simp
    ultimately show ?thesis
      using cont[unfolded continuous_on_sequentially, rule_format, of t "\<lambda>n. ?p n (j n)"] t
      unfolding comp_def j(3) eq by auto
  qed
  have [measurable]: "case_prod P \<in> borel_measurable bracket_energy" by (rule H)
  have lim: "AE z in bracket_energy. (\<lambda>n. ?G n z) \<longlonglongrightarrow> case_prod P z"
  proof (rule bracket_energy_AE_from_samples)
    show "Measurable.pred bracket_energy (\<lambda>z. (\<lambda>n. ?G n z) \<longlonglongrightarrow> case_prod P z)"
      by (rule measurable_limit2[OF Gm H])
    show "AE w in M. \<forall>t\<in>{0<..T}. (\<lambda>n. ?G n (t,w)) \<longlonglongrightarrow> case_prod P (t,w)"
      using eq cont
    proof eventually_elim
      fix w assume eq: "\<forall>t\<in>{0..T}. P t w = G t w" and c: "continuous_on {0..T} (\<lambda>t. G t w)"
      show "\<forall>t\<in>{0<..T}. (\<lambda>n. ?G n (t,w)) \<longlonglongrightarrow> case_prod P (t,w)"
      proof
        fix t assume t: "t \<in> {0<..T}"
        have "P t w = G t w" using eq t by auto
        from path[OF t c this] show "(\<lambda>n. ?G n (t,w)) \<longlonglongrightarrow> case_prod P (t,w)"
          by (simp only: case_prod_conv)
      qed
    qed
  qed
  have bd: "AE z in bracket_energy. \<bar>?G n z\<bar> \<le> \<bar>K\<bar>" for n
  proof (rule bracket_energy_AE_from_samples)
    show "Measurable.pred bracket_energy (\<lambda>z. \<bar>?G n z\<bar> \<le> \<bar>K\<bar>)" by measurable
    show "AE w in M. \<forall>t\<in>{0<..T}. \<bar>?G n (t,w)\<bar> \<le> \<bar>K\<bar>"
      using bound
    proof eventually_elim
      fix w assume h: "\<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> K"
      show "\<forall>t\<in>{0<..T}. \<bar>?G n (t,w)\<bar> \<le> \<bar>K\<bar>"
      proof
        fix t assume "t \<in> {0<..T}"
        from cell[OF this, of n w] obtain j where "j < ?N n" and step: "?G n (t,w) = G (?p n j) w" by blast
        from h rng[of j n, OF less_imp_le[OF this(1)]] have "\<bar>G (?p n j) w\<bar> \<le> K" by blast
        then show "\<bar>?G n (t,w)\<bar> \<le> \<bar>K\<bar>" unfolding step by (rule order_trans[OF _ abs_ge_self])
      qed
    qed
  qed
  interpret E: finite_measure bracket_energy by (rule finite_bracket_energy)
  have const: "(\<lambda>_. \<bar>K\<bar>) \<in> space\<^sub>N (Lp_space (ennreal 2) bracket_energy)"
    by (simp add: ito_L2_space_iff)
  show thesis
  proof (rule that[OF g])
    from Lp_domination_limit(2)[where f="?G" and g="case_prod P", OF H Gm const lim bd]
    show "(\<lambda>n. ito_L2_dist bracket_energy (?G n) (case_prod P)) \<longlonglongrightarrow> 0"
      unfolding tendsto_in\<^sub>N_def ennreal_numeral .
    fix n t w assume t: "t \<in> {0..T}"
    then have t0: "0 \<le> t" by simp
    show "ito_grid_sum X 0 (?bs n) (?C n) t w =
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t"
      using ito_indexed_grid(3)[of 0 "?N n" "?p n" "?C n" t w, unfolded prev] inc_Suc[of _ n]
      by (simp add: atLeast0LessThan capped_dyadic_stieltjes_sum_left_samples[OF horizon_nonnegative t0])
  qed
qed

lemma bounded_adapted_dyadic_grid_approximation:
  assumes G: "adapted_on {0..T} F G borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> B"
    and P: "case_prod P \<in> ito_L2_space bracket_energy"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
  obtains bs C where
    "\<And>n. ito_energy_grid (bs n) (C n)"
    "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) (case_prod P)) \<longlonglongrightarrow> 0"
    "\<And>n t w. t \<in> {0..T} \<Longrightarrow> ito_grid_sum X 0 (bs n) (C n) t w =
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t"
proof (cases "T = 0")
  case True
  let ?C = "\<lambda>_ _. 0::real"
  have g: "ito_energy_grid [] ?C" using ito_energy_grid_zero by (simp add: True)
  have [measurable]: "case_prod P \<in> borel_measurable bracket_energy"
    using P by (simp add: ito_L2_space_iff)
  have [measurable]: "ito_grid_input [] ?C \<in> borel_measurable bracket_energy"
    using ito_energy_grid_L2(1)[OF g] by (simp only: ito_L2_space_iff)
  have eq0: "AE z in bracket_energy. ito_grid_input [] ?C z = case_prod P z"
    by (rule bracket_energy_AE_from_samples) (measurable, simp add: True)
  have "ito_L2_dist bracket_energy (ito_grid_input [] ?C) (case_prod P) = 0"
    by (rule ito_L2_dist_zero_iff[OF ito_energy_grid_L2(1)[OF g] P, THEN iffD2, OF eq0])
  then show thesis by (intro that[of "\<lambda>_. []" "\<lambda>_. ?C"] g) (simp_all add: True)
next
  case False
  have "0 < T" using False horizon_nonnegative by simp
  moreover have "case_prod P \<in> borel_measurable bracket_energy" using P by (simp add: ito_L2_space_iff)
  ultimately show thesis by (rule bounded_adapted_dyadic_grid_approximation_pos[OF _ G cont bound _ eq]) (blast intro: that)
qed

private lemma bounded_dyadic_integral_of_predictable_version:
  assumes G: "adapted_on {0..T} F G borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and B: "0 \<le> B" and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> B"
    and P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
  obtains I D where
    "case_prod P \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    "\<And>n. D n \<in> ito_L2_space M"
    "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
    "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
proof -
  have Hm [measurable]: "case_prod P \<in> borel_measurable bracket_energy"
    by (rule predictable_bracket_energy_square(1)[OF P])
  have Hb: "AE z in bracket_energy. \<bar>case_prod P z\<bar> \<le> B"
  proof (rule bracket_energy_AE_from_samples)
    show "Measurable.pred bracket_energy (\<lambda>z. \<bar>case_prod P z\<bar> \<le> B)" by measurable
    show "AE w in M. \<forall>t\<in>{0<..T}. \<bar>case_prod P (t,w)\<bar> \<le> B"
      using eq bound by eventually_elim auto
  qed
  interpret E: finite_measure bracket_energy by (rule finite_bracket_energy)
  have H: "case_prod P \<in> ito_L2_space bracket_energy"
    unfolding ito_L2_space_iff
  proof (rule conjI[OF Hm], rule Bochner_Integration.integrable_bound[where f="\<lambda>_. B^2"])
    show "integrable bracket_energy (\<lambda>_. B^2)" by simp
    show "(\<lambda>z. (case_prod P z)^2) \<in> borel_measurable bracket_energy" by measurable
    show "AE z in bracket_energy. norm ((case_prod P z)^2) \<le> norm (B^2)"
      using Hb by eventually_elim (simp add: sq_mono_abs B)
  qed
  obtain I where I: "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "progressive_process M F 0 I" "adapted F I borel"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    by (rule ito_integral_process_progressive_exists[OF H]) blast
  obtain bs C where g: "\<And>n. ito_energy_grid (bs n) (C n)" and conv:
    "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) (case_prod P)) \<longlonglongrightarrow> 0"
    and grid_eq: "\<And>n t w. t \<in> {0..T} \<Longrightarrow> ito_grid_sum X 0 (bs n) (C n) t w =
      capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t"
    by (rule bounded_adapted_dyadic_grid_approximation[OF G cont bound H eq]) blast
  let ?G = "\<lambda>n. ito_grid_input (bs n) (C n)"
  let ?J = "\<lambda>n. ito_grid_sum X 0 (bs n) (C n)"
  have D: "\<exists>D. D \<in> ito_L2_space M \<and> (AE w in M. \<forall>t\<in>{0..T}. \<bar>?J n t w - I t w\<bar> \<le> D w) \<and>
    expectation (\<lambda>w. (D w)^2) \<le> 4 * (ito_L2_dist bracket_energy (?G n) (case_prod P))^2" for n
  proof -
    note J = ito_grid_sum_process[OF g[of n]]
    interpret J: martingale M F 0 "?J n" by (rule J(3))
    have a: "adapted F (?J n) borel"
      by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF J.adapted_process_axioms])
    have rep: "?J n t \<in> ito_integral_at (?G n) t" if "t \<in> {0..T}" for t
      by (rule ito_grid_sum_fixed_time_class[OF _ _ g]) (use that in auto)
    have c: "AE w in M. continuous_on {0..T} (\<lambda>t. ?J n t w)"
      "AE w in M. continuous_on {0..T} (\<lambda>t. I t w)"
      using J(5) I(5) by (eventually_elim; auto intro: continuous_on_subset)+
    obtain R where R: "R \<in> ito_L2_space M"
      "AE w in M. \<forall>t\<in>{0..T}. \<bar>?J n t w - I t w\<bar> \<le> R w"
      "expectation (\<lambda>w. (R w)^2) \<le> 4 * (ito_L2_dist bracket_energy (?G n) (case_prod P))^2"
      by (rule ito_integral_process_maximal_distance[OF ito_energy_grid_L2(1)[OF g] H a I(4) J(2) I(2) rep I(6) c])
        (assumption | rule that)+
    show ?thesis by (intro exI[of _ R] conjI R)
  qed
  obtain D where props: "\<forall>n. D n \<in> ito_L2_space M \<and>
    (AE w in M. \<forall>t\<in>{0..T}. \<bar>?J n t w - I t w\<bar> \<le> D n w) \<and>
    expectation (\<lambda>w. (D n w)^2) \<le> 4 * (ito_L2_dist bracket_energy (?G n) (case_prod P))^2"
    by (rule exE[OF choice[OF allI[OF D]]], rule that, assumption)
  note D = props[rule_format, THEN conjunct1] props[rule_format, THEN conjunct2, THEN conjunct1]
    props[rule_format, THEN conjunct2, THEN conjunct2]
  show thesis
  proof (rule that[OF H I(3,1,2,5,6) D(1)])
    show "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
      using D(2) by (simp add: AE_all_countable flip: grid_eq)
    have lim: "(\<lambda>n. 4 * (ito_L2_dist bracket_energy (?G n) (case_prod P))^2) \<longlonglongrightarrow> 0"
      using tendsto_mult[OF tendsto_const tendsto_power[OF conv, of 2], of 4] by simp
    show "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
      by (rule tendsto_sandwich[OF _ _ tendsto_const lim])
        (intro always_eventually allI integral_nonneg D(3); simp)+
  qed
qed

text \<open>The left-sum syntax shared with the Taylor telescope needs no
  bounded variation of the integrator. The errors dominate simultaneously
  on the compact, and the full sequence of errors goes to zero in L2.\<close>
lemma bounded_adapted_capped_dyadic_integral:
  assumes G: "adapted_on {0..T} F G borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and B: "0 \<le> B" and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> B"
  obtains P I D where
    "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
    "case_prod P \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    "\<And>n. D n \<in> ito_L2_space M"
    "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
    "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
proof -
  let ?G = "\<lambda>t. G (min t T)"
  have rng: "min t T \<in> {0..T}" if "0 \<le> t" for t using that horizon_nonnegative by simp
  have a: "adapted F ?G borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then have "min t T \<in> {0..T}" by (simp add: horizon_nonnegative)
    show "?G t \<in> borel_measurable (F t)"
      by (rule measurable_F_mono[OF min.cobounded1 adapted_onD[OF G \<open>min t T \<in> {0..T}\<close>]])
  qed
  have c: "AE w in M. continuous_on {0..} (\<lambda>t. ?G t w)"
    using cont
  proof eventually_elim
    fix w assume "continuous_on {0..T} (\<lambda>t. G t w)"
    then show "continuous_on {0..} (\<lambda>t. ?G t w)"
      by (rule continuous_on_compose2) (intro continuous_intros, auto intro: rng)
  qed
  obtain P where P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>t\<ge>0. P t w = ?G t w"
    by (rule AE_continuous_adapted_predictable_version[OF a c]) blast
  have eqT: "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
    using eq by eventually_elim (auto simp: min.absorb1)
  show thesis by (rule bounded_dyadic_integral_of_predictable_version[OF G cont B bound P eqT])
    (rule that[OF P eqT], assumption | rule refl)+
qed

text \<open>Extract on an arbitrary already chosen subsequence; in particular
  an unweighted quadratic-variation subsequence can be retained as a refinement.\<close>
lemma capped_dyadic_integral_uniform_AE_subsequence:
  fixes r :: "nat \<Rightarrow> nat"
  assumes r: "strict_mono r" and D: "\<And>n. D n \<in> ito_L2_space M"
    and err: "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
    and lim: "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
  obtains q where "strict_mono q"
    "AE w in M. uniform_limit {0..T}
      (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) (r (q j))) (\<lambda>t. I t w) sequentially"
proof -
  have z: "(0 :: 'a \<Rightarrow> real) \<in> ito_L2_space M" by simp
  have sq: "(ito_L2_dist M (D n) 0)^2 = expectation (\<lambda>w. (D n w)^2)" for n
    unfolding ito_L2_dist_sq[OF D z] by (simp add: zero_fun_def)
  have n0: "(\<lambda>n. ito_L2_dist M (D n) 0) \<longlonglongrightarrow> 0"
    using tendsto_real_sqrt[OF lim] unfolding sq[symmetric] by simp
  have conv: "tendsto_in\<^sub>N (Lp_space 2 M) (\<lambda>j. D (r j)) 0"
    using LIMSEQ_subseq_LIMSEQ[OF n0 r] by (simp add: tendsto_in\<^sub>N_def comp_def)
  obtain q where q: "strict_mono q" and ae: "AE w in M. (\<lambda>j. D (r (q j)) w) \<longlonglongrightarrow> 0"
    using Lp_tendsto_AE_subseq[of 2 M, unfolded ennreal_numeral, OF _ conv D z] by (auto simp: zero_fun_def)
  show thesis
  proof (rule that[OF q])
    from ae err show "AE w in M. uniform_limit {0..T}
      (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) (r (q j))) (\<lambda>t. I t w) sequentially"
    proof eventually_elim
      fix w assume d: "(\<lambda>j. D (r (q j)) w) \<longlonglongrightarrow> 0" and err: "\<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
      show "uniform_limit {0..T}
        (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) (r (q j))) (\<lambda>t. I t w) sequentially"
      proof (rule uniform_limitI)
        fix e :: real assume "0 < e"
        from order_tendstoD(2)[OF d this] show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          dist (capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) (r (q j)) t) (I t w) < e"
          by eventually_elim (use err in \<open>auto simp: dist_real_def intro: le_less_trans\<close>)
      qed
    qed
  qed
qed

lemma capped_dyadic_integral_qvar_uniform_AE_subsequence:
  assumes D: "\<And>n. D n \<in> ito_L2_space M"
    and err: "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
    and lim: "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
  obtains r where "strict_mono r"
    "AE w in M. uniform_limit {0..T}
      (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) (r j)) (\<lambda>t. I t w) sequentially \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
proof -
  obtain r where r: "strict_mono r" and Q: "AE w in M. uniform_limit {0..T}
    (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
    by (rule capped_dyadic_qvar_uniform_AE_subsequence[OF horizon_nonnegative]) blast
  obtain q where q: "strict_mono q" and U: "AE w in M. uniform_limit {0..T}
    (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) (r (q j))) (\<lambda>t. I t w) sequentially"
    by (rule capped_dyadic_integral_uniform_AE_subsequence[OF r D err lim]) blast
  have "strict_mono (r \<circ> q)" using r q unfolding comp_def strict_mono_def by blast
  then show thesis
  proof (rule that)
    from U Q show "AE w in M. uniform_limit {0..T}
      (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. X s w) ((r \<circ> q) j)) (\<lambda>t. I t w) sequentially \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T ((r \<circ> q) j) t w) (\<lambda>t. A t w) sequentially"
      unfolding comp_def by eventually_elim (intro conjI, assumption, rule uniform_limitI,
        rule eventually_subseq[OF q], rule uniform_limitD, assumption, assumption)
  qed
qed

subsection \<open>The square identity for bounded drivers\<close>

text \<open>The progressive process is the existing L2 integral of a predictable
  version of the driver, not a new definition by compensation. The identity
  holds on one full event on the entire deterministic horizon.\<close>
lemma bounded_driver_square_formula:
  assumes K: "0 \<le> K" and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>X t w\<bar> \<le> K"
  obtains P I where
    "predictable_process M F 0 P"
    "AE w in M. \<forall>t\<ge>0. P t w = X t w"
    "case_prod P \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    "AE w in M. \<forall>t\<in>{0..T}. (X t w)^2 - (X 0 w)^2 = 2 * I t w + A t w"
proof -
  interpret X: martingale M F 0 X by (rule X_martingale)
  have Xa: "adapted F X borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF X.adapted_process_axioms])
  obtain P where P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>t\<ge>0. P t w = X t w"
    by (rule AE_continuous_adapted_predictable_version[OF Xa X_continuous]) blast
  have Xc: "AE w in M. continuous_on {0..T} (\<lambda>t. X t w)"
    using X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have XaT: "adapted_on {0..T} F X borel" using Xa unfolding adapted_def adapted_on_def by auto
  have eqT: "AE w in M. \<forall>t\<in>{0..T}. P t w = X t w" using eq by eventually_elim auto
  obtain I D where I: "case_prod P \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    and D: "\<And>n. D n \<in> ito_L2_space M"
    "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. X s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
    "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
    by (rule bounded_dyadic_integral_of_predictable_version[OF XaT Xc K bound P eqT]) blast
  obtain r where U: "AE w in M. uniform_limit {0..T}
      (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. X s w) (\<lambda>s. X s w) (r j)) (\<lambda>t. I t w) sequentially \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
    by (rule capped_dyadic_integral_qvar_uniform_AE_subsequence[OF D]) blast
  show thesis
  proof (rule that[OF P eq I])
    from U show "AE w in M. \<forall>t\<in>{0..T}. (X t w)^2 - (X 0 w)^2 = 2 * I t w + A t w"
    proof eventually_elim
      fix w assume U: "uniform_limit {0..T}
        (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. X s w) (\<lambda>s. X s w) (r j)) (\<lambda>t. I t w) sequentially \<and>
        uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r j) t w) (\<lambda>t. A t w) sequentially"
      show "\<forall>t\<in>{0..T}. (X t w)^2 - (X 0 w)^2 = 2 * I t w + A t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have t0: "0 \<le> t" and tT: "t \<le> T" using t by auto
        let ?S = "\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. X s w) (\<lambda>s. X s w) (r j) t"
        let ?Q = "\<lambda>j. capped_dyadic_qvar X T (r j) t w"
        have eq: "2 * ?S j + ?Q j = (X t w)^2 - (X 0 w)^2" for j
          using capped_dyadic_square_telescope[OF horizon_nonnegative t0, of X w "r j"]
          by (simp add: min.absorb1[OF tT] capped_dyadic_stieltjes_sum_left_samples[OF horizon_nonnegative t0])
        have S: "?S \<longlonglongrightarrow> I t w" and Q: "?Q \<longlonglongrightarrow> A t w"
          using tendsto_uniform_limitI[OF U[THEN conjunct1] t] tendsto_uniform_limitI[OF U[THEN conjunct2] t] by auto
        have "(\<lambda>j. 2 * ?S j + ?Q j) \<longlonglongrightarrow> 2 * I t w + A t w"
          by (intro tendsto_add tendsto_mult tendsto_const S Q)
        then show "(X t w)^2 - (X 0 w)^2 = 2 * I t w + A t w"
          unfolding eq by (rule LIMSEQ_unique[OF tendsto_const])
      qed
    qed
  qed
qed

end


end

subsection \<open>The bracket of an integral\<close>

context filtered_probability_space
begin

lemma predictable_rational_past_sup:
  fixes Q :: "real set" and k :: "real \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes count: "countable Q" and past: "\<And>q. q \<in> Q \<Longrightarrow> 0 \<le> q \<and> k q \<in> borel_measurable (F q)"
  shows "predictable_process M F 0 (\<lambda>t w. enn2real (SUP q\<in>Q. if q < t then k q w else 0))"
proof -
  have slice: "(\<lambda>z. if q < fst z then k q (snd z) else 0) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    if q: "q \<in> Q" for q
  proof (rule borel_measurableI_greater)
    fix a :: ennreal
    let ?B = "{w \<in> space M. a < k q w}"
    have q0: "0 \<le> q" and km: "k q \<in> borel_measurable (F q)" using past[OF q] by auto
    have B: "?B \<in> sets (F q)" unfolding space_F[symmetric, of q] by (intro borel_measurable_less borel_measurable_const km)
    have rect: "{q<..q + real (Suc n)} \<times> ?B \<in> sets afp.\<Sigma>\<^sub>P" for n
      unfolding afp_predictable_sigma_sets
      by (intro sigma_sets.Basic UnI1 CollectI exI[of _ "?B"] exI[of _ q] exI[of _ "q + real (Suc n)"])
        (simp add: q0 B)
    have cover: "\<exists>n::nat. t \<le> q + real (Suc n)" for t
    proof -
      obtain n :: nat where "t - q < real n" using reals_Archimedean2 by blast
      then show ?thesis by (intro exI[of _ n]) simp
    qed
    have ray: "{q<..} \<times> ?B = (\<Union>n::nat. {q<..q + real (Suc n)} \<times> ?B)" using cover by auto
    have cut: "{z \<in> space afp.\<Sigma>\<^sub>P. a < (if q < fst z then k q (snd z) else 0)} = {q<..} \<times> ?B"
      using q0 by auto
    show "{z \<in> space afp.\<Sigma>\<^sub>P. a < (if q < fst z then k q (snd z) else 0)} \<in> sets afp.\<Sigma>\<^sub>P"
      unfolding cut ray by (intro sets.countable_UN) (auto intro: rect[simplified])
  qed
  show ?thesis
    by (unfold_locales, simp only: case_prod_unfold,
      intro borel_measurable_enn2real borel_measurable_SUP count slice)
qed

lemma ito_stopping_time_two_values:
  assumes s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
  shows "ito_stopping_time M F (\<lambda>w. if w \<in> E then ennreal t else ennreal s)"
proof (unfold ito_stopping_time_def, intro allI impI)
  fix r :: real assume r: "0 \<le> r"
  let ?D = "{w \<in> space M. (if w \<in> E then ennreal t else ennreal s) \<le> ennreal r}"
  have t: "0 \<le> t" using s st by simp
  have "?D = (if r < s then {} else if r < t then space M - E else space M)"
    using st by (auto simp: ennreal_le_iff r s t)
  moreover have "space M - E \<in> sets (F r)" if "s \<le> r"
    using subsetD[OF sets_F_mono[OF that] E] by (simp add: space_F[symmetric, of r])
  ultimately show "?D \<in> sets (F r)" by (auto simp: space_F[symmetric, of r])
qed

end

lemma continuous_increasing_rat_sup:
  fixes f :: "real \<Rightarrow> real"
  assumes u: "0 \<le> u" and zero: "f 0 = 0" and cont: "continuous_on {0..u} f"
    and mono: "mono_on {0..u} f"
  shows "(SUP q\<in>\<rat> \<inter> {0..<u}. ennreal (f q)) = ennreal (f u)"
proof (rule antisym)
  let ?S = "SUP q\<in>\<rat> \<inter> {0..<u}. ennreal (f q)"
  show upper: "?S \<le> ennreal (f u)"
    by (intro SUP_least ennreal_leI mono_onD[OF mono]) (use u in auto)
  show "ennreal (f u) \<le> ?S"
  proof (rule ccontr)
    assume "\<not> ennreal (f u) \<le> ?S"
    then have lt: "?S < ennreal (f u)" by simp
    have fin: "?S < top" by (rule less_le_trans[OF lt top_greatest])
    have pos: "0 < u" using lt u zero by (cases "u = 0") simp_all
    have "ennreal (enn2real ?S) < ennreal (f u)" using lt by (simp only: ennreal_enn2real[OF fin])
    then have gap: "0 < f u - enn2real ?S" by (simp only: ennreal_less_iff[OF enn2real_nonneg] diff_gt_0_iff_gt)
    obtain d where d: "0 < d" and near: "\<And>q. q \<in> {0..u} \<Longrightarrow> dist q u \<le> d \<Longrightarrow>
      dist (f q) (f u) < f u - enn2real ?S"
      by (rule continuous_onE[OF cont _ gap]) (use u in auto)
    have "max 0 (u-d) < u" using d pos by simp
    then obtain q where q: "q \<in> \<rat>" "max 0 (u-d) < q" "q < u" using Rats_dense_in_real by blast
    have "dist (f q) (f u) < f u - enn2real ?S" by (intro near) (use q in \<open>auto simp: dist_real_def\<close>)
    then have "enn2real ?S < f q" by (simp add: dist_real_def)
    then have "ennreal (enn2real ?S) < ennreal (f q)" by (simp only: ennreal_less_iff[OF enn2real_nonneg])
    then have "?S < ennreal (f q)" by (simp only: ennreal_enn2real[OF fin])
    moreover have "ennreal (f q) \<le> ?S" by (rule SUP_upper) (use q in auto)
    ultimately show False by simp
  qed
qed

lemma ennreal_SUP_past:
  fixes k f :: "real \<Rightarrow> ennreal"
  assumes index: "\<And>q. q \<in> Q \<and> q < t \<longleftrightarrow> q \<in> R"
    and agreement: "\<And>q. q \<in> R \<Longrightarrow> k q = f q"
  shows "(SUP q\<in>Q. if q < t then k q else 0) = (SUP q\<in>R. f q)"
proof (rule antisym; rule SUP_least)
  fix q assume q: "q \<in> Q"
  show "(if q < t then k q else 0) \<le> (SUP q\<in>R. f q)"
    using q index[of q] by (cases "q < t") (auto simp: agreement intro: SUP_upper)
next
  fix q assume q: "q \<in> R"
  moreover have "(if q < t then k q else 0) \<le> (SUP q\<in>Q. if q < t then k q else 0)"
    by (intro SUP_upper) (use index[of q] q in blast)
  ultimately show "f q \<le> (SUP q\<in>Q. if q < t then k q else 0)" using index[of q] by (simp add: agreement)
qed

context ito_horizon
begin

lemma path_energy_terminal_moment:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
  shows "integrable M (\<lambda>w. enn2real (bracket.ito_path_energy H T w))"
    "AE w in M. bracket.ito_path_energy H T w < top"
    "expectation (\<lambda>w. enn2real (bracket.ito_path_energy H T w)) =
      integral\<^sup>L bracket_energy (\<lambda>z. (case_prod H z)^2)"
proof -
  let ?p = "bracket.ito_path_energy H T"
  let ?f = "\<lambda>z. (case_prod H z)^2"
  have sq: "integrable bracket_energy ?f" using L2 unfolding ito_L2_space_iff by blast
  have mix: "(\<integral>\<^sup>+z. ennreal (?f z) \<partial>bracket_energy) = integral\<^sup>N M ?p"
    by (rule predictable_bracket_energy_square(2)[OF H])
  have pm [measurable]: "?p \<in> borel_measurable M"
  proof -
    have m: "(\<lambda>z. ennreal (?f z)) \<in> borel_measurable bracket_energy"
      using predictable_bracket_energy_square(1)[OF H] by measurable
    have eq: "(\<integral>\<^sup>+s. ennreal ((H s w)^2) \<partial>horizon_kernel w) = ?p w" for w
      unfolding bracket.ito_path_energy_def
      by (subst nn_integral_restrict_space) (simp, rule nn_integral_cong_AE,
        use prefix.AE_bracket_kernel_horizon in \<open>eventually_elim; simp add: indicator_def\<close>)
    from measurable_bracket_path_integral[OF m] show ?thesis by (simp only: case_prod_conv eq)
  qed
  have bound: "integral\<^sup>N M ?p < top" using sq by (simp add: integrable_iff_bounded mix)
  show fin: "AE w in M. ?p w < top" using nn_integral_PInf_AE[OF pm] bound by (simp add: less_top)
  have eq: "(\<integral>\<^sup>+w. ennreal (enn2real (?p w)) \<partial>M) = integral\<^sup>N M ?p"
    by (rule nn_integral_cong_AE) (use fin in \<open>eventually_elim; simp add: less_top\<close>)
  show "integrable M (\<lambda>w. enn2real (?p w))" using bound
    by (simp add: integrable_iff_bounded eq real_norm_def)
  show "expectation (\<lambda>w. enn2real (?p w)) = integral\<^sup>L bracket_energy ?f"
    by (subst (1 2) integral_eq_nn_integral) (auto simp: eq mix intro: borel_measurable_integrable[OF sq])
qed

lemma finite_path_energy_predictable_clock:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
  obtains K where "predictable_process M F 0 K" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (K t)"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
proof -
  let ?Q = "\<rat> \<inter> {0..<T} :: real set"
  have "\<forall>q\<in>?Q. \<exists>u. u \<in> borel_measurable (F q) \<and> (AE w in M. u w = bracket.ito_path_energy H q w)"
    by (intro ballI, fold Bex_def, rule bracket.path_energy_past_version[OF H]) simp
  from bchoice[OF this] obtain k where k:
    "\<forall>q\<in>?Q. k q \<in> borel_measurable (F q) \<and> (AE w in M. k q w = bracket.ito_path_energy H q w)" ..
  have count: "countable ?Q" by (intro countable_subset[OF _ countable_rat]) auto
  let ?K = "\<lambda>t w. enn2real (SUP q\<in>?Q. if q < t then k q w else 0)"
  have P: "predictable_process M F 0 ?K" by (intro predictable_rational_past_sup[OF count]) (use k in auto)
  interpret K: predictable_process M F 0 ?K by (rule P)
  have zero: "?K 0 = 0" by (simp add: zero_fun_def SUP_constant)
  have freeze: "?K t = ?K T" if "T \<le> t" for t
    by (rule ext, intro arg_cong[where f=enn2real] SUP_cong) (use that in auto)
  have eq: "AE w in M. \<forall>q\<in>?Q. k q w = bracket.ito_path_energy H q w"
    by (rule AE_ball_countable') (use count k in auto)
  have reg: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      ?K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    using eq path_energy_terminal_moment(2)[OF H L2] AE_space
  proof eventually_elim
    fix w assume eq: "\<forall>q\<in>?Q. k q w = bracket.ito_path_energy H q w"
      and fin: "bracket.ito_path_energy H T w < top" and w: "w \<in> space M"
    note r = bracket.path_energy_prefix_regular[OF H horizon_nonnegative w fin]
    let ?f = "\<lambda>t. enn2real (bracket.ito_path_energy H t w)"
    show "\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      ?K t w = ?f (min t T)"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      let ?u = "min t T"
      have u: "?u \<in> {0..T}" using t horizon_nonnegative by simp
      have "(SUP q\<in>?Q. if q < t then k q w else 0) = (SUP q\<in>\<rat> \<inter> {0..<?u}. ennreal (?f q))"
        by (rule ennreal_SUP_past) (auto simp: eq r(1))
      also have "\<dots> = ennreal (?f ?u)"
        by (intro continuous_increasing_rat_sup continuous_on_subset[OF r(3)] mono_onI r(2)) (use u in auto)
      finally show "bracket.ito_path_energy H ?u w < top \<and> ?K t w = ?f ?u" using r(1)[OF u] by simp
    qed
  qed
  have int: "integrable M (?K t)" if t: "0 \<le> t" for t
  proof (rule Bochner_Integration.integrable_bound[OF path_energy_terminal_moment(1)[OF H L2]
        measurable_F_imp_M[OF K.adapted[OF t]]])
    show "AE w in M. norm (?K t w) \<le> norm (enn2real (bracket.ito_path_energy H T w))"
      using reg AE_space
    proof eventually_elim
      fix w assume a: "\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
        ?K t w = enn2real (bracket.ito_path_energy H (min t T) w)" and w: "w \<in> space M"
      have fin: "bracket.ito_path_energy H T w < top" using a horizon_nonnegative by fastforce
      show "norm (?K t w) \<le> norm (enn2real (bracket.ito_path_energy H T w))"
        using a[rule_format, OF t, THEN conjunct2]
        by (simp add: abs_of_nonneg, intro bracket.path_energy_prefix_regular(2)[OF H horizon_nonnegative w fin])
          (use t horizon_nonnegative in auto)
    qed
  qed
  show thesis by (rule that[OF P zero freeze int reg])
qed

text \<open>To obtain the conditional identity, test the terminal isometry against
  the driver stopped at a past-event-dependent time. The deterministic-time
  terminal isometry alone does not prove the compensated martingale property.\<close>
lemma ito_integral_process_bracket:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
  obtains K where "ito_driver M F J K" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
proof -
  obtain K where K: "predictable_process M F 0 K" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (K t)"
    and eq: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule finite_path_energy_predictable_clock[OF H L2]) blast
  interpret J: progressive_process M F 0 J by (rule J(1))
  interpret K: predictable_process M F 0 K by (rule K(1))
  have Ja: "adapted F J borel" and Ka: "adapted F K borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule J.adapted_process_axioms K.adapted_process_axioms)+
  have jm: "martingale M F 0 J"
    by (rule ito_integral_process_martingale(1)[OF L2 Ja]) (rule J(2), assumption, rule J(3), assumption)
  have jsq: "integrable M (\<lambda>w. (J t w)^2)" if "0 \<le> t" for t
  proof -
    have "J t \<in> ito_L2_space M" by (rule ito_integral_process_martingale(2)[OF L2 Ja])
        (rule J(2), assumption, rule J(3), assumption, rule that)
    then show ?thesis unfolding ito_L2_space_iff by blast
  qed
  have Kpath: "AE w in M. K 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. K t w) \<and>
    (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> K s w \<le> K t w)"
    using eq AE_space
  proof eventually_elim
    fix w assume eq: "\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)" and w: "w \<in> space M"
    have min: "min t T \<in> {0..T}" if "0 \<le> t" for t using that horizon_nonnegative by simp
    have Keq: "K t w = enn2real (bracket.ito_path_energy H (min t T) w)" if "0 \<le> t" for t using eq that by blast
    have fin: "bracket.ito_path_energy H T w < top" using eq horizon_nonnegative by fastforce
    note r = bracket.path_energy_prefix_regular[OF H horizon_nonnegative w fin]
    let ?p = "\<lambda>t. enn2real (bracket.ito_path_energy H t w)"
    have cont: "continuous_on {0..} (\<lambda>t::real. min t T)" by (intro continuous_intros)
    have "continuous_on ((\<lambda>t. min t T) ` {0..}) ?p"
      by (rule continuous_on_subset[OF r(3)], rule image_subsetI) (simp only: atLeast_iff min)
    then have c: "continuous_on {0..} (\<lambda>t. ?p (min t T))"
      using continuous_on_compose[OF cont] by (simp add: comp_def)
    have m: "K s w \<le> K t w" if "0 \<le> s" "s \<le> t" for s t
      unfolding Keq[OF that(1)] Keq[OF order_trans[OF that]]
      by (rule r(2)[OF min[OF that(1)] min[OF order_trans[OF that]] min.mono[OF that(2) order_refl]])
    have "continuous_on {0..} (\<lambda>t. K t w)"
      by (subst continuous_on_cong[OF refl, where g="\<lambda>t. ?p (min t T)"]) (simp_all only: atLeast_iff Keq c)
    with K(2) show "K 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. K t w) \<and>
        (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> K s w \<le> K t w)"
      by (simp add: m zero_fun_def)
  qed
  let ?C = "\<lambda>t w. (J t w)^2 - K t w"
  have Ci: "integrable M (?C t)" if "0 \<le> t" for t
    using jsq[OF that] K(4)[OF that] by simp
  have Cf: "?C t = ?C T" if "T \<le> t" for t by (simp add: J(2)[OF that] K(3)[OF that])
  have stopped: "expectation (\<lambda>w. ?C (ito_stop \<tau> T w) w) = 0" if stop: "ito_stopping_time M F \<tau>" for \<tau>
  proof -
    obtain U B where S: "ito_driver M F U B" and ab:
      "AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop \<tau> t w) w \<and> B t w = A (ito_stop \<tau> t w) w"
      by (rule ito_stopped_driver[OF stop]) blast
    interpret S: ito_horizon M F U B T
      by (intro ito_horizon.intro[OF S] ito_horizon_axioms.intro horizon_nonnegative)
    have b: "AE w in M. \<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w" using ab by eventually_elim blast
    have h: "case_prod H \<in> ito_L2_space S.bracket_energy" by (rule stopped_bracket_energy_L2[OF stop S b L2])
    obtain Z where Z: "adapted F Z borel" "\<And>t. T \<le> t \<Longrightarrow> Z t = Z T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> S.ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..} (\<lambda>t. Z t w)"
      by (rule S.ito_integral_process_progressive_exists[OF h]) blast
    have zc: "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
      using Z(4) by eventually_elim (auto intro: continuous_on_subset)
    have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
      using J(4) by eventually_elim (auto intro: continuous_on_subset)
    have all: "AE w in M. \<forall>t\<in>{0..T}. Z t w = J (ito_stop \<tau> t w) w"
      by (rule ito_integral_process_stopped[OF stop S ab L2 h])
        (rule J(1), rule J(2), assumption, rule J(3), assumption, rule jc,
          rule Z(1), rule Z(2), assumption, rule Z(3), assumption, rule zc)
    have ae: "AE w in M. Z T w = J (ito_stop \<tau> T w) w"
      using all by eventually_elim (simp add: horizon_nonnegative)
    have TT: "T \<in> {0..T}" using horizon_nonnegative by simp
    note moment = S.ito_terminal_integral_second_moment[OF h Z(3)[OF TT]]
    let ?p = "\<lambda>w. enn2real (S.bracket.ito_path_energy H T w)"
    have path: "AE w in M. ?p w = K (ito_stop \<tau> T w) w"
      using b eq bracket_good_properties[THEN conjunct2, THEN conjunct1] S.bracket_good_properties[THEN conjunct2, THEN conjunct1]
    proof eventually_elim
      fix w assume b: "\<forall>t\<ge>0. B t w = A (ito_stop \<tau> t w) w"
        and eq: "\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
          K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
        and w: "w \<in> bracket_good" "w \<in> S.bracket_good"
      have e: "S.bracket.ito_path_energy H T w = bracket.ito_path_energy H (ito_stop \<tau> T w) w"
        by (rule prefix.stopped_path_energy[OF S.bracket.ito_bracket_axioms w b[rule_format]])
      show "?p w = K (ito_stop \<tau> T w) w"
        using eq[rule_format, of "ito_stop \<tau> T w", OF ito_stop_nonneg] by (simp add: e min.absorb1[OF ito_stop_le[OF horizon_nonnegative]])
    qed
    have [measurable]: "(\<lambda>w. J (ito_stop \<tau> T w) w) \<in> borel_measurable M"
      by (rule measurable_F_imp_M[OF adaptedD[OF progressive_ito_stop_adapted[OF stop J(1)] horizon_nonnegative]])
    have [measurable]: "(\<lambda>w. K (ito_stop \<tau> T w) w) \<in> borel_measurable M"
      by (rule measurable_F_imp_M[OF adaptedD[OF predictable_ito_stop_adapted[OF stop K(1)] horizon_nonnegative]])
    note energy = S.path_energy_terminal_moment[OF H h]
    note [measurable] = borel_measurable_integrable[OF moment(1)] borel_measurable_integrable[OF energy(1)]
    have same: "AE w in M. ?C (ito_stop \<tau> T w) w = (Z T w)^2 - ?p w"
      using ae path by eventually_elim simp
    have "expectation (\<lambda>w. ?C (ito_stop \<tau> T w) w) = expectation (\<lambda>w. (Z T w)^2 - ?p w)"
      by (rule integral_cong_AE[OF _ _ same]; measurable)
    also have "\<dots> = 0" using moment energy by simp
    finally show ?thesis .
  qed
  have test: "set_lebesgue_integral M E (?C s) = set_lebesgue_integral M E (?C t)"
    if s: "0 \<le> s" and st: "s \<le> t" and tT: "t \<le> T" and E: "E \<in> sets (F s)" for s t E
  proof -
    have t: "0 \<le> t" and sT: "s \<le> T" using s st tT by auto
    have EM: "E \<in> sets M" using E subalgebra_F[of s] by (auto simp: subalgebra_def)
    let ?D = "\<lambda>w. (indicator E w :: real) * (?C t w - ?C s w)"
    let ?stop = "\<lambda>w. if w \<in> E then ennreal t else ennreal s"
    have split: "?C (ito_stop ?stop T w) w = ?C s w + ?D w" for w
      using s t sT tT by (auto simp: ito_stop_def min.absorb2 indicator_def)
    have "expectation (?C s) = 0"
      using stopped[OF ito_stopping_time_const[of "ennreal s"]] s sT
      by (simp add: ito_stop_def min.absorb2)
    moreover have "expectation (\<lambda>w. ?C s w + ?D w) = 0"
      using stopped[OF ito_stopping_time_two_values[OF s st E]] unfolding split .
    moreover have "integrable M ?D" using EM Ci[OF s] Ci[OF t]
      by (simp add: mult.commute[of "indicator E _"] integrable_real_mult_indicator)
    ultimately have "expectation ?D = 0" by (simp add: Ci[OF s])
    moreover have "set_integrable M E (?C s)" "set_integrable M E (?C t)"
      unfolding set_integrable_def by (intro integrable_mult_indicator EM Ci s t)+
    ultimately show ?thesis
      using set_integral_diff(2)[of M E "?C t" "?C s"] unfolding set_lebesgue_integral_def by simp
  qed
  have comp: "martingale M F 0 ?C"
  proof (rule afp.martingale_of_set_integral_eq[OF _ Ci])
    show "adapted_process M F 0 ?C"
      unfolding adapted_iff_afp_adapted_process[symmetric] power2_eq_square
      by (intro adapted_real_diff adapted_real_mult Ja Ka)
    fix E s t assume s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
    show "set_lebesgue_integral M E (?C s) = set_lebesgue_integral M E (?C t)"
    proof (cases "s \<le> T")
      case True
      have "set_lebesgue_integral M E (?C s) = set_lebesgue_integral M E (?C (min t T))"
        by (rule test[OF s _ _ E]) (use True st in auto)
      also have "\<dots> = set_lebesgue_integral M E (?C t)"
      proof (cases "t \<le> T")
        case True
        then show ?thesis by (simp only: min.absorb1)
      next
        case False
        then have ge: "T \<le> t" by simp
        show ?thesis unfolding min.absorb2[OF ge] by (rule arg_cong[OF Cf[OF ge, symmetric]])
      qed
      finally show ?thesis .
    next
      case False
      then have Ts: "T \<le> s" by simp
      show ?thesis by (simp only: Cf[OF Ts] Cf[OF order_trans[OF Ts st]])
    qed
  qed
  have "ito_driver M F J K"
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro jm jsq J(4) K(1,4) Kpath comp)
  then show thesis by (rule that[OF _ K(2,3) eq])
qed

lemma ito_integral_process_bracket_exists:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
  obtains J K where "J 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    "ito_driver M F J K"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
proof -
  obtain J where J: "J 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "progressive_process M F 0 J"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    by (rule ito_integral_process_progressive_exists[OF L2]) blast
  obtain K where K: "ito_driver M F J K" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule ito_integral_process_bracket[OF H L2 J(3)])
      (rule J(2), assumption, rule J(4), assumption, rule J(5), blast)
  show thesis by (rule that[OF J(1) K(2) _ _ J(3) _ K(1,4)])
    (rule J(2), assumption, rule K(3), assumption, rule J(4), assumption)
qed

subsection \<open>Transport through the finite integral clock\<close>

lemma integral_bracket_kernel_density:
  assumes H: "predictable_process M F 0 H" and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
  shows "AE w in M. ito_bracket_prefix.bracket_kernel M K T w =
    density (bracket_kernel w) (\<lambda>s. ennreal ((H (max 0 (min T s)) w)^2))"
proof -
  interpret K: ito_driver M F J K by (rule D)
  have prefix: "AE w in M. \<forall>t\<in>{0..T}. bracket.ito_path_energy H t w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H t w)"
    using clock by eventually_elim (auto simp: min.absorb1)
  from prefix AE_space K.bracket_good_properties[THEN conjunct2, THEN conjunct1] show ?thesis
    by eventually_elim (intro bracket.path_energy_bracket_kernel[OF H horizon_nonnegative _ K.bracket.ito_bracket_axioms]; blast)
qed

lemma integral_bracket_signed_substitution:
  fixes g :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes H: "predictable_process M F 0 H" and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>s. g s w)"
  shows "AE w in M. \<forall>t\<in>{0..T}.
    set_integrable (ito_bracket_prefix.bracket_kernel M K T w) {0<..t} (\<lambda>s. g s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. g s w * (H s w)^2) \<and>
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. g s w) =
      (LINT s:{0<..t}|bracket_kernel w. g s w * (H s w)^2)"
proof -
  interpret K: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  from integral_bracket_kernel_density[OF H D clock] cont AE_space show ?thesis
  proof eventually_elim
    fix w assume eq: "K.bracket_kernel w =
      density (bracket_kernel w) (\<lambda>s. ennreal ((H (max 0 (min T s)) w)^2))"
      and cont: "continuous_on {0..T} (\<lambda>s. g s w)" and w: "w \<in> space M"
    interpret K: finite_measure "K.bracket_kernel w" by (rule K.finite_bracket_kernel)
    let ?c = "\<lambda>s. max 0 (min T s)"
    let ?h = "\<lambda>s. (H (?c s) w)^2"
    have h: "?h \<in> borel_measurable (bracket_kernel w)"
      by (rule borel_measurable_power)
        (use bracket.predictable_clamped_slice[OF H horizon_nonnegative w] in \<open>simp cong: measurable_cong_sets\<close>)
    obtain B where B: "0 \<le> B" "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (g s w) \<le> B"
      by (rule continuous_on_compact_bound[OF compact_Icc cont]) blast
    have cg: "continuous_on UNIV (\<lambda>s. g (?c s) w)"
      by (rule continuous_on_compose2[OF cont]) (use horizon_nonnegative in \<open>auto intro!: continuous_intros\<close>)
    have cgM: "(\<lambda>s. g (?c s) w) \<in> borel_measurable (bracket_kernel w)"
      using borel_measurable_continuous_onI[OF cg] by (simp cong: measurable_cong_sets)
    show "\<forall>t\<in>{0..T}. set_integrable (K.bracket_kernel w) {0<..t} (\<lambda>s. g s w) \<and>
      set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. g s w * (H s w)^2) \<and>
      (LINT s:{0<..t}|K.bracket_kernel w. g s w) = (LINT s:{0<..t}|bracket_kernel w. g s w * (H s w)^2)"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      let ?f = "\<lambda>s. indicator {0<..t} s * g (?c s) w"
      have f: "?f \<in> borel_measurable (bracket_kernel w)" using cgM by measurable
      have fk: "?f \<in> borel_measurable (K.bracket_kernel w)" using f by (simp cong: measurable_cong_sets)
      have i: "integrable (K.bracket_kernel w) ?f"
      proof (rule Bochner_Integration.integrable_bound[OF _ fk, where f="\<lambda>_. B"])
        show "integrable (K.bracket_kernel w) (\<lambda>_. B)" by simp
        show "AE s in K.bracket_kernel w. norm (?f s) \<le> norm B"
          by (intro AE_I2) (use horizon_nonnegative B in \<open>auto simp: indicator_def\<close>)
      qed
      have left: "?f s = indicator {0<..t} s *\<^sub>R g s w" for s
        using t by (auto simp: indicator_def min.absorb2 max.absorb2)
      have right: "?h s *\<^sub>R ?f s = indicator {0<..t} s *\<^sub>R (g s w * (H s w)^2)" for s
        using t by (auto simp: indicator_def min.absorb2 max.absorb2 algebra_simps)
      have nn: "AE s in bracket_kernel w. 0 \<le> ?h s" by simp
      from i integrable_density[OF f h nn] have j: "integrable (bracket_kernel w) (\<lambda>s. ?h s *\<^sub>R ?f s)"
        unfolding eq by blast
      have e: "integral\<^sup>L (K.bracket_kernel w) ?f = integral\<^sup>L (bracket_kernel w) (\<lambda>s. ?h s *\<^sub>R ?f s)"
        unfolding eq by (rule integral_density[OF f h nn])
      show "set_integrable (K.bracket_kernel w) {0<..t} (\<lambda>s. g s w) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. g s w * (H s w)^2) \<and>
        (LINT s:{0<..t}|K.bracket_kernel w. g s w) = (LINT s:{0<..t}|bracket_kernel w. g s w * (H s w)^2)"
        unfolding set_integrable_def set_lebesgue_integral_def left[symmetric] right[symmetric]
        using i j e by blast
    qed
  qed
qed

lemma integral_bracket_energy_density:
  assumes H: "predictable_process M F 0 H" and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
  shows "ito_horizon.bracket_energy M F K T = density bracket_energy (\<lambda>z. ennreal ((case_prod H z)^2))"
proof -
  interpret K: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  let ?h = "\<lambda>z. ennreal ((case_prod H z)^2)"
  have h: "?h \<in> borel_measurable bracket_energy" using predictable_bracket_energy_square(1)[OF H] by measurable
  show ?thesis
  proof (rule measure_eqI)
    show "sets K.bracket_energy = sets (density bracket_energy ?h)" by simp
    fix Q assume Q: "Q \<in> sets K.bracket_energy"
    then have Q': "Q \<in> sets bracket_energy" by simp
    have meas: "(\<lambda>z. ?h z * indicator Q z) \<in> borel_measurable bracket_energy" using h Q' by measurable
    show "emeasure K.bracket_energy Q = emeasure (density bracket_energy ?h) Q"
      unfolding K.emeasure_bracket_energy[OF Q] emeasure_density[OF h Q'] bracket_energy_nn_integral[OF meas]
    proof (rule nn_integral_cong_AE)
      from integral_bracket_kernel_density[OF H D clock] AE_space
      show "AE w in M. emeasure (K.bracket_kernel w) ((\<lambda>s. (s,w)) -` Q) =
        (\<integral>\<^sup>+s. ?h (s,w) * indicator Q (s,w) \<partial>horizon_kernel w)"
      proof eventually_elim
        fix w assume eq: "K.bracket_kernel w = density (bracket_kernel w) (\<lambda>s. ennreal ((H (max 0 (min T s)) w)^2))"
          and w: "w \<in> space M"
        let ?q = "(\<lambda>s. (s,w)) -` Q"
        have q: "?q \<in> sets (bracket_kernel w)" using sets_Pair2[OF trace_in_product, of Q w] Q' by simp
        have hs: "(\<lambda>s. ennreal ((H (max 0 (min T s)) w)^2)) \<in> borel_measurable (bracket_kernel w)"
          by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
            (use bracket.predictable_clamped_slice[OF H horizon_nonnegative w] in \<open>simp cong: measurable_cong_sets\<close>)
        have I: "{0<..T} \<inter> space (bracket_kernel w) \<in> sets (bracket_kernel w)" by simp
        show "emeasure (K.bracket_kernel w) ?q = (\<integral>\<^sup>+s. ?h (s,w) * indicator Q (s,w) \<partial>horizon_kernel w)"
          unfolding eq emeasure_density[OF hs q] nn_integral_restrict_space[OF I]
          by (rule nn_integral_cong_AE)
            (use prefix.AE_bracket_kernel_horizon[of w] in \<open>eventually_elim; simp add: indicator_def min.absorb2 max.absorb2\<close>)
      qed
    qed
  qed
qed

lemma integral_bracket_energy_L2:
  assumes H: "predictable_process M F 0 H" and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and g: "g \<in> borel_measurable bracket_energy"
  defines "N \<equiv> ito_horizon.bracket_energy M F K T"
  shows "g \<in> ito_L2_space N \<longleftrightarrow> (\<lambda>z. g z * case_prod H z) \<in> ito_L2_space bracket_energy"
    "(\<integral>\<^sup>+z. ennreal ((g z)^2) \<partial>N) = (\<integral>\<^sup>+z. ennreal ((g z * case_prod H z)^2) \<partial>bracket_energy)"
    "g \<in> ito_L2_space N \<Longrightarrow>
      ito_L2_dist N g 0 = ito_L2_dist bracket_energy (\<lambda>z. g z * case_prod H z) 0"
proof -
  let ?h = "case_prod H"
  let ?p = "\<lambda>z. g z * ?h z"
  have h: "?h \<in> borel_measurable bracket_energy" by (rule predictable_bracket_energy_square(1)[OF H])
  have p: "?p \<in> borel_measurable bracket_energy" using h g by measurable
  have d: "N = density bracket_energy (\<lambda>z. ennreal ((?h z)^2))"
    unfolding N_def by (rule integral_bracket_energy_density[OF H D clock])
  have gN: "g \<in> borel_measurable N" using g unfolding d by (simp cong: measurable_cong_sets)
  have hs: "(\<lambda>z. (?h z)^2) \<in> borel_measurable bracket_energy" by (rule borel_measurable_power[OF h])
  have gs: "(\<lambda>z. (g z)^2) \<in> borel_measurable bracket_energy" by (rule borel_measurable_power[OF g])
  have sq: "(?h z)^2 * (g z)^2 = (?p z)^2" for z by (simp add: power_mult_distrib mult.commute)
  have nn: "AE z in bracket_energy. 0 \<le> (?h z)^2" by simp
  show l2: "g \<in> ito_L2_space N \<longleftrightarrow> ?p \<in> ito_L2_space bracket_energy"
    using integrable_density[OF gs hs nn] gN p by (simp add: ito_L2_space_iff d real_scaleR_def sq)
  show "(\<integral>\<^sup>+z. ennreal ((g z)^2) \<partial>N) = (\<integral>\<^sup>+z. ennreal ((?p z)^2) \<partial>bracket_energy)"
    unfolding d by (subst nn_integral_density)
      (use hs gs in measurable, use hs gs in measurable, intro nn_integral_cong, simp add: sq[symmetric] ennreal_mult')
  assume g2: "g \<in> ito_L2_space N"
  have p2: "?p \<in> ito_L2_space bracket_energy" using l2 g2 by blast
  have zN: "(0 :: (real \<times> 'a) \<Rightarrow> real) \<in> ito_L2_space N"
    and zA: "(0 :: (real \<times> 'a) \<Rightarrow> real) \<in> ito_L2_space bracket_energy" by simp_all
  have "(ito_L2_dist N g 0)^2 = (\<integral>z. (g z)^2 \<partial>N)"
    unfolding ito_L2_dist_sq[OF g2 zN] by (simp add: zero_fun_def)
  also have "\<dots> = (\<integral>z. (?p z)^2 \<partial>bracket_energy)"
    unfolding d by (simp only: integral_density[OF gs hs nn] real_scaleR_def sq)
  also have "\<dots> = (ito_L2_dist bracket_energy ?p 0)^2"
    unfolding ito_L2_dist_sq[OF p2 zA] by (simp add: zero_fun_def)
  finally show "ito_L2_dist N g 0 = ito_L2_dist bracket_energy ?p 0" by (simp add: power2_eq_iff_nonneg)
qed

lemma integral_bracket_energy_L2_dist:
  assumes H: "predictable_process M F 0 H" and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and l2: "g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)"
      "q \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)"
  shows "ito_L2_dist (ito_horizon.bracket_energy M F K T) g q =
    ito_L2_dist bracket_energy (\<lambda>z. g z * case_prod H z) (\<lambda>z. q z * case_prod H z)"
proof -
  have l2': "g - q \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)" using l2 by simp
  have m: "g - q \<in> borel_measurable bracket_energy"
    using l2' unfolding integral_bracket_energy_density[OF H D clock]
    by (simp add: ito_L2_space_iff cong: measurable_cong_sets)
  from integral_bracket_energy_L2(3)[OF H D clock m l2'] show ?thesis
    by (simp add: minus_fun_def left_diff_distrib)
qed

subsection \<open>Association on a deterministic horizon\<close>

lemma ito_grid_sum_driver_distance_bound:
  assumes p: "ito_partition a T qs" and pm: "ito_past_measurable F a qs D"
    and a: "0 \<le> a" and B: "0 \<le> B" and e: "0 \<le> e"
    and bd: "\<And>b w. b \<in> set qs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>D b w\<bar> \<le> B"
    and U: "\<And>u. u \<in> {0..T} \<Longrightarrow> U u \<in> ito_L2_space M"
    and V: "\<And>u. u \<in> {0..T} \<Longrightarrow> V u \<in> ito_L2_space M"
    and err: "\<And>u. u \<in> {0..T} \<Longrightarrow> ito_L2_dist M (U u) (V u) \<le> e"
  shows "ito_L2_dist M (ito_grid_sum U a qs D T) (ito_grid_sum V a qs D T) \<le> 2 * real (length qs) * B * e"
  using p pm a bd
proof (induction qs arbitrary: a)
  case Nil
  have "ito_grid_sum U a [] D T = ito_grid_sum V a [] D T" by (intro ext) simp
  then show ?case by (simp add: zero_fun_def[symmetric])
next
  case (Cons b qs)
  have p: "ito_partition b T qs" and ab: "a < b" and m: "D b \<in> borel_measurable (F a)"
    using Cons.prems by simp_all
  have bT: "b \<le> T" using ito_partition_bounds[OF p] by simp
  have times: "a \<in> {0..T}" "b \<in> {0..T}" using ab bT Cons.prems(3) by auto
  have m: "D b \<in> borel_measurable M" by (rule measurable_F_imp_M[OF m])
  have db: "AE w in M. \<bar>D b w\<bar> \<le> B" by (rule AE_I2, rule Cons.prems(4)) simp
  have Ui: "(U b - U a) \<in> ito_L2_space M" and Vi: "(V b - V a) \<in> ito_L2_space M"
    by (auto intro: spaceN_diff U V times)
  let ?u = "\<lambda>w. D b w * (U b w - U a w)" and ?v = "\<lambda>w. D b w * (V b w - V a w)"
  have h: "?u \<in> ito_L2_space M" "?v \<in> ito_L2_space M"
    using ito_L2_bounded_mult[OF m B db Ui] ito_L2_bounded_mult[OF m B db Vi] by (simp_all add: minus_fun_def)
  have i: "ito_L2_dist M (U b - U a) (V b - V a) \<le> 2 * e"
    using ito_L2_dist_linear_le[OF U[OF times(2)] V[OF times(2)], of 1 "-1" "U a" "V a"] err[OF times(1)] err[OF times(2)]
    by (simp only: scaleR_minus_left scaleR_one diff_conv_add_uminus[symmetric] abs_one abs_minus mult_1; linarith)
  have "ito_L2_dist M ?u ?v \<le> B * ito_L2_dist M (U b - U a) (V b - V a)"
    using ito_L2_dist_bounded_mult_le[OF m B db Ui Vi] by (simp only: minus_fun_def)
  also have "\<dots> \<le> B * (2 * e)" by (rule mult_left_mono[OF i B])
  finally have head: "ito_L2_dist M ?u ?v \<le> 2 * B * e" by (simp add: mult_ac)
  let ?U = "ito_grid_sum U b qs D T" and ?V = "ito_grid_sum V b qs D T"
  have tail: "ito_L2_dist M ?U ?V \<le> 2 * real (length qs) * B * e"
    by (rule Cons.IH[OF p]) (use ab Cons.prems in auto)
  have eq: "ito_grid_sum U a (b#qs) D T = ?u + ?U" "ito_grid_sum V a (b#qs) D T = ?v + ?V"
    by (intro ext; simp add: plus_fun_def min.absorb2 bT less_imp_le[OF ab] order_trans[OF less_imp_le[OF ab] bT])+
  have "ito_L2_dist M (?u + ?U) (?v + ?V) \<le> ito_L2_dist M ?u ?v + ito_L2_dist M ?U ?V"
    using ito_L2_dist_linear_le[OF h, of 1 1 ?U ?V] by (simp only: scaleR_one abs_one mult_1)
  also have "\<dots> \<le> 2 * B * e + 2 * real (length qs) * B * e" using head tail by linarith
  also have "\<dots> = 2 * real (length (b#qs)) * B * e" by (simp add: algebra_simps)
  finally show ?case unfolding eq .
qed

lemma ito_terminal_integral_associate_bounded_grid:
  assumes h: "h \<in> ito_L2_space bracket_energy" and driver: "ito_driver M F J K"
    and rep: "\<And>u. u \<in> {0..T} \<Longrightarrow> J u \<in> ito_integral_at h u"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D"
    and B: "0 \<le> B" "\<And>b w. b \<in> set qs \<Longrightarrow> w \<in> space M \<Longrightarrow> \<bar>D b w\<bar> \<le> B"
  shows "ito_grid_sum J 0 qs D T \<in> ito_terminal_integral
      (ito_L2_class bracket_energy (\<lambda>z. ito_grid_input qs D z * h z))"
proof -
  interpret S: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF driver] ito_horizon_axioms.intro horizon_nonnegative)
  interpret J: martingale M F 0 J by (rule S.X_martingale)
  let ?Q = "ito_step 0 qs D" and ?q = "ito_grid_input qs D"
  let ?V = "ito_grid_sum J 0 qs D T" and ?qh = "\<lambda>z. ?q z * h z"
  have qg: "S.ito_energy_grid qs D" by (rule S.ito_energy_grid_bounded[OF q, where K="\<lambda>_. B"], rule B(2))
  have V: "?V \<in> ito_L2_space M" by (rule S.ito_energy_grid_L2(2)[OF qg])
  have qm: "?q \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF order_refl q])
  have Qb: "\<bar>?Q u w\<bar> \<le> B" if "w \<in> space M" for u w
    by (rule ito_step_abs_bound[OF q(1) B(1)]) (use B(2) that in blast)
  have qb: "AE z in bracket_energy. \<bar>?q z\<bar> \<le> B"
    by (rule AE_I2) (auto simp: space_bracket_energy case_prod_unfold intro: Qb)
  have qh: "?qh \<in> ito_L2_space bracket_energy" by (rule ito_L2_bounded_mult[OF qm B(1) qb h])
  let ?eps = "\<lambda>n::nat. inverse (real (Suc n))"
  have "\<exists>ps C L. ito_partition 0 T ps \<and> ito_past_measurable F 0 ps C \<and>
    0 \<le> L \<and> (\<forall>b w. \<bar>C b w\<bar> \<le> L) \<and> ito_L2_dist bracket_energy (ito_grid_input ps C) h < ?eps n" for n
  proof -
    have "0 < ?eps n" by simp
    then obtain bs C where p: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C"
      "ito_L2_dist bracket_energy (ito_grid_input bs C) h < ?eps n"
      and b: "\<exists>L. \<forall>u w. \<bar>C u w\<bar> \<le> L"
      by (rule ito_bounded_grid_approximation[OF h]) blast
    obtain L where L: "\<forall>u w. \<bar>C u w\<bar> \<le> L" using b by blast
    have "0 \<le> max 0 L" by simp
    moreover have "\<forall>u w. \<bar>C u w\<bar> \<le> max 0 L"
      by (intro allI order_trans[OF L[rule_format] max.cobounded2])
    ultimately have "0 \<le> max 0 L \<and> (\<forall>u w. \<bar>C u w\<bar> \<le> max 0 L)" by blast
    with p show ?thesis by blast
  qed
  then obtain ps C L where p: "ito_partition 0 T (ps n)" "ito_past_measurable F 0 (ps n) (C n)"
    and L: "0 \<le> L n" "\<bar>C n b w\<bar> \<le> L n"
    and err: "ito_L2_dist bracket_energy (ito_grid_input (ps n) (C n)) h < ?eps n" for n b w
    by metis
  let ?P = "\<lambda>n. ito_step 0 (ps n) (C n)" and ?p = "\<lambda>n. ito_grid_input (ps n) (C n)"
  let ?rs = "\<lambda>n. sorted_list_of_set (set (ps n) \<union> set qs)"
  let ?E = "\<lambda>n b w. ?Q b w * ?P n b w"
  let ?U = "\<lambda>n. ito_grid_sum X 0 (ps n) (C n)"
  have pg: "ito_energy_grid (ps n) (C n)" for n
    by (rule ito_energy_grid_bounded[OF p, where K="\<lambda>_. L n"], rule L(2))
  have sub: "set (ps n) \<subseteq> {0<..T}" "set qs \<subseteq> {0<..T}" for n
    using ito_partition_bounds[OF p(1)[of n]] ito_partition_bounds[OF q(1)] by auto
  note pr = ito_refine_step[OF p finite_set sub(2)]
  note qr = ito_refine_step[OF q finite_set sub(1), unfolded Un_commute[of "set qs"]]
  have eg: "ito_energy_grid (?rs n) (?E n)" for n
  proof (rule ito_energy_grid_bounded[OF pr(1), where K="\<lambda>_. B * L n"])
    show "ito_past_measurable F 0 (?rs n) (?E n)"
      by (rule ito_past_measurable_map[OF qr(2) pr(2), where f="(*)"]) measurable
    fix b w assume "b \<in> set (?rs n)" and w: "w \<in> space M"
    have pb: "\<bar>?P n b w\<bar> \<le> L n" by (rule ito_step_abs_bound[OF p(1) L(1)]) (rule L(2))
    show "\<bar>?E n b w\<bar> \<le> B * L n"
      unfolding abs_mult by (rule mult_mono[OF Qb[OF w] pb]) (simp_all add: B L)
  qed
  let ?in = "\<lambda>n. ito_grid_input (?rs n) (?E n)"
  have prod: "?in n z = ?q z * ?p n z" if "z \<in> space bracket_energy" for n z
  proof -
    obtain t w where z: "z = (t,w)" by (cases z)
    have "t \<in> {0<..T}" using that by (simp add: z space_bracket_energy)
    then show ?thesis unfolding z case_prod_conv
      by (simp only: ito_step_cell_map[OF pr(1), where f="(*)"] pr(3) qr(3))
  qed
  have in_err: "ito_L2_dist bracket_energy (?in n) ?qh \<le> B * ?eps n" for n
  proof -
    have "ito_L2_dist bracket_energy (?in n) ?qh =
        ito_L2_dist bracket_energy (\<lambda>z. ?q z * ?p n z) ?qh"
      by (rule ito_L2_dist_cong_AE_left[OF ito_energy_grid_L2(1)[OF eg]
        ito_L2_bounded_mult[OF qm B(1) qb ito_energy_grid_L2(1)[OF pg]]], rule AE_I2, rule prod)
    also have "\<dots> \<le> B * ito_L2_dist bracket_energy (?p n) h"
      by (rule ito_L2_dist_bounded_mult_le[OF qm B(1) qb ito_energy_grid_L2(1)[OF pg] h])
    also have "\<dots> \<le> B * ?eps n" by (rule mult_left_mono[OF less_imp_le[OF err] B(1)])
    finally show ?thesis .
  qed
  have out_err: "ito_L2_dist M (ito_grid_sum X 0 (?rs n) (?E n) T) ?V \<le> (2 * real (length qs) * B) * ?eps n" for n
  proof -
    have e: "ito_L2_dist M (?U n u) (J u) \<le> ?eps n" if "u \<in> {0..T}" for u
      using that by (intro order_trans[OF ito_grid_sum_fixed_time_L2[OF _ _ h pg rep] less_imp_le[OF err]]) auto
    have J2: "J u \<in> ito_L2_space M" if "u \<in> {0..T}" for u
      using that J.random_variable S.X_square_integrable by (auto simp: ito_L2_space_iff)
    have U2: "?U n u \<in> ito_L2_space M" if "u \<in> {0..T}" for u
      using that by (auto intro: ito_grid_sum_process(4)[OF pg])
    have en: "0 \<le> ?eps n" by simp
    show ?thesis unfolding ito_grid_sum_associate_refine[OF p(1) q(1), symmetric]
      by (rule ito_grid_sum_driver_distance_bound[OF q order_refl B(1) en B(2) U2 J2 e])
  qed
  have lim: "(\<lambda>n. c * ?eps n) \<longlonglongrightarrow> 0" for c :: real
    using tendsto_mult[OF tendsto_const LIMSEQ_inverse_real_of_nat, of c] by simp
  have l2lim: "f \<longlonglongrightarrow> 0" if "\<And>n. 0 \<le> f n" "\<And>n. f n \<le> c * ?eps n" for f c
    by (rule tendsto_sandwich[OF _ _ tendsto_const lim[of c]]; intro eventuallyI that)
  show ?thesis unfolding ito_terminal_integral_rep[OF qh] ito_terminal_approx_def
    by (intro conjI V exI[of _ ?rs] exI[of _ ?E] allI eg l2lim[OF _ in_err] l2lim[OF _ out_err]) simp_all
qed

lemma ito_associate_product_L2:
  assumes H: "predictable_process M F 0 H" and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and g: "g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)"
  shows "(\<lambda>z. g z * case_prod H z) \<in> ito_L2_space bracket_energy"
proof -
  have "g \<in> borel_measurable bracket_energy" using g
    unfolding integral_bracket_energy_density[OF H D clock]
    by (simp add: ito_L2_space_iff cong: measurable_cong_sets)
  with g show ?thesis using integral_bracket_energy_L2(1)[OF H D clock] by blast
qed

text \<open>The slice memberships identify the actual inner integral. The clock
  transports input distances only; equality of outputs uses a common
  approximating random variable in the two terminal classes.\<close>
lemma ito_terminal_integral_associate:
  assumes H: "predictable_process M F 0 H" and h: "case_prod H \<in> ito_L2_space bracket_energy"
    and D: "ito_driver M F J K"
    and rep: "\<And>u. u \<in> {0..T} \<Longrightarrow> J u \<in> ito_integral_at (case_prod H) u"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and g: "g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)"
  shows "ito_horizon.ito_terminal_integral M F J K T (ito_L2_class (ito_horizon.bracket_energy M F K T) g) =
    ito_terminal_integral (ito_L2_class bracket_energy (\<lambda>z. g z * case_prod H z))"
proof -
  interpret S: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  let ?p = "\<lambda>q z. q z * case_prod H z"
  note prod = ito_associate_product_L2[OF H D clock]
  have gh: "?p g \<in> ito_L2_space bracket_energy" by (rule prod[OF g])
  obtain Y where Y2: "Y \<in> ito_L2_space M"
    and Yc: "S.ito_terminal_integral (ito_L2_class S.bracket_energy g) = ito_L2_class M Y"
    by (rule S.ito_terminal_integral_L2[OF g]) blast
  obtain Z where Z2: "Z \<in> ito_L2_space M"
    and Zc: "ito_terminal_integral (ito_L2_class bracket_energy (?p g)) = ito_L2_class M Z"
    by (rule ito_terminal_integral_L2[OF gh]) blast
  note L2 = Y2 Z2 and cls = Yc Zc
  have Y: "Y \<in> S.ito_terminal_integral (ito_L2_class S.bracket_energy g)"
    and Z: "Z \<in> ito_terminal_integral (ito_L2_class bracket_energy (?p g))"
    unfolding cls using L2 by (simp_all add: ito_L2_class_def)
  have small: "ito_L2_dist M Y Z < 2 * e" if e: "0 < e" for e
  proof -
    obtain qs C where q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs C"
      and b: "\<exists>B. \<forall>u w. \<bar>C u w\<bar> \<le> B"
      and d: "ito_L2_dist S.bracket_energy (ito_grid_input qs C) g < e"
      by (rule S.ito_bounded_grid_approximation[OF g e]) blast
    obtain L where L: "\<And>u w. \<bar>C u w\<bar> \<le> L" using b by blast
    let ?B = "max 0 L"
    have B: "0 \<le> ?B" "\<And>u w. \<bar>C u w\<bar> \<le> ?B"
      by (simp, rule order_trans[OF L max.cobounded2])
    have qg: "S.ito_energy_grid qs C" by (rule S.ito_energy_grid_bounded[OF q, where K="\<lambda>_. ?B"], rule B(2))
    let ?q = "ito_grid_input qs C" and ?v = "ito_grid_sum J 0 qs C T"
    note qL = S.ito_energy_grid_L2[OF qg]
    have v: "?v \<in> S.ito_terminal_integral (ito_L2_class S.bracket_energy ?q)"
      unfolding S.ito_terminal_integral_grid[OF qg] using qL(2) by (simp add: ito_L2_class_def)
    have vo: "?v \<in> ito_terminal_integral (ito_L2_class bracket_energy (?p ?q))"
      by (rule ito_terminal_integral_associate_bounded_grid[OF h D rep q B(1)]; (assumption | rule B(2)))
    have dy: "ito_L2_dist M ?v Y = ito_L2_dist S.bracket_energy ?q g"
      by (rule S.ito_terminal_integral_isometry[OF qL(1) g v Y])
    have dz: "ito_L2_dist M ?v Z = ito_L2_dist S.bracket_energy ?q g"
      using ito_terminal_integral_isometry[OF prod[OF qL(1)] gh vo Z]
        integral_bracket_energy_L2_dist[OF H D clock qL(1) g] by simp
    show ?thesis using ito_L2_dist_triangle[OF L2(1) qL(2), of Z] dy dz d
      unfolding ito_L2_dist_commute[of M Y ?v] by linarith
  qed
  have zero: "ito_L2_dist M Y Z = 0"
  proof (rule ccontr)
    assume "ito_L2_dist M Y Z \<noteq> 0"
    then have "0 < ito_L2_dist M Y Z / 2" using Norm_nonneg[of "Lp_space 2 M" "Y - Z"] by linarith
    from small[OF this] show False by simp
  qed
  show ?thesis unfolding cls
    by (rule ito_L2_class_eq_iff[OF L2, THEN iffD2, OF ito_L2_dist_zero_iff[OF L2, THEN iffD1, OF zero]])
qed

lemma ito_integral_at_associate:
  assumes H: "predictable_process M F 0 H" and h: "case_prod H \<in> ito_L2_space bracket_energy"
    and D: "ito_driver M F J K"
    and rep: "\<And>u. u \<in> {0..T} \<Longrightarrow> J u \<in> ito_integral_at (case_prod H) u"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and g: "g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)" and t: "t \<in> {0..T}"
  shows "ito_horizon.ito_integral_at M F J K g t = ito_integral_at (\<lambda>z. g z * case_prod H z) t"
proof -
  interpret S: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  have t': "0 \<le> t" "t \<le> T" using t by auto
  interpret U: ito_horizon M F J K t
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro t'(1))
  let ?E = "{0<..t} \<times> space M"
  let ?cut = "\<lambda>v z. indicator ?E z * v z"
  have E: "?E \<in> sets S.bracket_energy" unfolding S.sets_bracket_energy sets_restrict_space
    by (rule image_eqI[of _ _ ?E]) (use t' U.energy_carrier_predictable in auto)
  have gt: "?cut g \<in> ito_L2_space S.bracket_energy"
    by (rule ito_L2_bounded_mult[OF borel_measurable_indicator[OF E], where B=1]) (auto simp: indicator_def intro!: AE_I2 g)
  have p: "(\<lambda>z. g z * case_prod H z) \<in> ito_L2_space bracket_energy"
    by (rule ito_associate_product_L2[OF H D clock g])
  have assoc: "S.ito_terminal_integral (ito_L2_class S.bracket_energy (?cut g)) =
      ito_terminal_integral (ito_L2_class bracket_energy (\<lambda>z. ?cut g z * case_prod H z))"
    by (rule ito_terminal_integral_associate[OF H h D rep clock gt]) assumption
  show ?thesis
    unfolding S.ito_terminal_integral_restrict_horizon[OF t' g] ito_terminal_integral_restrict_horizon[OF t' p]
      assoc by (simp only: mult.assoc)
qed

lemma ito_integral_process_associate:
  assumes H: "predictable_process M F 0 H" and h: "case_prod H \<in> ito_L2_space bracket_energy"
    and D: "ito_driver M F J K"
    and rep: "\<And>u. u \<in> {0..T} \<Longrightarrow> J u \<in> ito_integral_at (case_prod H) u"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and g: "g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T)"
    and YZ: "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_horizon.ito_integral_at M F J K g t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> Z t \<in> ito_integral_at (\<lambda>z. g z * case_prod H z) t"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)" "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  and "(\<And>t. T \<le> t \<Longrightarrow> Y t = Y T) \<Longrightarrow> (\<And>t. T \<le> t \<Longrightarrow> Z t = Z T) \<Longrightarrow>
    AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  show eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  proof (rule ito_integral_process_unique[OF ito_associate_product_L2[OF H D clock g] _ YZ(2) cont])
    fix t assume t: "t \<in> {0..T}"
    have "ito_horizon.ito_integral_at M F J K g t = ito_integral_at (\<lambda>z. g z * case_prod H z) t"
      by (rule ito_integral_at_associate[OF H h D rep clock g t]) assumption
    with YZ(1)[OF t] show "Y t \<in> ito_integral_at (\<lambda>z. g z * case_prod H z) t" by simp
  qed
  assume freeze: "\<And>t. T \<le> t \<Longrightarrow> Y t = Y T" "\<And>t. T \<le> t \<Longrightarrow> Z t = Z T"
  from eq show "AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
  proof eventually_elim
    fix w assume eq: "\<forall>t\<in>{0..T}. Y t w = Z t w"
    show "\<forall>t\<ge>0. Y t w = Z t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "Y t w = Z t w"
      proof (cases "t \<le> T")
        case True with t eq show ?thesis by simp
      next
        case False
        then have ge: "T \<le> t" by simp
        show ?thesis unfolding freeze[OF ge] using eq horizon_nonnegative by simp
      qed
    qed
  qed
qed

lemma ito_integral_process_weighted_qvar:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
  obtains J K r where
    "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    "ito_driver M F J K" "strict_mono r"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    "\<And>G. (AE w in M. continuous_on {0..T} (\<lambda>s. G s w)) \<Longrightarrow>
      AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) sequentially"
proof -
  obtain J K where J: "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and D: "ito_driver M F J K"
    and K: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF H L2]) blast
  obtain r where r: "strict_mono r" and Q:
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar J T (r j) t w) (\<lambda>t. K t w) sequentially"
    by (rule ito_driver.capped_dyadic_qvar_uniform_AE_subsequence[OF D horizon_nonnegative]) blast
  show thesis by (rule that[OF J(1) _ D r K])
    (rule J(2), assumption, rule ito_driver.capped_dyadic_weighted_qvar_AE[OF D horizon_nonnegative r Q], assumption)
qed

text \<open>Adding a continuous finite-variation path and a time-constant
  initial value does not change the weighted limit. The weight may depend
  on the resulting process; the subsequence is chosen before the weight
  and drift. For each such choice both limits and the clock identity hold
  together on one full event.\<close>
lemma ito_integral_process_finite_variation_weighted_qvar:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
  obtains J K r where
    "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    "ito_driver M F J K" "strict_mono r"
    "\<And>y V G. (AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
        ito_bounded_variation (\<lambda>s. V s w) T \<and> continuous_on {0..T} (\<lambda>s. G s w)) \<Longrightarrow>
      AE w in M. (\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
          K t w = enn2real (bracket.ito_path_energy H (min t T) w)) \<and>
        uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w)
          (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) sequentially \<and>
        uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G (r j) t w)
          (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) sequentially"
proof -
  obtain J K r where J: "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and D: "ito_driver M F J K" and r: "strict_mono r"
    and K: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and U: "\<And>G. (AE w in M. continuous_on {0..T} (\<lambda>s. G s w)) \<Longrightarrow>
      AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) sequentially"
    by (rule ito_integral_process_weighted_qvar[OF H L2]) blast
  show thesis
  proof (rule that[OF J D r])
    fix y :: "'a \<Rightarrow> real" and V G :: "real \<Rightarrow> 'a \<Rightarrow> real"
    assume paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      ito_bounded_variation (\<lambda>s. V s w) T \<and> continuous_on {0..T} (\<lambda>s. G s w)"
    have G: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)" using paths by eventually_elim simp
    let ?Y = "\<lambda>s w. y w + V s w + J s w"
    let ?I = "\<lambda>w t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w"
    from paths ito_driver.X_continuous[OF D] K U[OF G]
    show "AE w in M. (\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
        K t w = enn2real (bracket.ito_path_energy H (min t T) w)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w) (?I w) sequentially \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Y T G (r j) t w) (?I w) sequentially"
    proof eventually_elim
      fix w assume paths: "continuous_on {0..T} (\<lambda>s. V s w) \<and>
          ito_bounded_variation (\<lambda>s. V s w) T \<and> continuous_on {0..T} (\<lambda>s. G s w)"
        and J: "continuous_on {0..} (\<lambda>s. J s w)"
        and K: "\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
          K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
        and U: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w) (?I w) sequentially"
      have Jc: "continuous_on {0..T} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF J]) auto
      let ?E = "\<lambda>n t. capped_dyadic_weighted_qvar ?Y T G n t w - capped_dyadic_weighted_qvar J T G n t w"
      have E: "uniform_limit {0..T} ?E (\<lambda>_. 0) sequentially"
        by (rule capped_dyadic_weighted_qvar_finite_variation_error[where J=J and w=w, OF horizon_nonnegative Jc])
          (use paths in auto)
      have Er: "uniform_limit {0..T} (\<lambda>j t. ?E (r j) t) (\<lambda>_. 0) sequentially"
        by (rule uniform_limitI, rule eventually_subseq[OF r], rule uniform_limitD[OF E])
      from uniform_limit_add[OF Er U] K U show
        "(\<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
          K t w = enn2real (bracket.ito_path_energy H (min t T) w)) \<and>
        uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w) (?I w) sequentially \<and>
        uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Y T G (r j) t w) (?I w) sequentially"
        by simp
    qed
  qed
qed

text \<open>A representative of a trace input need not be predictable off the
  energy carrier. Zero extension changes no value used by a prefix class.\<close>
lemma ito_integral_process_bracket_trace_exists:
  assumes h: "h \<in> ito_L2_space bracket_energy"
  obtains H J K where "predictable_process M F 0 H" "\<And>z. z \<in> energy_carrier \<Longrightarrow> case_prod H z = h z"
    "J 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at h t"
    "ito_driver M F J K"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
proof -
  let ?H = "\<lambda>t w. if (t,w) \<in> energy_carrier then h (t,w) else 0"
  have agree: "case_prod ?H z = h z" if "z \<in> energy_carrier" for z using that by (cases z) simp
  have hm: "h \<in> borel_measurable predictable_trace" using h by (simp add: ito_L2_space_iff cong: measurable_cong_sets)
  have S: "energy_carrier \<inter> space afp.\<Sigma>\<^sub>P \<in> sets afp.\<Sigma>\<^sub>P"
    by (rule sets.Int[OF energy_carrier_predictable sets.top])
  have pred: "predictable_process M F 0 ?H"
  proof unfold_locales
    have masked: "case_prod ?H = (\<lambda>z. indicator energy_carrier z *\<^sub>R h z)"
    proof (rule ext)
      fix z show "case_prod ?H z = indicator energy_carrier z *\<^sub>R h z"
        by (cases z) (simp add: indicator_def)
    qed
    show "case_prod ?H \<in> borel_measurable afp.\<Sigma>\<^sub>P" unfolding masked
      by (rule borel_measurable_restrict_space_iff[OF S, THEN iffD1, OF hm])
  qed
  have m: "case_prod ?H \<in> borel_measurable bracket_energy" by (rule predictable_bracket_energy_square(1)[OF pred])
  have i: "integrable bracket_energy (\<lambda>z. h z ^ 2)" using h by (simp add: ito_L2_space_iff)
  have L2: "case_prod ?H \<in> ito_L2_space bracket_energy"
    unfolding ito_L2_space_iff
    by (intro conjI m integrable_cong_AE_imp[OF i borel_measurable_power[OF m]] AE_I2) (simp only: space_bracket_energy agree)
  obtain J K where JK: "J 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
    "\<And>t. T \<le> t \<Longrightarrow> K t = K T" "progressive_process M F 0 J"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod ?H) t" "ito_driver M F J K"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy ?H (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF pred L2]) blast
  have rep: "J t \<in> ito_integral_at h t" if t: "t \<in> {0..T}" for t
  proof -
    interpret S: ito_horizon M F X A t by unfold_locales (use t in simp)
    have "ito_L2_class S.bracket_energy (case_prod ?H) = ito_L2_class S.bracket_energy h"
      unfolding ito_L2_class_def by (intro Collect_cong conj_cong AE_cong)
        (use t in \<open>auto intro: agree simp: S.space_bracket_energy\<close>)
    then show ?thesis using JK(6)[OF t] by simp
  qed
  show thesis by (rule that[OF pred _ JK(1,2) _ _ JK(5) _ JK(7,8)])
    (rule agree, assumption, rule JK(3), assumption, rule JK(4), assumption, rule rep, assumption)
qed

lemma ito_integral_process_associate_trace_exists:
  assumes h: "h \<in> ito_L2_space bracket_energy"
  obtains J K where "J 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    "progressive_process M F 0 J" "ito_driver M F J K"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at h t"
    "\<And>g. g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T) \<Longrightarrow> (\<lambda>z. g z * h z) \<in> ito_L2_space bracket_energy"
    "\<And>g t. g \<in> ito_L2_space (ito_horizon.bracket_energy M F K T) \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      ito_horizon.ito_integral_at M F J K g t = ito_integral_at (\<lambda>z. g z * h z) t"
proof -
  obtain H J K where H: "predictable_process M F 0 H"
    and eq: "\<And>z. z \<in> energy_carrier \<Longrightarrow> case_prod H z = h z"
    and J: "J 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at h t"
    and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule ito_integral_process_bracket_trace_exists[OF h]) blast
  have hm: "case_prod H \<in> borel_measurable bracket_energy" by (rule predictable_bracket_energy_square(1)[OF H])
  have cong: "v \<in> ito_L2_space bracket_energy" if u: "u \<in> ito_L2_space bracket_energy"
    and m: "v \<in> borel_measurable bracket_energy" and eq: "\<And>z. z \<in> energy_carrier \<Longrightarrow> u z = v z" for u v
  proof -
    have i: "integrable bracket_energy (\<lambda>z. (u z)^2)" using u by (simp add: ito_L2_space_iff)
    show ?thesis unfolding ito_L2_space_iff
      by (intro conjI m integrable_cong_AE_imp[OF i borel_measurable_power[OF m]] AE_I2)
        (simp only: space_bracket_energy eq)
  qed
  have L2: "case_prod H \<in> ito_L2_space bracket_energy" by (rule cong[OF h hm], rule eq[symmetric])
  have cls: "ito_integral_at u t = ito_integral_at v t" if t: "t \<in> {0..T}"
    and eq: "\<And>z. z \<in> energy_carrier \<Longrightarrow> u z = v z" for u v t
  proof -
    interpret S: ito_horizon M F X A t by unfold_locales (use t in simp)
    have agree: "u z = v z" if "z \<in> space S.bracket_energy" for z
      by (rule eq) (use t that in \<open>auto simp: S.space_bracket_energy intro: order_trans\<close>)
    have "ito_L2_class S.bracket_energy u = ito_L2_class S.bracket_energy v"
      unfolding ito_L2_class_def by (intro Collect_cong conj_cong AE_cong) (auto simp: agree)
    then show ?thesis by simp
  qed
  have rep: "J t \<in> ito_integral_at (case_prod H) t" if "t \<in> {0..T}" for t
  proof -
    have "ito_integral_at (case_prod H) t = ito_integral_at h t"
      by (rule cls[OF that], rule eq, assumption)
    with J(6)[OF that] show ?thesis by simp
  qed
  let ?N = "ito_horizon.bracket_energy M F K T"
  show thesis
  proof (rule that[OF J(1,2) _ _ J(5) D])
    show "J t = J T" if "T \<le> t" for t by (rule J(3)[OF that])
    show "K t = K T" if "T \<le> t" for t by (rule J(4)[OF that])
    show "J t \<in> ito_integral_at h t" if "t \<in> {0..T}" for t by (rule J(6)[OF that])
  next
    fix g assume g: "g \<in> ito_L2_space ?N"
    have "g \<in> borel_measurable bracket_energy" using g
      unfolding integral_bracket_energy_density[OF H D clock]
      by (simp add: ito_L2_space_iff cong: measurable_cong_sets)
    then have gm: "(\<lambda>z. g z * h z) \<in> borel_measurable bracket_energy"
      using h[unfolded ito_L2_space_iff, THEN conjunct1] by measurable
    show "(\<lambda>z. g z * h z) \<in> ito_L2_space bracket_energy"
      by (rule cong[OF ito_associate_product_L2[OF H D clock g] gm]) (simp only: eq)
  next
    fix g t assume g: "g \<in> ito_L2_space ?N" and t: "t \<in> {0..T}"
    have "ito_horizon.ito_integral_at M F J K g t = ito_integral_at (\<lambda>z. g z * case_prod H z) t"
      by (rule ito_integral_at_associate[OF H L2 D rep clock g t]) assumption
    also have "\<dots> = ito_integral_at (\<lambda>z. g z * h z) t"
      by (rule cls[OF t]) (simp only: eq)
    finally show "ito_horizon.ito_integral_at M F J K g t = ito_integral_at (\<lambda>z. g z * h z) t" .
  qed
qed

lemma ito_integral_process_bracket_cong_energy_AE:
  assumes h: "h \<in> ito_L2_space bracket_energy" and g: "g \<in> ito_L2_space bracket_energy"
    and hg: "AE z in bracket_energy. h z = g z"
    and D: "ito_driver M F J B" "ito_driver M F L C"
    and freeze: "\<And>t. T \<le> t \<Longrightarrow> J t = J T" "\<And>t. T \<le> t \<Longrightarrow> L t = L T"
    and rep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at h t"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> L t \<in> ito_integral_at g t"
  shows "AE w in M. \<forall>t\<ge>0. B t w = C t w"
proof -
  interpret J: ito_driver M F J B by (rule D(1))
  interpret L: ito_driver M F L C by (rule D(2))
  have Jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using J.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have Lc: "AE w in M. continuous_on {0..T} (\<lambda>t. L t w)"
    using L.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have eq: "AE w in M. \<forall>t\<in>{0..T}. J t w = L t w"
    by (rule ito_integral_process_cong_energy_AE[OF h g hg _ _ Jc Lc])
      (rule rep(1), assumption, rule rep(2), assumption)
  have all: "AE w in M. \<forall>t\<ge>0. J t w = L t w"
    using eq
  proof eventually_elim
    fix w assume eq: "\<forall>t\<in>{0..T}. J t w = L t w"
    show "\<forall>t\<ge>0. J t w = L t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "J t w = L t w"
      proof (cases "t \<le> T")
        case True with eq t show ?thesis by simp
      next
        case False
        then have ge: "T \<le> t" by simp
        show ?thesis unfolding freeze[OF ge] using eq horizon_nonnegative by simp
      qed
    qed
  qed
  interpret Jm: martingale M F 0 J by (rule J.X_martingale)
  interpret C: predictable_process M F 0 C by (rule L.A_predictable)
  let ?comp = "\<lambda>t w. (J t w)^2 - C t w"
  have adapt: "adapted F ?comp borel"
    unfolding power2_eq_square by (intro adapted_real_diff adapted_real_mult
      adapted_iff_afp_adapted_process[THEN iffD2] Jm.adapted_process_axioms C.adapted_process_axioms)
  have comp: "martingale M F 0 ?comp"
    by (rule martingale_fixed_time_AE_cong[OF L.compensated_martingale adapt])
      (use all in \<open>eventually_elim; simp\<close>)
  have "ito_driver M F J C"
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro J.X_martingale
      J.X_square_integrable J.X_continuous L.A_predictable L.A_paths L.A_integrable comp)
  then show ?thesis by (rule J.supplied_bracket_unique)
qed

end

context ito_bracket
begin

lemma local_path_energy_predictable_clock:
  assumes H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_path_energy H (real (Suc n)) w < top"
  obtains K where "ito_bracket M F K" "K 0 = 0"
    "AE w in M. \<forall>t\<ge>0. ito_path_energy H t w < top \<and> K t w = enn2real (ito_path_energy H t w)"
proof -
  obtain k G where km: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
    and G: "AE w in M. w \<in> G"
    and ke: "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = ito_path_energy H q w"
    and finite: "\<And>t w. 0 \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ito_path_energy H t w < top"
    and mono: "\<And>s t w. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow>
      enn2real (ito_path_energy H s w) \<le> enn2real (ito_path_energy H t w)"
    and cont: "\<And>w. w \<in> G \<Longrightarrow> continuous_on {0..} (\<lambda>t. enn2real (ito_path_energy H t w))"
    by (rule path_energy_rational_versions[OF H fin]) blast
  let ?Q = "\<rat> \<inter> {0..} :: real set"
  let ?K = "\<lambda>t w. enn2real (SUP q\<in>?Q. if q < t then k q w else 0)"
  have count: "countable ?Q" by (intro countable_subset[OF _ countable_rat]) auto
  have p: "predictable_process M F 0 ?K"
    by (rule predictable_rational_past_sup[OF count]) (auto intro: km)
  have z: "?K 0 = 0" by (simp add: zero_fun_def SUP_constant)
  have eq: "?K t w = enn2real (ito_path_energy H t w)" if t: "0 \<le> t" and w: "w \<in> G" for t w
  proof -
    let ?f = "\<lambda>t. enn2real (ito_path_energy H t w)"
    have "(SUP q\<in>?Q. if q < t then k q w else 0) = (SUP q\<in>\<rat> \<inter> {0..<t}. ennreal (?f q))"
      by (rule ennreal_SUP_past) (auto simp: ke[OF _ _ w] finite[OF _ w])
    also have "\<dots> = ennreal (?f t)"
      by (intro continuous_increasing_rat_sup[OF t] continuous_on_subset[OF cont[OF w]] mono_onI mono[OF _ _ w]) auto
    finally show ?thesis by simp
  qed
  have path: "AE w in M. ?K 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?K t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?K s w \<le> ?K t w)"
    using G
  proof eventually_elim
    fix w assume w: "w \<in> G"
    have "continuous_on {0..} (\<lambda>t. ?K t w)"
      by (subst continuous_on_cong[OF refl, where g="\<lambda>t. enn2real (ito_path_energy H t w)"])
        (simp_all only: atLeast_iff eq[OF _ w] cont[OF w])
    moreover have "?K s w \<le> ?K t w" if "0 \<le> s" "s \<le> t" for s t
      unfolding eq[OF that(1) w] eq[OF order_trans[OF that] w] by (rule mono[OF that w])
    moreover have "?K 0 w = 0" using fun_cong[OF z, of w] by (simp only: zero_fun_def)
    ultimately show "?K 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?K t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?K s w \<le> ?K t w)"
      by blast
  qed
  have B: "ito_bracket M F ?K"
    by (intro ito_bracket.intro filtered_probability_space_axioms ito_bracket_axioms.intro p path)
  have both: "AE w in M. \<forall>t\<ge>0. ito_path_energy H t w < top \<and> ?K t w = enn2real (ito_path_energy H t w)"
    using G
  proof eventually_elim
    fix w assume w: "w \<in> G"
    show "\<forall>t\<ge>0. ito_path_energy H t w < top \<and> ?K t w = enn2real (ito_path_energy H t w)"
      by (intro allI impI conjI finite[OF _ w] eq[OF _ w])
  qed
  show thesis by (rule that[OF B z both])
qed

text \<open>The global clock need not have integrable deterministic-time slices.
  The compensated process is a true martingale after each admissible stop.
  For a fixed pair of test times, one finite horizon suffices to transfer
  the compensated identities to the actual sampled processes.\<close>
lemma local_ito_integral_rep_bracket:
  assumes J: "local_ito_integral_rep M F X A H J"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_path_energy H (real (Suc n)) w < top"
  obtains K where "ito_bracket M F K" "K 0 = 0"
    "AE w in M. \<forall>t\<ge>0. ito_path_energy H t w < top \<and> K t w = enn2real (ito_path_energy H t w)"
    "\<And>\<tau> U B i. local_ito_integral_stages M F X A H \<tau> U B \<Longrightarrow>
      martingale M F 0 (\<lambda>t w. (J (ito_stop (\<tau> i) t w) w)^2 - K (ito_stop (\<tau> i) t w) w)"
proof -
  obtain K where K: "ito_bracket M F K" "K 0 = 0"
    and eq: "AE w in M. \<forall>t\<ge>0. ito_path_energy H t w < top \<and> K t w = enn2real (ito_path_energy H t w)"
    by (rule local_path_energy_predictable_clock[OF H fin]) blast
  show thesis
  proof (rule that[OF K eq])
    fix \<tau> U B i assume stages: "local_ito_integral_stages M F X A H \<tau> U B"
    note stage = local_ito_integral_stagesD[OF stages]
    let ?v = "ito_stop (\<tau> i)"
    let ?Y = "\<lambda>t w. J (?v t w) w" and ?B = "\<lambda>t w. K (?v t w) w"
    let ?C = "\<lambda>t w. (?Y t w)^2 - ?B t w"
    have Jp: "progressive_process M F 0 J" using J unfolding local_ito_integral_rep_def by blast
    have Ya: "adapted F ?Y borel" by (rule progressive_ito_stop_adapted[OF stage(1) Jp])
    have Ba: "adapted F ?B borel" by (rule predictable_ito_stop_adapted[OF stage(1) ito_bracket.A_predictable[OF K(1)]])
    have Ca: "adapted F ?C borel" unfolding power2_eq_square by (intro adapted_real_diff adapted_real_mult Ya Ba)
    have Cm: "?C t \<in> borel_measurable M" if "0 \<le> t" for t
      by (rule measurable_F_imp_M[OF adaptedD[OF Ca that]])
    interpret B: ito_driver M F "U i" "B i" by (rule stage(4))
    have be: "AE w in M. \<forall>t\<ge>0. B i t w = A (?v t w) w" using stage(5) by eventually_elim blast
    have pe: "AE w in M. \<forall>t\<ge>0. B.bracket.ito_path_energy H t w = ito_path_energy H (?v t w) w"
      using be bracket_good_properties[THEN conjunct2, THEN conjunct1] B.bracket_good_properties[THEN conjunct2, THEN conjunct1]
    proof eventually_elim
      fix w assume be: "\<forall>t\<ge>0. B i t w = A (?v t w) w"
        and w: "w \<in> bracket_good" "w \<in> B.bracket_good"
      show "\<forall>t\<ge>0. B.bracket.ito_path_energy H t w = ito_path_energy H (?v t w) w"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        interpret T: ito_bracket_prefix M F A t by unfold_locales (rule t)
        show "B.bracket.ito_path_energy H t w = ito_path_energy H (?v t w) w"
          by (rule T.stopped_path_energy[OF B.bracket.ito_bracket_axioms w be[rule_format]])
      qed
    qed
    have compact: "\<exists>D. martingale M F 0 D \<and> (AE w in M. \<forall>t\<in>{0..T}. D t w = ?C t w)"
      if T: "0 \<le> T" for T
    proof -
      interpret T: ito_horizon M F "U i" "B i" T
        by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro T)
      obtain L P where cls: "\<And>t. t \<in> {0..T} \<Longrightarrow> L t \<in> T.ito_integral_at (case_prod H) t"
        and D: "ito_driver M F L P"
        and p: "AE w in M. \<forall>t\<ge>0. B.bracket.ito_path_energy H (min t T) w < top \<and>
          P t w = enn2real (B.bracket.ito_path_energy H (min t T) w)"
        by (rule T.ito_integral_process_bracket_exists[OF H stage(6)[OF T]]) blast
      have c: "AE w in M. continuous_on {0..T} (\<lambda>t. L t w)"
        using ito_driver.X_continuous[OF D] by eventually_elim (auto intro: continuous_on_subset)
      have ye: "AE w in M. \<forall>t\<in>{0..T}. ?Y t w = L t w"
        by (rule local_ito_integral_rep_stopped_horizon[OF J stages T _ c]) (rule cls, assumption)
      have ae: "AE w in M. \<forall>t\<in>{0..T}. (L t w)^2 - P t w = ?C t w"
        using ye p pe eq
        by eventually_elim (auto simp: min.absorb1 dest!: bspec[where A="{0..T}"])
      show ?thesis by (rule exI[of _ "\<lambda>t w. (L t w)^2 - P t w"], intro conjI ito_driver.compensated_martingale[OF D] ae)
    qed
    have Ci: "integrable M (?C t)" if t: "0 \<le> t" for t
    proof -
      obtain D where D: "martingale M F 0 D" and de: "AE w in M. \<forall>r\<in>{0..t}. D r w = ?C r w"
        using compact[OF t] by blast
      have "AE w in M. D t w = ?C t w" using de by eventually_elim (simp add: t)
      then show ?thesis by (rule integrable_cong_AE_imp[OF martingale.integrable[OF D t] Cm[OF t]])
    qed
    show "martingale M F 0 ?C"
    proof (rule afp.martingale_of_set_integral_eq[OF adapted_iff_afp_adapted_process[THEN iffD1, OF Ca] Ci])
      fix E s t assume s: "0 \<le> s" and st: "s \<le> t" and E: "E \<in> sets (F s)"
      have t: "0 \<le> t" by (rule order_trans[OF s st])
      obtain D where D: "martingale M F 0 D" and de: "AE w in M. \<forall>r\<in>{0..t}. D r w = ?C r w"
        using compact[OF t] by blast
      have EM: "E \<in> sets M" using E subalgebra_F[of s] by (auto simp: subalgebra_def)
      have transfer: "set_lebesgue_integral M E (D r) = set_lebesgue_integral M E (?C r)"
        if "r \<in> {0..t}" for r
      proof -
        have r: "0 \<le> r" using that by simp
        have rde: "AE w in M. D r w = ?C r w" using de by eventually_elim (erule bspec[OF _ that])
        show ?thesis using rde
          by (intro set_lebesgue_integral_cong_AE[OF _ borel_measurable_integrable[OF martingale.integrable[OF D r]] Cm[OF r]]) (auto simp: EM)
      qed
      have times: "s \<in> {0..t}" "t \<in> {0..t}" using s st t by simp_all
      show "set_lebesgue_integral M E (?C s) = set_lebesgue_integral M E (?C t)"
        unfolding transfer[OF times(1), symmetric] transfer[OF times(2), symmetric]
        by (rule martingale.set_integral_eq[OF D E s st])
    qed
  qed
qed

context
begin

private lemma ito_driver_from_compensated_witness:
  fixes S D R :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "martingale M F 0 S"
    and sq: "\<And>t. 0 \<le> t \<Longrightarrow> integrable M (\<lambda>w. (S t w)^2)"
    and sc: "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
    and D: "martingale M F 0 D"
    and eq: "AE w in M. \<forall>t\<ge>0. D t w = (S t w)^2 - R t w"
    and paths: "AE w in M. R 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. R t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> R s w \<le> R t w)"
  obtains P where "ito_driver M F S P" "AE w in M. \<forall>t\<ge>0. P t w = R t w"
proof -
  interpret S: martingale M F 0 S by (rule S)
  interpret D: martingale M F 0 D by (rule D)
  have Sa: "adapted F S borel" and Da: "adapted F D borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF S.adapted_process_axioms],
        rule adapted_iff_afp_adapted_process[THEN iffD2, OF D.adapted_process_axioms])
  let ?Q = "\<lambda>t w. (S t w)^2 - D t w"
  have Qa: "adapted F ?Q borel" unfolding power2_eq_square
    by (rule adapted_real_diff[OF adapted_real_mult[OF Sa Sa] Da])
  have qe: "AE w in M. \<forall>t\<ge>0. ?Q t w = R t w" using eq by eventually_elim simp
  have qc: "AE w in M. continuous_on {0..} (\<lambda>t. ?Q t w)"
    using qe paths by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. R t w"], auto)
  obtain P where p: "predictable_process M F 0 P" and pe: "AE w in M. \<forall>t\<ge>0. P t w = ?Q t w"
    by (rule AE_continuous_adapted_predictable_version[OF Qa qc])
  interpret P: predictable_process M F 0 P by (rule p)
  have Pa: "adapted F P borel" by (rule adapted_iff_afp_adapted_process[THEN iffD2, OF P.adapted_process_axioms])
  have pi: "integrable M (P t)" if t: "0 \<le> t" for t
    by (rule integrable_cong_AE_imp[OF Bochner_Integration.integrable_diff[OF sq[OF t] D.integrable[OF t]]
          measurable_F_imp_M[OF adaptedD[OF Pa t]]])
      (use pe in \<open>eventually_elim, auto simp: t\<close>)
  have pr: "AE w in M. \<forall>t\<ge>0. P t w = R t w" using pe qe by eventually_elim simp
  have pp: "AE w in M. P 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. P t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> P s w \<le> P t w)"
    using pr paths by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. R t w"], auto)
  have cm: "martingale M F 0 (\<lambda>t w. (S t w)^2 - P t w)"
  proof (rule martingale_fixed_time_AE_cong[OF D])
    show "adapted F (\<lambda>t w. (S t w)^2 - P t w) borel" unfolding power2_eq_square
      by (rule adapted_real_diff[OF adapted_real_mult[OF Sa Sa] Pa])
    show "AE w in M. D t w = (S t w)^2 - P t w" if "0 \<le> t" for t
      using pe by eventually_elim (simp add: that)
  qed
  have "ito_driver M F S P"
    by (intro ito_driver.intro filtered_probability_space_axioms ito_driver_axioms.intro S sq sc p pp pi cm)
  then show thesis by (rule that[OF _ pr])
qed

text \<open>Compare witnesses on pairwise minimum stops, then remove the stops
  using both exhaustions. The competing clock need not itself be measurable:
  the conclusion identifies it with the predictable path-energy version.
  Witness agreement is simultaneous in time, so it permits random sampling.\<close>
lemma local_ito_integral_rep_bracket_unique:
  fixes \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes J: "local_ito_integral_rep M F X A H J"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_path_energy H (real (Suc n)) w < top"
    and L: "AE w in M. L 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. L t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> L s w \<le> L t w)"
    and stop: "\<And>j. ito_stopping_time M F (\<sigma> j)"
    and ex: "AE w in M. \<forall>t\<ge>0. \<exists>j. ennreal t < \<sigma> j w"
    and C: "\<And>j. martingale M F 0 (C j)"
    and Ceq: "\<And>j. AE w in M. \<forall>t\<ge>0. C j t w = (J (ito_stop (\<sigma> j) t w) w)^2 - L (ito_stop (\<sigma> j) t w) w"
  shows "AE w in M. \<forall>t\<ge>0. L t w = enn2real (ito_path_energy H t w)"
proof -
  let ?S = "\<lambda>Y \<rho> t w. Y (ito_stop \<rho> t w) w"
  obtain K where K: "ito_bracket M F K"
    and ke: "AE w in M. \<forall>t\<ge>0. ito_path_energy H t w < top \<and> K t w = enn2real (ito_path_energy H t w)"
    and km: "\<And>\<tau> U B i. local_ito_integral_stages M F X A H \<tau> U B \<Longrightarrow>
      martingale M F 0 (\<lambda>t w. (?S J (\<tau> i) t w)^2 - ?S K (\<tau> i) t w)"
    by (rule local_ito_integral_rep_bracket[OF J H fin]) blast
  obtain \<tau> U B where st: "local_ito_integral_stages M F X A H \<tau> U B"
    and jc: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    using J unfolding local_ito_integral_rep_def by blast
  note stage = local_ito_integral_stagesD[OF st]
  have stopped_paths: "AE w in M. ?S R \<rho> 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?S R \<rho> t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?S R \<rho> s w \<le> ?S R \<rho> t w)"
    if "AE w in M. R 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. R t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> R s w \<le> R t w)"
    for R :: "real \<Rightarrow> 'a \<Rightarrow> real" and \<rho>
    using that
  proof eventually_elim
    fix w assume paths: "R 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. R t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> R s w \<le> R t w)"
    have m: "R s w \<le> R t w" if "0 \<le> s" "s \<le> t" for s t using paths that by blast
    show "?S R \<rho> 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?S R \<rho> t w) \<and>
      (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> ?S R \<rho> s w \<le> ?S R \<rho> t w)"
      using paths by (simp add: continuous_on_ito_stop m[OF ito_stop_nonneg monoD[OF ito_stop_mono]])
  qed
  let ?d = "\<lambda>i j w. min (\<tau> i w) (\<sigma> j w)"
  have compare: "AE w in M. \<forall>t\<ge>0. ?S L (?d i j) t w = ?S K (?d i j) t w" for i j
  proof -
    let ?Y = "?S J (\<tau> i)" and ?R = "?S K (\<tau> i)"
    have ys: "integrable M (\<lambda>w. (?Y t w)^2)" if t: "0 \<le> t" for t
    proof -
      interpret T: ito_horizon M F "U i" "B i" t
        by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro t)
      obtain f where cls: "T.ito_integral_at (case_prod H) t = ito_L2_class M f"
        by (rule T.ito_terminal_integral_L2[OF stage(6)[OF t]]) blast
      have "?Y t \<in> T.ito_integral_at (case_prod H) t"
        by (rule local_ito_integral_rep_stopped(1)[OF J st t])
      then show ?thesis unfolding cls by (simp add: ito_L2_class_def ito_L2_space_iff)
    qed
    have yc: "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)"
      using jc by eventually_elim (rule continuous_on_ito_stop[where Y=J])
    have de: "AE w in M. \<forall>t\<ge>0. (?Y t w)^2 - ?R t w = (?Y t w)^2 - ?R t w" by simp
    obtain P where P: "ito_driver M F ?Y P" and pe: "AE w in M. \<forall>t\<ge>0. P t w = ?R t w"
      by (rule ito_driver_from_compensated_witness[OF local_ito_integral_rep_stopped(2)[OF J st]
          ys yc km[OF st, of i] de stopped_paths[OF ito_bracket.A_paths[OF K]]])
    obtain V P0 where V: "ito_driver M F V P0" and ve: "AE w in M. \<forall>t\<ge>0.
        V t w = ?S ?Y (\<sigma> j) t w \<and> P0 t w = ?S P (\<sigma> j) t w"
      by (rule ito_driver.ito_stopped_driver[OF P stop])
    have v: "AE w in M. \<forall>t\<ge>0. V t w = ?S J (?d i j) t w \<and> P0 t w = ?S K (?d i j) t w"
      using ve pe by eventually_elim (auto simp: ito_stop_min min.commute)
    have cc: "AE w in M. continuous_on {0..} (\<lambda>t. C j t w)"
      using jc L Ceq[of j] by eventually_elim
        (subst continuous_on_cong[where g="\<lambda>t. (?S J (\<sigma> j) t w)^2 - ?S L (\<sigma> j) t w"],
          auto intro!: continuous_intros continuous_on_ito_stop)
    obtain Q where qm: "martingale M F 0 (?S Q (\<tau> i))"
      and qe: "AE w in M. \<forall>t\<ge>0. ?S Q (\<tau> i) t w = ?S (C j) (\<tau> i) t w"
      by (rule martingale_ito_stop_predictable_version[OF stage(1) C cc]) blast
    have dq: "AE w in M. \<forall>t\<ge>0. ?S Q (\<tau> i) t w = (V t w)^2 - ?S L (?d i j) t w"
      using v qe Ceq[of j] by eventually_elim (auto simp: ito_stop_min)
    obtain P1 where P1: "ito_driver M F V P1" and p1: "AE w in M. \<forall>t\<ge>0. P1 t w = ?S L (?d i j) t w"
      by (rule ito_driver_from_compensated_witness[OF ito_driver.X_martingale[OF V]
          ito_driver.X_square_integrable[OF V] ito_driver.X_continuous[OF V] qm dq stopped_paths[OF L]])
    show ?thesis using ito_driver.supplied_bracket_unique[OF V P1] v p1 by eventually_elim simp
  qed
  have all: "AE w in M. \<forall>i j. \<forall>t\<ge>0. ?S L (?d i j) t w = ?S K (?d i j) t w"
    unfolding AE_all_countable by (intro allI compare)
  have "AE w in M. \<forall>t\<ge>0. L t w = K t w"
    using all stage(3) ex
  proof eventually_elim
    fix w assume eq: "\<forall>i j. \<forall>t\<ge>0. ?S L (?d i j) t w = ?S K (?d i j) t w"
      and et: "\<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w" and es: "\<forall>t\<ge>0. \<exists>j. ennreal t < \<sigma> j w"
    show "\<forall>t\<ge>0. L t w = K t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain i j where i: "ennreal t < \<tau> i w" and j: "ennreal t < \<sigma> j w" using et es t by blast
      have "ito_stop (?d i j) t w = t"
        by (rule ito_stop_unreached[OF t]) (simp add: less_imp_le[OF i] less_imp_le[OF j])
      then show "L t w = K t w" using eq[rule_format, OF t, of i j] by simp
    qed
  qed
  then show ?thesis using ke by eventually_elim auto
qed

end

end

subsection \<open>Deterministic capped Taylor expansion\<close>

definition scalar_taylor_time_residual where
  "scalar_taylor_time_residual f ft (p::real) q (x::real) z = f q z - f p z - ft p x * (q - p)"

definition scalar_taylor_space_residual where
  "scalar_taylor_space_residual f fx fxx (p::real) (x::real) z =
    f p z - f p x - fx p x * (z - x) - fxx p x / 2 * (z - x)^2"

text \<open>The time expansion uses the right state, and the space expansion uses
  the left time. Both residuals vanish when the capped ends coincide.\<close>
definition capped_dyadic_taylor_remainder where
  "capped_dyadic_taylor_remainder T Y f ft fx fxx n t =
    (let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. scalar_taylor_time_residual f ft (c k) (c (Suc k)) (Y (c k)) (Y (c (Suc k))) +
        scalar_taylor_space_residual f fx fxx (c k) (Y (c k)) (Y (c (Suc k))))"

lemma capped_dyadic_taylor_remainder_zero [simp]:
  "capped_dyadic_taylor_remainder 0 Y f ft fx fxx n t = 0"
  "0 \<le> T \<Longrightarrow> capped_dyadic_taylor_remainder T Y f ft fx fxx n 0 = 0"
  by (simp_all add: capped_dyadic_taylor_remainder_def scalar_taylor_time_residual_def
      scalar_taylor_space_residual_def min.absorb1)

context
begin

private lemma scalar_taylor_time_witness:
  assumes pq: "p \<le> q" and der: "\<And>s. s \<in> {p..q} \<Longrightarrow> ((\<lambda>u. f u z) has_real_derivative ft s z) (at s)"
  obtains s where "s \<in> {p..q}"
    "scalar_taylor_time_residual f ft p q x z = (ft s z - ft p x) * (q - p)"
proof (cases "p = q")
  case True
  show thesis by (rule that[of p]) (simp_all add: True scalar_taylor_time_residual_def)
next
  case False
  then have lt: "p < q" using pq by simp
  obtain s where s: "p < s" "s < q" and eq: "f q z - f p z = (q - p) * ft s z"
    using MVT2[OF lt, of "\<lambda>u. f u z" "\<lambda>s. ft s z"] der by auto
  show thesis by (rule that[of s]) (use s eq in \<open>auto simp: scalar_taylor_time_residual_def algebra_simps\<close>)
qed

private lemma scalar_taylor_space_witness:
  assumes x: "x \<in> {L..U}" and z: "z \<in> {L..U}"
    and dx: "\<And>u. u \<in> {L..U} \<Longrightarrow> (f p has_real_derivative fx p u) (at u)"
    and dxx: "\<And>u. u \<in> {L..U} \<Longrightarrow> (fx p has_real_derivative fxx p u) (at u)"
  obtains u where "u \<in> {L..U}" "\<bar>u - x\<bar> \<le> \<bar>z - x\<bar>"
    "scalar_taylor_space_residual f fx fxx p x z = (fxx p u - fxx p x) / 2 * (z - x)^2"
proof (cases "x = z")
  case True
  show thesis by (rule that[OF x]) (simp_all add: True scalar_taylor_space_residual_def)
next
  case False
  let ?D = "\<lambda>m::nat. if m = 0 then f p else if m = 1 then fx p else fxx p"
  have der: "\<forall>m u. m < 2 \<and> L \<le> u \<and> u \<le> U \<longrightarrow> (?D m has_real_derivative ?D (Suc m) u) (at u)"
    using dx dxx by (auto simp: numeral_2_eq_2 less_Suc_eq)
  have "\<exists>u. (if z < x then z < u \<and> u < x else x < u \<and> u < z) \<and>
      f p z = (\<Sum>m<2. (?D m x / fact m) * (z - x)^m) + (?D 2 u / fact 2) * (z - x)^2"
    by (rule Taylor[where a=L and b=U, OF _ _ der]) (use x z False in auto)
  then obtain u where u: "if z < x then z < u \<and> u < x else x < u \<and> u < z"
    and eq: "f p z = f p x + fx p x * (z - x) + fxx p u / 2 * (z - x)^2"
    by (auto simp: numeral_2_eq_2 sum.lessThan_Suc)
  show thesis
  proof (rule that[of u])
    show "u \<in> {L..U}" "\<bar>u - x\<bar> \<le> \<bar>z - x\<bar>" using u x z by (auto split: if_splits; linarith)+
    show "scalar_taylor_space_residual f fx fxx p x z = (fxx p u - fxx p x) / 2 * (z - x)^2"
      unfolding scalar_taylor_space_residual_def by (subst eq) (simp add: algebra_simps diff_divide_distrib)
  qed
qed

lemma capped_dyadic_taylor_telescope:
  assumes t: "t \<in> {0..T}"
  shows "f t (Y t) - f 0 (Y 0) =
    capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s)) id n t +
    capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) Y n t +
    capped_dyadic_weighted_qvar (\<lambda>s (_::unit). Y s) T (\<lambda>s _. fxx s (Y s)) n t () / 2 +
    capped_dyadic_taylor_remainder T Y f ft fx fxx n t"
proof -
  let ?c = "\<lambda>k::nat. min t (T * real k / 2^n)"
  let ?x = "\<lambda>k. Y (?c k)"
  let ?F = "\<lambda>k. f (?c k) (?x k)"
  let ?d = "\<lambda>k. ?c (Suc k) - ?c k" and ?e = "\<lambda>k. ?x (Suc k) - ?x k"
  let ?rt = "\<lambda>k. scalar_taylor_time_residual f ft (?c k) (?c (Suc k)) (?x k) (?x (Suc k))"
  let ?rx = "\<lambda>k. scalar_taylor_space_residual f fx fxx (?c k) (?x k) (?x (Suc k))"
  have c: "?c 0 = 0" "?c (2^n) = t" using t by (simp_all add: min.absorb1 min.absorb2)
  have eq: "?F (Suc k) - ?F k = ft (?c k) (?x k) * ?d k + fx (?c k) (?x k) * ?e k +
      (fxx (?c k) (?x k) * (?e k)^2) / 2 + (?rt k + ?rx k)" for k
    unfolding scalar_taylor_time_residual_def scalar_taylor_space_residual_def
    by (simp add: algebra_simps times_divide_eq_left)
  have "(\<Sum>k<2^n. ?F (Suc k) - ?F k) = f t (Y t) - f 0 (Y 0)"
    by (simp only: sum_lessThan_telescope[where f="?F"] c)
  then show ?thesis unfolding eq sum.distrib sum_divide_distrib[symmetric] capped_dyadic_stieltjes_sum_def
      capped_dyadic_weighted_qvar_def capped_dyadic_taylor_remainder_def Let_def
    using t by (simp add: max.absorb2 id_def sum.distrib)
qed

lemma capped_dyadic_taylor_telescope_drift:
  fixes y :: real and V J :: "real \<Rightarrow> real"
  assumes t: "t \<in> {0..T}"
  defines "Y \<equiv> \<lambda>s. y + V s + J s"
  shows "f t (Y t) - f 0 (Y 0) =
    capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s)) id n t +
    capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) V n t +
    capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) J n t +
    capped_dyadic_weighted_qvar (\<lambda>s (_::unit). Y s) T (\<lambda>s _. fxx s (Y s)) n t () / 2 +
    capped_dyadic_taylor_remainder T Y f ft fx fxx n t"
proof -
  have "capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) Y n t =
      capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) V n t +
      capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) J n t"
    unfolding capped_dyadic_stieltjes_sum_def Let_def Y_def
    by (simp add: algebra_simps sum.distrib sum_subtractf)
  with capped_dyadic_taylor_telescope[OF t, of f Y ft n fx fxx] show ?thesis by linarith
qed

lemma capped_dyadic_taylor_remainder_bound:
  fixes Y :: "real \<Rightarrow> real"
  assumes t: "t \<in> {0..T}" and Y: "Y ` {0..T} \<subseteq> {L..U}"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> x \<in> {L..U} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> x \<in> {L..U} \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> x \<in> {L..U} \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and path_osc: "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s \<le> T / 2^n \<Longrightarrow> dist (Y u) (Y s) \<le> hY"
    and time_osc: "\<And>s u x z. (s,x) \<in> {0..T} \<times> {L..U} \<Longrightarrow> (u,z) \<in> {0..T} \<times> {L..U} \<Longrightarrow>
      dist (u,z) (s,x) \<le> T / 2^n + hY \<Longrightarrow> dist (ft u z) (ft s x) \<le> bt"
    and space_osc: "\<And>s x z. (s,x) \<in> {0..T} \<times> {L..U} \<Longrightarrow> (s,z) \<in> {0..T} \<times> {L..U} \<Longrightarrow>
      dist z x \<le> hY \<Longrightarrow> dist (fxx s z) (fxx s x) \<le> bx"
  shows "\<bar>capped_dyadic_taylor_remainder T Y f ft fx fxx n t\<bar> \<le>
    bt * T + bx / 2 * capped_dyadic_qvar (\<lambda>s (_::unit). Y s) T n t ()"
proof -
  let ?p = "\<lambda>k::nat. T * real k / 2^n"
  let ?c = "\<lambda>k. min t (?p k)"
  let ?x = "\<lambda>k. Y (?c k)"
  let ?d = "\<lambda>k. ?c (Suc k) - ?c k" and ?e = "\<lambda>k. ?x (Suc k) - ?x k"
  let ?rt = "\<lambda>k. scalar_taylor_time_residual f ft (?c k) (?c (Suc k)) (?x k) (?x (Suc k))"
  let ?rx = "\<lambda>k. scalar_taylor_space_residual f fx fxx (?c k) (?x k) (?x (Suc k))"
  have T: "0 \<le> T" using t by auto
  have p: "mono ?p" using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have c: "mono ?c" by (intro monoI min.mono order_refl monoD[OF p])
  have cv: "?c k \<in> {0..T}" for k using t T by auto
  then have xv: "?x k \<in> {L..U}" for k using Y by blast
  have step: "0 \<le> ?d k" "?d k \<le> T / 2^n" for k
  proof -
    show "0 \<le> ?d k" using monoD[OF c, of k "Suc k"] by simp
    have "?d k \<le> ?p (Suc k) - ?p k" using monoD[OF p, of k "Suc k"] by (auto simp: min_def)
    also have "\<dots> = T / 2^n" by (simp add: diff_divide_distrib[symmetric] algebra_simps)
    finally show "?d k \<le> T / 2^n" .
  qed
  have cell: "\<bar>?rt k + ?rx k\<bar> \<le> bt * ?d k + bx / 2 * (?e k)^2" for k
  proof -
    let ?a = "?c k" and ?b = "?c (Suc k)" and ?y = "?x k" and ?z = "?x (Suc k)"
    have ev: "dist ?z ?y \<le> hY" by (rule path_osc[OF cv cv]) (simp only: dist_real_def abs_of_nonneg[OF step(1)] step(2))
    obtain s where s: "s \<in> {?a..?b}" and rt: "?rt k = (ft s ?z - ft ?a ?y) * ?d k"
    proof (rule scalar_taylor_time_witness)
      show "?a \<le> ?b" by (rule monoD[OF c]) simp
      show "((\<lambda>u. f u ?z) has_real_derivative ft s ?z) (at s)" if "s \<in> {?a..?b}" for s
        by (rule dt[OF _ xv]) (use cv[of k] cv[of "Suc k"] that in auto)
    qed
    obtain u where u: "u \<in> {L..U}" and uv: "\<bar>u - ?y\<bar> \<le> \<bar>?e k\<bar>"
      and rx: "?rx k = (fxx ?a u - fxx ?a ?y) / 2 * (?e k)^2"
      by (rule scalar_taylor_space_witness[where f=f and fx=fx and fxx=fxx and p="?a", OF xv[of k] xv[of "Suc k"] dx[OF cv[of k]] dxx[OF cv[of k]]])
    have sr: "s \<in> {0..T}" using s cv[of k] cv[of "Suc k"] by auto
    have sd: "dist s ?a \<le> T / 2^n" using s step(2)[of k] by (auto simp: dist_real_def)
    have dis: "dist (s,?z) (?a,?y) \<le> T / 2^n + hY"
      unfolding dist_Pair_Pair by (rule order_trans[OF sqrt_sum_squares_le_sum add_mono[OF sd ev]]) simp_all
    have at: "\<bar>ft s ?z - ft ?a ?y\<bar> \<le> bt"
      unfolding dist_real_def[symmetric]
      by (rule time_osc[OF _ _ dis]) (use cv[of k] xv[of k] xv[of "Suc k"] sr in simp_all)
    have ax: "\<bar>fxx ?a u - fxx ?a ?y\<bar> \<le> bx"
      unfolding dist_real_def[symmetric]
      by (rule space_osc) (use cv[of k] xv[of k] u uv ev in \<open>auto simp: dist_real_def intro: order_trans\<close>)
    have "\<bar>?rt k + ?rx k\<bar> \<le> \<bar>?rt k\<bar> + \<bar>?rx k\<bar>" by (rule abs_triangle_ineq)
    also have "\<dots> \<le> bt * ?d k + bx / 2 * (?e k)^2"
      unfolding rt rx by (simp only: abs_mult abs_divide abs_of_nonneg[OF step(1)] abs_of_nonneg[OF zero_le_power2]
        abs_of_nonneg[OF zero_le_numeral], intro add_mono mult_right_mono divide_right_mono at ax step(1) zero_le_power2, simp only: zero_le_numeral)
    finally show ?thesis .
  qed
  have ends: "?c 0 = 0" "?c (2^n) = t" using t by (simp_all add: min.absorb1 min.absorb2)
  have "\<bar>(\<Sum>k<2^n. ?rt k + ?rx k)\<bar> \<le> (\<Sum>k<2^n. \<bar>?rt k + ?rx k\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>k<2^n. bt * ?d k + bx / 2 * (?e k)^2)" by (intro sum_mono cell)
  also have "\<dots> = bt * t + bx / 2 * capped_dyadic_qvar (\<lambda>s (_::unit). Y s) T n t ()"
    unfolding sum.distrib sum_distrib_left[symmetric] capped_dyadic_qvar_def qvar_def
    by (simp only: sum_lessThan_telescope[where f="?c"] ends diff_zero)
  also have "\<dots> \<le> bt * T + bx / 2 * capped_dyadic_qvar (\<lambda>s (_::unit). Y s) T n t ()"
  proof (intro add_right_mono mult_left_mono)
    show "t \<le> T" using t by simp
    have "0 \<le> hY" using path_osc[OF cv[of 0] cv[of 0]] T by simp
    then have "dist (ft 0 (Y 0)) (ft 0 (Y 0)) \<le> bt"
      by (intro time_osc) (use cv[of 0] xv[of 0] T ends in auto)
    then show "0 \<le> bt" by simp
  qed
  finally show ?thesis unfolding capped_dyadic_taylor_remainder_def Let_def .
qed

end

text \<open>The quadratic-sum bound is needed at every prefix on the chosen
  sequence, not just at the terminal time. The unfinished squared increment
  can decrease within a cell.\<close>
lemma capped_dyadic_taylor_remainder_uniform:
  fixes Y :: "real \<Rightarrow> real"
  assumes T: "0 \<le> T" and Y: "continuous_on {0..T} Y" "Y ` {0..T} \<subseteq> {L..U}"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> x \<in> {L..U} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> x \<in> {L..U} \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> x \<in> {L..U} \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cxx: "continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
    and r: "strict_mono r"
    and B: "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar (\<lambda>s (_::unit). Y s) T (r j) t () \<le> B"
  shows "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_taylor_remainder T Y f ft fx fxx (r j) t) (\<lambda>_. 0) sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  let ?Q = "\<lambda>j t. capped_dyadic_qvar (\<lambda>s (_::unit). Y s) T (r j) t ()"
  let ?D = "{0..T} \<times> {L..U}"
  let ?C = "T + \<bar>B\<bar> + 1"
  let ?a = "e / ?C"
  have C: "0 < ?C" using T by simp
  have a: "0 < ?a" using C e by simp
  have scale: "?a * T + ?a / 2 * B < e"
  proof -
    have "T + B / 2 < ?C" using abs_ge_self[of B] abs_ge_zero[of B] by linarith
    then have "?a * (T + B / 2) < ?a * ?C" by (rule mult_strict_left_mono[OF _ a])
    then have "?a * (T + B / 2) < e"
      by (simp only: times_divide_eq_left nonzero_mult_div_cancel_right[OF less_imp_neq[OF C, symmetric]])
    then show ?thesis by (simp only: distrib_left times_divide_eq_left times_divide_eq_right)
  qed
  have D: "compact ?D" by (intro compact_Times compact_Icc)
  have osc: "\<exists>d>0. \<forall>v\<in>?D. \<forall>u\<in>?D. dist u v < d \<longrightarrow> dist (g u) (g v) < ?a"
    if "continuous_on ?D g" for g :: "real \<times> real \<Rightarrow> real"
    by (rule compact_uniformly_continuous[OF that D, unfolded uniformly_continuous_on_def, rule_format, OF a])
  obtain dtol xtol where tol: "0 < dtol" "0 < xtol"
    and tosc: "\<And>v u. v \<in> ?D \<Longrightarrow> u \<in> ?D \<Longrightarrow> dist u v < dtol \<Longrightarrow> dist (case_prod ft u) (case_prod ft v) < ?a"
    and xosc: "\<And>v u. v \<in> ?D \<Longrightarrow> u \<in> ?D \<Longrightarrow> dist u v < xtol \<Longrightarrow> dist (case_prod fxx u) (case_prod fxx v) < ?a"
    using osc[OF ct] osc[OF cxx] by blast
  let ?hY = "min dtol xtol / 2"
  have hY: "0 < ?hY" using tol by simp
  obtain h where h: "0 < h" and inc:
    "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s < h \<Longrightarrow> dist (Y u) (Y s) < ?hY"
    using uniformly_continuous_onE[OF compact_uniformly_continuous[OF Y(1) compact_Icc] hY] by blast
  have hmin: "0 < min h ?hY" using h hY by simp
  have "(\<lambda>n. T / (2::real)^n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
  from tendstoD[OF this hmin] have mesh: "\<forall>\<^sub>F n in sequentially. T / 2^n < min h ?hY"
    using T by (auto elim!: eventually_mono simp: dist_real_def abs_of_nonneg)
  from eventually_subseq[OF r mesh] B
  show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. dist (capped_dyadic_taylor_remainder T Y f ft fx fxx (r j) t) 0 < e"
  proof eventually_elim
    fix j assume mesh: "T / 2^r j < min h ?hY" and Q: "\<forall>t\<in>{0..T}. ?Q j t \<le> B"
    show "\<forall>t\<in>{0..T}. dist (capped_dyadic_taylor_remainder T Y f ft fx fxx (r j) t) 0 < e"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      have "\<bar>capped_dyadic_taylor_remainder T Y f ft fx fxx (r j) t\<bar> \<le> ?a * T + ?a / 2 * ?Q j t"
      proof (rule capped_dyadic_taylor_remainder_bound[OF t Y(2) dt dx dxx, where hY="?hY"])
        show "dist (Y u) (Y s) \<le> ?hY" if su: "s \<in> {0..T}" "u \<in> {0..T}" and d: "dist u s \<le> T / 2^r j" for s u
          by (rule less_imp_le[OF inc[OF su]]) (use d mesh in linarith)
        show "dist (ft u z) (ft s x) \<le> ?a" if su: "(s,x) \<in> ?D" "(u,z) \<in> ?D"
          and d: "dist (u,z) (s,x) \<le> T / 2^r j + ?hY" for s u x z
        proof -
          have "dist (u,z) (s,x) < dtol" using d mesh by linarith
          from tosc[OF su this] show ?thesis by simp
        qed
        show "dist (fxx s z) (fxx s x) \<le> ?a" if xz: "(s,x) \<in> ?D" "(s,z) \<in> ?D"
          and d: "dist z x \<le> ?hY" for s x z
        proof -
          have "dist z x < xtol" using d tol by linarith
          then have "dist (s,z) (s,x) < xtol" by (simp add: dist_Pair_Pair)
          from xosc[OF xz this] show ?thesis by simp
        qed
      qed
      also have "\<dots> \<le> ?a * T + ?a / 2 * B"
        by (intro add_left_mono mult_left_mono Q[rule_format, OF t]) (rule divide_nonneg_nonneg[OF less_imp_le[OF a]], simp only: zero_le_numeral)
      also have "\<dots> < e" by (rule scale)
      finally show "dist (capped_dyadic_taylor_remainder T Y f ft fx fxx (r j) t) 0 < e" by (simp add: dist_real_def)
    qed
  qed
qed

lemma capped_dyadic_weighted_qvar_one [simp]:
  "capped_dyadic_weighted_qvar Y T (\<lambda>_ _. 1) n t w = capped_dyadic_qvar Y T n t w"
  by (simp add: capped_dyadic_weighted_qvar_def capped_dyadic_qvar_def qvar_def)

lemma capped_dyadic_qvar_eventually_bounded:
  assumes K: "continuous_on {0..T} K"
    and Q: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar Y T (r j) t w) K sequentially"
  obtains B where "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar Y T (r j) t w \<le> B"
proof -
  obtain B where B: "\<And>t. t \<in> {0..T} \<Longrightarrow> \<bar>K t\<bar> \<le> B"
    using continuous_on_compact_bound[OF compact_Icc K] by (auto simp: real_norm_def)
  show thesis
  proof (rule that[of "B + 1"])
    from uniform_limitD[OF Q zero_less_one] show
      "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar Y T (r j) t w \<le> B + 1"
    proof eventually_elim
      fix j assume q: "\<forall>t\<in>{0..T}. dist (capped_dyadic_qvar Y T (r j) t w) (K t) < 1"
      show "\<forall>t\<in>{0..T}. capped_dyadic_qvar Y T (r j) t w \<le> B + 1"
      proof (intro ballI)
        fix t assume t: "t \<in> {0..T}"
        from q[rule_format, OF t] B[OF t] show "capped_dyadic_qvar Y T (r j) t w \<le> B + 1"
          unfolding dist_real_def abs_le_iff abs_less_iff by linarith
      qed
    qed
  qed
qed

lemma continuous_on_scalar_taylor_weight:
  assumes Y: "continuous_on {0..T} Y" "Y ` {0..T} \<subseteq> {L..U}"
    and G: "continuous_on ({0..T} \<times> {L..U}) (case_prod g)"
  shows "continuous_on {0..T} (\<lambda>s. g s (Y s))"
  using continuous_on_compose2[OF G continuous_on_Pair[OF continuous_on_id Y(1)]] Y(2)
  by auto

lemma capped_dyadic_taylor_time_drift_limits:
  assumes T: "0 \<le> T" and Y: "continuous_on {0..T} Y" "Y ` {0..T} \<subseteq> {L..U}"
    and ct: "continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and V: "continuous_on {0..T} V" "ito_bounded_variation V T"
  shows "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s)) id)
      (\<lambda>t. LINT s:{0<..t}|lborel. ft s (Y s)) sequentially"
    and "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) V)
      (signed_stieltjes_integral T (\<lambda>s. fx s (Y s)) V) sequentially"
proof -
  let ?g = "\<lambda>s. ft s (Y s)"
  let ?Z = "interval_measure (\<lambda>_::real. 0)"
  have zero: "(LINT s:{0<..t}|?Z. ?g s) = 0" for t
  proof -
    have "{0<..t} \<in> null_sets ?Z"
      by (cases "0 \<le> t") (simp_all add: null_sets_def emeasure_interval_measure_Ioc continuous_const)
    then have "AE s in ?Z. s \<notin> {0<..t}" by (rule AE_not_in)
    then have "AE s in ?Z. indicator {0<..t} s *\<^sub>R ?g s = 0"
      by eventually_elim (simp add: indicator_def)
    then show ?thesis unfolding set_lebesgue_integral_def by (rule integral_eq_zero_AE)
  qed
  have "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T ?g id)
      (\<lambda>t. (LINT s:{0<..t}|interval_measure id. ?g s) - (LINT s:{0<..t}|?Z. ?g s)) sequentially"
    by (rule capped_dyadic_stieltjes_sum_uniform_signed[OF T continuous_on_scalar_taylor_weight[OF Y ct]])
      (auto simp: mono_def id_def intro!: continuous_intros)
  then show "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T ?g id)
      (\<lambda>t. LINT s:{0<..t}|lborel. ?g s) sequentially"
    by (simp add: zero lborel_eq_real id_def)
  show "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T (\<lambda>s. fx s (Y s)) V)
      (signed_stieltjes_integral T (\<lambda>s. fx s (Y s)) V) sequentially"
    by (rule signed_stieltjes_integral_uniform[OF T continuous_on_scalar_taylor_weight[OF Y cx] V])
qed
subsection \<open>Finite-horizon scalar Itô formula\<close>

context ito_horizon
begin

text \<open>The driver and clock are supplied. In particular, one may first use
  \<open>ito_integral_process_bracket_exists\<close> and then interpret this horizon
  with its actual integral and bracket. Only the first spatial derivative
  along the state path needs a deterministic almost-sure compact bound.
  The initial term uses the actual state at zero, not just \<open>y\<close>.\<close>
lemma scalar_ito_formula_finite:
  fixes f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + X s w"
  assumes y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
    and bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. \<bar>fx s (Y s w)\<bar> \<le> B"
  obtains P I where
    "predictable_process M F 0 P" "AE w in M. \<forall>s\<in>{0..T}. P s w = fx s (Y s w)"
    "case_prod P \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|bracket_kernel w. fxx s (Y s w)) / 2"
proof -
  let ?g = "\<lambda>a s w. a s (Y s w)"
  interpret J: martingale M F 0 X by (rule X_martingale)
  have G: "adapted_on {0..T} F (?g fx) borel"
    unfolding adapted_on_def
  proof (intro ballI)
    fix s assume s: "s \<in> {0..T}"
    then have s0: "0 \<le> s" by simp
    have "continuous_on UNIV (fx s)"
      by (intro continuous_at_imp_continuous_on ballI, rule DERIV_isCont[OF dxx[OF s]])
    moreover have "Y s \<in> borel_measurable (F s)"
      unfolding Y_def by (intro borel_measurable_add measurable_F_mono[OF s0 y] adapted_onD[OF V s] J.adapted[OF s0])
    ultimately show "?g fx s \<in> borel_measurable (F s)"
      by (rule borel_measurable_continuous_on)
  qed
  have state: "continuous_on {0..T} (\<lambda>s. Y s w)" if
    "continuous_on {0..T} (\<lambda>s. V s w)" "continuous_on {0..T} (\<lambda>s. X s w)" for w
    unfolding Y_def by (intro continuous_intros that)
  have rect: "\<exists>L U. (\<lambda>s. Y s w) ` {0..T} \<subseteq> {L..U}" if c: "continuous_on {0..T} (\<lambda>s. Y s w)" for w
  proof -
    obtain B where B: "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (Y s w) \<le> B"
      by (rule continuous_on_compact_bound[OF compact_Icc c]) blast
    show ?thesis
    proof (rule exI[of _ "-B"], rule exI[of _ B])
      show "(\<lambda>s. Y s w) ` {0..T} \<subseteq> {-B..B}"
      proof (rule image_subsetI)
        fix s assume "s \<in> {0..T}"
        from B[OF this] show "Y s w \<in> {-B..B}" by (simp add: real_norm_def abs_le_iff)
      qed
    qed
  qed
  have weights: "AE w in M. continuous_on {0..T} (\<lambda>s. ?g fx s w) \<and> continuous_on {0..T} (\<lambda>s. ?g fxx s w)"
    using paths X_continuous
  proof eventually_elim
    fix w assume V: "continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
      and X: "continuous_on {0..} (\<lambda>s. X s w)"
    have "continuous_on {0..T} (\<lambda>s. X s w)" by (rule continuous_on_subset[OF X]) auto
    with V have Y: "continuous_on {0..T} (\<lambda>s. Y s w)" by (intro state) auto
    obtain L U where Yrange: "(\<lambda>s. Y s w) ` {0..T} \<subseteq> {L..U}" using rect[OF Y] by blast
    show "continuous_on {0..T} (\<lambda>s. ?g fx s w) \<and> continuous_on {0..T} (\<lambda>s. ?g fxx s w)"
      by (intro conjI continuous_on_scalar_taylor_weight[OF Y Yrange] cx cxx)
  qed
  obtain B where B: "0 \<le> B" and bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?g fx s w\<bar> \<le> B"
    using bound by blast
  have fx_path: "AE w in M. continuous_on {0..T} (\<lambda>s. ?g fx s w)" using weights by eventually_elim simp
  obtain P I D where P: "predictable_process M F 0 P" "AE w in M. \<forall>s\<in>{0..T}. P s w = ?g fx s w"
    and I: "case_prod P \<in> ito_L2_space bracket_energy" "progressive_process M F 0 I" "I 0 = 0"
      "\<And>t. T \<le> t \<Longrightarrow> I t = I T" "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod P) t"
    and D: "\<And>n. D n \<in> ito_L2_space M"
      "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?g fx s w) (\<lambda>s. X s w) n t - I t w\<bar> \<le> D n w"
      "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
    by (rule bounded_adapted_capped_dyadic_integral[OF G fx_path B bd]) blast
  let ?S = "\<lambda>r w j. capped_dyadic_stieltjes_sum T (\<lambda>s. ?g fx s w) (\<lambda>s. X s w) (r j)"
  let ?Q = "\<lambda>r w j t. capped_dyadic_qvar X T (r j) t w"
  obtain r where r: "strict_mono r" and SQ: "AE w in M.
    uniform_limit {0..T} (?S r w) (\<lambda>t. I t w) sequentially \<and>
    uniform_limit {0..T} (?Q r w) (\<lambda>t. A t w) sequentially"
    by (rule capped_dyadic_integral_qvar_uniform_AE_subsequence[OF D]) blast
  let ?W = "\<lambda>w t. LINT s:{0<..t}|bracket_kernel w. ?g fxx s w"
  have W: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar X T (?g fxx) (r j) t w) (?W w) sequentially"
    by (rule capped_dyadic_weighted_qvar_AE[OF horizon_nonnegative r])
      (use SQ weights in \<open>eventually_elim, simp\<close>)+
  have restrict: "uniform_limit {0..T} (\<lambda>j. h (r j)) l sequentially"
    if "uniform_limit {0..T} h l sequentially" for h :: "nat \<Rightarrow> real \<Rightarrow> real" and l
    by (rule uniform_limitI, rule eventually_subseq[OF r], rule uniform_limitD[OF that])
  show thesis
  proof (rule that[OF P I])
    from paths X_continuous A_paths SQ W
    show "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ?g ft s w) + signed_stieltjes_integral T (\<lambda>s. ?g fx s w) (\<lambda>s. V s w) t +
        I t w + ?W w t / 2"
    proof eventually_elim
      fix w assume V: "continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
        and J: "continuous_on {0..} (\<lambda>s. X s w)"
        and K: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>s. A s w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
        and SQ: "uniform_limit {0..T} (?S r w) (\<lambda>t. I t w) sequentially \<and>
          uniform_limit {0..T} (?Q r w) (\<lambda>t. A t w) sequentially"
        and W: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar X T (?g fxx) (r j) t w) (?W w) sequentially"
      have Jc: "continuous_on {0..T} (\<lambda>s. X s w)" by (rule continuous_on_subset[OF J]) auto
      have Kc: "continuous_on {0..T} (\<lambda>s. A s w)" using K by (auto intro: continuous_on_subset)
      have Vc: "continuous_on {0..T} (\<lambda>s. V s w)" and BV: "ito_bounded_variation (\<lambda>s. V s w) T" using V by auto
      have Yc: "continuous_on {0..T} (\<lambda>s. Y s w)" by (rule state[OF Vc Jc])
      obtain L U where Yrange: "(\<lambda>s. Y s w) ` {0..T} \<subseteq> {L..U}" using rect[OF Yc] by blast
      have drift_error: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar Y T G (r j) t w -
          capped_dyadic_weighted_qvar X T G (r j) t w) (\<lambda>_. 0) sequentially"
        if "continuous_on {0..T} (\<lambda>s. G s w)" for G
        unfolding Y_def
        by (rule restrict, rule capped_dyadic_weighted_qvar_finite_variation_error[where J=X and V=V and G=G and w=w,
            OF horizon_nonnegative Jc Vc BV that])
      have WY: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar Y T (?g fxx) (r j) t w) (?W w) sequentially"
        using uniform_limit_add[OF drift_error[of "?g fxx", OF continuous_on_scalar_taylor_weight[OF Yc Yrange cxx]] W] by simp
      have QY: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar Y T (r j) t w) (\<lambda>t. A t w) sequentially"
        using uniform_limit_add[OF drift_error[of "\<lambda>_ _. 1", OF continuous_on_const] SQ[THEN conjunct2]] by simp
      obtain C where C: "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          capped_dyadic_qvar (\<lambda>s (_::unit). Y s w) T (r j) t () \<le> C"
        using capped_dyadic_qvar_eventually_bounded[OF Kc QY]
        unfolding capped_dyadic_qvar_def qvar_def by blast
      have R: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_taylor_remainder T (\<lambda>s. Y s w) f ft fx fxx (r j) t)
          (\<lambda>_. 0) sequentially"
        by (rule capped_dyadic_taylor_remainder_uniform[OF horizon_nonnegative Yc Yrange _ _ _ ct cxx r C])
          (auto intro: dt dx dxx)
      note TD = capped_dyadic_taylor_time_drift_limits[OF horizon_nonnegative Yc Yrange ct cx Vc BV]
      show "\<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
          (LINT s:{0<..t}|lborel. ?g ft s w) + signed_stieltjes_integral T (\<lambda>s. ?g fx s w) (\<lambda>s. V s w) t +
          I t w + ?W w t / 2"
      proof
        fix t assume t: "t \<in> {0..T}"
        let ?time = "\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. ?g ft s w) id (r j) t"
        let ?drift = "\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. ?g fx s w) (\<lambda>s. V s w) (r j) t"
        let ?q = "\<lambda>j. capped_dyadic_weighted_qvar Y T (?g fxx) (r j) t w"
        let ?rem = "\<lambda>j. capped_dyadic_taylor_remainder T (\<lambda>s. Y s w) f ft fx fxx (r j) t"
        have eq: "?time j + ?drift j + ?S r w j t + ?q j / 2 + ?rem j = f t (Y t w) - f 0 (Y 0 w)" for j
          using capped_dyadic_taylor_telescope_drift[OF t, where y="y w" and V="\<lambda>s. V s w" and J="\<lambda>s. X s w"
              and f=f and ft=ft and fx=fx and fxx=fxx and n="r j"]
          by (simp only: Y_def capped_dyadic_weighted_qvar_def eq_commute)
        have "(\<lambda>j. ?time j + ?drift j + ?S r w j t + ?q j / 2 + ?rem j) \<longlonglongrightarrow>
            (LINT s:{0<..t}|lborel. ?g ft s w) + signed_stieltjes_integral T (\<lambda>s. ?g fx s w) (\<lambda>s. V s w) t +
            I t w + ?W w t / 2 + 0"
          by (intro tendsto_add tendsto_divide tendsto_const tendsto_uniform_limitI[OF restrict[OF TD(1)] t]
              tendsto_uniform_limitI[OF restrict[OF TD(2)] t] tendsto_uniform_limitI[OF SQ[THEN conjunct1] t]
              tendsto_uniform_limitI[OF WY t] tendsto_uniform_limitI[OF R t]) simp
        then show "f t (Y t w) - f 0 (Y 0 w) =
            (LINT s:{0<..t}|lborel. ?g ft s w) + signed_stieltjes_integral T (\<lambda>s. ?g fx s w) (\<lambda>s. V s w) t +
            I t w + ?W w t / 2"
          unfolding eq by (auto dest: LIMSEQ_unique[OF tendsto_const])
      qed
    qed
  qed
qed

text \<open>In original-driver coordinates the stochastic integrand is the
  predictable spatial weight times H, while the signed bracket weight is
  multiplied by the square of H. The progressive representative is the
  one already supplied by the finite formula in the integral's driver.\<close>
lemma scalar_ito_formula_finite_associate:
  fixes f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V J Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes H: "predictable_process M F 0 H" and h: "case_prod H \<in> ito_L2_space bracket_energy"
    and D: "ito_driver M F J K"
    and rep: "\<And>u. u \<in> {0..T} \<Longrightarrow> J u \<in> ito_integral_at (case_prod H) u"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
    and bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. \<bar>fx s (Y s w)\<bar> \<le> B"
  obtains P I where
    "predictable_process M F 0 P" "AE w in M. \<forall>s\<in>{0..T}. P s w = fx s (Y s w)"
    "(\<lambda>z. case_prod P z * case_prod H z) \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_horizon.ito_integral_at M F J K (case_prod P) t"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t"
    "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|bracket_kernel w. fxx s (Y s w) * (H s w)^2) / 2"
proof -
  interpret S: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  let ?W = "\<lambda>s w. fxx s (Y s w)"
  obtain P I where P: "predictable_process M F 0 P" "AE w in M. \<forall>s\<in>{0..T}. P s w = fx s (Y s w)"
    "case_prod P \<in> ito_L2_space S.bracket_energy"
    and I: "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
      "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> S.ito_integral_at (case_prod P) t"
    and formula: "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|S.bracket_kernel w. ?W s w) / 2"
    using S.scalar_ito_formula_finite[OF y V paths dt dx dxx ct cx cxx bound[unfolded Y_def]]
    unfolding Y_def by blast
  have W: "AE w in M. continuous_on {0..T} (\<lambda>s. ?W s w)"
    using paths S.X_continuous
  proof eventually_elim
    fix w assume V: "continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
      and J: "continuous_on {0..} (\<lambda>s. J s w)"
    have "continuous_on {0..T} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF J]) auto
    then have c: "continuous_on {0..T} (\<lambda>s. Y s w)"
      using V unfolding Y_def by (intro continuous_intros) auto
    obtain B where B: "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (Y s w) \<le> B"
      by (rule continuous_on_compact_bound[OF compact_Icc c]) blast
    have "(\<lambda>s. Y s w) ` {0..T} \<subseteq> {-B..B}"
    proof (rule image_subsetI)
      fix s assume "s \<in> {0..T}"
      from B[OF this] show "Y s w \<in> {-B..B}" by (simp add: real_norm_def abs_le_iff)
    qed
    then show "continuous_on {0..T} (\<lambda>s. ?W s w)" by (rule continuous_on_scalar_taylor_weight[OF c _ cxx])
  qed
  note subst_clock = integral_bracket_signed_substitution[OF H D clock W]
  have slice: "I t \<in> ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t" if t: "t \<in> {0..T}" for t
  proof -
    have "S.ito_integral_at (case_prod P) t = ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t"
      by (rule ito_integral_at_associate[OF H h D rep clock P(3) t]) assumption
    with I(5)[OF t] show ?thesis by simp
  qed
  show thesis
  proof (rule that[OF P(1,2) ito_associate_product_L2[OF H D clock P(3)] I(1,2) _ I(4)])
    show "I t = I T" if "T \<le> t" for t by (rule I(3)[OF that])
    show "I t \<in> S.ito_integral_at (case_prod P) t" if "t \<in> {0..T}" for t by (rule I(5)[OF that])
    show "I t \<in> ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t" if "t \<in> {0..T}" for t by (rule slice[OF that])
  next
    show "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|bracket_kernel w. ?W s w * (H s w)^2) / 2"
      using formula subst_clock by eventually_elim simp
  qed
qed

end

subsection \<open>Predictable spatial weight for the local scalar formula\<close>

context ito_bracket
begin

text \<open>Only continuity of the drift paths is used for this weight, not
  their bounded variation. The compact bound is chosen for each sample and
  horizon; it does not imply finite expected unstopped energy.\<close>
lemma scalar_ito_formula_predictable_weight:
  fixes fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V J Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes J: "local_ito_integral_rep M F X A H J"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>k::nat. AE w in M. ito_path_energy H (real (Suc k)) w < top"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and cx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
  obtains P where "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<ge>0. P s w = fx s (Y s w)"
    "predictable_process M F 0 (\<lambda>s w. P s w * H s w)"
    "AE w in M. \<forall>T\<ge>0. ito_path_energy (\<lambda>s w. P s w * H s w) T w < top"
proof -
  let ?G = "\<lambda>s w. fx s (Y s w)"
  interpret J: progressive_process M F 0 J
    using J unfolding local_ito_integral_rep_def by blast
  have jpath: "AE w in M. continuous_on {0..} (\<lambda>s. J s w)"
    using J unfolding local_ito_integral_rep_def by blast
  have G: "adapted F ?G borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix s :: real assume "s \<in> {0..}"
    then have s: "0 \<le> s" by simp
    have "continuous_on UNIV (fx s)"
      by (intro continuous_at_imp_continuous_on ballI, rule DERIV_isCont[OF dxx[OF s]])
    moreover have "Y s \<in> borel_measurable (F s)"
      unfolding Y_def by (intro borel_measurable_add measurable_F_mono[OF s y] adaptedD[OF V s] J.adapted[OF s])
    ultimately show "?G s \<in> borel_measurable (F s)" by (rule borel_measurable_continuous_on)
  qed
  have vpath: "AE w in M. \<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    unfolding AE_all_countable by (rule allI, rule paths)
  have gpath: "AE w in M. continuous_on {0..} (\<lambda>s. ?G s w)"
    using vpath jpath
  proof eventually_elim
    fix w assume v: "\<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
      and j: "continuous_on {0..} (\<lambda>s. J s w)"
    have compact_path: "continuous_on {0..real (Suc k)} (\<lambda>s. ?G s w)" for k
    proof -
      let ?T = "real (Suc k)"
      have jc: "continuous_on {0..?T} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF j]) auto
      have yc: "continuous_on {0..?T} (\<lambda>s. Y s w)"
        unfolding Y_def using v[rule_format, of k] jc by (intro continuous_intros)
      obtain b where b: "\<And>s. s \<in> {0..?T} \<Longrightarrow> norm (Y s w) \<le> b"
        by (rule continuous_on_compact_bound[OF compact_Icc yc]) blast
      have "(\<lambda>s. Y s w) ` {0..?T} \<subseteq> {-b..b}"
      proof (rule image_subsetI)
        fix s assume "s \<in> {0..?T}"
        from b[OF this] show "Y s w \<in> {-b..b}" by (simp add: abs_le_iff)
      qed
      then show ?thesis by (rule continuous_on_scalar_taylor_weight[OF yc _ cx]) simp
    qed
    show "continuous_on {0..} (\<lambda>s. ?G s w)"
    proof (rule continuous_onI)
      fix s e :: real assume s: "s \<in> {0..}" and e: "0 < e"
      obtain k :: nat where k: "s < real (Suc k)" using ito_integer_horizon_gt by blast
      let ?T = "real (Suc k)"
      have "s \<in> {0..?T}" using s k by simp
      from continuous_onE[OF compact_path this e] obtain d where d: "0 < d"
        and near: "\<And>u. u \<in> {0..?T} \<Longrightarrow> dist u s \<le> d \<Longrightarrow> dist (?G u w) (?G s w) < e" by blast
      show "\<exists>d>0. \<forall>u\<in>{0..}. dist u s < d \<longrightarrow> dist (?G u w) (?G s w) \<le> e"
      proof (intro exI[of _ "min d (?T - s)"] conjI ballI impI)
        show "0 < min d (?T - s)" using d k by simp
        fix u assume u: "u \<in> {0..}" and dist: "dist u s < min d (?T - s)"
        have "u \<in> {0..?T}" using u dist by (auto simp: dist_real_def)
        then show "dist (?G u w) (?G s w) \<le> e" by (rule less_imp_le[OF near]) (use dist in simp)
      qed
    qed
  qed
  obtain P where P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>s\<ge>0. P s w = ?G s w"
    by (rule AE_continuous_adapted_predictable_version[OF G gpath]) blast
  let ?PH = "\<lambda>s w. P s w * H s w"
  have PH: "predictable_process M F 0 ?PH"
  proof -
    have "case_prod ?PH \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF P] predictable_process.predictable[OF H]
      unfolding case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have hfin: "AE w in M. \<forall>k::nat. ito_path_energy H (real (Suc k)) w < top"
    unfolding AE_all_countable by (rule allI, rule fin)
  show thesis
  proof (rule that[OF P eq PH])
    show "AE w in M. \<forall>T\<ge>0. ito_path_energy ?PH T w < top"
      using eq gpath hfin AE_space
    proof eventually_elim
      fix w assume eq: "\<forall>s\<ge>0. P s w = ?G s w" and c: "continuous_on {0..} (\<lambda>s. ?G s w)"
        and fin: "\<forall>k::nat. ito_path_energy H (real (Suc k)) w < top" and w: "w \<in> space M"
      show "\<forall>T\<ge>0. ito_path_energy ?PH T w < top"
      proof (intro allI impI)
        fix T :: real assume T: "0 \<le> T"
        interpret T: ito_bracket_prefix M F A T
          by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
        have cT: "continuous_on {0..T} (\<lambda>s. ?G s w)" by (rule continuous_on_subset[OF c]) auto
        obtain b where b: "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (?G s w) \<le> b"
          by (rule continuous_on_compact_bound[OF compact_Icc cT]) blast
        let ?h = "\<lambda>s. ennreal ((H (max 0 (min T s)) w)^2)"
        have meas: "?h \<in> borel_measurable (T.bracket_kernel w)"
          by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
            (use predictable_clamped_slice[OF H T w] in \<open>simp cong: measurable_cong_sets\<close>)
        have "ito_path_energy ?PH T w \<le> (\<integral>\<^sup>+s. ennreal (b^2) * ?h s \<partial>T.bracket_kernel w)"
          unfolding ito_path_energy_def
        proof (rule nn_integral_mono_AE, use T.AE_bracket_kernel_horizon in eventually_elim)
          fix s assume s: "s \<in> {0<..T}"
          have "\<bar>P s w\<bar> \<le> b" using b[of s] s eq by auto
          then have "(P s w)^2 \<le> b^2" by (intro power_mono_even) simp_all
          then show "ennreal ((?PH s w)^2) \<le> ennreal (b^2) * ?h s"
            using s by (simp add: power_mult_distrib ennreal_mult mult_right_mono min.absorb2 max.absorb2)
        qed
        also have "\<dots> = ennreal (b^2) * ito_path_energy H T w"
          unfolding nn_integral_cmult[OF meas] ito_path_energy_def
          by (intro arg_cong[where f="(*) (ennreal (b^2))"] nn_integral_cong_AE)
            (use T.AE_bracket_kernel_horizon in \<open>eventually_elim, simp add: min.absorb2 max.absorb2\<close>)
        also have "\<dots> < top"
        proof -
          obtain k :: nat where k: "T \<in> {0..real (Suc k)}" by (rule ito_integer_horizon[OF T]) blast
          have "ito_path_energy H T w < top"
            by (rule path_energy_prefix_regular(1)[OF H _ w fin[rule_format, of k] k]) simp
          then show ?thesis by (simp add: ennreal_mult_less_top)
        qed
        finally show "ito_path_energy ?PH T w < top" .
      qed
    qed
  qed
qed

end

subsection \<open>Common raw stages for the two local integrals\<close>

context ito_bracket
begin

lemma scalar_ito_formula_common_stages:
  fixes X H V J P :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and fx :: "real \<Rightarrow> real \<Rightarrow> real" and y :: "'a \<Rightarrow> real"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)" and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>k::nat. AE w in M. ito_path_energy H (real (Suc k)) w < top"
    and J: "local_ito_integral_rep M F X A H J"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and vc: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and PH: "predictable_process M F 0 (\<lambda>s w. P s w * H s w)"
    and Peq: "AE w in M. \<forall>s\<ge>0. P s w = fx s (y w + V s w + J s w)"
    and cx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
  obtains \<tau> U B where
    "local_ito_integral_stages M F X A H \<tau> U B"
    "local_ito_integral_stages M F X A (\<lambda>s w. P s w * H s w) \<tau> U B"
    "\<And>n w. \<tau> n w \<le> ennreal (real (Suc n))"
    "\<And>n w. real (Suc n) < \<bar>y w + V 0 w\<bar> \<Longrightarrow> \<tau> n w = 0"
    "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. \<bar>J s w\<bar> \<le> real (Suc n)) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> \<bar>y w + V 0 w\<bar> \<le> real (Suc n) \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. \<bar>V s w - V 0 w\<bar> \<le> real (Suc n)))"
proof -
  let ?r = "\<lambda>n. real (Suc n)"
  let ?c = "\<lambda>w. y w + V 0 w"
  let ?W = "\<lambda>s w. V s w - V 0 w"
  let ?L = "\<lambda>s w. \<bar>J s w\<bar> + \<bar>?W s w\<bar>"
  let ?S = "\<lambda>t w. SUP s\<in>{0..t}. ?L s w"
  let ?K = "\<lambda>t w. enn2real (ito_path_energy H t w)"
  let ?D = "\<lambda>t w. A t w + ?K t w + ?S t w"
  let ?PH = "\<lambda>s w. P s w * H s w"
  interpret J: progressive_process M F 0 J using J unfolding local_ito_integral_rep_def by blast
  have J0: "J 0 = 0" and Jc: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    using J unfolding local_ito_integral_rep_def by blast+
  have vc_all: "AE w in M. \<forall>k::nat. continuous_on {0..?r k} (\<lambda>s. V s w)"
    unfolding AE_all_countable by (intro allI vc)
  have Vc: "AE w in M. continuous_on {0..} (\<lambda>s. V s w)"
    using vc_all
  proof eventually_elim
    fix w assume v: "\<forall>k::nat. continuous_on {0..?r k} (\<lambda>s. V s w)"
    show "continuous_on {0..} (\<lambda>s. V s w)"
    proof (rule continuous_onI)
      fix s e :: real assume s: "s \<in> {0..}" and e: "0 < e"
      obtain k where k: "s < ?r k" using ito_integer_horizon_gt by blast
      have "s \<in> {0..?r k}" using s k by simp
      from continuous_onE[OF v[rule_format, of k] this e] obtain d where d: "0 < d"
        and near: "\<And>u. u \<in> {0..?r k} \<Longrightarrow> dist u s \<le> d \<Longrightarrow> dist (V u w) (V s w) < e" by blast
      show "\<exists>d>0. \<forall>u\<in>{0..}. dist u s < d \<longrightarrow> dist (V u w) (V s w) \<le> e"
      proof (intro exI[of _ "min d (?r k - s)"] conjI ballI impI)
        show "0 < min d (?r k - s)" using d k by simp
        fix u assume u: "u \<in> {0..}" and dist: "dist u s < min d (?r k - s)"
        have "u \<in> {0..?r k}" using u dist by (auto simp: dist_real_def)
        then show "dist (V u w) (V s w) \<le> e" by (rule less_imp_le[OF near]) (use dist in simp)
      qed
    qed
  qed
  have lc: "AE w in M. continuous_on {0..} (\<lambda>t. ?L t w)"
    using Vc Jc by eventually_elim (intro continuous_intros)
  obtain k G where km: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
    and aeG: "AE w in M. w \<in> G" and good: "\<And>w. w \<in> G \<Longrightarrow> w \<in> bracket_good"
    and k: "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = ito_path_energy H q w"
    and Kfin: "\<And>t w. 0 \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ito_path_energy H t w < top"
    and Km: "\<And>s t w. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ?K s w \<le> ?K t w"
    and Kc: "\<And>w. w \<in> G \<Longrightarrow> continuous_on {0..} (\<lambda>t. ?K t w)"
    by (rule path_energy_rational_versions[OF H fin]) blast
  have Az: "A 0 w = 0" and Ac: "continuous_on {0..} (\<lambda>t. A t w)"
    and Am: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> A s w \<le> A t w" if "w \<in> G" for w
    using bracket_good_properties good[OF that] by blast+
  have An: "0 \<le> A t w" if "0 \<le> t" "w \<in> G" for t w
    using Am[OF that(2) order_refl that(1)] Az[OF that(2)] by simp
  have D0: "?D 0 w = 0" if "w \<in> G" for w using Az[OF that] by (simp add: J0)
  let ?d = "\<lambda>q w. ennreal (A q w) + k q w + (SUP s\<in>\<rat> \<inter> {0..q}. ennreal (?L s w))"
  have dm: "?d q \<in> borel_measurable (F q)" if q: "q \<in> \<rat>" "0 \<le> q" for q
  proof (intro borel_measurable_add bracket_evaluation_measurable[OF q(2), THEN measurable_compose[OF _ measurable_ennreal]] km[OF q] borel_measurable_SUP)
    show "countable (\<rat> \<inter> {0..q})" by (rule countable_subset[OF _ countable_rat]) auto
    fix s assume s: "s \<in> \<rat> \<inter> {0..q}"
    have s': "0 \<le> s" "s \<le> q" using s by auto
    have "J s \<in> borel_measurable (F q)" "V s \<in> borel_measurable (F q)" "V 0 \<in> borel_measurable (F q)"
      by (rule measurable_F_mono[OF s'(2) J.adapted[OF s'(1)]],
          rule measurable_F_mono[OF s'(2) adaptedD[OF V s'(1)]],
          rule measurable_F_mono[OF q(2) adaptedD[OF V order_refl]])
    then show "(\<lambda>w. ennreal (?L s w)) \<in> borel_measurable (F q)" by measurable
  qed
  have paths: "AE w in M. ?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
    using aeG lc
  proof eventually_elim
    fix w assume w: "w \<in> G" and lw: "continuous_on {0..} (\<lambda>t. ?L t w)"
    show "?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
      by (intro conjI D0[OF w] continuous_intros Ac[OF w] Kc[OF w] continuous_running_sup(1)[OF lw])
        (auto simp: mono_on_def intro!: add_mono Am[OF w] Km[OF _ _ w] mono_onD[OF continuous_running_sup(2)[OF lw]])
  qed
  have obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. ?d q w = ennreal (?D q w)"
    using aeG lc
  proof eventually_elim
    fix w assume w: "w \<in> G" and lw: "continuous_on {0..} (\<lambda>t. ?L t w)"
    show "\<forall>q\<in>\<rat> \<inter> {0..}. ?d q w = ennreal (?D q w)"
    proof (intro ballI)
      fix q :: real assume q: "q \<in> \<rat> \<inter> {0..}"
      then have q': "0 \<le> q" "q \<in> \<rat>" by auto
      have sn: "0 \<le> ?S q w" by (rule order_trans[OF _ continuous_running_sup(3)[OF lw q'(1)]]) simp
      have sum: "0 \<le> A q w + ?K q w" by (intro add_nonneg_nonneg An[OF q'(1) w] enn2real_nonneg)
      show "?d q w = ennreal (?D q w)"
        by (simp only: k[OF q'(2,1) w] ennreal_running_sup_rational[OF lw q'(1)]
            ennreal_plus[OF sum sn] ennreal_plus[OF An[OF q'(1) w] enn2real_nonneg] ennreal_enn2real[OF Kfin[OF q'(1) w]])
    qed
  qed
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w"
    using exhaust
  proof eventually_elim
    fix w assume r: "\<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" and s: "\<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    show "\<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w"
    proof (intro allI impI)
      fix t :: real assume "0 \<le> t"
      then obtain i j where "ennreal t < \<rho> i w" "ennreal t < \<sigma> j w" using r s by blast
      then have "ennreal t < \<rho> (max i j) w \<and> ennreal t < \<sigma> (max i j) w"
        using monoD[OF mono(1), of i "max i j" w] monoD[OF mono(2), of j "max i j" w] by (auto intro: less_le_trans)
      then show "\<exists>n. ennreal t < \<rho> n w \<and> ennreal t < \<sigma> n w" by blast
    qed
  qed
  obtain R where R: "\<And>n. ito_stopping_time M F (R n)" "\<And>w. mono (\<lambda>n. R n w)"
    "\<And>n w. R n w \<le> ennreal (?r n)" "\<And>n w. R n w \<le> \<rho> n w" "\<And>n w. R n w \<le> \<sigma> n w"
    and Re: "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
    by (rule ito_raw_monitor_exhaustion[OF dm paths obs stops mono ex]) (assumption | rule that)+
  let ?\<tau> = "\<lambda>n w. if \<bar>?c w\<bar> \<le> ?r n then R n w else 0"
  have stop: "ito_stopping_time M F (?\<tau> n)" for n
    unfolding ito_stopping_time_def
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    let ?E = "{w \<in> space M. \<bar>?c w\<bar> \<le> ?r n}"
    have c: "(\<lambda>w. \<bar>?c w\<bar>) \<in> borel_measurable (F t)"
      by (intro measurable_F_mono[OF t] borel_measurable_abs borel_measurable_add y adaptedD[OF V]) simp
    have E: "?E \<in> sets (F t)" using borel_measurable_le[OF c, of "\<lambda>_. ?r n"] by (simp add: space_F)
    have test: "{w \<in> space M. ?\<tau> n w \<le> ennreal t} =
      ({w \<in> space M. R n w \<le> ennreal t} \<inter> ?E) \<union> (space (F t) - ?E)" by (auto simp: space_F)
    show "{w \<in> space M. ?\<tau> n w \<le> ennreal t} \<in> sets (F t)"
      unfolding test by (intro sets.Un sets.Int sets.compl_sets E ito_stopping_timeD[OF R(1)[of n] t])
  qed
  have inc: "mono (\<lambda>n. ?\<tau> n w)" for w
  proof (rule monoI)
    fix n m :: nat assume nm: "n \<le> m"
    have "?r n \<le> ?r m" using nm by simp
    with monoD[OF R(2) nm, of w] show "?\<tau> n w \<le> ?\<tau> m w" by auto
  qed
  have cap: "?\<tau> n w \<le> ennreal (?r n)" and below: "?\<tau> n w \<le> \<rho> n w" "?\<tau> n w \<le> \<sigma> n w" for n w
    using R(3-5)[of n w] by simp_all
  have exhaustion: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?\<tau> n w"
    using Re
  proof eventually_elim
    fix w assume re: "(\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
    show "\<forall>t\<ge>0. \<exists>n. ennreal t < ?\<tau> n w"
    proof (intro allI impI)
      fix t :: real assume "0 \<le> t"
      then obtain i where i: "ennreal t < R i w" using re by blast
      obtain j where j: "\<bar>?c w\<bar> < ?r j" using ito_integer_horizon_gt by blast
      have "ennreal t < R (max i j) w" by (rule less_le_trans[OF i monoD[OF R(2)]]) simp
      moreover have "\<bar>?c w\<bar> \<le> ?r (max i j)" using j by linarith
      ultimately show "\<exists>n. ennreal t < ?\<tau> n w" by (intro exI[of _ "max i j"]) simp
    qed
  qed
  have stopped: "ito_stop (?\<tau> n) t w = (if \<bar>?c w\<bar> \<le> ?r n then ito_stop (R n) t w else 0)" for n t w
    by (auto simp: ito_stop_def)
  have control: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow>
      A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy H (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
    using aeG lc Re
  proof eventually_elim
    fix w assume w: "w \<in> G" and lw: "continuous_on {0..} (\<lambda>t. ?L t w)"
      and re: "(\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
        (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
    show "\<forall>n t. 0 \<le> t \<longrightarrow>
      A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy H (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
    proof (intro allI impI)
      fix n :: nat and t :: real assume t: "0 \<le> t"
      let ?u = "ito_stop (?\<tau> n) t w"
      have d: "?D ?u w \<le> ?r n"
      proof (cases "\<bar>?c w\<bar> \<le> ?r n")
        case True
        have "?D (ito_stop (R n) t w) w \<le> ?r n" using re t by blast
        then show ?thesis by (simp only: stopped True if_True)
      next
        case False
        show ?thesis unfolding stopped by (simp only: False if_False D0[OF w])
      qed
      have le: "?L s w \<le> ?S ?u w" if s: "s \<in> {0..?u}" for s
        using s by (intro order_trans[OF continuous_running_sup(3)[OF lw] mono_onD[OF continuous_running_sup(2)[OF lw]]]) auto
      have sn: "0 \<le> ?S ?u w" using le[of 0] by simp
      have an: "0 \<le> A ?u w" by (rule An[OF ito_stop_nonneg w])
      have a: "A ?u w \<le> ?r n" and h: "?K ?u w \<le> ?r n" and l: "?S ?u w \<le> ?r n"
        using d sn an enn2real_nonneg[of "ito_path_energy H ?u w"] by linarith+
      have "ito_path_energy H ?u w \<le> ennreal (?r n)"
        by (metis Kfin[OF ito_stop_nonneg w] ennreal_enn2real ennreal_leI h)
      with a le l show "A ?u w \<le> ?r n \<and> ito_path_energy H ?u w \<le> ennreal (?r n) \<and> (\<forall>s\<in>{0..?u}. ?L s w \<le> ?r n)"
        by (blast intro: order_trans)
    qed
  qed
  have bd: "AE w in M. (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. \<bar>J s w\<bar> \<le> ?r n) \<and>
      (0 < ito_stop (?\<tau> n) T w \<longrightarrow> \<bar>?c w\<bar> \<le> ?r n \<and>
        (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. \<bar>?W s w\<bar> \<le> ?r n))" if T: "0 \<le> T" for n T
    using control
  proof eventually_elim
    fix w assume ctl: "\<forall>n t. 0 \<le> t \<longrightarrow>
      A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy H (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
    let ?u = "ito_stop (?\<tau> n) T w"
    have init: "0 < ?u \<Longrightarrow> \<bar>?c w\<bar> \<le> ?r n" unfolding stopped by (auto split: if_splits)
    have b: "\<bar>J s w\<bar> \<le> ?r n" "\<bar>?W s w\<bar> \<le> ?r n" if "s \<in> {0..?u}" for s
    proof -
      have "?L s w \<le> ?r n" using ctl that T by blast
      then show "\<bar>J s w\<bar> \<le> ?r n" "\<bar>?W s w\<bar> \<le> ?r n"
        using abs_ge_zero[of "J s w"] abs_ge_zero[of "?W s w"] by linarith+
    qed
    show "(\<forall>s\<in>{0..?u}. \<bar>J s w\<bar> \<le> ?r n) \<and> (0 < ?u \<longrightarrow> \<bar>?c w\<bar> \<le> ?r n \<and> (\<forall>s\<in>{0..?u}. \<bar>?W s w\<bar> \<le> ?r n))"
      using b init by blast
  qed
  have bA: "AE w in M. \<forall>t\<ge>0. A (ito_stop (?\<tau> n) t w) w \<le> ?r n" for n
    using control by eventually_elim blast
  let ?stage = "\<lambda>n U B. ito_driver M F U B \<and>
    (AE w in M. \<forall>t\<ge>0. U t w = X (ito_stop (?\<tau> n) t w) w - X 0 w \<and> B t w = A (ito_stop (?\<tau> n) t w) w)"
  have "\<forall>n. \<exists>U B. ?stage n U B"
    by (intro allI, rule ito_bounded_local_driver[OF stop below Xc A_predictable A_paths Y C Ye Ce bA]) blast
  from choice[OF this] obtain U where "\<forall>n. \<exists>B. ?stage n (U n) B" ..
  from choice[OF this] obtain B where stage: "\<forall>n. ?stage n (U n) (B n)" ..
  have D: "ito_driver M F (U n) (B n)" for n using stage by blast
  have eq: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (?\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (?\<tau> n) t w) w"
    unfolding AE_all_countable using stage by blast
  have L2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (B n) T)"
    "case_prod ?PH \<in> ito_L2_space (ito_horizon.bracket_energy M F (B n) T)" if T: "0 \<le> T" for n T
  proof -
    interpret S: ito_horizon M F "U n" "B n" T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro T)
    interpret T: ito_bracket_prefix M F A T
      by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
    let ?box = "{0..?r n} \<times> {-2 * ?r n..2 * ?r n}"
    have cbox: "continuous_on ?box (case_prod fx)" by (rule cx) simp
    obtain b where box: "\<And>z. z \<in> ?box \<Longrightarrow> norm (case_prod fx z) \<le> b"
      by (rule continuous_on_compact_bound[OF compact_Times[OF compact_Icc compact_Icc] cbox]) blast
    have b: "\<bar>fx s x\<bar> \<le> b" if "s \<in> {0..?r n}" "x \<in> {-2 * ?r n..2 * ?r n}" for s x
      using box[of "(s,x)"] that by simp
    have path: "AE w in M. S.bracket.ito_path_energy H T w \<le> ennreal (?r n) \<and>
      S.bracket.ito_path_energy ?PH T w \<le> ennreal (b^2) * ennreal (?r n)"
      using eq aeG S.bracket.bracket_good_properties[THEN conjunct2, THEN conjunct1] control Peq AE_space
    proof eventually_elim
      fix w assume eq: "\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (?\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (?\<tau> n) t w) w"
        and G: "w \<in> G" and B: "w \<in> S.bracket.bracket_good" and w: "w \<in> space M"
        and ctl: "\<forall>n t. 0 \<le> t \<longrightarrow> A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy H (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
          (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
        and p: "\<forall>s\<ge>0. P s w = fx s (y w + V s w + J s w)"
      let ?u = "ito_stop (?\<tau> n) T w"
      have cut: "S.bracket.ito_path_energy Q T w = ito_path_energy Q ?u w" for Q
        by (rule T.stopped_path_energy[OF S.bracket.ito_bracket_axioms good[OF G] B]) (use eq in blast)
      interpret u: ito_bracket_prefix M F A ?u
        by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro ito_stop_nonneg)
      have uh: "ito_path_energy H ?u w \<le> ennreal (?r n)" using ctl T by blast
      have uc: "?u \<le> ?r n" by (subst ito_stop_sublevel[OF _ T]) (use cap in auto)
      have weight: "\<bar>P s w\<bar> \<le> b" if s: "s \<in> {0<..?u}" for s
      proof -
        have "\<bar>?c w\<bar> \<le> ?r n" using s unfolding stopped by (auto split: if_splits)
        moreover have "?L s w \<le> ?r n"
        proof -
          have "s \<in> {0..?u}" using s by auto
          with ctl T show ?thesis by blast
        qed
        ultimately have "\<bar>y w + V s w + J s w\<bar> \<le> 2 * ?r n"
          by (smt (verit) abs_le_iff)
        then show ?thesis using b[of s "y w + V s w + J s w"] p s uc
          by (auto simp: abs_le_iff intro: order_trans)
      qed
      let ?h = "\<lambda>s. ennreal ((H (max 0 (min ?u s)) w)^2)"
      have us: "0 \<le> ?u" by (rule ito_stop_nonneg)
      have hs: "(\<lambda>s. H (max 0 (min ?u s)) w) \<in> borel_measurable borel"
        by (rule predictable_clamped_slice[OF H us w])
      have mh: "?h \<in> borel_measurable (u.bracket_kernel w)"
        by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
          (simp only: measurable_cong_sets[OF u.sets_bracket_kernel refl] hs)
      have "ito_path_energy ?PH ?u w \<le> (\<integral>\<^sup>+s. ennreal (b^2) * ?h s \<partial>u.bracket_kernel w)"
        unfolding ito_path_energy_def
      proof (rule nn_integral_mono_AE, use u.AE_bracket_kernel_horizon in eventually_elim)
        fix s assume s: "s \<in> {0<..?u}"
        have "(P s w)^2 \<le> b^2" by (intro power_mono_even) (simp, use weight[OF s] in linarith)
        then show "ennreal ((?PH s w)^2) \<le> ennreal (b^2) * ?h s"
          using s by (simp add: power_mult_distrib ennreal_mult mult_right_mono min.absorb2 max.absorb2)
      qed
      also have "\<dots> = ennreal (b^2) * ito_path_energy H ?u w"
        unfolding nn_integral_cmult[OF mh] ito_path_energy_def
        by (intro arg_cong[where f="(*) (ennreal (b^2))"] nn_integral_cong_AE)
          (use u.AE_bracket_kernel_horizon in \<open>eventually_elim, simp add: min.absorb2 max.absorb2\<close>)
      also have "\<dots> \<le> ennreal (b^2) * ennreal (?r n)" by (rule mult_left_mono[OF uh]) simp
      finally show "S.bracket.ito_path_energy H T w \<le> ennreal (?r n) \<and>
        S.bracket.ito_path_energy ?PH T w \<le> ennreal (b^2) * ennreal (?r n)" unfolding cut using uh by simp
    qed
    have l2: "case_prod Q \<in> ito_L2_space S.bracket_energy" if Q: "predictable_process M F 0 Q"
      and bd: "AE w in M. S.bracket.ito_path_energy Q T w \<le> L" and L: "L < top" for Q L
    proof -
      have m: "case_prod Q \<in> borel_measurable S.bracket_energy" by (rule S.predictable_bracket_energy_square(1)[OF Q])
      have "(\<integral>\<^sup>+z. ennreal ((case_prod Q z)^2) \<partial>S.bracket_energy) \<le> L"
        unfolding S.predictable_bracket_energy_square(2)[OF Q]
        using nn_integral_mono_AE[OF bd] by (simp add: emeasure_space_1)
      then have "integrable S.bracket_energy (\<lambda>z. (case_prod Q z)^2)"
        unfolding integrable_iff_bounded using m L by (auto simp: real_norm_def intro: le_less_trans)
      then show ?thesis using m by (simp add: ito_L2_space_iff)
    qed
    have hbd: "AE w in M. S.bracket.ito_path_energy H T w \<le> ennreal (?r n)"
      using path by eventually_elim simp
    have phbd: "AE w in M. S.bracket.ito_path_energy ?PH T w \<le> ennreal (b^2) * ennreal (?r n)"
      using path by eventually_elim simp
    show "case_prod H \<in> ito_L2_space S.bracket_energy" by (rule l2[OF H hbd]) simp
    show "case_prod ?PH \<in> ito_L2_space S.bracket_energy"
      by (rule l2[OF PH phbd]) (simp add: ennreal_mult_less_top)
  qed
  have "local_ito_integral_stages M F X A H ?\<tau> U B" "local_ito_integral_stages M F X A ?PH ?\<tau> U B"
    unfolding local_ito_integral_stages_def using stop inc exhaustion D eq L2 by blast+
  then show thesis by (rule that[OF _ _ cap _ bd]) simp
qed

end

subsection \<open>Scalar formula on a bounded local stage\<close>

context ito_bracket
begin

text \<open>The clips bound the finite-stage state even after the stop. Agreement
  of the spatial weights is needed only through the stop; the time argument
  is never stopped. A zero stop contributes only the zero-prefix identity.\<close>
lemma scalar_ito_formula_local_stage:
  fixes f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V J Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes T: "0 \<le> T" and r: "0 \<le> r"
    and H: "predictable_process M F 0 H" and P: "predictable_process M F 0 P"
    and Peq: "AE w in M. \<forall>s\<in>{0..T}. P s w = fx s (Y s w)"
    and J: "local_ito_integral_rep M F X A H J"
    and I: "local_ito_integral_rep M F X A (\<lambda>s w. P s w * H s w) I"
    and stages: "local_ito_integral_stages M F X A H \<tau> U B"
      "local_ito_integral_stages M F X A (\<lambda>s w. P s w * H s w) \<tau> U B"
    and Bnd: "AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. \<bar>J s w\<bar> \<le> r) \<and>
      (0 < ito_stop (\<tau> i) T w \<longrightarrow> \<bar>y w + V 0 w\<bar> \<le> r \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. \<bar>V s w - V 0 w\<bar> \<le> r))"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
  shows "AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> i) T w}. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. fxx s (Y s w) * (H s w)^2) / 2"
proof -
  let ?\<tau> = "\<tau> i"
  let ?a = "\<lambda>w. ito_stop ?\<tau> T w"
  note stage = local_ito_integral_stagesD[OF stages(1)]
  interpret D: ito_horizon M F "U i" "B i" T
    by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro T)
  interpret A: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  obtain L K where LK: "ito_driver M F L K"
    and L: "\<And>s. s \<in> {0..T} \<Longrightarrow> L s \<in> D.ito_integral_at (case_prod H) s"
    and K: "AE w in M. \<forall>s\<ge>0. D.bracket.ito_path_energy H (min s T) w < top \<and>
      K s w = enn2real (D.bracket.ito_path_energy H (min s T) w)"
    by (rule D.ito_integral_process_bracket_exists[OF H stage(6)[OF T]]) blast
  interpret L: ito_driver M F L K by (rule LK)
  have Lc: "AE w in M. continuous_on {0..T} (\<lambda>s. L s w)"
    using L.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have LJ: "AE w in M. \<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = L s w"
    by (rule local_ito_integral_rep_stopped_horizon[OF J stages(1) T _ Lc]) (rule L, assumption)
  let ?c = "\<lambda>x. max (-r) (min r x)"
  let ?y = "\<lambda>w. ?c (y w + V 0 w)"
  let ?W = "\<lambda>s w. ?c (V s w - V 0 w)"
  let ?Z = "\<lambda>s w. ?y w + ?W s w + L s w"
  have clip_bound: "\<bar>?c x\<bar> \<le> r" for x using r by (auto simp: abs_le_iff)
  have clip_id: "\<bar>x\<bar> \<le> r \<Longrightarrow> ?c x = x" for x by (simp add: abs_le_iff min.absorb2 max.absorb2)
  have clip_lip: "\<bar>?c x - ?c z\<bar> \<le> \<bar>x - z\<bar>" for x z
    by (auto simp: min_def max_def abs_if split: if_splits)
  have V0: "V 0 \<in> borel_measurable (F 0)" by (rule adapted_onD[OF V]) (simp add: T)
  have y': "?y \<in> borel_measurable (F 0)" using y V0 by measurable
  have W: "adapted_on {0..T} F ?W borel"
  proof (unfold adapted_on_def, intro ballI)
    fix s assume s: "s \<in> {0..T}"
    have "V 0 \<in> borel_measurable (F s)" using s by (auto intro!: measurable_F_mono[OF _ V0])
    then show "?W s \<in> borel_measurable (F s)" using adapted_onD[OF V s] by measurable
  qed
  have Wpaths: "AE w in M. continuous_on {0..T} (\<lambda>s. ?W s w) \<and> ito_bounded_variation (\<lambda>s. ?W s w) T"
    using paths
  proof eventually_elim
    fix w assume p: "continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
    have c: "continuous_on {0..T} (\<lambda>s. ?W s w)" using p by (intro continuous_intros) simp
    have "ito_bounded_variation ((\<lambda>x. ?c (x - V 0 w)) \<circ> (\<lambda>s. V s w)) T"
      by (rule ito_bounded_variation_compose_nonexpansive) (use p clip_lip in auto)
    then show "continuous_on {0..T} (\<lambda>s. ?W s w) \<and> ito_bounded_variation (\<lambda>s. ?W s w) T"
      using c by (simp add: comp_def)
  qed
  have Zrange: "AE w in M. \<forall>s\<in>{0..T}. (s, ?Z s w) \<in> {0..T} \<times> {-3*r..3*r}"
    using LJ Bnd
  proof eventually_elim
    fix w assume lj: "\<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = L s w"
      and bd: "(\<forall>s\<in>{0..?a w}. \<bar>J s w\<bar> \<le> r) \<and>
        (0 < ?a w \<longrightarrow> \<bar>y w + V 0 w\<bar> \<le> r \<and> (\<forall>s\<in>{0..?a w}. \<bar>V s w - V 0 w\<bar> \<le> r))"
    show "\<forall>s\<in>{0..T}. (s, ?Z s w) \<in> {0..T} \<times> {-3*r..3*r}"
    proof
      fix s assume s: "s \<in> {0..T}"
      then have "ito_stop ?\<tau> s w \<le> ?a w" by (auto intro: monoD[OF ito_stop_mono])
      then have cap: "ito_stop ?\<tau> s w \<in> {0..?a w}" by simp
      have "\<bar>L s w\<bar> \<le> r" using bd[THEN conjunct1, rule_format, OF cap] unfolding lj[rule_format, OF s] .
      then have "\<bar>?Z s w\<bar> \<le> 3*r" using clip_bound[of "y w + V 0 w"] clip_bound[of "V s w - V 0 w"]
        abs_triangle_ineq[of "?y w" "?W s w"] abs_triangle_ineq[of "?y w + ?W s w" "L s w"] by linarith
      with s show "(s, ?Z s w) \<in> {0..T} \<times> {-3*r..3*r}" by (simp add: abs_le_iff)
    qed
  qed
  have bound: "\<exists>b\<ge>0. AE w in M. \<forall>s\<in>{0..T}. \<bar>fx s (?Z s w)\<bar> \<le> b"
  proof -
    obtain b where b: "\<And>x. x \<in> {0..T} \<times> {-3*r..3*r} \<Longrightarrow> norm (case_prod fx x) \<le> b"
      by (rule continuous_on_compact_bound[OF compact_Times[OF compact_Icc compact_Icc] cx]) blast
    have "AE w in M. \<forall>s\<in>{0..T}. \<bar>fx s (?Z s w)\<bar> \<le> max 0 b"
      using Zrange
    proof eventually_elim
      fix w assume z: "\<forall>s\<in>{0..T}. (s, ?Z s w) \<in> {0..T} \<times> {-3*r..3*r}"
      show "\<forall>s\<in>{0..T}. \<bar>fx s (?Z s w)\<bar> \<le> max 0 b"
      proof
        fix s assume s: "s \<in> {0..T}"
        from b[OF z[rule_format, OF s]] have "\<bar>fx s (?Z s w)\<bar> \<le> b" by simp
        then show "\<bar>fx s (?Z s w)\<bar> \<le> max 0 b" by (rule order_trans[OF _ max.cobounded2])
      qed
    qed
    then show ?thesis by (intro exI[of _ "max 0 b"]) simp
  qed
  obtain Q R where Q: "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = fx s (?Z s w)"
    and R: "AE w in M. continuous_on {0..} (\<lambda>s. R s w)"
      "\<And>s. s \<in> {0..T} \<Longrightarrow> R s \<in> D.ito_integral_at (\<lambda>z. case_prod Q z * case_prod H z) s"
    and form: "AE w in M. \<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
      (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
      signed_stieltjes_integral T (\<lambda>s. fx s (?Z s w)) (\<lambda>s. ?W s w) t + R t w +
      (LINT s:{0<..t}|D.bracket_kernel w. fxx s (?Z s w) * (H s w)^2) / 2"
  proof (rule D.scalar_ito_formula_finite_associate[OF H stage(6)[OF T] LK _ K y' W Wpaths _ _ _ ct cx cxx bound])
    show "L s \<in> D.ito_integral_at (case_prod H) s" if "s \<in> {0..T}" for s by (rule L[OF that])
    show "((\<lambda>u. f u x) has_real_derivative ft s x) (at s)" if "s \<in> {0..T}" for s x by (rule dt[OF that])
    show "(f s has_real_derivative fx s x) (at x)" if "s \<in> {0..T}" for s x by (rule dx[OF that])
    show "(fx s has_real_derivative fxx s x) (at x)" if "s \<in> {0..T}" for s x by (rule dxx[OF that])
    fix Q R assume q: "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = fx s (?Z s w)"
      and c: "AE w in M. continuous_on {0..} (\<lambda>s. R s w)"
      and cls: "\<And>s. s \<in> {0..T} \<Longrightarrow> R s \<in> D.ito_integral_at (\<lambda>z. case_prod Q z * case_prod H z) s"
      and formula: "AE w in M. \<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
        (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (?Z s w)) (\<lambda>s. ?W s w) t + R t w +
        (LINT s:{0<..t}|D.bracket_kernel w. fxx s (?Z s w) * (H s w)^2) / 2"
    show thesis by (rule that[OF q c _ formula]) (rule cls, assumption)
  qed
  have unstopped: "ito_stop ?\<tau> s w = s" if s: "s \<in> {0..?a w}" for s w
  proof -
    have "0 \<le> s" "s \<le> T" using s ito_stop_le[OF T, of ?\<tau> w] by auto
    then show ?thesis using s by (simp only: ito_stop_cap[symmetric] atLeastAtMost_iff min.absorb1)
  qed
  have clip_ag: "AE w in M. 0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    using LJ Bnd
  proof eventually_elim
    fix w assume lj: "\<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = L s w"
      and bd: "(\<forall>s\<in>{0..?a w}. \<bar>J s w\<bar> \<le> r) \<and>
        (0 < ?a w \<longrightarrow> \<bar>y w + V 0 w\<bar> \<le> r \<and> (\<forall>s\<in>{0..?a w}. \<bar>V s w - V 0 w\<bar> \<le> r))"
    show "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    proof (intro impI ballI)
      fix s assume pos: "0 < ?a w" and s: "s \<in> {0..?a w}"
      have sT: "s \<in> {0..T}" using s ito_stop_le[OF T, of ?\<tau> w] by simp
      have l: "L s w = J s w" using lj[rule_format, OF sT] unstopped[OF s] by simp
      from bd[THEN conjunct2, rule_format, OF pos] have a: "\<bar>y w + V 0 w\<bar> \<le> r" and b: "\<bar>V s w - V 0 w\<bar> \<le> r"
        using s by auto
      show "?Z s w = Y s w \<and> ?W s w = V s w - V 0 w"
        unfolding Y_def by (simp add: clip_id[OF a] clip_id[OF b] l)
    qed
  qed
  have agree: "AE w in M. \<forall>s\<in>{0<..?a w}. P s w * H s w = Q s w * H s w"
    using Peq Q(2) clip_ag
  proof eventually_elim
    fix w assume p: "\<forall>s\<in>{0..T}. P s w = fx s (Y s w)" and q: "\<forall>s\<in>{0..T}. Q s w = fx s (?Z s w)"
      and z: "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    show "\<forall>s\<in>{0<..?a w}. P s w * H s w = Q s w * H s w"
    proof
      fix s assume s: "s \<in> {0<..?a w}"
      have sT: "s \<in> {0..T}" using s ito_stop_le[OF T, of ?\<tau> w] by simp
      have a: "0 < ?a w" and sA: "s \<in> {0..?a w}" using s by auto
      have "?Z s w = Y s w" by (rule z[rule_format, OF a sA, THEN conjunct1])
      then show "P s w * H s w = Q s w * H s w"
        by (simp add: p[rule_format, OF sT] q[rule_format, OF sT])
    qed
  qed
  have prod: "predictable_process M F 0 (\<lambda>s w. G s w * H s w)" if G: "predictable_process M F 0 G" for G
  proof -
    have "(\<lambda>z. case_prod G z * case_prod H z) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF G] predictable_process.predictable[OF H] by measurable
    then show ?thesis by unfold_locales (simp add: case_prod_unfold)
  qed
  have eq: "AE w in M. \<forall>t\<ge>0. B i t w = A (ito_stop ?\<tau> t w) w"
    using stage(5) by eventually_elim blast
  have int_eq: "D.ito_integral_at (case_prod (\<lambda>s w. P s w * H s w)) s =
      D.ito_integral_at (case_prod (\<lambda>s w. Q s w * H s w)) s" if "s \<in> {0..T}" for s
    by (rule A.stopped_bracket_support_integral_cong(2)[OF stage(4) eq prod[OF P] prod[OF Q(1)] agree
      local_ito_integral_stagesD(6)[OF stages(2) T] that])
  have R' : "R s \<in> D.ito_integral_at (case_prod (\<lambda>s w. P s w * H s w)) s" if "s \<in> {0..T}" for s
    unfolding int_eq[OF that] using R(2)[OF that] by (simp add: case_prod_unfold)
  have Rc: "AE w in M. continuous_on {0..T} (\<lambda>s. R s w)"
    using R(1) by eventually_elim (auto intro: continuous_on_subset)
  have RI: "AE w in M. \<forall>s\<in>{0..T}. I (ito_stop ?\<tau> s w) w = R s w"
    by (rule local_ito_integral_rep_stopped_horizon[OF I stages(2) T _ Rc]) (rule R', assumption)
  have zero: "I 0 = 0" using I unfolding local_ito_integral_rep_def by blast
  show ?thesis
    using form clip_ag RI eq bracket_good_properties[THEN conjunct2, THEN conjunct1]
      D.bracket_good_properties[THEN conjunct2, THEN conjunct1]
  proof eventually_elim
    fix w assume form: "\<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
       (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
       signed_stieltjes_integral T (\<lambda>s. fx s (?Z s w)) (\<lambda>s. ?W s w) t + R t w +
       (LINT s:{0<..t}|D.bracket_kernel w. fxx s (?Z s w) * (H s w)^2) / 2"
      and ag: "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
      and ri: "\<forall>s\<in>{0..T}. I (ito_stop ?\<tau> s w) w = R s w"
      and eq: "\<forall>t\<ge>0. B i t w = A (ito_stop ?\<tau> t w) w"
      and good: "w \<in> bracket_good" "w \<in> D.bracket_good"
    show "\<forall>t\<in>{0..?a w}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
      (LINT s:{0<..t}|A.bracket_kernel w. fxx s (Y s w) * (H s w)^2) / 2"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..?a w}"
      show "f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|A.bracket_kernel w. fxx s (Y s w) * (H s w)^2) / 2"
      proof (cases "t = 0")
        case True
        then show ?thesis by (simp add: T zero set_lebesgue_integral_def)
      next
        case False
        with t have a: "0 < ?a w" by auto
        have tT: "t \<in> {0..T}" using t ito_stop_le[OF T, of ?\<tau> w] by simp
        have stop: "ito_stop ?\<tau> t w = t" by (rule unstopped[OF t])
        have za: "?Z s w = Y s w \<and> ?W s w = V s w - V 0 w" if "s \<in> {0..t}" for s
          by (rule ag[rule_format, OF a]) (use t that in auto)
        note z = za[THEN conjunct1] and v = za[THEN conjunct2]
        have z': "?Z s w = Y s w" if "s \<in> {0<..t}" for s by (rule z) (use that in auto)
        have time: "(LINT s:{0<..t}|lborel. ft s (?Z s w)) = (LINT s:{0<..t}|lborel. ft s (Y s w))"
          by (rule set_lebesgue_integral_cong) (simp, intro allI impI, subst z', assumption, rule refl)
        have drift: "signed_stieltjes_integral T (\<lambda>s. fx s (?Z s w)) (\<lambda>s. ?W s w) t =
            signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t"
        proof (rule signed_stieltjes_integral_cong_prefix[OF _ T])
          show "0 \<le> t" using t by simp
          show "fx s (?Z s w) = fx s (Y s w)" if "s \<in> {0..t}" for s by (simp only: z[OF that])
          show "?W u w - ?W s w = V u w - V s w" if "s \<in> {0..t}" "u \<in> {0..t}" for s u
            unfolding v[OF that(1)] v[OF that(2)] by simp
        qed
        have density: "D.bracket_kernel w = density (A.bracket_kernel w) (indicator {..?a w})"
          by (rule A.stopped_bracket_prefix_kernel[OF D.bracket.ito_bracket_axioms good], rule eq[rule_format])
        have bracket: "(LINT s:{0<..t}|D.bracket_kernel w. fxx s (?Z s w) * (H s w)^2) =
          (LINT s:{0<..t}|A.bracket_kernel w. fxx s (Y s w) * (H s w)^2)"
          unfolding density
        proof (subst set_lebesgue_integral_density_indicator_superset)
          show "{0<..t} \<subseteq> {..?a w}" using t by auto
          show "{0<..t} \<in> sets (A.bracket_kernel w)" "{..?a w} \<in> sets (A.bracket_kernel w)" by simp_all
          show "(LINT s:{0<..t}|A.bracket_kernel w. fxx s (?Z s w) * (H s w)^2) =
              (LINT s:{0<..t}|A.bracket_kernel w. fxx s (Y s w) * (H s w)^2)"
            by (rule set_lebesgue_integral_cong) (simp, intro allI impI, subst z', assumption, rule refl)
        qed
        have zt: "?Z t w = Y t w" and z0: "?Z 0 w = Y 0 w" by (rule z, use t in simp)+
        have "I t w = R t w" using ri[rule_format, OF tT] by (simp only: stop)
        with form[rule_format, OF tT] show ?thesis by (simp only: zt z0 time drift bracket)
      qed
    qed
  qed
qed

text \<open>The two indices of the finite identities, stage and integer horizon,
  are countable. Signed prefix consistency then allows every real horizon
  on the resulting single full event.\<close>
lemma scalar_ito_formula_from_bounded_stages:
  fixes f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V J Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes H: "predictable_process M F 0 H" and P: "predictable_process M F 0 P"
    and Peq: "AE w in M. \<forall>s\<ge>0. P s w = fx s (Y s w)"
    and J: "local_ito_integral_rep M F X A H J"
    and I: "local_ito_integral_rep M F X A (\<lambda>s w. P s w * H s w) I"
    and stages: "local_ito_integral_stages M F X A H \<tau> U B"
      "local_ito_integral_stages M F X A (\<lambda>s w. P s w * H s w) \<tau> U B"
    and r: "\<And>i. 0 \<le> r i"
    and bd: "\<And>i T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. \<bar>J s w\<bar> \<le> r i) \<and>
      (0 < ito_stop (\<tau> i) T w \<longrightarrow> \<bar>y w + V 0 w\<bar> \<le> r i \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. \<bar>V s w - V 0 w\<bar> \<le> r i))"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      ito_bounded_variation (\<lambda>s. V s w) (real (Suc k))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
  shows "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. fxx s (Y s w) * (H s w)^2) / 2"
proof -
  let ?G = "\<lambda>T t w. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. fxx s (Y s w) * (H s w)^2) / 2"
  have finite: "AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> i) (real (Suc k)) w}. ?G (real (Suc k)) t w" for i k
  proof -
    let ?T = "real (Suc k)"
    have T: "0 \<le> ?T" by simp
    have p: "AE w in M. \<forall>s\<in>{0..?T}. P s w = fx s (Y s w)" using Peq by eventually_elim auto
    have v: "adapted_on {0..?T} F V borel" using V unfolding adapted_def by (rule adapted_on_mono) auto
    show ?thesis unfolding Y_def
      by (rule scalar_ito_formula_local_stage[OF T r[of i] H P p[unfolded Y_def] J I stages bd[OF T, of i] y v paths[of k] _ _ _ ct[OF T] cx[OF T] cxx[OF T]])
        (auto intro: dt dx dxx)
  qed
  have joint: "AE w in M. \<forall>i k. \<forall>t\<in>{0..ito_stop (\<tau> i) (real (Suc k)) w}. ?G (real (Suc k)) t w"
    unfolding AE_all_countable by (rule allI finite)+
  have vpath: "AE w in M. \<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
    ito_bounded_variation (\<lambda>s. V s w) (real (Suc k))" unfolding AE_all_countable by (rule allI, rule paths)
  have jpath: "AE w in M. continuous_on {0..} (\<lambda>s. J s w)" using J unfolding local_ito_integral_rep_def by blast
  show ?thesis using joint vpath jpath local_ito_integral_stagesD(3)[OF stages(1)]
  proof eventually_elim
    fix w assume g: "\<forall>i k. \<forall>t\<in>{0..ito_stop (\<tau> i) (real (Suc k)) w}. ?G (real (Suc k)) t w"
      and v: "\<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) (real (Suc k))"
      and j: "continuous_on {0..} (\<lambda>s. J s w)"
      and e: "\<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w"
    show "\<forall>T\<ge>0. \<forall>t\<in>{0..T}. ?G T t w"
    proof (intro allI impI ballI)
      fix T t :: real assume T: "0 \<le> T" and t: "t \<in> {0..T}"
      obtain k :: nat where k: "T \<le> real (Suc k)" using ito_integer_horizon_gt[of T] by (blast intro: less_imp_le)
      let ?L = "real (Suc k)"
      have L: "0 \<le> ?L" by simp
      obtain i where i: "ennreal ?L < \<tau> i w" using e[rule_format, OF L] by blast
      have "ito_stop (\<tau> i) ?L w = ?L" by (rule ito_stop_unreached[OF L], rule less_imp_le[OF i])
      then have tL: "t \<in> {0..ito_stop (\<tau> i) ?L w}" using t k by simp
      have Jc: "continuous_on {0..?L} (\<lambda>s. J s w)" by (rule continuous_on_subset[OF j]) auto
      from v[rule_format, of k] have Vc: "continuous_on {0..?L} (\<lambda>s. V s w)"
        and Vb: "ito_bounded_variation (\<lambda>s. V s w) ?L" by simp_all
      have Yc: "continuous_on {0..?L} (\<lambda>s. Y s w)" unfolding Y_def using Jc Vc by (intro continuous_intros)
      obtain b where b: "\<And>s. s \<in> {0..?L} \<Longrightarrow> norm (Y s w) \<le> b"
        by (rule continuous_on_compact_bound[OF compact_Icc Yc]) blast
      have Yr: "(\<lambda>s. Y s w) ` {0..?L} \<subseteq> {-b..b}"
      proof (rule image_subsetI)
        fix s assume "s \<in> {0..?L}"
        from b[OF this] show "Y s w \<in> {-b..b}" by (simp add: abs_le_iff)
      qed
      have fc: "continuous_on {0..?L} (\<lambda>s. fx s (Y s w))"
        by (rule continuous_on_scalar_taylor_weight[OF Yc Yr cx[OF L]])
      note drift = signed_stieltjes_integral_restrict_prefix[OF t k fc Vc Vb]
      interpret L: ito_bracket_prefix M F A ?L
        by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro L)
      have br: "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. fxx s (Y s w) * (H s w)^2) =
        (LINT s:{0<..t}|L.bracket_kernel w. fxx s (Y s w) * (H s w)^2)"
        unfolding L.bracket_kernel_restrict_prefix[OF T k]
        by (rule set_lebesgue_integral_density_indicator_superset) (simp only: L.sets_bracket_kernel, simp, simp only: L.sets_bracket_kernel, simp, use t in auto)
      from g[rule_format, OF tL] show "?G T t w" unfolding drift br .
    qed
  qed
qed


text \<open>The local formula uses the actual representative of the original
  input. The product integral needs no expected unstopped energy bound.\<close>
lemma scalar_ito_formula_local:
  fixes X H V J :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real" and y :: "'a \<Rightarrow> real"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)" and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>k::nat. AE w in M. ito_path_energy H (real (Suc k)) w < top"
    and J: "local_ito_integral_rep M F X A H J"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      ito_bounded_variation (\<lambda>s. V s w) (real (Suc k))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>T L U. 0 \<le> T \<Longrightarrow> continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
  obtains P I where "predictable_process M F 0 P"
    "AE w in M. \<forall>s\<ge>0. P s w = fx s (y w + V s w + J s w)"
    "local_ito_integral_rep M F X A (\<lambda>s w. P s w * H s w) I"
    "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w)) +
      signed_stieltjes_integral T (\<lambda>s. fx s (y w + V s w + J s w)) (\<lambda>s. V s w) t + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. fxx s (y w + V s w + J s w) * (H s w)^2) / 2"
proof -
  have vc: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)" for k
    using paths[of k] by eventually_elim simp
  obtain P where P: "predictable_process M F 0 P"
    and eq: "AE w in M. \<forall>s\<ge>0. P s w = fx s (y w + V s w + J s w)"
    and PH: "predictable_process M F 0 (\<lambda>s w. P s w * H s w)"
    by (rule scalar_ito_formula_predictable_weight[OF J H fin y V vc dxx cx]) blast
  let ?r = "\<lambda>n. real (Suc n)"
  obtain \<tau> U B where st: "local_ito_integral_stages M F X A H \<tau> U B"
    "local_ito_integral_stages M F X A (\<lambda>s w. P s w * H s w) \<tau> U B"
    and bd: "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. \<bar>J s w\<bar> \<le> ?r n) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> \<bar>y w + V 0 w\<bar> \<le> ?r n \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. \<bar>V s w - V 0 w\<bar> \<le> ?r n))"
    by (rule scalar_ito_formula_common_stages[OF Xc stops mono exhaust Y C Ye Ce H fin J y V vc PH eq cx]) (assumption | rule that)+
  obtain I where I: "local_ito_integral_rep M F X A (\<lambda>s w. P s w * H s w) I"
    by (rule local_ito_integral_rep_from_stages[OF st(2)]) blast
  show thesis
    by (rule that[OF P eq I], rule scalar_ito_formula_from_bounded_stages[OF H P eq J I st _ bd y V paths dt dx dxx ct cx cxx]) simp
qed

end

end
