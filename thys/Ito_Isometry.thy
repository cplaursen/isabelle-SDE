theory Ito_Isometry
  imports Ito_Elementary
begin

section \<open>Bracket-weighted isometry\<close>

context ito_horizon
begin
context
begin

private lemma integral_add_square:
  fixes f g :: "'b \<Rightarrow> real"
  assumes i: "integrable N (\<lambda>x. (f x)^2)" "integrable N (\<lambda>x. (g x)^2)"
    "integrable N (\<lambda>x. f x * g x)"
  shows "integrable N (\<lambda>x. (f x + g x)^2)"
    and "integral\<^sup>L N (\<lambda>x. (f x + g x)^2) =
      integral\<^sup>L N (\<lambda>x. (f x)^2) + 2 * integral\<^sup>L N (\<lambda>x. f x * g x) +
      integral\<^sup>L N (\<lambda>x. (g x)^2)"
proof -
  have expand: "(f x + g x)^2 = (f x)^2 + 2 * (f x * g x) + (g x)^2" for x
    by (simp only: power2_sum mult.assoc)
  show "integrable N (\<lambda>x. (f x + g x)^2)"
    unfolding expand using i by simp
  show "integral\<^sup>L N (\<lambda>x. (f x + g x)^2) =
      integral\<^sup>L N (\<lambda>x. (f x)^2) + 2 * integral\<^sup>L N (\<lambda>x. f x * g x) +
      integral\<^sup>L N (\<lambda>x. (g x)^2)"
    unfolding expand using i by simp
qed

text \<open>Carry the past sum into the next cell. It is measurable at that
  cell's left endpoint, so the cross term vanishes by conditioning, not by
  independence of the summands. Only weighted cell energy is required.\<close>

private lemma ito_grid_sum_accumulator:
  assumes "0 \<le> a" "ito_partition a T bs" "ito_past_measurable F a bs C"
    "ito_finite_energy M A a bs C" "P \<in> borel_measurable (F a)" "integrable M (\<lambda>w. (P w)^2)"
  shows "integrable M (\<lambda>w. P w + ito_grid_sum X a bs C T w) \<and>
    integrable M (\<lambda>w. (P w + ito_grid_sum X a bs C T w)^2) \<and>
    expectation (\<lambda>w. P w + ito_grid_sum X a bs C T w) = expectation P \<and>
    expectation (\<lambda>w. (P w + ito_grid_sum X a bs C T w)^2) =
      expectation (\<lambda>w. (P w)^2) + enn2real (ito_grid_energy M A a bs C)"
  using assms
proof (induction bs arbitrary: a P)
  case Nil
  then show ?case using square_integrable_imp_integrable[OF measurable_F_imp_M[OF Nil.prems(5)] Nil.prems(6)]
    by simp
next
  case (Cons b bs)
  note a = Cons.prems(1) and past = Cons.prems(5) and sq = Cons.prems(6)
  have ab: "a \<le> b" and grid: "ito_partition b T bs" and m: "C b \<in> borel_measurable (F a)"
    and tail: "ito_past_measurable F b bs C" "ito_finite_energy M A b bs C"
    using Cons.prems by auto
  have b: "0 \<le> b" by (rule order_trans[OF a ab])
  have bT: "b \<le> T" using ito_partition_bounds[OF grid] by blast
  let ?Y = "\<lambda>w. C b w * (X b w - X a w)"
  let ?V = "\<lambda>w. (C b w)^2 * (A b w - A a w)"
  let ?Q = "\<lambda>w. P w + ?Y w"
  have cell: "integrable M ?V" using Cons.prems(4) by simp
  note Y = finite_energy_increment[OF a ab m cell]
  note cross = past_product_increment_zero[OF a ab m cell past sq]
  have Qm: "?Q \<in> borel_measurable (F b)" using measurable_F_mono[OF ab past] Y(1) by measurable
  note Qsq = integral_add_square[OF sq Y(2) cross(1)]
  have "integrable M P" by (rule square_integrable_imp_integrable[OF measurable_F_imp_M[OF past] sq])
  then have Qmean: "expectation ?Q = expectation P" using Y(3,5) by simp
  have nn: "AE w in M. 0 \<le> ?V w"
    using A_paths by eventually_elim (auto intro!: mult_nonneg_nonneg simp: a ab)
  have eq: "expectation (\<lambda>w. (?Q w)^2) = expectation (\<lambda>w. (P w)^2) +
      enn2real (\<integral>\<^sup>+w. ennreal (?V w) \<partial>M)"
    by (simp only: Qsq(2) cross(2) Y(4) mult_zero_right add_0_right
        integral_eq_nn_integral[OF borel_measurable_integrable[OF cell] nn])
  have fin: "(\<integral>\<^sup>+w. ennreal (?V w) \<partial>M) < top" "ito_grid_energy M A b bs C < top"
    by (simp_all only: infinity_ennreal_def[symmetric] cell tail(2)
        integrable_weighted_cell_iff[OF a ab m, symmetric] ito_grid_energy_finite_iff[OF b grid tail(1)])
  show ?case using Cons.IH[OF b grid tail Qm Qsq(1)]
    by (simp add: min.absorb2 bT order_trans[OF ab bT] add.assoc Qmean eq enn2real_plus[OF fin])
qed

lemma ito_elementary_terminal_isometry:
  assumes grid: "ito_partition 0 T bs" "ito_past_measurable F 0 bs C" "ito_finite_energy M A 0 bs C"
  shows "integrable M (ito_grid_sum X 0 bs C T)"
    and "expectation (ito_grid_sum X 0 bs C T) = 0"
    and "integrable M (\<lambda>w. (ito_grid_sum X 0 bs C T w)^2)"
    and "expectation (\<lambda>w. (ito_grid_sum X 0 bs C T w)^2) =
      integral\<^sup>L bracket_energy (\<lambda>z. (ito_step 0 bs C (fst z) (snd z))^2)"
    and "integrable bracket_energy (\<lambda>z. (ito_step 0 bs C (fst z) (snd z))^2)"
proof -
  let ?H = "\<lambda>z. ito_step 0 bs C (fst z) (snd z)"
  have H: "?H \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF order_refl grid(1,2), unfolded case_prod_unfold])
  have rhs: "integral\<^sup>L bracket_energy (\<lambda>z. (?H z)^2) = enn2real (ito_grid_energy M A 0 bs C)"
    by (subst integral_eq_nn_integral[OF borel_measurable_power[OF H]])
      (simp, simp only: ito_step_energy_eq_grid_energy[OF order_refl grid(1,2)])
  have zero: "(\<lambda>_::'a. 0::real) \<in> borel_measurable (F 0)" "integrable M (\<lambda>_. (0::real)^2)" by simp_all
  from ito_grid_sum_accumulator[OF order_refl grid zero] show
    "integrable M (ito_grid_sum X 0 bs C T)" "expectation (ito_grid_sum X 0 bs C T) = 0"
    "integrable M (\<lambda>w. (ito_grid_sum X 0 bs C T w)^2)"
    "expectation (\<lambda>w. (ito_grid_sum X 0 bs C T w)^2) = integral\<^sup>L bracket_energy (\<lambda>z. (?H z)^2)"
    by (simp_all add: rhs)
  show "integrable bracket_energy (\<lambda>z. (?H z)^2)"
    by (rule ito_step_square_integrable_iff[OF order_refl grid(1,2), THEN iffD2, OF grid(3)])
qed

subsection \<open>Two-grid consequences\<close>

private lemma ito_elementary_linear_terminal:
  fixes c d :: real
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
  shows "integrable M (\<lambda>w. (c * ito_grid_sum X 0 ps C T w + d * ito_grid_sum X 0 qs D T w)^2)"
    and "expectation (\<lambda>w. (c * ito_grid_sum X 0 ps C T w + d * ito_grid_sum X 0 qs D T w)^2) =
      integral\<^sup>L bracket_energy (\<lambda>z. (c * ito_step 0 ps C (fst z) (snd z) + d * ito_step 0 qs D (fst z) (snd z))^2)"
    and "integrable bracket_energy
      (\<lambda>z. (c * ito_step 0 ps C (fst z) (snd z) + d * ito_step 0 qs D (fst z) (snd z))^2)"
proof -
  note lin = ito_elementary_linear(1)[OF p q] ito_elementary_linear(2-5)[OF p q, where c=c and d=d]
  let ?S = "\<lambda>w. c * ito_grid_sum X 0 ps C T w + d * ito_grid_sum X 0 qs D T w"
  let ?H = "\<lambda>z. c * ito_step 0 ps C (fst z) (snd z) + d * ito_step 0 qs D (fst z) (snd z)"
  from ito_elementary_terminal_isometry(3-5)[OF lin(1-3)] show
    "integrable M (\<lambda>w. (?S w)^2)"
    "expectation (\<lambda>w. (?S w)^2) = integral\<^sup>L bracket_energy (\<lambda>z. (?H z)^2)"
    "integrable bracket_energy (\<lambda>z. (?H z)^2)"
    by (simp_all only: lin(4,5))
qed

lemma ito_elementary_polarization:
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
  shows "expectation (\<lambda>w. ito_grid_sum X 0 ps C T w * ito_grid_sum X 0 qs D T w) =
    integral\<^sup>L bracket_energy (\<lambda>z. ito_step 0 ps C (fst z) (snd z) * ito_step 0 qs D (fst z) (snd z))"
proof -
  let ?S = "ito_grid_sum X 0 ps C T" and ?U = "ito_grid_sum X 0 qs D T"
  let ?H = "\<lambda>z. ito_step 0 ps C (fst z) (snd z)" and ?J = "\<lambda>z. ito_step 0 qs D (fst z) (snd z)"
  note S = ito_elementary_terminal_isometry[OF p] and U = ito_elementary_terminal_isometry[OF q]
  have iSU: "integrable M (\<lambda>w. ?S w * ?U w)"
    by (rule integrable_real_product_of_squares[OF borel_measurable_integrable[OF S(1)]
          borel_measurable_integrable[OF U(1)] S(3) U(3)])
  have iHJ: "integrable bracket_energy (\<lambda>z. ?H z * ?J z)"
    by (rule integrable_real_product_of_squares[OF
          measurable_ito_step_bracket_energy[OF order_refl p(1,2), unfolded case_prod_unfold]
          measurable_ito_step_bracket_energy[OF order_refl q(1,2), unfolded case_prod_unfold] S(5) U(5)])
  have "expectation (\<lambda>w. (?S w + ?U w)^2) = integral\<^sup>L bracket_energy (\<lambda>z. (?H z + ?J z)^2)"
    using ito_elementary_linear_terminal(2)[OF p q, of 1 1] by simp
  then show ?thesis
    unfolding integral_add_square(2)[OF S(3) U(3) iSU]
      integral_add_square(2)[where f="?H" and g="?J", OF S(5) U(5) iHJ] S(4) U(4)
    by linarith
qed

lemma ito_elementary_distance_sq:
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
  shows "integrable M (\<lambda>w. (ito_grid_sum X 0 ps C T w - ito_grid_sum X 0 qs D T w)^2)"
    and "expectation (\<lambda>w. (ito_grid_sum X 0 ps C T w - ito_grid_sum X 0 qs D T w)^2) =
      integral\<^sup>L bracket_energy (\<lambda>z. (ito_step 0 ps C (fst z) (snd z) - ito_step 0 qs D (fst z) (snd z))^2)"
    and "integrable bracket_energy
      (\<lambda>z. (ito_step 0 ps C (fst z) (snd z) - ito_step 0 qs D (fst z) (snd z))^2)"
  using ito_elementary_linear_terminal[OF p q, of 1 "-1"] by simp_all

lemma ito_elementary_L2_continuous:
  fixes ps :: "nat \<Rightarrow> real list"
  assumes p: "\<And>n. ito_partition 0 T (ps n)" "\<And>n. ito_past_measurable F 0 (ps n) (C n)"
    "\<And>n. ito_finite_energy M A 0 (ps n) (C n)"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
    and lim: "(\<lambda>n. integral\<^sup>L bracket_energy
      (\<lambda>z. (ito_step 0 (ps n) (C n) (fst z) (snd z) - ito_step 0 qs D (fst z) (snd z))^2)) \<longlonglongrightarrow> 0"
  shows "(\<lambda>n. expectation (\<lambda>w. (ito_grid_sum X 0 (ps n) (C n) T w - ito_grid_sum X 0 qs D T w)^2))
    \<longlonglongrightarrow> 0"
  unfolding ito_elementary_distance_sq(2)[OF p q] by (rule lim)

text \<open>Equality for the energy measure gives sample almost-sure equality
  at the terminal time; no equality of coefficients on a common M-full
  set or assertion about all evaluation times is needed.\<close>

lemma ito_elementary_terminal_cong_AE:
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
    and zero: "integral\<^sup>L bracket_energy
      (\<lambda>z. (ito_step 0 ps C (fst z) (snd z) - ito_step 0 qs D (fst z) (snd z))^2) = 0"
  shows "AE w in M. ito_grid_sum X 0 ps C T w = ito_grid_sum X 0 qs D T w"
proof -
  let ?f = "\<lambda>w. (ito_grid_sum X 0 ps C T w - ito_grid_sum X 0 qs D T w)^2"
  note dist = ito_elementary_distance_sq[OF p q]
  have nn: "AE w in M. 0 \<le> ?f w" by simp
  have "AE w in M. ?f w = 0"
    using zero unfolding dist(2)[symmetric] by (rule integral_nonneg_eq_0_iff_AE[OF dist(1) nn, THEN iffD1])
  then show ?thesis by eventually_elim simp
qed

corollary ito_elementary_terminal_cong_energy_AE:
  assumes p: "ito_partition 0 T ps" "ito_past_measurable F 0 ps C" "ito_finite_energy M A 0 ps C"
    and q: "ito_partition 0 T qs" "ito_past_measurable F 0 qs D" "ito_finite_energy M A 0 qs D"
    and eq: "AE z in bracket_energy. ito_step 0 ps C (fst z) (snd z) = ito_step 0 qs D (fst z) (snd z)"
  shows "AE w in M. ito_grid_sum X 0 ps C T w = ito_grid_sum X 0 qs D T w"
proof (rule ito_elementary_terminal_cong_AE[OF p q])
  have "AE z in bracket_energy. (ito_step 0 ps C (fst z) (snd z) - ito_step 0 qs D (fst z) (snd z))^2 = 0"
    using eq by eventually_elim simp
  then show "integral\<^sup>L bracket_energy
    (\<lambda>z. (ito_step 0 ps C (fst z) (snd z) - ito_step 0 qs D (fst z) (snd z))^2) = 0"
    by (rule integral_eq_zero_AE)
qed

end

end

end
