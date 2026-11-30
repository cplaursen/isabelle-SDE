theory Ito_Covariation
  imports Ito_Formula
begin

section \<open>Cross-energy prefixes\<close>

context ito_horizon
begin

definition ito_cross_prefix where
  "ito_cross_prefix H G t w =
    (LINT s:{0<..min t T}|bracket_kernel w. H s w * G s w)"

definition ito_abs_cross_prefix where
  "ito_abs_cross_prefix H G t w =
    (LINT s:{0<..min t T}|bracket_kernel w. abs (H s w * G s w))"

lemma ito_integral_bracket_square_prefix:
  assumes H: "predictable_process M F 0 U" and D: "ito_driver M F V B"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy U (min t T) w < top \<and>
      B t w = enn2real (bracket.ito_path_energy U (min t T) w)"
  shows "AE w in M. \<forall>u\<in>{0..T}.
    set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (U s w)^2) \<and>
    B u w = (LINT s:{0<..u}|bracket_kernel w. (U s w)^2)"
proof -
  interpret B: ito_horizon M F V B T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  have cont: "AE w in M. continuous_on {0..T} (\<lambda>s. (1::real))"
    by (simp add: AE_space)
  have subst: "AE w in M. \<forall>u\<in>{0..T}.
      set_integrable (B.bracket_kernel w) {0<..u} (\<lambda>s. 1::real) \<and>
      set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (U s w)^2) \<and>
      (LINT s:{0<..u}|B.bracket_kernel w. 1::real) =
        (LINT s:{0<..u}|bracket_kernel w. (U s w)^2)"
    using integral_bracket_signed_substitution[OF H D clock cont]
    by (simp add: AE_conj_iff)
  from subst clock B.bracket_good_properties[THEN conjunct2, THEN conjunct1] AE_space
  show ?thesis
  proof eventually_elim
    fix w assume w: "w \<in> space M"
      and sub: "\<forall>u\<in>{0..T}. set_integrable (B.bracket_kernel w) {0<..u} (\<lambda>s. 1::real) \<and>
        set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (U s w)^2) \<and>
        (LINT s:{0<..u}|B.bracket_kernel w. 1::real) =
          (LINT s:{0<..u}|bracket_kernel w. (U s w)^2)"
      and good: "w \<in> B.bracket_good"
      and cl: "\<forall>t\<ge>0. bracket.ito_path_energy U (min t T) w < top \<and>
        B t w = enn2real (bracket.ito_path_energy U (min t T) w)"
    show "\<forall>u\<in>{0..T}. set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (U s w)^2) \<and>
      B u w = (LINT s:{0<..u}|bracket_kernel w. (U s w)^2)"
    proof (intro ballI)
      fix u assume u: "u \<in> {0..T}"
      have nonneg: "0 \<le> B u w"
        using good B.bracket_good_properties u
        by (auto simp: B.bracket_clock_def dest!: bspec)
      have mass: "emeasure (B.bracket_kernel w) {0<..u} = ennreal (B u w)"
        using good u horizon_nonnegative cl nonneg
        by (simp add: B.bracket_kernel_Ioc B.bracket_clock_def min.absorb2 max.absorb2)
      have integral: "(LINT s:{0<..u}|B.bracket_kernel w. 1::real) = B u w"
        using mass nonneg by (simp add: set_integral_const measure_def)
      from sub[rule_format, OF u] integral show
        "set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (U s w)^2) \<and>
          B u w = (LINT s:{0<..u}|bracket_kernel w. (U s w)^2)"
        using sub[rule_format, OF u] integral by auto
    qed
  qed
qed

context
begin

private lemma ito_abs_cross_energy_moment:
  assumes H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
  shows "integrable bracket_energy (\<lambda>z. abs (case_prod H z * case_prod G z))"
    "(\<integral>z. abs (case_prod H z * case_prod G z) \<partial>bracket_energy)^2 \<le>
      (\<integral>z. (case_prod H z)^2 \<partial>bracket_energy) *
      (\<integral>z. (case_prod G z)^2 \<partial>bracket_energy)"
proof -
  let ?N = bracket_energy
  let ?f = "case_prod H"
  let ?g = "case_prod G"
  let ?h = "\<lambda>z. abs (?f z * ?g z)"
  from H2 G2 have [measurable]: "?f \<in> borel_measurable ?N" "?g \<in> borel_measurable ?N"
    and sq: "integrable ?N (\<lambda>z. (?f z)^2)" "integrable ?N (\<lambda>z. (?g z)^2)"
    unfolding ito_L2_space_iff by blast+
  have cs: "(\<integral>\<^sup>+z. ennreal (?h z) \<partial>?N)^2 \<le>
      (\<integral>\<^sup>+z. ennreal ((?f z)^2) \<partial>?N) * (\<integral>\<^sup>+z. ennreal ((?g z)^2) \<partial>?N)"
    using Cauchy_Schwarz_nn_integral[of "\<lambda>z. ennreal (abs (?f z))" ?N "\<lambda>z. ennreal (abs (?g z))"]
    by (simp add: abs_mult ennreal_mult ennreal_power)
  have sq_eq: "(\<integral>\<^sup>+z. ennreal ((?f z)^2) \<partial>?N) = ennreal (\<integral>z. (?f z)^2 \<partial>?N)"
    "(\<integral>\<^sup>+z. ennreal ((?g z)^2) \<partial>?N) = ennreal (\<integral>z. (?g z)^2 \<partial>?N)"
    by (rule nn_integral_eq_integral[OF sq(1) AE_I2[OF zero_le_power2]],
        rule nn_integral_eq_integral[OF sq(2) AE_I2[OF zero_le_power2]])
  have fin: "(\<integral>\<^sup>+z. ennreal ((?f z)^2) \<partial>?N) * (\<integral>\<^sup>+z. ennreal ((?g z)^2) \<partial>?N) < top"
    by (simp add: sq_eq ennreal_mult_less_top)
  have bound: "(\<integral>\<^sup>+z. ennreal (?h z) \<partial>?N) < top"
    using le_less_trans[OF cs fin] by (simp add: power_less_top_ennreal)
  show h: "integrable ?N ?h" using bound by (simp add: integrable_iff_bounded real_norm_def)
  have nn: "0 \<le> (\<integral>z. ?h z \<partial>?N)" "0 \<le> (\<integral>z. (?f z)^2 \<partial>?N)" "0 \<le> (\<integral>z. (?g z)^2 \<partial>?N)"
    by (intro Bochner_Integration.integral_nonneg; simp)+
  show "(\<integral>z. ?h z \<partial>?N)^2 \<le> (\<integral>z. (?f z)^2 \<partial>?N) * (\<integral>z. (?g z)^2 \<partial>?N)"
    using cs by (simp only: nn_integral_eq_integral[OF h AE_I2[OF abs_ge_zero]] sq_eq
      ennreal_power[OF nn(1)] ennreal_mult[OF nn(2,3), symmetric]
      ennreal_le_iff[OF mult_nonneg_nonneg[OF nn(2,3)]])
qed


private abbreviation ito_abs_cross_path_nn_integral where
  "ito_abs_cross_path_nn_integral H G w \<equiv>
    (\<integral>\<^sup>+s. ennreal (abs (H s w * G s w)) \<partial>horizon_kernel w)"

private lemma ito_abs_cross_path_nn_integral_mix:
  assumes h: "integrable bracket_energy (\<lambda>z. abs (case_prod H z * case_prod G z))"
  shows "ito_abs_cross_path_nn_integral H G \<in> borel_measurable M"
    "(\<integral>\<^sup>+w. ito_abs_cross_path_nn_integral H G w \<partial>M) =
      (\<integral>\<^sup>+z. ennreal (abs (case_prod H z * case_prod G z)) \<partial>bracket_energy)"
    "(\<integral>\<^sup>+w. ito_abs_cross_path_nn_integral H G w \<partial>M) < top"
    "AE w in M. ito_abs_cross_path_nn_integral H G w < top"
proof -
  let ?h = "\<lambda>z. abs (case_prod H z * case_prod G z)"
  let ?p = "ito_abs_cross_path_nn_integral H G"
  have m: "(\<lambda>z. ennreal (?h z)) \<in> borel_measurable bracket_energy" using h by measurable
  from measurable_bracket_path_integral[OF m] show pm: "?p \<in> borel_measurable M"
    by (simp only: case_prod_conv)
  from bracket_energy_nn_integral[OF m, symmetric]
  show mix: "integral\<^sup>N M ?p = (\<integral>\<^sup>+z. ennreal (?h z) \<partial>bracket_energy)"
    by (simp only: case_prod_conv)
  show bound: "integral\<^sup>N M ?p < top" using h by (simp add: mix integrable_iff_bounded real_norm_def)
  show "AE w in M. ?p w < top"
    using nn_integral_PInf_AE[OF pm] bound by (simp add: less_top)
qed

private lemma ito_cross_terminal_path:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and w: "w \<in> space M"
  shows "ito_abs_cross_prefix H G T w = enn2real (ito_abs_cross_path_nn_integral H G w)"
    "ito_abs_cross_path_nn_integral H G w < top \<Longrightarrow>
      set_integrable (bracket_kernel w) {0<..T} (\<lambda>s. H s w * G s w)"
    "ito_abs_cross_path_nn_integral H G w < top \<Longrightarrow>
      set_integrable (bracket_kernel w) {0<..T} (\<lambda>s. abs (H s w * G s w))"
proof -
  let ?K = "bracket_kernel w"
  let ?h = "\<lambda>s. H s w * G s w"
  let ?I = "\<lambda>s. indicator {0<..T} s :: real"
  let ?c = "\<lambda>s. max 0 (min T s)"
  from bracket.predictable_clamped_slice[OF H horizon_nonnegative w]
    bracket.predictable_clamped_slice[OF G horizon_nonnegative w]
  have "(\<lambda>s. ?I s * (H (?c s) w * G (?c s) w)) \<in> borel_measurable borel" by measurable
  moreover have "(?I s * (H (?c s) w * G (?c s) w)) = ?I s * ?h s" for s
    by (auto simp: indicator_def)
  ultimately have hm [measurable]: "(\<lambda>s. ?I s * ?h s) \<in> borel_measurable ?K"
    by (simp cong: measurable_cong_sets measurable_cong)
  have abs_eq: "abs (?I s * ?h s) = ?I s * abs (?h s)" for s
    by (simp add: abs_mult abs_indicator)
  have am [measurable]: "(\<lambda>s. ?I s * abs (?h s)) \<in> borel_measurable ?K"
    using borel_measurable_abs[OF hm] by (simp only: abs_eq)
  have nn: "0 \<le> ?I s * abs (?h s)" for s by (simp add: abs_eq[symmetric])
  have p: "ito_abs_cross_path_nn_integral H G w = (\<integral>\<^sup>+s. ennreal (?I s * abs (?h s)) \<partial>?K)"
    by (subst nn_integral_restrict_space) (simp, intro nn_integral_cong, simp add: indicator_def)
  show "ito_abs_cross_prefix H G T w = enn2real (ito_abs_cross_path_nn_integral H G w)"
    unfolding ito_abs_cross_prefix_def set_lebesgue_integral_def min.idem real_scaleR_def
    by (simp only: p integral_eq_nn_integral[OF am AE_I2[OF nn]])
  assume fin: "ito_abs_cross_path_nn_integral H G w < top"
  from fin show "set_integrable ?K {0<..T} ?h"
    by (simp add: set_integrable_def integrable_iff_bounded real_norm_def abs_eq p)
  from fin show "set_integrable ?K {0<..T} (\<lambda>s. abs (?h s))"
    by (simp add: set_integrable_def integrable_iff_bounded real_norm_def abs_of_nonneg[OF nn] p)
qed

lemma ito_abs_cross_prefix_moment:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
  shows "integrable M (ito_abs_cross_prefix H G T)"
    "expectation (ito_abs_cross_prefix H G T) =
      (\<integral>z. abs (case_prod H z * case_prod G z) \<partial>bracket_energy)"
    "(expectation (ito_abs_cross_prefix H G T))^2 \<le>
      (\<integral>z. (case_prod H z)^2 \<partial>bracket_energy) *
      (\<integral>z. (case_prod G z)^2 \<partial>bracket_energy)"
proof -
  let ?p = "ito_abs_cross_path_nn_integral H G"
  let ?B = "ito_abs_cross_prefix H G T"
  let ?h = "\<lambda>z. abs (case_prod H z * case_prod G z)"
  note h = ito_abs_cross_energy_moment(1)[OF H2 G2]
  note mix = ito_abs_cross_path_nn_integral_mix[OF h]
  have eq: "?B w = enn2real (?p w)" if "w \<in> space M" for w
    by (rule ito_cross_terminal_path(1)[OF H G that])
  have Bm [measurable]: "?B \<in> borel_measurable M"
    by (subst measurable_cong[OF eq]) (assumption, rule borel_measurable_enn2real[OF mix(1)])
  have B0: "AE w in M. 0 \<le> ?B w" using AE_space by eventually_elim (simp add: eq)
  have nn: "(\<integral>\<^sup>+w. ennreal (?B w) \<partial>M) = integral\<^sup>N M ?p"
    by (rule nn_integral_cong_AE) (use mix(4) AE_space in \<open>eventually_elim; simp add: eq less_top\<close>)
  show "integrable M ?B" by (rule integrableI_nonneg[OF Bm B0]) (simp only: nn infinity_ennreal_def mix(3))
  show moment: "expectation ?B = integral\<^sup>L bracket_energy ?h"
    by (subst (1 2) integral_eq_nn_integral) (auto simp: nn mix(2) intro: Bm B0 borel_measurable_integrable[OF h])
  show "(expectation ?B)^2 \<le>
    (\<integral>z. (case_prod H z)^2 \<partial>bracket_energy) * (\<integral>z. (case_prod G z)^2 \<partial>bracket_energy)"
    unfolding moment by (rule ito_abs_cross_energy_moment(2)[OF H2 G2])
qed

lemma ito_cross_prefix_integrable:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
  shows "AE w in M. \<forall>t\<in>{0..T}.
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H s w * G s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H s w * G s w))"
proof -
  have "AE w in M. ito_abs_cross_path_nn_integral H G w < top"
    by (rule ito_abs_cross_path_nn_integral_mix(4)[OF ito_abs_cross_energy_moment(1)[OF H2 G2]])
  from this AE_space show ?thesis
  proof eventually_elim
    fix w assume w: "w \<in> space M" and fin: "ito_abs_cross_path_nn_integral H G w < top"
    from ito_cross_terminal_path(2,3)[OF H G w fin] show "\<forall>t\<in>{0..T}.
      set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H s w * G s w) \<and>
      set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H s w * G s w))"
      by (intro ballI conjI) (auto intro: set_integrable_subset)
  qed
qed


private lemma ito_cross_prefix_variation_path:
  assumes u: "u \<in> {0..T}"
    and h: "set_integrable (bracket_kernel w) {0<..T} (\<lambda>s. H s w * G s w)"
    and habs: "set_integrable (bracket_kernel w) {0<..T} (\<lambda>s. abs (H s w * G s w))"
  shows "ito_bounded_variation (\<lambda>s. ito_cross_prefix H G s w) u \<and>
    Sup (ito_variation_sums (\<lambda>s. ito_cross_prefix H G s w) 0 u) \<le> ito_abs_cross_prefix H G u w"
proof -
  let ?K = "bracket_kernel w"
  let ?h = "\<lambda>s. H s w * G s w"
  let ?C = "\<lambda>s. ito_cross_prefix H G s w"
  let ?B = "\<lambda>s. ito_abs_cross_prefix H G s w"
  have step: "abs (?C b - ?C a) \<le> ?B b - ?B a" if a: "0 \<le> a" and ab: "a \<le> b" and b: "b \<le> T" for a b
  proof -
    have interval: "set_integrable ?K {a<..b} f" if f: "set_integrable ?K {0<..T} f" for f :: "real \<Rightarrow> real"
      by (rule set_integrable_subset[OF f]) (use a b in auto)
    have split: "(LINT s:{0<..b}|?K. f s) - (LINT s:{0<..a}|?K. f s) = (LINT s:{a<..b}|?K. f s)"
      if f: "set_integrable ?K {0<..T} f" for f :: "real \<Rightarrow> real"
    proof -
      have union: "{0<..a} \<union> {a<..b} = {0<..b}" using a ab by auto
      have "(LINT s:{0<..b}|?K. f s) = (LINT s:{0<..a}|?K. f s) + (LINT s:{a<..b}|?K. f s)"
        by (intro set_integral_Un[of "{0<..a}" "{a<..b}", unfolded union] interval[OF f] set_integrable_subset[OF f])
          (use ab b in auto)
      then show ?thesis by simp
    qed
    have "abs (LINT s:{a<..b}|?K. ?h s) \<le> (LINT s:{a<..b}|?K. abs (?h s))"
      unfolding set_lebesgue_integral_def
      by (intro integral_abs_bound_integral interval[OF h, unfolded set_integrable_def]
          interval[OF habs, unfolded set_integrable_def]) (simp add: abs_mult abs_indicator)
    then show ?thesis
      by (simp only: ito_cross_prefix_def ito_abs_cross_prefix_def min.absorb1[OF order_trans[OF ab b]]
          min.absorb1[OF b] split[OF h] split[OF habs])
  qed
  have mono: "?B a \<le> ?B b" if "0 \<le> a" "a \<le> b" "b \<le> T" for a b using step[OF that] by linarith
  have zero: "?B 0 = 0" using horizon_nonnegative by (simp add: ito_abs_cross_prefix_def min.absorb1 set_lebesgue_integral_def)
  let ?V = "ito_variation_sums ?C 0 u"
  have upper: "r \<le> ?B u" if "r \<in> ?V" for r
  proof -
    from that obtain N q where q: "mono_on {..N} q" "0 \<le> q 0" "q N \<le> u"
      and r: "r = (\<Sum>k<N. abs (?C (q (Suc k)) - ?C (q k)))" unfolding ito_variation_sums_def by blast
    have qmono: "q i \<le> q j" if "i \<le> j" "j \<le> N" for i j
      by (rule mono_onD[OF q(1)]) (use that in auto)
    have bounds: "0 \<le> q i" "q i \<le> u" if "i \<le> N" for i
      using qmono[OF le0 that] qmono[OF that le_refl] q(2,3) by auto
    have "r \<le> (\<Sum>k<N. ?B (q (Suc k)) - ?B (q k))" unfolding r
    proof (rule sum_mono)
      fix k assume "k \<in> {..<N}"
      then have "k \<le> N" "Suc k \<le> N" by auto
      then show "abs (?C (q (Suc k)) - ?C (q k)) \<le> ?B (q (Suc k)) - ?B (q k)"
        by (intro step bounds(1) qmono) (use bounds(2) u in \<open>auto intro: order_trans\<close>)
    qed
    also have "(\<Sum>k<N. ?B (q (Suc k)) - ?B (q k)) = ?B (q N) - ?B (q 0)"
      by (rule sum_lessThan_telescope[where f="\<lambda>k. ?B (q k)"])
    also have "... \<le> ?B u"
      using mono[of 0 "q 0"] mono[of "q N" u] bounds[of N] bounds[of 0] u zero by auto
    finally show ?thesis .
  qed
  have "0 \<in> ?V" using u unfolding ito_variation_sums_def
    by (intro CollectI exI[of _ 0] exI[of _ "\<lambda>_. 0"]) (simp add: mono_on_def)
  then show ?thesis unfolding ito_bounded_variation_def
    by (auto intro: bdd_aboveI[OF upper] cSup_least[OF _ upper])
qed

lemma ito_cross_prefix_variation:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
  shows "AE w in M. \<forall>u\<in>{0..T}.
    ito_bounded_variation (\<lambda>s. ito_cross_prefix H G s w) u \<and>
    Sup (ito_variation_sums (\<lambda>s. ito_cross_prefix H G s w) 0 u) \<le> ito_abs_cross_prefix H G u w"
  using ito_cross_prefix_integrable[OF H G H2 G2]
proof eventually_elim
  fix w assume prefixes: "\<forall>t\<in>{0..T}.
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H s w * G s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H s w * G s w))"
  have "T \<in> {0..T}" using horizon_nonnegative by simp
  from bspec[OF prefixes this] show "\<forall>u\<in>{0..T}.
    ito_bounded_variation (\<lambda>s. ito_cross_prefix H G s w) u \<and>
    Sup (ito_variation_sums (\<lambda>s. ito_cross_prefix H G s w) 0 u) \<le> ito_abs_cross_prefix H G u w"
    by (intro ballI ito_cross_prefix_variation_path) auto
qed

end

subsection \<open>Predictable cross-bracket by polarization\<close>

context
begin

private lemma ito_variation_sums_cong_on:
  assumes eq: "\<And>s. s \<in> {a..b} \<Longrightarrow> v s = w s"
  shows "ito_variation_sums v a b = ito_variation_sums w a b"
proof -
  have sums: "(\<Sum>k<N. abs (v (p (Suc k)) - v (p k))) =
      (\<Sum>k<N. abs (w (p (Suc k)) - w (p k)))"
    if p: "mono_on {..N} p" "a \<le> p 0" "p N \<le> b" for N p
  proof -
    have "p i \<in> {a..b}" if "i \<le> N" for i
      using mono_onD[OF p(1), of 0 i] mono_onD[OF p(1), of i N] p(2,3) that by auto
    then show ?thesis by (intro sum.cong refl) (auto simp: eq)
  qed
  show ?thesis unfolding ito_variation_sums_def using sums by fastforce
qed

lemma ito_cross_bracket_from_polarization:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
    and plus: "ito_driver M F Zp Bp" "Bp 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Bp t = Bp T"
      "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (\<lambda>s w. H s w + G s w) (min t T) w < top \<and>
        Bp t w = enn2real (bracket.ito_path_energy (\<lambda>s w. H s w + G s w) (min t T) w)"
    and minus: "ito_driver M F Zm Bm" "Bm 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Bm t = Bm T"
      "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (\<lambda>s w. H s w - G s w) (min t T) w < top \<and>
        Bm t w = enn2real (bracket.ito_path_energy (\<lambda>s w. H s w - G s w) (min t T) w)"
  defines "C \<equiv> \<lambda>t w. (Bp t w - Bm t w) / 4"
  shows "predictable_process M F 0 C" "C 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> C t = C T"
    "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
    "AE w in M. continuous_on {0..} (\<lambda>t. C t w) \<and>
      (\<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. C s w) u \<and>
        Sup (ito_variation_sums (\<lambda>s. C s w) 0 u) \<le> ito_abs_cross_prefix H G u w)"
proof -
  interpret p: ito_driver M F Zp Bp by (rule plus(1))
  interpret m: ito_driver M F Zm Bm by (rule minus(1))
  interpret d: predictable_process M F 0 "\<lambda>t w. Bp t w - Bm t w"
    by (rule predictable_process.diff_predictable[OF p.A_predictable m.A_predictable])
  show "predictable_process M F 0 C"
    using d.scaleR_right_const'_predictable[of "1/4"] unfolding C_def
    by (simp only: real_scaleR_def divide_inverse mult_1 mult.commute)
  show "C 0 = 0" unfolding C_def using plus(2) minus(2) by (simp add: zero_fun_def)
  show freeze: "C t = C T" if "T \<le> t" for t
    unfolding C_def by (simp only: plus(3)[OF that] minus(3)[OF that])
  let ?U = "\<lambda>s w. H s w + G s w"
  let ?V = "\<lambda>s w. H s w - G s w"
  note U = predictable_process.add_predictable[OF H G]
  note V = predictable_process.diff_predictable[OF H G]
  from ito_integral_bracket_square_prefix[OF U plus(1,4)]
    ito_integral_bracket_square_prefix[OF V minus(1,4)]
  show same: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
  proof eventually_elim
    fix w
    let ?K = "bracket_kernel w"
    assume p: "\<forall>u\<in>{0..T}. set_integrable ?K {0<..u} (\<lambda>s. (?U s w)^2) \<and>
      Bp u w = (LINT s:{0<..u}|?K. (?U s w)^2)"
      and m: "\<forall>u\<in>{0..T}. set_integrable ?K {0<..u} (\<lambda>s. (?V s w)^2) \<and>
      Bm u w = (LINT s:{0<..u}|?K. (?V s w)^2)"
    show "\<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
    proof (intro allI impI)
      fix t :: real
      assume t: "0 \<le> t"
      let ?u = "min t T"
      have u: "?u \<in> {0..T}" using t horizon_nonnegative by simp
      have cap: "C t = C ?u"
        by (cases "t \<le> T") (simp only: min.absorb1, metis min.absorb2 freeze linear)
      have polar: "(h + g)^2 - (h - g)^2 = 4 * (h * g)" for h g :: real
        by (simp add: power2_eq_square algebra_simps; linarith)
      from p[rule_format, OF u] m[rule_format, OF u]
      have diff: "Bp ?u w - Bm ?u w =
        (LINT s:{0<..?u}|?K. (?U s w)^2 - (?V s w)^2)"
        by (simp add: set_integral_diff(2))
      have "C t w = C ?u w" by (simp only: cap)
      also have "\<dots> = ito_cross_prefix H G t w"
        unfolding ito_cross_prefix_def C_def using diff by (simp add: polar)
      finally show "C t w = ito_cross_prefix H G t w" .
    qed
  qed
  have cont: "AE w in M. continuous_on {0..} (\<lambda>t. C t w)" using p.A_paths m.A_paths
    unfolding C_def by eventually_elim (auto intro!: continuous_intros)
  have bv: "AE w in M. \<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. C s w) u \<and>
      Sup (ito_variation_sums (\<lambda>s. C s w) 0 u) \<le> ito_abs_cross_prefix H G u w"
    using same ito_cross_prefix_variation[OF H G H2 G2]
  proof eventually_elim
    fix w assume eq: "\<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
      and bv: "\<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. ito_cross_prefix H G s w) u \<and>
        Sup (ito_variation_sums (\<lambda>s. ito_cross_prefix H G s w) 0 u) \<le> ito_abs_cross_prefix H G u w"
    have "ito_variation_sums (\<lambda>s. C s w) 0 u =
        ito_variation_sums (\<lambda>s. ito_cross_prefix H G s w) 0 u" for u
      by (rule ito_variation_sums_cong_on) (use eq in auto)
    with bv show "\<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. C s w) u \<and>
        Sup (ito_variation_sums (\<lambda>s. C s w) 0 u) \<le> ito_abs_cross_prefix H G u w"
      by (simp add: ito_bounded_variation_def)
  qed
  from cont bv show "AE w in M. continuous_on {0..} (\<lambda>t. C t w) \<and>
      (\<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. C s w) u \<and>
        Sup (ito_variation_sums (\<lambda>s. C s w) 0 u) \<le> ito_abs_cross_prefix H G u w)"
    by (simp only: AE_conj_iff)
qed

lemma ito_predictable_cross_bracket_exists:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
  obtains C where "predictable_process M F 0 C" "C 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> C t = C T"
    "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
    "AE w in M. continuous_on {0..} (\<lambda>t. C t w) \<and>
      (\<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. C s w) u \<and>
        Sup (ito_variation_sums (\<lambda>s. C s w) 0 u) \<le> ito_abs_cross_prefix H G u w)"
proof -
  let ?U = "\<lambda>s w. H s w + G s w"
  let ?V = "\<lambda>s w. H s w - G s w"
  have U2: "case_prod ?U \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF H2 G2] by (simp add: case_prod_unfold plus_fun_def)
  have V2: "case_prod ?V \<in> ito_L2_space bracket_energy"
    using spaceN_diff[OF H2 G2] by (simp add: case_prod_unfold minus_fun_def)
  obtain Zp Bp where p: "ito_driver M F Zp Bp" "Bp 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Bp t = Bp T"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?U (min t T) w < top \<and>
      Bp t w = enn2real (bracket.ito_path_energy ?U (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF predictable_process.add_predictable[OF H G] U2]) blast
  obtain Zm Bm where m: "ito_driver M F Zm Bm" "Bm 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Bm t = Bm T"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?V (min t T) w < top \<and>
      Bm t w = enn2real (bracket.ito_path_energy ?V (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF predictable_process.diff_predictable[OF H G] V2]) blast
  show thesis by (rule that[OF ito_cross_bracket_from_polarization[OF H G H2 G2 p m]])
qed

end

end

end
