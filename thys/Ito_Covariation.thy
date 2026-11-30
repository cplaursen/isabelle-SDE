theory Ito_Covariation
  imports Ito_Formula Ito_Local_Bridge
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

subsection \<open>Algebra and compensation\<close>

lemma ito_cross_bracket_compensated_martingale:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "progressive_process M F 0 K" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    and C: "predictable_process M F 0 C"
      "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
  shows "martingale M F 0 (\<lambda>t w. J t w * K t w - C t w)"
    "martingale M F 0 (\<lambda>t w. K t w * J t w - C t w)"
proof -
  let ?U = "\<lambda>s w. H s w + G s w"
  let ?V = "\<lambda>s w. H s w - G s w"
  have U2: "case_prod ?U \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF H2 G2] by (simp add: case_prod_unfold plus_fun_def)
  have V2: "case_prod ?V \<in> ito_L2_space bracket_energy"
    using spaceN_diff[OF H2 G2] by (simp add: case_prod_unfold minus_fun_def)
  obtain Zp Bp where p: "Zp 0 = 0" "Bp 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Zp t = Zp T"
    "\<And>t. T \<le> t \<Longrightarrow> Bp t = Bp T" "progressive_process M F 0 Zp"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Zp t \<in> ito_integral_at (case_prod ?U) t"
    "ito_driver M F Zp Bp"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?U (min t T) w < top \<and>
      Bp t w = enn2real (bracket.ito_path_energy ?U (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF predictable_process.add_predictable[OF H G] U2]) blast
  obtain Zm Bm where m: "Zm 0 = 0" "Bm 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Zm t = Zm T"
    "\<And>t. T \<le> t \<Longrightarrow> Bm t = Bm T" "progressive_process M F 0 Zm"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Zm t \<in> ito_integral_at (case_prod ?V) t"
    "ito_driver M F Zm Bm"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?V (min t T) w < top \<and>
      Bm t w = enn2real (bracket.ito_path_energy ?V (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF predictable_process.diff_predictable[OF H G] V2]) blast
  have jL2: "J t \<in> ito_L2_space M" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note HS = horizon_input_L2[OF t' H2]
    have "J t \<in> ito_L2_space M"
      using J(3)[OF t] unfolding S.ito_terminal_integral_rep[OF HS] S.ito_terminal_approx_def by blast
    then show ?thesis .
  qed
  have kL2: "K t \<in> ito_L2_space M" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note GS = horizon_input_L2[OF t' G2]
    have "K t \<in> ito_L2_space M"
      using K(3)[OF t] unfolding S.ito_terminal_integral_rep[OF GS] S.ito_terminal_approx_def by blast
    then show ?thesis .
  qed
  have plusrep: "(\<lambda>w. J t w + K t w) \<in> ito_integral_at (case_prod ?U) t" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note HS = horizon_input_L2[OF t' H2] and GS = horizon_input_L2[OF t' G2]
    have "ito_integral_at (case_prod H + case_prod G) t = ito_L2_class M (J t + K t)"
      using S.ito_terminal_integral_linear[OF HS GS J(3)[OF t] K(3)[OF t], of 1 1] by simp
    then show ?thesis using spaceN_add[OF jL2[OF t] kL2[OF t]]
      by (simp add: ito_L2_class_def case_prod_unfold plus_fun_def)
  qed
  have minusrep: "(\<lambda>w. J t w - K t w) \<in> ito_integral_at (case_prod ?V) t" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note HS = horizon_input_L2[OF t' H2] and GS = horizon_input_L2[OF t' G2]
    have "ito_integral_at (case_prod H - case_prod G) t = ito_L2_class M (J t - K t)"
      using S.ito_terminal_integral_linear[OF HS GS J(3)[OF t] K(3)[OF t], of 1 "-1"] by simp
    then show ?thesis using spaceN_diff[OF jL2[OF t] kL2[OF t]]
      by (simp add: ito_L2_class_def case_prod_unfold minus_fun_def)
  qed
  interpret P: ito_driver M F Zp Bp by (rule p(7))
  interpret N: ito_driver M F Zm Bm by (rule m(7))
  have zpc: "AE w in M. continuous_on {0..T} (\<lambda>t. Zp t w)"
    using P.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have zmc: "AE w in M. continuous_on {0..T} (\<lambda>t. Zm t w)"
    using N.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have sumc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w + K t w)"
    using J(4) K(4) by eventually_elim (auto intro!: continuous_intros)
  have diffc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w - K t w)"
    using J(4) K(4) by eventually_elim (auto intro!: continuous_intros)
  have eq_p: "AE w in M. \<forall>t\<in>{0..T}. Zp t w = J t w + K t w"
  proof (rule ito_integral_process_unique[OF U2 _ _ zpc sumc])
    fix t assume t: "t \<in> {0..T}"
    from p show "Zp t \<in> ito_integral_at (case_prod ?U) t" using t by blast
  next
    fix t assume t: "t \<in> {0..T}"
    show "(\<lambda>w. J t w + K t w) \<in> ito_integral_at (case_prod ?U) t" by (rule plusrep[OF t])
  qed
  have eq_m: "AE w in M. \<forall>t\<in>{0..T}. Zm t w = J t w - K t w"
  proof (rule ito_integral_process_unique[OF V2 _ _ zmc diffc])
    fix t assume t: "t \<in> {0..T}"
    from m show "Zm t \<in> ito_integral_at (case_prod ?V) t" using t by blast
  next
    fix t assume t: "t \<in> {0..T}"
    show "(\<lambda>w. J t w - K t w) \<in> ito_integral_at (case_prod ?V) t" by (rule minusrep[OF t])
  qed
  have pol4: "AE w in M. \<forall>t\<ge>0. (Bp t w - Bm t w) / 4 = ito_cross_prefix H G t w"
    by (rule ito_cross_bracket_from_polarization(4)[OF H G H2 G2 p(7) p(2) p(4) p(8) m(7) m(2) m(4) m(8)])
  have cpolar: "AE w in M. \<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
    using pol4 C(2)
  proof eventually_elim
    fix w assume p1: "\<forall>t\<ge>0. (Bp t w - Bm t w) / 4 = ito_cross_prefix H G t w"
      and p2: "\<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
    show "\<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      from p2[rule_format, OF t] p1[rule_format, OF t] show "C t w = (Bp t w - Bm t w) / 4" by simp
    qed
  qed
  interpret jP: progressive_process M F 0 J by (rule J(1))
  interpret kP: progressive_process M F 0 K by (rule K(1))
  interpret cP: predictable_process M F 0 C by (rule C(1))
  have aJ: "adapted F J borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule jP.adapted_process_axioms)
  have aK: "adapted F K borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule kP.adapted_process_axioms)
  have aC: "adapted F C borel"
    by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule cP.adapted_process_axioms)
  have adP: "adapted F (\<lambda>t w. J t w * K t w - C t w) borel"
    by (rule adapted_real_diff[OF adapted_real_mult[OF aJ aK] aC])
  have adP': "adapted F (\<lambda>t w. K t w * J t w - C t w) borel"
    by (rule adapted_real_diff[OF adapted_real_mult[OF aK aJ] aC])
  have polar: "(h + g)^2 - (h - g)^2 = 4 * (h * g)" for h g :: real
    by (simp add: power2_eq_square algebra_simps; linarith)
  have zp_all: "AE w in M. \<forall>t\<ge>0. Zp t w = J t w + K t w"
    using eq_p AE_space
  proof eventually_elim
    fix w assume e: "\<forall>t\<in>{0..T}. Zp t w = J t w + K t w"
    show "\<forall>t\<ge>0. Zp t w = J t w + K t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "Zp t w = J t w + K t w"
      proof (cases "T \<le> t")
        case True
        have "T \<in> {0..T}" using horizon_nonnegative by simp
        from p(3)[OF True] e[rule_format, OF this] J(2)[OF True] K(2)[OF True]
        show ?thesis by simp
      next
        case False
        then have "t \<in> {0..T}" using t by simp
        from e[rule_format, OF this] show ?thesis .
      qed
    qed
  qed
  have zm_all: "AE w in M. \<forall>t\<ge>0. Zm t w = J t w - K t w"
    using eq_m AE_space
  proof eventually_elim
    fix w assume e: "\<forall>t\<in>{0..T}. Zm t w = J t w - K t w"
    show "\<forall>t\<ge>0. Zm t w = J t w - K t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      show "Zm t w = J t w - K t w"
      proof (cases "T \<le> t")
        case True
        have "T \<in> {0..T}" using horizon_nonnegative by simp
        from m(3)[OF True] e[rule_format, OF this] J(2)[OF True] K(2)[OF True]
        show ?thesis by simp
      next
        case False
        then have "t \<in> {0..T}" using t by simp
        from e[rule_format, OF this] show ?thesis .
      qed
    qed
  qed
  have e12: "AE w in M. \<forall>t\<ge>0. Zp t w = J t w + K t w \<and> Zm t w = J t w - K t w"
    using zp_all zm_all
  proof eventually_elim
    fix w assume a: "\<forall>t\<ge>0. Zp t w = J t w + K t w" and b: "\<forall>t\<ge>0. Zm t w = J t w - K t w"
    show "\<forall>t\<ge>0. Zp t w = J t w + K t w \<and> Zm t w = J t w - K t w" using a b by blast
  qed
  have trio: "AE w in M. \<forall>t\<ge>0. Zp t w = J t w + K t w \<and> Zm t w = J t w - K t w \<and> C t w = (Bp t w - Bm t w) / 4"
    using e12 cpolar
  proof eventually_elim
    fix w assume a: "\<forall>t\<ge>0. Zp t w = J t w + K t w \<and> Zm t w = J t w - K t w"
      and c: "\<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
    show "\<forall>t\<ge>0. Zp t w = J t w + K t w \<and> Zm t w = J t w - K t w \<and> C t w = (Bp t w - Bm t w) / 4"
      using a c by blast
  qed
  have quart: "martingale M F 0 (\<lambda>t w. (1/4) *\<^sub>R ((Zp t w)^2 - Bp t w - ((Zm t w)^2 - Bm t w)))"
    using martingale.scaleR_const[OF martingale.diff[OF P.compensated_martingale N.compensated_martingale], of "1/4"] .
  have scal2: "(z1^2 - b1) - (z2^2 - b2) = 4 * (j * k - c)"
    if z1: "z1 = j + k" and z2: "z2 = j - k" and bb: "b1 - b2 = 4 * c"
    for z1 z2 b1 b2 j k c :: real
  proof -
    have g1a: "z1^2 - z2^2 = (j + k)^2 - (j - k)^2" using z1 z2 by simp
    have g1c: "b1 - b2 = 4 * c" using bb by simp
    have g1: "(z1^2 - z2^2) - (b1 - b2) = 4 * (j * k) - 4 * c"
      using g1a polar g1c by simp
    have g3: "4 * (j * k) - 4 * c = 4 * (j * k - c)" by (simp add: field_simps)
    have g2: "(z1^2 - b1) - (z2^2 - b2) = (z1^2 - z2^2) - (b1 - b2)"
      by (simp add: algebra_simps)
    have "(z1^2 - b1) - (z2^2 - b2) = (z1^2 - z2^2) - (b1 - b2)" by (rule g2)
    also have "... = 4 * (j * k) - 4 * c" by (rule g1)
    also have "... = 4 * (j * k - c)" by (rule g3)
    finally show ?thesis .
  qed
  have m1: "martingale M F 0 (\<lambda>t w. J t w * K t w - C t w)"
  proof (rule martingale_fixed_time_AE_cong[OF quart adP])
    fix t :: real assume t: "0 \<le> t"
    show "AE w in M. (1/4) *\<^sub>R ((Zp t w)^2 - Bp t w - ((Zm t w)^2 - Bm t w)) = J t w * K t w - C t w"
      using trio
    proof eventually_elim
      fix w assume e: "\<forall>s\<ge>0. Zp s w = J s w + K s w \<and> Zm s w = J s w - K s w \<and> C s w = (Bp s w - Bm s w) / 4"
      have pz: "Zp t w = J t w + K t w" using e[rule_format, OF t] by blast
      have zm: "Zm t w = J t w - K t w" using e[rule_format, OF t] by blast
      have cc: "C t w = (Bp t w - Bm t w) / 4" using e[rule_format, OF t] by blast
      have bmeq: "Bp t w - Bm t w = 4 * C t w" using cc by simp
      have x: "((Zp t w)^2 - Bp t w) - ((Zm t w)^2 - Bm t w) = 4 * (J t w * K t w - C t w)"
        by (rule scal2[rule_format, OF pz zm bmeq])
      have x2: "(1/4) *\<^sub>R ((Zp t w)^2 - Bp t w - ((Zm t w)^2 - Bm t w)) = J t w * K t w - C t w"
        unfolding x by (simp add: real_scaleR_def field_simps)
      show "(1/4) *\<^sub>R ((Zp t w)^2 - Bp t w - ((Zm t w)^2 - Bm t w)) = J t w * K t w - C t w" by (rule x2)
    qed
  qed
  have m2: "martingale M F 0 (\<lambda>t w. K t w * J t w - C t w)"
  proof (rule martingale_fixed_time_AE_cong[OF m1 adP'])
    fix t :: real assume t: "0 \<le> t"
    show "AE w in M. J t w * K t w - C t w = K t w * J t w - C t w" by simp
  qed
  show "martingale M F 0 (\<lambda>t w. J t w * K t w - C t w)" by (rule m1)
  show "martingale M F 0 (\<lambda>t w. K t w * J t w - C t w)" by (rule m2)
qed

lemma ito_cross_bracket_unique:
  fixes C D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes C: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
    and D: "AE w in M. \<forall>t\<ge>0. D t w = ito_cross_prefix H G t w"
  shows "AE w in M. \<forall>t\<ge>0. C t w = D t w"
proof -
  show ?thesis using C D proof eventually_elim
    fix w assume c: "\<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
      and d: "\<forall>t\<ge>0. D t w = ito_cross_prefix H G t w"
    show "\<forall>t\<ge>0. C t w = D t w" using c d by auto
  qed
qed

lemma ito_cross_bracket_symmetric:
  fixes C D :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes C: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
    and D: "AE w in M. \<forall>t\<ge>0. D t w = ito_cross_prefix G H t w"
  shows "AE w in M. \<forall>t\<ge>0. C t w = D t w"
proof -
  show ?thesis using C D
    by eventually_elim (simp add: ito_cross_prefix_def mult.commute)
qed

lemma ito_cross_bracket_cong_energy_AE:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H': "predictable_process M F 0 H'" and G': "predictable_process M F 0 G'"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy" "case_prod H' \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy" "case_prod G' \<in> ito_L2_space bracket_energy"
    and eq: "AE z in bracket_energy. case_prod H z = case_prod H' z"
      "AE z in bracket_energy. case_prod G z = case_prod G' z"
    and C: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
  shows "\<And>t. t \<in> {0..T} \<Longrightarrow> ito_integral_at (case_prod H) t = ito_integral_at (case_prod H') t"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> ito_integral_at (case_prod G) t = ito_integral_at (case_prod G') t"
    "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H' G' t w"
proof -
  have carrier: "{0<..t} \<times> space M \<in> sets bracket_energy"
    if b: "0 \<le> t" "t \<le> T" for t
  proof -
    interpret S: ito_horizon M F X A t by unfold_locales (rule b(1))
    show ?thesis unfolding sets_bracket_energy sets_restrict_space
      by (rule image_eqI[of _ _ "{0<..t} \<times> space M"])
        (use b S.energy_carrier_predictable in auto)
  qed
  show "\<And>t. t \<in> {0..T} \<Longrightarrow> ito_integral_at (case_prod H) t = ito_integral_at (case_prod H') t"
  proof -
    fix t assume t: "t \<in> {0..T}"
    then have b: "0 \<le> t" "t \<le> T" by auto
    let ?U = "{0<..t} \<times> space M"
    have U: "?U \<inter> space bracket_energy \<in> sets bracket_energy"
      by (rule sets.Int[OF carrier[OF b] sets.top])
    have ae': "AE z in ito_horizon.bracket_energy M F A t. case_prod H z = case_prod H' z"
      unfolding bracket_energy_restrict_horizon[OF b] AE_restrict_space_iff[OF U]
      using eq(1) by eventually_elim simp
    have cls: "ito_L2_class (ito_horizon.bracket_energy M F A t) (case_prod H) =
        ito_L2_class (ito_horizon.bracket_energy M F A t) (case_prod H')"
      by (rule ito_L2_class_eq_iff[THEN iffD2, OF horizon_input_L2[OF b H2(1)]
        horizon_input_L2[OF b H2(2)] ae'])
    show "ito_integral_at (case_prod H) t = ito_integral_at (case_prod H') t" using cls by simp
  qed
  show "\<And>t. t \<in> {0..T} \<Longrightarrow> ito_integral_at (case_prod G) t = ito_integral_at (case_prod G') t"
  proof -
    fix t assume t: "t \<in> {0..T}"
    then have b: "0 \<le> t" "t \<le> T" by auto
    let ?U = "{0<..t} \<times> space M"
    have U: "?U \<inter> space bracket_energy \<in> sets bracket_energy"
      by (rule sets.Int[OF carrier[OF b] sets.top])
    have ae': "AE z in ito_horizon.bracket_energy M F A t. case_prod G z = case_prod G' z"
      unfolding bracket_energy_restrict_horizon[OF b] AE_restrict_space_iff[OF U]
      using eq(2) by eventually_elim simp
    have cls: "ito_L2_class (ito_horizon.bracket_energy M F A t) (case_prod G) =
        ito_L2_class (ito_horizon.bracket_energy M F A t) (case_prod G')"
      by (rule ito_L2_class_eq_iff[THEN iffD2, OF horizon_input_L2[OF b G2(1)]
        horizon_input_L2[OF b G2(2)] ae'])
    show "ito_integral_at (case_prod G) t = ito_integral_at (case_prod G') t" using cls by simp
  qed
  let ?P = "\<lambda>z. case_prod H z = case_prod H' z \<and> case_prod G z = case_prod G' z"
  let ?E = "{z \<in> space bracket_energy. \<not> ?P z}"
  have mP: "Measurable.pred bracket_energy ?P"
    using predictable_bracket_energy_square(1)[OF H] predictable_bracket_energy_square(1)[OF H']
      predictable_bracket_energy_square(1)[OF G] predictable_bracket_energy_square(1)[OF G'] by measurable
  have E: "?E \<in> sets bracket_energy" using mP by measurable
  have aeP: "AE z in bracket_energy. ?P z" using eq by eventually_elim blast
  have zero: "emeasure bracket_energy ?E = 0"
    using aeP by (simp only: AE_iff_measurable[OF E refl])
  have secmeas: "(\<lambda>w. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E)) \<in> borel_measurable M"
    by (rule measurable_bracket_section, rule trace_in_product) (use E in \<open>simp add: sets_bracket_energy\<close>)
  have seczero: "AE w in M. emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E) = 0"
    using zero unfolding emeasure_bracket_energy[OF E]
    by (intro nn_integral_0_iff_AE[THEN iffD1, OF secmeas])
  have path: "AE w in M. AE t in bracket_kernel w. ?P (t,w)"
    using seczero AE_space
  proof eventually_elim
    fix w assume z: "emeasure (bracket_kernel w) ((\<lambda>t. (t,w)) -` ?E) = 0" and w: "w \<in> space M"
    have Eprod: "?E \<in> sets (borel \<Otimes>\<^sub>M M)"
      by (rule trace_in_product) (use E in \<open>simp add: sets_bracket_energy\<close>)
    have secset: "((\<lambda>t. (t,w)) -` ?E) \<in> sets (bracket_kernel w)"
      using sets_Pair2[OF Eprod, of w] w by (simp add: space_F)
    have null: "((\<lambda>t. (t,w)) -` ?E) \<in> null_sets (bracket_kernel w)"
      using z secset by (simp add: null_sets_def)
    show "AE t in bracket_kernel w. ?P (t,w)"
      using AE_not_in[OF null] prefix.AE_bracket_kernel_horizon[of w]
      by eventually_elim (use w in \<open>auto simp: space_bracket_energy\<close>)
  qed
  have i: "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H s w * G s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H s w * G s w))"
    by (rule ito_cross_prefix_integrable[OF H G H2(1) G2(1)])
  have i': "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H' s w * G' s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H' s w * G' s w))"
    by (rule ito_cross_prefix_integrable[OF H' G' H2(2) G2(2)])
  show "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H' G' t w"
    using C path i i'
  proof eventually_elim
    fix w assume c: "\<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
      and p: "AE t in bracket_kernel w. ?P (t,w)"
      and i: "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H s w * G s w) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H s w * G s w))"
      and i': "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H' s w * G' s w) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H' s w * G' s w))"
    show "\<forall>t\<ge>0. C t w = ito_cross_prefix H' G' t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      let ?u = "min t T"
      have u: "?u \<in> {0..T}" using t horizon_nonnegative by simp
      have int: "ito_cross_prefix H G t w = ito_cross_prefix H' G' t w"
        unfolding ito_cross_prefix_def set_lebesgue_integral_def
      proof (rule integral_cong_AE)
        show "(\<lambda>x. indicat_real {0<..?u} x *\<^sub>R (H x w * G x w)) \<in> borel_measurable (bracket_kernel w)"
          using i[rule_format, OF u, THEN conjunct1, unfolded set_integrable_def] by measurable
        show "(\<lambda>x. indicat_real {0<..?u} x *\<^sub>R (H' x w * G' x w)) \<in> borel_measurable (bracket_kernel w)"
          using i'[rule_format, OF u, THEN conjunct1, unfolded set_integrable_def] by measurable
        show "AE x in bracket_kernel w. indicat_real {0<..?u} x *\<^sub>R (H x w * G x w) =
            indicat_real {0<..?u} x *\<^sub>R (H' x w * G' x w)"
          using p by eventually_elim auto
      qed
      show "C t w = ito_cross_prefix H' G' t w"
        using c[rule_format, OF t] int by simp
    qed
  qed
qed

corollary ito_cross_bracket_compensated_martingale_cong_energy_AE:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H': "predictable_process M F 0 H'" and G': "predictable_process M F 0 G'"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy" "case_prod H' \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy" "case_prod G' \<in> ito_L2_space bracket_energy"
    and eq: "AE z in bracket_energy. case_prod H z = case_prod H' z"
      "AE z in bracket_energy. case_prod G z = case_prod G' z"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H') t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "progressive_process M F 0 K" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G') t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    and C: "predictable_process M F 0 C"
      "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
  shows "martingale M F 0 (\<lambda>t w. J t w * K t w - C t w)"
proof -
  note cong = ito_cross_bracket_cong_energy_AE[OF H G H' G' H2(1) H2(2) G2(1) G2(2) eq C(2)]
  have Jr: "J t \<in> ito_integral_at (case_prod H') t" if t: "t \<in> {0..T}" for t
    using J(3)[OF t] cong(1)[OF t] by simp
  have Kr: "K t \<in> ito_integral_at (case_prod G') t" if t: "t \<in> {0..T}" for t
    using K(3)[OF t] cong(2)[OF t] by simp
  show ?thesis
    by (rule ito_cross_bracket_compensated_martingale(1)[OF H' G' H2(2) G2(2)
      J(1) J(2) Jr J(4) K(1) K(2) Kr K(4) C(1) cong(3)])
qed

lemma ito_cross_bracket_compensated_martingale_cong:
  fixes J K C J' K' C' :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes comp: "martingale M F 0 (\<lambda>t w. J t w * K t w - C t w)"
    and adapted: "adapted F J' borel" "adapted F K' borel" "adapted F C' borel"
    and J: "AE w in M. \<forall>t\<ge>0. J t w = J' t w"
    and K: "AE w in M. \<forall>t\<ge>0. K t w = K' t w"
    and C: "AE w in M. \<forall>t\<ge>0. C t w = C' t w"
  shows "AE w in M. \<forall>t\<ge>0. J t w * K t w - C t w = J' t w * K' t w - C' t w"
    "martingale M F 0 (\<lambda>t w. J' t w * K' t w - C' t w)"
proof -
  show "AE w in M. \<forall>t\<ge>0. J t w * K t w - C t w = J' t w * K' t w - C' t w"
    using J K C by eventually_elim auto
  have ad: "adapted F (\<lambda>t w. J' t w * K' t w - C' t w) borel"
    by (rule adapted_real_diff[OF adapted_real_mult[OF adapted(1) adapted(2)] adapted(3)])
  show "martingale M F 0 (\<lambda>t w. J' t w * K' t w - C' t w)"
  proof (rule martingale_fixed_time_AE_cong[OF comp ad])
    fix t :: real assume t: "0 \<le> t"
    show "AE w in M. J t w * K t w - C t w = J' t w * K' t w - C' t w"
      using J K C by eventually_elim (use t in auto)
  qed
qed

lemma ito_cross_bracket_linear_left:
  assumes H: "predictable_process M F 0 H1" "predictable_process M F 0 H2"
    and G: "predictable_process M F 0 G"
    and L2: "case_prod H1 \<in> ito_L2_space bracket_energy" "case_prod H2 \<in> ito_L2_space bracket_energy"
      "case_prod G \<in> ito_L2_space bracket_energy"
    and C1: "AE w in M. \<forall>t\<ge>0. C1 t w = ito_cross_prefix H1 G t w"
    and C2: "AE w in M. \<forall>t\<ge>0. C2 t w = ito_cross_prefix H2 G t w"
    and C: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix (\<lambda>s w. a * H1 s w + b * H2 s w) G t w"
  shows "AE w in M. \<forall>t\<ge>0. C t w = a * C1 t w + b * C2 t w"
proof -
  have i1: "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H1 s w * G s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H1 s w * G s w))"
    by (rule ito_cross_prefix_integrable[OF H(1) G L2(1) L2(3)])
  have i2: "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H2 s w * G s w) \<and>
    set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H2 s w * G s w))"
    by (rule ito_cross_prefix_integrable[OF H(2) G L2(2) L2(3)])
  show ?thesis using C C1 C2 i1 i2
  proof eventually_elim
    fix w assume c: "\<forall>t\<ge>0. C t w = ito_cross_prefix (\<lambda>s w. a * H1 s w + b * H2 s w) G t w"
      and c1: "\<forall>t\<ge>0. C1 t w = ito_cross_prefix H1 G t w"
      and c2: "\<forall>t\<ge>0. C2 t w = ito_cross_prefix H2 G t w"
      and p1: "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H1 s w * G s w) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H1 s w * G s w))"
      and p2: "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. H2 s w * G s w) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. abs (H2 s w * G s w))"
    show "\<forall>t\<ge>0. C t w = a * C1 t w + b * C2 t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      let ?u = "min t T"
      have u: "?u \<in> {0..T}" using t horizon_nonnegative by simp
      have e1: "set_integrable (bracket_kernel w) {0<..?u} (\<lambda>s. a * (H1 s w * G s w))"
        using integrable_mult_right[OF p1[rule_format, OF u, THEN conjunct1, unfolded set_integrable_def], of a]
        by (simp add: set_integrable_def real_scaleR_def mult.assoc mult.left_commute)
      have e2: "set_integrable (bracket_kernel w) {0<..?u} (\<lambda>s. b * (H2 s w * G s w))"
        using integrable_mult_right[OF p2[rule_format, OF u, THEN conjunct1, unfolded set_integrable_def], of b]
        by (simp add: set_integrable_def real_scaleR_def mult.assoc mult.left_commute)
      have distrib: "(a * H1 s w + b * H2 s w) * G s w =
        a * (H1 s w * G s w) + b * (H2 s w * G s w)" for s
        by (simp add: distrib_right mult.assoc)
      have int: "ito_cross_prefix (\<lambda>s w. a * H1 s w + b * H2 s w) G t w =
          a * ito_cross_prefix H1 G t w + b * ito_cross_prefix H2 G t w"
        unfolding ito_cross_prefix_def
        by (simp only: distrib set_integral_add(2)[OF e1 e2] set_integral_mult_right)
      show "C t w = a * C1 t w + b * C2 t w"
        using c[rule_format, OF t] c1[rule_format, OF t] c2[rule_format, OF t] int by simp
    qed
  qed
qed

lemma ito_cross_bracket_linear_right:
  assumes H: "predictable_process M F 0 H"
    and G: "predictable_process M F 0 G1" "predictable_process M F 0 G2"
    and L2: "case_prod H \<in> ito_L2_space bracket_energy" "case_prod G1 \<in> ito_L2_space bracket_energy"
      "case_prod G2 \<in> ito_L2_space bracket_energy"
    and C1: "AE w in M. \<forall>t\<ge>0. C1 t w = ito_cross_prefix H G1 t w"
    and C2: "AE w in M. \<forall>t\<ge>0. C2 t w = ito_cross_prefix H G2 t w"
    and C: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H (\<lambda>s w. a * G1 s w + b * G2 s w) t w"
  shows "AE w in M. \<forall>t\<ge>0. C t w = a * C1 t w + b * C2 t w"
proof -
  have C1': "AE w in M. \<forall>t\<ge>0. C1 t w = ito_cross_prefix G1 H t w"
    using C1 by eventually_elim (simp add: ito_cross_prefix_def mult.commute)
  have C2': "AE w in M. \<forall>t\<ge>0. C2 t w = ito_cross_prefix G2 H t w"
    using C2 by eventually_elim (simp add: ito_cross_prefix_def mult.commute)
  have C': "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix (\<lambda>s w. a * G1 s w + b * G2 s w) H t w"
    using C by eventually_elim (simp add: ito_cross_prefix_def mult.commute)
  show ?thesis
    by (rule ito_cross_bracket_linear_left[OF G(1) G(2) H L2(2) L2(3) L2(1) C1' C2' C'])
qed

lemma ito_cross_bracket_diagonal:
  assumes H: "predictable_process M F 0 H" and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and B: "ito_driver M F J B"
    and C: "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H H t w"
  shows "AE w in M. \<forall>t\<ge>0. C t w = B t w"
proof -
  interpret b: ito_driver M F J B by (rule B)
  obtain D where D: "ito_driver M F J D" "D 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> D t = D T"
      "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
        D t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule ito_integral_process_bracket[OF H H2 J(1) J(2) J(3) b.X_continuous])
      (assumption | rule that)+
  have sq: "AE w in M. \<forall>u\<in>{0..T}. set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (H s w)^2) \<and>
      D u w = (LINT s:{0<..u}|bracket_kernel w. (H s w)^2)"
    by (rule ito_integral_bracket_square_prefix[OF H D(1) D(4)])
  have unique: "AE w in M. \<forall>t\<ge>0. B t w = D t w"
    by (rule ito_driver.supplied_bracket_unique[OF B D(1)])
  show ?thesis using C sq unique
  proof eventually_elim
    fix w assume c: "\<forall>t\<ge>0. C t w = ito_cross_prefix H H t w"
      and sq: "\<forall>u\<in>{0..T}. set_integrable (bracket_kernel w) {0<..u} (\<lambda>s. (H s w)^2) \<and>
        D u w = (LINT s:{0<..u}|bracket_kernel w. (H s w)^2)"
      and db: "\<forall>t\<ge>0. B t w = D t w"
    show "\<forall>t\<ge>0. C t w = B t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      let ?u = "min t T"
      have u: "?u \<in> {0..T}" using t horizon_nonnegative by simp
      have frozen: "D t w = D ?u w"
      proof (cases "t \<le> T")
        case True then show ?thesis by (simp add: min.absorb1)
      next
        case False
        then have "T \<le> t" by simp
        then show ?thesis using D(3)[of t] by (simp add: min.absorb2)
      qed
      have cross: "ito_cross_prefix H H t w = (LINT s:{0<..?u}|bracket_kernel w. (H s w)^2)"
        by (simp add: ito_cross_prefix_def power2_eq_square)
      show "C t w = B t w"
        using c[rule_format, OF t] db[rule_format, OF t]
          sq[rule_format, OF u, THEN conjunct2] cross frozen by simp
    qed
  qed
qed

subsection \<open>Cross-increment sums on the capped dyadic grid\<close>

definition ito_cross_qvar ::
  "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_cross_qvar J K u n t w =
    (let d = (\<lambda>k::nat. min t (u * real k / 2^n)) in
      \<Sum>k<2^n. (J (d (Suc k)) w - J (d k) w) * (K (d (Suc k)) w - K (d k) w))"

lemma ito_cross_qvar_polarization:
  "ito_cross_qvar J K u n t w =
    (capped_dyadic_qvar (\<lambda>s w. J s w + K s w) u n t w -
     capped_dyadic_qvar (\<lambda>s w. J s w - K s w) u n t w) / 4"
proof -
  have cell: "((J (min t (u * (1 + real k) / 2 ^ n)) w
        + K (min t (u * (1 + real k) / 2 ^ n)) w)
      - (J (min t (u * real k / 2 ^ n)) w + K (min t (u * real k / 2 ^ n)) w))\<^sup>2
      - ((J (min t (u * (1 + real k) / 2 ^ n)) w
        - K (min t (u * (1 + real k) / 2 ^ n)) w)
      - (J (min t (u * real k / 2 ^ n)) w - K (min t (u * real k / 2 ^ n)) w))\<^sup>2
    = 4 * ((J (min t (u * (1 + real k) / 2 ^ n)) w - J (min t (u * real k / 2 ^ n)) w)
      * (K (min t (u * (1 + real k) / 2 ^ n)) w - K (min t (u * real k / 2 ^ n)) w))"
    for k :: nat
    by algebra
  show ?thesis
    unfolding ito_cross_qvar_def capped_dyadic_qvar_def qvar_def
    apply (simp add: sum_subtractf[symmetric] sum_distrib_right cell)
    apply (rule sum.cong)
    apply simp_all
    done
qed

theorem ito_cross_qvar_uniform_in_probability:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "progressive_process M F 0 K" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    and C: "predictable_process M F 0 C"
      "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
  obtains S :: "nat \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. S n \<in> borel_measurable M" "\<And>n w. 0 \<le> S n w"
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_cross_qvar J K T n t w - C t w\<bar>)"
    "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
proof -
  let ?U = "\<lambda>s w. H s w + G s w"
  let ?V = "\<lambda>s w. H s w - G s w"
  have U2: "case_prod ?U \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF H2 G2] by (simp add: case_prod_unfold plus_fun_def)
  have V2: "case_prod ?V \<in> ito_L2_space bracket_energy"
    using spaceN_diff[OF H2 G2] by (simp add: case_prod_unfold minus_fun_def)
  obtain Zp Bp where p: "Zp 0 = 0" "Bp 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Zp t = Zp T"
    "\<And>t. T \<le> t \<Longrightarrow> Bp t = Bp T" "progressive_process M F 0 Zp"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Zp t \<in> ito_integral_at (case_prod ?U) t"
    "ito_driver M F Zp Bp"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?U (min t T) w < top \<and>
      Bp t w = enn2real (bracket.ito_path_energy ?U (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF predictable_process.add_predictable[OF H G] U2]) blast
  obtain Zm Bm where m: "Zm 0 = 0" "Bm 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Zm t = Zm T"
    "\<And>t. T \<le> t \<Longrightarrow> Bm t = Bm T" "progressive_process M F 0 Zm"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Zm t \<in> ito_integral_at (case_prod ?V) t"
    "ito_driver M F Zm Bm"
    "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy ?V (min t T) w < top \<and>
      Bm t w = enn2real (bracket.ito_path_energy ?V (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF predictable_process.diff_predictable[OF H G] V2]) blast
  have jL2: "J t \<in> ito_L2_space M" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note HS = horizon_input_L2[OF t' H2]
    have "J t \<in> ito_L2_space M"
      using J(3)[OF t] unfolding S.ito_terminal_integral_rep[OF HS] S.ito_terminal_approx_def by blast
    then show ?thesis .
  qed
  have kL2: "K t \<in> ito_L2_space M" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note GS = horizon_input_L2[OF t' G2]
    have "K t \<in> ito_L2_space M"
      using K(3)[OF t] unfolding S.ito_terminal_integral_rep[OF GS] S.ito_terminal_approx_def by blast
    then show ?thesis .
  qed
  have plusrep: "(\<lambda>w. J t w + K t w) \<in> ito_integral_at (case_prod ?U) t" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note HS = horizon_input_L2[OF t' H2] and GS = horizon_input_L2[OF t' G2]
    have "ito_integral_at (case_prod H + case_prod G) t = ito_L2_class M (J t + K t)"
      using S.ito_terminal_integral_linear[OF HS GS J(3)[OF t] K(3)[OF t], of 1 1] by simp
    then show ?thesis using spaceN_add[OF jL2[OF t] kL2[OF t]]
      by (simp add: ito_L2_class_def case_prod_unfold plus_fun_def)
  qed
  have minusrep: "(\<lambda>w. J t w - K t w) \<in> ito_integral_at (case_prod ?V) t" if t: "t \<in> {0..T}" for t
  proof -
    from t have t': "0 \<le> t" "t \<le> T" by auto
    interpret S: ito_horizon M F X A t by unfold_locales (rule t'(1))
    note HS = horizon_input_L2[OF t' H2] and GS = horizon_input_L2[OF t' G2]
    have "ito_integral_at (case_prod H - case_prod G) t = ito_L2_class M (J t - K t)"
      using S.ito_terminal_integral_linear[OF HS GS J(3)[OF t] K(3)[OF t], of 1 "-1"] by simp
    then show ?thesis using spaceN_diff[OF jL2[OF t] kL2[OF t]]
      by (simp add: ito_L2_class_def case_prod_unfold minus_fun_def)
  qed
  interpret P: ito_driver M F Zp Bp by (rule p(7))
  interpret N: ito_driver M F Zm Bm by (rule m(7))
  have zpc: "AE w in M. continuous_on {0..T} (\<lambda>t. Zp t w)"
    using P.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have zmc: "AE w in M. continuous_on {0..T} (\<lambda>t. Zm t w)"
    using N.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have sumc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w + K t w)"
    using J(4) K(4) by eventually_elim (auto intro!: continuous_intros)
  have diffc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w - K t w)"
    using J(4) K(4) by eventually_elim (auto intro!: continuous_intros)
  have eq_p: "AE w in M. \<forall>t\<in>{0..T}. Zp t w = J t w + K t w"
  proof (rule ito_integral_process_unique[OF U2 _ _ zpc sumc])
    fix t assume t: "t \<in> {0..T}"
    from p show "Zp t \<in> ito_integral_at (case_prod ?U) t" using t by blast
  next
    fix t assume t: "t \<in> {0..T}"
    show "(\<lambda>w. J t w + K t w) \<in> ito_integral_at (case_prod ?U) t" by (rule plusrep[OF t])
  qed
  have eq_m: "AE w in M. \<forall>t\<in>{0..T}. Zm t w = J t w - K t w"
  proof (rule ito_integral_process_unique[OF V2 _ _ zmc diffc])
    fix t assume t: "t \<in> {0..T}"
    from m show "Zm t \<in> ito_integral_at (case_prod ?V) t" using t by blast
  next
    fix t assume t: "t \<in> {0..T}"
    show "(\<lambda>w. J t w - K t w) \<in> ito_integral_at (case_prod ?V) t" by (rule minusrep[OF t])
  qed
  have pol4: "AE w in M. \<forall>t\<ge>0. (Bp t w - Bm t w) / 4 = ito_cross_prefix H G t w"
    by (rule ito_cross_bracket_from_polarization(4)[OF H G H2 G2 p(7) p(2) p(4) p(8) m(7) m(2) m(4) m(8)])
  have cpolar: "AE w in M. \<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
    using pol4 C(2) by eventually_elim auto
  obtain Sp where Spm: "\<And>n. Sp n \<in> borel_measurable M" and Sp0: "\<And>n w. 0 \<le> Sp n w"
    and Spsup: "AE w in M. \<forall>n. Sp n w =
      (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar Zp T n t w - Bp t w\<bar>)"
    and Sptail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < Sp n w}) \<longlonglongrightarrow> 0"
    by (rule P.capped_dyadic_qvar_uniform_in_probability[OF horizon_nonnegative]) blast
  obtain Sm where Smm: "\<And>n. Sm n \<in> borel_measurable M" and Sm0: "\<And>n w. 0 \<le> Sm n w"
    and Smsup: "AE w in M. \<forall>n. Sm n w =
      (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar Zm T n t w - Bm t w\<bar>)"
    and Smtail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < Sm n w}) \<longlonglongrightarrow> 0"
    by (rule N.capped_dyadic_qvar_uniform_in_probability[OF horizon_nonnegative]) blast
  have qcont: "continuous_on {0..T} (\<lambda>t. ito_cross_qvar J K T n t w)"
    if jc: "continuous_on {0..T} (\<lambda>t. J t w)"
    and kc: "continuous_on {0..T} (\<lambda>t. K t w)" for n w
  proof -
    have capJ: "continuous_on {0..T} (\<lambda>t. J (min t (T * real j / 2^n)) w)" for j :: nat
    proof -
      let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
      have "?c ` {0..T} \<subseteq> {0..T}" using horizon_nonnegative by auto
      then have "continuous_on (?c ` {0..T}) (\<lambda>t. J t w)"
        by (rule continuous_on_subset[OF jc])
      then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. J t w"]
        by (simp add: comp_def continuous_intros)
    qed
    have capK: "continuous_on {0..T} (\<lambda>t. K (min t (T * real j / 2^n)) w)" for j :: nat
    proof -
      let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
      have "?c ` {0..T} \<subseteq> {0..T}" using horizon_nonnegative by auto
      then have "continuous_on (?c ` {0..T}) (\<lambda>t. K t w)"
        by (rule continuous_on_subset[OF kc])
      then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. K t w"]
        by (simp add: comp_def continuous_intros)
    qed
    show ?thesis unfolding ito_cross_qvar_def Let_def
      by (intro continuous_intros capJ capK)
  qed
  show thesis
  proof (cases "T = 0")
    case True
    show ?thesis
    proof (rule that[of "\<lambda>_ _. 0"])
      show "AE w in M. \<forall>n. 0 = (SUP t\<in>{0..T}. \<bar>ito_cross_qvar J K T n t w - C t w\<bar>)"
        using cpolar
      proof eventually_elim
        fix w assume c: "\<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
        have "C 0 w = 0" using c[rule_format, of 0] p(2) m(2) by simp
        then show "\<forall>n. 0 = (SUP t\<in>{0..T}. \<bar>ito_cross_qvar J K T n t w - C t w\<bar>)"
          by (simp add: True ito_cross_qvar_def)
      qed
    qed simp_all
  next
    case False
    then have pos: "0 < T" using horizon_nonnegative by simp
    interpret G: horizon_sq_int_martingale M F X T
      by (intro horizon_sq_int_martingale.intro[OF X_martingale]
          horizon_sq_int_martingale_axioms.intro pos prob_space_axioms X_square_integrable)
    interpret jP: progressive_process M F 0 J by (rule J(1))
    interpret kP: progressive_process M F 0 K by (rule K(1))
    interpret cP: predictable_process M F 0 C by (rule C(1))
    have aJ: "adapted F J borel"
      by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule jP.adapted_process_axioms)
    have aK: "adapted F K borel"
      by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule kP.adapted_process_axioms)
    have aC: "adapted F C borel"
      by (rule adapted_iff_afp_adapted_process[THEN iffD2]; rule cP.adapted_process_axioms)
    have qm: "ito_cross_qvar J K T n t \<in> borel_measurable M" if t: "0 \<le> t" for n t
    proof -
      have pts: "0 \<le> min t (T * real k / 2^n)" for k :: nat
        using t horizon_nonnegative by simp
      have jm: "J (min t (T * real k / 2^n)) \<in> borel_measurable M" for k :: nat
        by (rule measurable_F_imp_M[OF adaptedD[OF aJ pts]])
      have km: "K (min t (T * real k / 2^n)) \<in> borel_measurable M" for k :: nat
        by (rule measurable_F_imp_M[OF adaptedD[OF aK pts]])
      show ?thesis unfolding ito_cross_qvar_def Let_def using jm km by measurable
    qed
    let ?I = "{(l,k::nat). k \<le> 2^l}"
    let ?h = "\<lambda>n t w. \<bar>ito_cross_qvar J K T n t w - C t w\<bar>"
    let ?S = "\<lambda>n w. enn2real (SUP (l,k)\<in>?I. ennreal (?h n (G.dy l k) w))"
    have dp: "G.dy l k \<in> {0..T}" if "k \<le> 2^l" for l k
      using G.dy_nonneg G.dy_le_u[OF that] by simp
    have Sm: "?S n \<in> borel_measurable M" for n
    proof (intro borel_measurable_enn2real borel_measurable_SUP)
      show "countable ?I" by simp
      fix z assume "z \<in> ?I"
      then obtain l k where z: "z = (l,k)" by (cases z) auto
      have t: "0 \<le> G.dy l k" by (rule G.dy_nonneg)
      show "(\<lambda>w. case z of (l,k) \<Rightarrow> ennreal (?h n (G.dy l k) w)) \<in> borel_measurable M"
        unfolding z case_prod_conv using qm[OF t] measurable_F_imp_M[OF adaptedD[OF aC t]] by measurable
    qed
    have S0: "0 \<le> ?S n w" for n w by simp
    have seq: "AE w in M. \<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
      using cpolar J(4) K(4) P.A_paths N.A_paths
    proof eventually_elim
      fix w assume cp: "\<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
        and jc: "continuous_on {0..T} (\<lambda>t. J t w)"
        and kc: "continuous_on {0..T} (\<lambda>t. K t w)"
        and bp: "Bp 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Bp t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> Bp s w \<le> Bp t w)"
        and bm: "Bm 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Bm t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> Bm s w \<le> Bm t w)"
      have bpc: "continuous_on {0..T} (\<lambda>t. Bp t w)"
        by (rule continuous_on_subset[OF bp[THEN conjunct2, THEN conjunct1]]) auto
      have bmc: "continuous_on {0..T} (\<lambda>t. Bm t w)"
        by (rule continuous_on_subset[OF bm[THEN conjunct2, THEN conjunct1]]) auto
      have bc: "continuous_on {0..T} (\<lambda>t. (Bp t w - Bm t w) / 4)"
        using bpc bmc by (intro continuous_intros; simp_all)
      have cc: "continuous_on {0..T} (\<lambda>t. C t w)"
        by (rule continuous_on_cong[THEN iffD2, OF refl _ bc]) (use cp in auto)
      show "\<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
      proof
        fix n
        have c: "continuous_on {0..T} (\<lambda>t. ?h n t w)"
          by (intro continuous_intros cc qcont[OF jc kc])
        have ne: "{0..T} \<noteq> {}" using horizon_nonnegative by simp
        from continuous_attains_sup[OF compact_Icc ne c]
        obtain t where t: "t \<in> {0..T}" and max: "\<And>u. u \<in> {0..T} \<Longrightarrow> ?h n u w \<le> ?h n t w" by blast
        let ?E = "SUP (l,k)\<in>?I. ennreal (?h n (G.dy l k) w)"
        have upper: "?E \<le> ennreal (?h n t w)" by (rule SUP_least) (auto intro: ennreal_leI max dp)
        let ?k = "\<lambda>l. nat \<lfloor>t * 2^l / T\<rfloor>"
        have idx: "?k l \<le> 2^l" for l using G.dy_floor_idx[of t l] t by simp
        have lim: "(\<lambda>l. ?h n (G.dy l (?k l)) w) \<longlonglongrightarrow> ?h n t w"
          using c t dp[OF idx] G.dy_floor_tendsto[of t]
          unfolding continuous_on_sequentially comp_def by simp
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
    let ?hp = "\<lambda>n t w. \<bar>capped_dyadic_qvar Zp T n t w - Bp t w\<bar>"
    let ?hm = "\<lambda>n t w. \<bar>capped_dyadic_qvar Zm T n t w - Bm t w\<bar>"
    have bound: "AE w in M. \<forall>n. ?S n w \<le> (Sp n w + Sm n w) / 4"
      using seq Spsup Smsup eq_p eq_m cpolar J(4) K(4) P.X_continuous N.X_continuous P.A_paths N.A_paths
    proof eventually_elim
      fix w assume se: "\<forall>n. ?S n w = (SUP t\<in>{0..T}. ?h n t w)"
        and pe: "\<forall>n. Sp n w = (SUP t\<in>{0..T}. ?hp n t w)"
        and me: "\<forall>n. Sm n w = (SUP t\<in>{0..T}. ?hm n t w)"
        and zp: "\<forall>t\<in>{0..T}. Zp t w = J t w + K t w"
        and zm: "\<forall>t\<in>{0..T}. Zm t w = J t w - K t w"
        and cp: "\<forall>t\<ge>0. C t w = (Bp t w - Bm t w) / 4"
        and jc: "continuous_on {0..T} (\<lambda>t. J t w)"
        and kc: "continuous_on {0..T} (\<lambda>t. K t w)"
        and zpc': "continuous_on {0..} (\<lambda>t. Zp t w)"
        and zmc': "continuous_on {0..} (\<lambda>t. Zm t w)"
        and bp: "Bp 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Bp t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> Bp s w \<le> Bp t w)"
        and bm: "Bm 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. Bm t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> Bm s w \<le> Bm t w)"
      have zpc: "continuous_on {0..T} (\<lambda>t. Zp t w)"
        using zpc' by (auto intro: continuous_on_subset)
      have zmc: "continuous_on {0..T} (\<lambda>t. Zm t w)"
        using zmc' by (auto intro: continuous_on_subset)
      have bpc: "continuous_on {0..T} (\<lambda>t. Bp t w)"
        by (rule continuous_on_subset[OF bp[THEN conjunct2, THEN conjunct1]]) auto
      have bmc: "continuous_on {0..T} (\<lambda>t. Bm t w)"
        by (rule continuous_on_subset[OF bm[THEN conjunct2, THEN conjunct1]]) auto
      have bc: "continuous_on {0..T} (\<lambda>t. (Bp t w - Bm t w) / 4)"
        using bpc bmc by (intro continuous_intros; simp_all)
      have cc: "continuous_on {0..T} (\<lambda>t. C t w)"
        by (rule continuous_on_cong[THEN iffD2, OF refl _ bc]) (use cp in auto)
      have pbd: "?hp n t w \<le> Sp n w" if t: "t \<in> {0..T}" for n t
        unfolding pe[rule_format]
        by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded
            compact_continuous_image compact_Icc continuous_intros
            capped_dyadic_qvar_continuous[where Y=Zp and w=w, OF horizon_nonnegative zpc] bpc)
      have mbd: "?hm n t w \<le> Sm n w" if t: "t \<in> {0..T}" for n t
        unfolding me[rule_format]
        by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded
            compact_continuous_image compact_Icc continuous_intros
            capped_dyadic_qvar_continuous[where Y=Zm and w=w, OF horizon_nonnegative zmc] bmc)
      have point: "?h n t w \<le> (Sp n w + Sm n w) / 4" if t: "t \<in> {0..T}" for n t
      proof -
        have cap: "min t (T * real k / 2^n) \<in> {0..T}" for k :: nat
          using t horizon_nonnegative by auto
        have qp: "capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T n t w = capped_dyadic_qvar Zp T n t w"
          unfolding capped_dyadic_qvar_def qvar_def by (simp only: zp[rule_format, OF cap])
        have qm': "capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T n t w = capped_dyadic_qvar Zm T n t w"
          unfolding capped_dyadic_qvar_def qvar_def by (simp only: zm[rule_format, OF cap])
        have tri: "\<bar>(a-b)/4\<bar> \<le> (\<bar>a\<bar> + \<bar>b\<bar>) / 4" for a b :: real
          using abs_triangle_ineq4[of a b] by (simp add: abs_divide)
        have err0: "ito_cross_qvar J K T n t w - C t w =
          ((capped_dyadic_qvar Zp T n t w - Bp t w) -
            (capped_dyadic_qvar Zm T n t w - Bm t w))/4"
          using cp[rule_format, of t] t
          by (simp add: ito_cross_qvar_polarization qp qm'; algebra)
        have err: "?h n t w = \<bar>((capped_dyadic_qvar Zp T n t w - Bp t w) -
          (capped_dyadic_qvar Zm T n t w - Bm t w))/4\<bar>"
          by (simp add: err0)
        have "\<bar>(capped_dyadic_qvar Zp T n t w - Bp t w -
          (capped_dyadic_qvar Zm T n t w - Bm t w))/4\<bar>
          \<le> (\<bar>capped_dyadic_qvar Zp T n t w - Bp t w\<bar> +
            \<bar>capped_dyadic_qvar Zm T n t w - Bm t w\<bar>)/4"
          by (rule tri)
        also have "\<dots> \<le> (Sp n w + Sm n w)/4"
          by (intro divide_right_mono add_mono pbd[OF t, of n] mbd[OF t, of n]) simp
        finally show ?thesis unfolding err .
      qed
      show "\<forall>n. ?S n w \<le> (Sp n w + Sm n w) / 4"
      proof
        fix n
        have c: "continuous_on {0..T} (\<lambda>t. ?h n t w)"
          by (intro continuous_intros cc qcont[OF jc kc])
        have ne: "{0..T} \<noteq> {}" using horizon_nonnegative by simp
        from continuous_attains_sup[OF compact_Icc ne c]
        obtain t where t: "t \<in> {0..T}" and max: "\<And>u. u \<in> {0..T} \<Longrightarrow> ?h n u w \<le> ?h n t w" by blast
        have "(SUP u\<in>{0..T}. ?h n u w) = ?h n t w"
          by (rule cSup_eq_maximum) (use t max in auto)
        then show "?S n w \<le> (Sp n w + Sm n w) / 4"
          using se[rule_format, of n] point[OF t] by simp
      qed
    qed
    let ?E = "\<lambda>e n. {w\<in>space M. e < ?S n w}"
    let ?EP = "\<lambda>e n. {w\<in>space M. e < Sp n w}"
    let ?EM = "\<lambda>e n. {w\<in>space M. e < Sm n w}"
    have Em: "?E e n \<in> sets M" for e n using Sm[of n] by measurable
    have EPm: "?EP e n \<in> sets M" for e n using Spm[of n] by measurable
    have EMm: "?EM e n \<in> sets M" for e n using Smm[of n] by measurable
    have sub: "AE w in M. w \<in> ?E e n \<longrightarrow> w \<in> ?EP (2*e) n \<union> ?EM (2*e) n" for e n
      using bound
    proof eventually_elim
      fix w assume b: "\<forall>n. ?S n w \<le> (Sp n w + Sm n w) / 4"
      show "w \<in> ?E e n \<longrightarrow> w \<in> ?EP (2*e) n \<union> ?EM (2*e) n"
      proof
        assume we: "w \<in> ?E e n"
        then have lt: "e < ?S n w" by simp
        have "2*e < Sp n w \<or> 2*e < Sm n w"
        proof (cases "2*e < Sp n w")
          case True then show ?thesis by simp
        next
          case False
          have sb: "4 * ?S n w \<le> Sp n w + Sm n w"
            using mult_left_mono[OF b[rule_format, of n], of 4] by simp
          have eb: "4 * e < 4 * ?S n w"
            by (rule mult_strict_left_mono[OF lt]) simp
          have sp: "Sp n w \<le> 2*e" using False by simp
          have "2*e < Sm n w" using sb eb sp by linarith
          then show ?thesis by simp
        qed
        then show "w \<in> ?EP (2*e) n \<union> ?EM (2*e) n" using we by auto
      qed
    qed
    have measure_bound: "measure M (?E e n) \<le> measure M (?EP (2*e) n) + measure M (?EM (2*e) n)" for e n
    proof -
      have "measure M (?E e n) \<le> measure M (?EP (2*e) n \<union> ?EM (2*e) n)"
        by (rule finite_measure_mono_AE[OF sub sets.Un[OF EPm EMm]])
      also have "\<dots> \<le> measure M (?EP (2*e) n) + measure M (?EM (2*e) n)"
        by (rule measure_subadditive[OF EPm EMm]) simp_all
      finally show ?thesis .
    qed
    have limit: "(\<lambda>n. measure M (?E e n)) \<longlonglongrightarrow> 0" if e: "0 < e" for e
    proof -
      have lp: "(\<lambda>n. measure M (?EP (2*e) n)) \<longlonglongrightarrow> 0"
        by (rule Sptail) (use e in simp)
      have lm: "(\<lambda>n. measure M (?EM (2*e) n)) \<longlonglongrightarrow> 0"
        by (rule Smtail) (use e in simp)
      have ls: "(\<lambda>n. measure M (?EP (2*e) n) + measure M (?EM (2*e) n)) \<longlonglongrightarrow> 0"
        using tendsto_add[OF lp lm] by simp
      show ?thesis by (rule tendsto_sandwich[OF _ _ tendsto_const ls])
        (intro always_eventually allI measure_nonneg measure_bound)+
    qed
    show ?thesis using Sm S0 seq limit by (rule that)
  qed
qed

theorem ito_cross_qvar_uniform_AE_subsequence:
  assumes H: "predictable_process M F 0 H" and G: "predictable_process M F 0 G"
    and H2: "case_prod H \<in> ito_L2_space bracket_energy"
    and G2: "case_prod G \<in> ito_L2_space bracket_energy"
    and J: "progressive_process M F 0 J" "\<And>t. T \<le> t \<Longrightarrow> J t = J T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "progressive_process M F 0 K" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    and C: "predictable_process M F 0 C"
      "AE w in M. \<forall>t\<ge>0. C t w = ito_cross_prefix H G t w"
  obtains r where "strict_mono r"
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. ito_cross_qvar J K T (r j) t w)
      (\<lambda>t. C t w) sequentially"
proof -
  obtain S where Sm [measurable]: "\<And>n. S n \<in> borel_measurable M" and S:
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_cross_qvar J K T n t w - C t w\<bar>)"
    and tail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
    by (rule ito_cross_qvar_uniform_in_probability[OF H G H2 G2
      J(1) J(2) J(3) J(4) K(1) K(2) K(3) K(4) C(1) C(2)]) (assumption | rule that)+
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
  obtain D where D: "predictable_process M F 0 D" "D 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> D t = D T"
    "AE w in M. \<forall>t\<ge>0. D t w = ito_cross_prefix H G t w"
    "AE w in M. continuous_on {0..} (\<lambda>t. D t w) \<and>
      (\<forall>u\<in>{0..T}. ito_bounded_variation (\<lambda>s. D s w) u \<and>
        Sup (ito_variation_sums (\<lambda>s. D s w) 0 u) \<le> ito_abs_cross_prefix H G u w)"
    by (rule ito_predictable_cross_bracket_exists[OF H G H2 G2]) blast
  have cd: "AE w in M. \<forall>t\<ge>0. C t w = D t w"
    by (rule ito_cross_bracket_unique[OF C(2) D(4)])
  have cc: "AE w in M. continuous_on {0..T} (\<lambda>t. C t w)"
    using cd D(5) by eventually_elim
      (subst continuous_on_cong[where g="\<lambda>t. D t w"], auto intro: continuous_on_subset)
  have qcont: "continuous_on {0..T} (\<lambda>t. ito_cross_qvar J K T n t w)"
    if jc: "continuous_on {0..T} (\<lambda>t. J t w)"
    and kc: "continuous_on {0..T} (\<lambda>t. K t w)" for n w
  proof -
    have capJ: "continuous_on {0..T} (\<lambda>t. J (min t (T * real j / 2^n)) w)" for j :: nat
    proof -
      let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
      have "?c ` {0..T} \<subseteq> {0..T}" using horizon_nonnegative by auto
      then have "continuous_on (?c ` {0..T}) (\<lambda>t. J t w)"
        by (rule continuous_on_subset[OF jc])
      then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. J t w"]
        by (simp add: comp_def continuous_intros)
    qed
    have capK: "continuous_on {0..T} (\<lambda>t. K (min t (T * real j / 2^n)) w)" for j :: nat
    proof -
      let ?c = "\<lambda>t::real. min t (T * real j / 2^n)"
      have "?c ` {0..T} \<subseteq> {0..T}" using horizon_nonnegative by auto
      then have "continuous_on (?c ` {0..T}) (\<lambda>t. K t w)"
        by (rule continuous_on_subset[OF kc])
      then show ?thesis using continuous_on_compose[of "{0..T}" ?c "\<lambda>t. K t w"]
        by (simp add: comp_def continuous_intros)
    qed
    show ?thesis unfolding ito_cross_qvar_def Let_def
      by (intro continuous_intros capJ capK)
  qed
  show thesis
  proof (rule that[OF r])
    from ev S J(4) K(4) cc
    show "AE w in M. uniform_limit {0..T} (\<lambda>j t. ito_cross_qvar J K T (r j) t w)
      (\<lambda>t. C t w) sequentially"
    proof eventually_elim
      fix w assume ev: "eventually (\<lambda>j. w \<in> space M - ?E j (r j)) sequentially"
        and S: "\<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>ito_cross_qvar J K T n t w - C t w\<bar>)"
        and jc: "continuous_on {0..T} (\<lambda>t. J t w)"
        and kc: "continuous_on {0..T} (\<lambda>t. K t w)"
        and cc: "continuous_on {0..T} (\<lambda>t. C t w)"
      have bd: "\<bar>ito_cross_qvar J K T n t w - C t w\<bar> \<le> S n w" if "t \<in> {0..T}" for n t
        unfolding S[rule_format]
        by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded
            compact_continuous_image compact_Icc continuous_intros qcont[OF jc kc] cc)
      show "uniform_limit {0..T} (\<lambda>j t. ito_cross_qvar J K T (r j) t w) (\<lambda>t. C t w) sequentially"
      proof (rule uniform_limitI)
        fix e :: real assume e: "0 < e"
        have ea: "eventually (\<lambda>j. ?a j < e) sequentially"
          by (rule order_tendstoD(2)[OF a0 e])
        show "eventually (\<lambda>j. \<forall>t\<in>{0..T}.
          dist (ito_cross_qvar J K T (r j) t w) (C t w) < e) sequentially"
          using ev ea
        proof eventually_elim
          fix j assume evj: "w \<in> space M - ?E j (r j)" and aj: "?a j < e"
          have bound: "\<bar>ito_cross_qvar J K T (r j) t w - C t w\<bar> \<le> ?a j"
            if t: "t \<in> {0..T}" for t
          proof -
            have "\<bar>ito_cross_qvar J K T (r j) t w - C t w\<bar> \<le> S (r j) w"
              by (rule bd[OF t])
            also have "S (r j) w \<le> ?a j"
            proof -
              have "\<not> ?a j < S (r j) w" using evj by auto
              then show ?thesis by simp
            qed
            finally show ?thesis .
          qed
          show "\<forall>t\<in>{0..T}. dist (ito_cross_qvar J K T (r j) t w) (C t w) < e"
          proof
            fix t assume t: "t \<in> {0..T}"
            have "\<bar>ito_cross_qvar J K T (r j) t w - C t w\<bar> < e"
              using bound[OF t] aj by linarith
            then show "dist (ito_cross_qvar J K T (r j) t w) (C t w) < e"
              by (simp add: dist_real_def)
          qed
        qed
      qed
    qed
  qed
qed

end

section \<open>Local stochastic cross terms\<close>

lemma (in ito_horizon) ito_integral_at_input_linear:
  fixes c d :: real
  assumes t: "t \<in> {0..T}" and h: "h \<in> ito_L2_space bracket_energy"
    and g: "g \<in> ito_L2_space bracket_energy"
    and Y: "Y \<in> ito_integral_at h t" and Z: "Z \<in> ito_integral_at g t"
  shows "(\<lambda>w. c * Y w + d * Z w) \<in> ito_integral_at (\<lambda>z. c * h z + d * g z) t"
proof -
  have bounds: "0 \<le> t" "t \<le> T" using t by auto
  interpret S: ito_horizon M F X A t by unfold_locales (rule bounds(1))
  note eq = S.ito_terminal_integral_linear[OF horizon_input_L2[OF bounds h] horizon_input_L2[OF bounds g] Y Z, of c d]
  obtain y where y: "ito_integral_at h t = ito_L2_class M y" by (rule ito_integral_at_class[OF bounds h]) blast
  obtain z where z: "ito_integral_at g t = ito_L2_class M z" by (rule ito_integral_at_class[OF bounds g]) blast
  have Y2: "Y \<in> ito_L2_space M" using Y by (simp only: y, simp add: ito_L2_class_def)
  have Z2: "Z \<in> ito_L2_space M" using Z by (simp only: z, simp add: ito_L2_class_def)
  show ?thesis using eq spaceN_add[OF spaceN_cmult[OF Y2, of c] spaceN_cmult[OF Z2, of d]]
    by (simp add: ito_L2_class_def plus_fun_def scaleR_fun_def real_scaleR_def)
qed

lemma (in ito_bracket) local_ito_integral_stages_common:
  assumes H: "local_ito_integral_stages M F X A H a U B"
    and G: "local_ito_integral_stages M F X A G b V C"
  defines "r \<equiv> \<lambda>i w. min (a i w) (b i w)"
  obtains W D where "local_ito_integral_stages M F X A H r W D"
    "local_ito_integral_stages M F X A G r W D"
proof -
  note a = local_ito_integral_stagesD[OF H] and b = local_ito_integral_stagesD[OF G]
  have stop: "ito_stopping_time M F (r i)" for i
    unfolding r_def by (rule ito_stopping_time_min[OF a(1) b(1)])
  have inc: "mono (\<lambda>i. r i w)" for w
    unfolding r_def by (intro monoI min.mono monoD[OF a(2)] monoD[OF b(2)])
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < r i w"
    using a(3) b(3)
  proof eventually_elim
    fix w assume ae: "\<forall>t\<ge>0. \<exists>i. ennreal t < a i w"
      and be: "\<forall>t\<ge>0. \<exists>i. ennreal t < b i w"
    show "\<forall>t\<ge>0. \<exists>i. ennreal t < r i w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain i j where i: "ennreal t < a i w" and j: "ennreal t < b j w"
        using ae[rule_format, OF t] be[rule_format, OF t] by blast
      have "ennreal t < a (max i j) w" by (rule less_le_trans[OF i monoD[OF a(2)]]) simp
      moreover have "ennreal t < b (max i j) w" by (rule less_le_trans[OF j monoD[OF b(2)]]) simp
      ultimately show "\<exists>i. ennreal t < r i w" unfolding r_def by (intro exI[of _ "max i j"]) simp
    qed
  qed
  let ?stage = "\<lambda>i (W,D). ito_driver M F W D \<and> (AE w in M. \<forall>t\<ge>0.
    W t w = U i (ito_stop (r i) t w) w \<and> D t w = B i (ito_stop (r i) t w) w)"
  have exists: "\<exists>p. ?stage i p" for i
    by (rule ito_driver.ito_stopped_driver[OF a(4) stop]) (intro exI[where x="(_, _)"], simp)
  have all_exists: "\<forall>i. \<exists>p. ?stage i p" by (intro allI exists)
  obtain p where p: "\<And>i. ?stage i (p i)" using choice[OF all_exists] by blast
  let ?W = "\<lambda>i. fst (p i)" and ?D = "\<lambda>i. snd (p i)"
  have driver: "\<And>i. ito_driver M F (?W i) (?D i)"
    and eq: "\<And>i. AE w in M. \<forall>t\<ge>0.
      ?W i t w = U i (ito_stop (r i) t w) w \<and> ?D i t w = B i (ito_stop (r i) t w) w"
    using p by (simp_all add: case_prod_unfold)
  have eq_a: "AE w in M. \<forall>i t. 0 \<le> t \<longrightarrow>
    ?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
  proof -
    have all: "AE w in M. \<forall>i. \<forall>t\<ge>0.
      ?W i t w = U i (ito_stop (r i) t w) w \<and> ?D i t w = B i (ito_stop (r i) t w) w"
      unfolding AE_all_countable by (intro allI eq)
    show ?thesis using all a(5)
    proof eventually_elim
      fix w assume e: "\<forall>i. \<forall>t\<ge>0.
          ?W i t w = U i (ito_stop (r i) t w) w \<and> ?D i t w = B i (ito_stop (r i) t w) w"
        and a': "\<forall>i t. 0 \<le> t \<longrightarrow>
          U i t w = X (ito_stop (a i) t w) w - X 0 w \<and> B i t w = A (ito_stop (a i) t w) w"
      show "\<forall>i t. 0 \<le> t \<longrightarrow>
        ?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
      proof (intro allI impI)
        fix i :: nat and t :: real assume t: "0 \<le> t"
        have compose: "ito_stop (a i) (ito_stop (r i) t w) w = ito_stop (r i) t w"
          by (rule ito_stop_compose_le) (simp add: r_def)
        show "?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
          using e[rule_format, of t i] a'[rule_format, of "ito_stop (r i) t w" i] t by (simp add: compose)
      qed
    qed
  qed
  have eq_b: "AE w in M. \<forall>t\<ge>0. ?D i t w = C i (ito_stop (r i) t w) w" for i
    using eq_a b(5)
  proof eventually_elim
    fix w assume e: "\<forall>i t. 0 \<le> t \<longrightarrow>
        ?W i t w = X (ito_stop (r i) t w) w - X 0 w \<and> ?D i t w = A (ito_stop (r i) t w) w"
      and b': "\<forall>i t. 0 \<le> t \<longrightarrow>
        V i t w = X (ito_stop (b i) t w) w - X 0 w \<and> C i t w = A (ito_stop (b i) t w) w"
    show "\<forall>t\<ge>0. ?D i t w = C i (ito_stop (r i) t w) w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have compose: "ito_stop (b i) (ito_stop (r i) t w) w = ito_stop (r i) t w"
        by (rule ito_stop_compose_le) (simp add: r_def)
      show "?D i t w = C i (ito_stop (r i) t w) w"
        using e[rule_format, of t i] b'[rule_format, of "ito_stop (r i) t w" i] t by (simp add: compose)
    qed
  qed
  have h2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (?D i) t)" if t: "0 \<le> t" for i t
  proof -
    interpret U: ito_horizon M F "U i" "B i" t
      by (intro ito_horizon.intro[OF a(4)] ito_horizon_axioms.intro t)
    show ?thesis by (rule U.stopped_bracket_energy_L2[OF stop driver _ a(6)[OF t]])
      (use eq[of i] in \<open>eventually_elim, blast\<close>)
  qed
  have g2: "case_prod G \<in> ito_L2_space (ito_horizon.bracket_energy M F (?D i) t)" if t: "0 \<le> t" for i t
  proof -
    interpret V: ito_horizon M F "V i" "C i" t
      by (intro ito_horizon.intro[OF b(4)] ito_horizon_axioms.intro t)
    show ?thesis by (rule V.stopped_bracket_energy_L2[OF stop driver eq_b b(6)[OF t]])
  qed
  show thesis
  proof (rule that)
    show "local_ito_integral_stages M F X A H r ?W ?D"
      unfolding local_ito_integral_stages_def using stop inc ex driver eq_a h2 by blast
    show "local_ito_integral_stages M F X A G r ?W ?D"
      unfolding local_ito_integral_stages_def using stop inc ex driver eq_a g2 by blast
  qed
qed

lemma (in ito_bracket) local_ito_integral_rep_linear:
  fixes c d :: real
  assumes J: "local_ito_integral_rep M F X A H J"
    and K: "local_ito_integral_rep M F X A G K"
  shows "local_ito_integral_rep M F X A (\<lambda>s w. c * H s w + d * G s w)
    (\<lambda>t w. c * J t w + d * K t w)"
proof -
  let ?I = "\<lambda>s w. c * H s w + d * G s w"
  let ?L = "\<lambda>t w. c * J t w + d * K t w"
  obtain a U B where H: "local_ito_integral_stages M F X A H a U B"
    using J unfolding local_ito_integral_rep_def by blast
  obtain b V C where G: "local_ito_integral_stages M F X A G b V C"
    using K unfolding local_ito_integral_rep_def by blast
  let ?r = "\<lambda>i w. min (a i w) (b i w)"
  obtain W D where h: "local_ito_integral_stages M F X A H ?r W D"
    and g: "local_ito_integral_stages M F X A G ?r W D"
    by (rule local_ito_integral_stages_common[OF H G]) blast
  note hs = local_ito_integral_stagesD[OF h] and gs = local_ito_integral_stagesD[OF g]
  have l2: "case_prod ?I \<in> ito_L2_space (ito_horizon.bracket_energy M F (D i) t)"
    if t: "0 \<le> t" for i t
    using spaceN_add[OF spaceN_cmult[OF hs(6)[OF t, of i], of c] spaceN_cmult[OF gs(6)[OF t, of i], of d]]
    by (simp add: case_prod_unfold plus_fun_def scaleR_fun_def real_scaleR_def)
  have stage: "local_ito_integral_stages M F X A ?I ?r W D"
    unfolding local_ito_integral_stages_def using hs(1,2,3,4,5) l2 by blast
  have slice: "(\<lambda>w. ?L (ito_stop (?r i) t w) w) \<in> ito_horizon.ito_integral_at M F (W i) (D i) (case_prod ?I) t"
    if t: "0 \<le> t" for i t
  proof -
    interpret W: ito_horizon M F "W i" "D i" t
      by (intro ito_horizon.intro[OF hs(4)] ito_horizon_axioms.intro t)
    have tt: "t \<in> {0..t}" using t by simp
    show ?thesis
      using W.ito_integral_at_input_linear[OF tt hs(6)[OF t, of i] gs(6)[OF t, of i]
          local_ito_integral_rep_stopped(1)[OF J h t, of i] local_ito_integral_rep_stopped(1)[OF K g t, of i], of c d]
      by (simp add: case_prod_unfold)
  qed
  have prog: "progressive_process M F 0 J" "progressive_process M F 0 K"
    using J K unfolding local_ito_integral_rep_def by blast+
  have Lprog: "progressive_process M F 0 ?L"
  proof (unfold_locales)
    fix t :: real assume t: "0 \<le> t"
    show "case_prod ?L \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
      using progressive_process.progressive[OF prog(1) t] progressive_process.progressive[OF prog(2) t]
      unfolding case_prod_unfold by measurable
  qed
  have zero: "J 0 = 0" "K 0 = 0" using J K unfolding local_ito_integral_rep_def by blast+
  have Lzero: "?L 0 = 0" by (simp add: zero zero_fun_def)
  have cont: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    using J K unfolding local_ito_integral_rep_def by blast+
  have Lcont: "AE w in M. continuous_on {0..} (\<lambda>t. ?L t w)"
    using cont by eventually_elim (intro continuous_intros)
  show ?thesis unfolding local_ito_integral_rep_def using Lprog Lzero Lcont stage slice by blast
qed

context ito_horizon
begin

lemma ito_integral_at_predictable_version:
  assumes h: "h \<in> ito_L2_space bracket_energy"
    and J: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at h t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
  obtains P where "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w"
proof -
  obtain Y where Y: "adapted F Y borel" "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> Y t \<in> ito_integral_at h t"
    by (rule ito_integral_process_exists[OF h]) blast
  obtain P where pred: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>t\<ge>0. P t w = Y t w"
    by (rule AE_continuous_adapted_predictable_version[OF Y(1,2)]) blast
  have cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    using Y(2) by eventually_elim (auto intro: continuous_on_subset)
  have "AE w in M. \<forall>t\<in>{0..T}. Y t w = J t w"
    by (rule ito_integral_process_unique[OF h Y(3) J(1) cont J(2)])
  then have "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w"
    using eq by eventually_elim auto
  then show thesis by (rule that[OF pred])
qed

lemma ito_weighted_horizon_cut_local_integral:
  assumes P: "predictable_process M F 0 P" "AE w in M. continuous_on {0..T} (\<lambda>s. P s w)"
    and G: "predictable_process M F 0 G" "case_prod G \<in> ito_L2_space bracket_energy"
  defines "Q \<equiv> \<lambda>s w. P s w * G s w"
  shows "predictable_process M F 0 Q"
    "AE w in M. \<forall>t\<in>{0..T}. bracket.ito_path_energy Q t w < top"
    "\<exists>R. local_ito_integral_rep M F X A (ito_horizon_cut T Q) R"
proof -
  show pred: "predictable_process M F 0 Q"
  proof -
    have "case_prod Q \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF P(1)] predictable_process.predictable[OF G(1)]
      unfolding Q_def case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have fin: "AE w in M. bracket.ito_path_energy Q T w < top"
    using P(2) path_energy_terminal_moment(2)[OF G] AE_space
  proof eventually_elim
    fix w assume c: "continuous_on {0..T} (\<lambda>s. P s w)"
      and fin: "bracket.ito_path_energy G T w < top" and w: "w \<in> space M"
    obtain b where b: "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (P s w) \<le> b"
      by (rule continuous_on_compact_bound[OF compact_Icc c]) blast
    let ?g = "\<lambda>s. ennreal ((G (max 0 (min T s)) w)^2)"
    have meas: "?g \<in> borel_measurable (bracket_kernel w)"
      by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
        (use bracket.predictable_clamped_slice[OF G(1) horizon_nonnegative w] in
          \<open>simp cong: measurable_cong_sets\<close>)
    have "bracket.ito_path_energy Q T w \<le> (\<integral>\<^sup>+s. ennreal (b^2) * ?g s \<partial>bracket_kernel w)"
      unfolding bracket.ito_path_energy_def Q_def
    proof (rule nn_integral_mono_AE, use prefix.AE_bracket_kernel_horizon in eventually_elim)
      fix s assume s: "s \<in> {0<..T}"
      have "\<bar>P s w\<bar> \<le> b" using b[of s] s by auto
      then have "(P s w)^2 \<le> b^2" by (intro power_mono_even) simp_all
      then show "ennreal ((P s w * G s w)^2) \<le> ennreal (b^2) * ?g s"
        using s by (simp add: power_mult_distrib ennreal_mult mult_right_mono min.absorb2 max.absorb2)
    qed
    also have "\<dots> = ennreal (b^2) * bracket.ito_path_energy G T w"
      unfolding nn_integral_cmult[OF meas] bracket.ito_path_energy_def
      by (intro arg_cong[where f="(*) (ennreal (b^2))"] nn_integral_cong_AE)
        (use prefix.AE_bracket_kernel_horizon in \<open>eventually_elim, simp add: min.absorb2 max.absorb2\<close>)
    also have "\<dots> < top" using fin by (simp add: ennreal_mult_less_top)
    finally show "bracket.ito_path_energy Q T w < top" .
  qed
  show "AE w in M. \<forall>t\<in>{0..T}. bracket.ito_path_energy Q t w < top"
    using fin AE_space by eventually_elim (blast intro: bracket.path_energy_prefix_regular(1)[OF pred horizon_nonnegative])
  let ?cut = "ito_horizon_cut T Q"
  have cut: "predictable_process M F 0 ?cut" by (rule predictable_ito_horizon_cut[OF pred])
  have cut_fin: "AE w in M. bracket.ito_path_energy ?cut (real (Suc n)) w < top" for n
    using bracket.ito_horizon_cut_path_energy_finite[OF pred horizon_nonnegative fin]
    by eventually_elim simp
  interpret D: ito_driver M F "\<lambda>t w. X t w - X 0 w" A by (rule ito_driver_centered)
  show "\<exists>R. local_ito_integral_rep M F X A ?cut R"
    by (rule bracket.local_ito_integral_rep_exists[where \<rho>="\<lambda>_ _. top" and \<sigma>="\<lambda>_ _. top",
          OF X_continuous ito_stopping_time_const ito_stopping_time_const _ _ _ _
            D.X_martingale D.compensated_martingale _ _ cut cut_fin]) simp_all
qed

lemma ito_cross_local_integrals:
  assumes H: "predictable_process M F 0 H" "case_prod H \<in> ito_L2_space bracket_energy"
    and G: "predictable_process M F 0 G" "case_prod G \<in> ito_L2_space bracket_energy"
    and J: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
  obtains P Q R S where "predictable_process M F 0 P" "predictable_process M F 0 Q"
    "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w \<and> Q t w = K t w"
    "predictable_process M F 0 (\<lambda>s w. P s w * G s w)"
    "predictable_process M F 0 (\<lambda>s w. Q s w * H s w)"
    "AE w in M. \<forall>t\<in>{0..T}. bracket.ito_path_energy (\<lambda>s w. P s w * G s w) t w < top \<and>
      bracket.ito_path_energy (\<lambda>s w. Q s w * H s w) t w < top"
    "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. P s w * G s w)) R"
    "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. Q s w * H s w)) S"
proof -
  obtain P where P: "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w"
    by (rule ito_integral_at_predictable_version[OF H(2) J]) blast
  obtain Q where Q: "predictable_process M F 0 Q" "AE w in M. \<forall>t\<in>{0..T}. Q t w = K t w"
    by (rule ito_integral_at_predictable_version[OF G(2) K]) blast
  have Pc: "AE w in M. continuous_on {0..T} (\<lambda>t. P t w)"
    using P(2) J(2) by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. J t w"], auto)
  have Qc: "AE w in M. continuous_on {0..T} (\<lambda>t. Q t w)"
    using Q(2) K(2) by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. K t w"], auto)
  let ?PG = "\<lambda>s w. P s w * G s w"
  let ?QH = "\<lambda>s w. Q s w * H s w"
  note PG = ito_weighted_horizon_cut_local_integral[OF P(1) Pc G]
  note QH = ito_weighted_horizon_cut_local_integral[OF Q(1) Qc H]
  obtain R S where R: "local_ito_integral_rep M F X A (ito_horizon_cut T ?PG) R"
    and S: "local_ito_integral_rep M F X A (ito_horizon_cut T ?QH) S"
    using PG(3) QH(3) by blast
  show thesis
  proof (rule that[OF P(1) Q(1) _ PG(1) QH(1) _ R S])
    show "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w \<and> Q t w = K t w"
      using P(2) Q(2) by eventually_elim blast
    show "AE w in M. \<forall>t\<in>{0..T}. bracket.ito_path_energy ?PG t w < top \<and>
      bracket.ito_path_energy ?QH t w < top"
      using PG(2) QH(2) by eventually_elim blast
  qed
qed

lemma ito_horizon_cut_square_formula:
  assumes U: "predictable_process M F 0 U" "case_prod U \<in> ito_L2_space bracket_energy"
    and L: "local_ito_integral_rep M F X A (ito_horizon_cut T U) L"
  obtains D I where "predictable_process M F 0 D"
    "AE w in M. \<forall>s\<ge>0. D s w = 2 * L s w"
    "local_ito_integral_rep M F X A (\<lambda>s w. D s w * ito_horizon_cut T U s w) I"
    "AE w in M. \<forall>t\<in>{0..T}. (L t w)^2 = I t w + ito_cross_prefix U U t w"
proof -
  let ?cut = "ito_horizon_cut T U"
  have cut: "predictable_process M F 0 ?cut" by (rule predictable_ito_horizon_cut[OF U(1)])
  have fin: "AE w in M. bracket.ito_path_energy ?cut (real (Suc k)) w < top" for k
    using bracket.ito_horizon_cut_path_energy_finite[OF U(1) horizon_nonnegative path_energy_terminal_moment(2)[OF U]]
    by eventually_elim simp
  interpret X0: ito_driver M F "\<lambda>t w. X t w - X 0 w" A by (rule ito_driver_centered)
  let ?r = "\<lambda>_::nat. \<lambda>_. top::ennreal"
  have stop: "ito_stopping_time M F (?r n)" for n by (rule ito_stopping_time_const)
  have mono: "mono (\<lambda>n. ?r n w)" for w by (simp add: mono_def)
  have exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?r n w" by simp
  have Y: "AE w in M. \<forall>t\<ge>0. X t w - X 0 w = X (ito_stop (?r n) t w) w - X 0 w" for n by simp
  have C: "AE w in M. \<forall>t\<ge>0. (X t w - X 0 w)^2 - A t w =
    (X (ito_stop (?r n) t w) w - X 0 w)^2 - A (ito_stop (?r n) t w) w" for n by simp
  have y: "(\<lambda>_. 0::real) \<in> borel_measurable (F 0)" by simp
  have V: "adapted F (\<lambda>_ _. 0::real) borel" by (simp add: adapted_def adapted_on_def)
  have paths: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>_::real. 0::real) \<and>
    ito_bounded_variation (\<lambda>_. 0) (real (Suc k))" for k
    by (intro AE_I2 conjI continuous_on_const)
      (auto simp: ito_bounded_variation_def ito_variation_sums_def bdd_above_def intro!: exI[of _ 0])
  have dt: "((\<lambda>u::real. x^2) has_real_derivative 0) (at s)"
    and dx: "((\<lambda>x. x^2) has_real_derivative 2*x) (at x)"
    and dxx: "((\<lambda>x. 2*x) has_real_derivative 2) (at x)" for s x
    by (auto intro!: derivative_eq_intros)
  have ct: "continuous_on ({0..r} \<times> {a..b}) (case_prod (\<lambda>_ _. 0::real))"
    and cx: "continuous_on ({0..r} \<times> {a..b}) (case_prod (\<lambda>_ x::real. 2*x))"
    and cxx: "continuous_on ({0..r} \<times> {a..b}) (case_prod (\<lambda>_ _. 2::real))" for r a b :: real
    unfolding case_prod_unfold by (intro continuous_intros)+
  have L0: "L 0 w = 0" for w using L unfolding local_ito_integral_rep_def zero_fun_def by simp
  obtain D I where D: "predictable_process M F 0 D" "AE w in M. \<forall>s\<ge>0. D s w = 2 * L s w"
    and I: "local_ito_integral_rep M F X A (\<lambda>s w. D s w * ?cut s w) I"
    and formula: "AE w in M. \<forall>r\<ge>0. \<forall>t\<in>{0..r}. (L t w)^2 = I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A r w. (?cut s w)^2)"
  proof (rule bracket.scalar_ito_formula_local[OF X_continuous stop stop mono mono exhaust exhaust
      X0.X_martingale X0.compensated_martingale Y C cut fin L y V paths,
      where f="\<lambda>_ x. x^2" and ft="\<lambda>_ _. 0" and fx="\<lambda>_ x. 2*x" and fxx="\<lambda>_ _. 2"])
    fix D I
    assume D: "predictable_process M F 0 D" "AE w in M. \<forall>s\<ge>0. D s w = 2 * (0 + 0 + L s w)"
      and I: "local_ito_integral_rep M F X A (\<lambda>s w. D s w * ?cut s w) I"
      and formula: "AE w in M. \<forall>r\<ge>0. \<forall>t\<in>{0..r}.
        (0 + 0 + L t w)^2 - (0 + 0 + L 0 w)^2 = (LINT s:{0<..t}|lborel. 0::real) +
        signed_stieltjes_integral r (\<lambda>s. 2 * (0 + 0 + L s w)) (\<lambda>_. 0) t + I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A r w. 2 * (?cut s w)^2) / 2"
    show thesis by (rule that[OF D(1) _ I])
      (use D(2) formula in \<open>simp_all add: L0 signed_stieltjes_integral_def capped_dyadic_stieltjes_sum_def
        set_integral_mult_right\<close>)
  qed (use dt dx dxx ct cx cxx in auto)
  show thesis
  proof (rule that[OF D I], use formula in eventually_elim)
    fix w assume formula: "\<forall>r\<ge>0. \<forall>t\<in>{0..r}. (L t w)^2 = I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A r w. (?cut s w)^2)"
    show "\<forall>t\<in>{0..T}. (L t w)^2 = I t w + ito_cross_prefix U U t w"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      have "(LINT s:{0<..t}|bracket_kernel w. (?cut s w)^2) =
          (LINT s:{0<..t}|bracket_kernel w. U s w * U s w)"
        by (rule set_lebesgue_integral_cong) (use t in \<open>auto simp: ito_horizon_cut_def power2_eq_square\<close>)
      then show "(L t w)^2 = I t w + ito_cross_prefix U U t w"
        using formula[rule_format, OF horizon_nonnegative t] t
        by (simp add: ito_cross_prefix_def min.absorb1)
    qed
  qed
qed

lemma ito_cross_prefix_polarization:
  assumes H: "predictable_process M F 0 H" "case_prod H \<in> ito_L2_space bracket_energy"
    and G: "predictable_process M F 0 G" "case_prod G \<in> ito_L2_space bracket_energy"
  defines "U \<equiv> \<lambda>s w. H s w + G s w" and "V \<equiv> \<lambda>s w. H s w - G s w"
  shows "AE w in M. \<forall>t\<in>{0..T}.
    (ito_cross_prefix U U t w - ito_cross_prefix V V t w) / 4 = ito_cross_prefix H G t w"
proof -
  have U: "predictable_process M F 0 U" and V: "predictable_process M F 0 V"
    unfolding U_def V_def by (rule predictable_process.add_predictable[OF H(1) G(1)],
      rule predictable_process.diff_predictable[OF H(1) G(1)])
  have U2: "case_prod U \<in> ito_L2_space bracket_energy"
    and V2: "case_prod V \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF H(2) G(2)] spaceN_diff[OF H(2) G(2)]
    by (simp_all add: U_def V_def case_prod_unfold plus_fun_def minus_fun_def)
  have polar: "(h + g) * (h + g) - (h - g) * (h - g) = 4 * (h * g)" for h g :: real
    by (simp add: algebra_simps; linarith)
  from ito_cross_prefix_integrable[OF U U U2 U2] ito_cross_prefix_integrable[OF V V V2 V2]
  show ?thesis
  proof eventually_elim
    fix w
    let ?K = "bracket_kernel w"
    assume U: "\<forall>t\<in>{0..T}. set_integrable ?K {0<..t} (\<lambda>s. U s w * U s w) \<and>
      set_integrable ?K {0<..t} (\<lambda>s. abs (U s w * U s w))"
      and V: "\<forall>t\<in>{0..T}. set_integrable ?K {0<..t} (\<lambda>s. V s w * V s w) \<and>
      set_integrable ?K {0<..t} (\<lambda>s. abs (V s w * V s w))"
    show "\<forall>t\<in>{0..T}. (ito_cross_prefix U U t w - ito_cross_prefix V V t w) / 4 = ito_cross_prefix H G t w"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      from bspec[OF U t] bspec[OF V t]
      have "ito_cross_prefix U U t w - ito_cross_prefix V V t w =
        (LINT s:{0<..t}|?K. U s w * U s w - V s w * V s w)"
        using t by (simp add: ito_cross_prefix_def min.absorb1 set_integral_diff(2))
      then show "(ito_cross_prefix U U t w - ito_cross_prefix V V t w) / 4 = ito_cross_prefix H G t w"
        using t by (simp add: U_def V_def polar ito_cross_prefix_def min.absorb1 set_integral_mult_right)
    qed
  qed
qed

lemma ito_integral_product_rule:
  assumes H: "predictable_process M F 0 H" "case_prod H \<in> ito_L2_space bracket_energy"
    and G: "predictable_process M F 0 G" "case_prod G \<in> ito_L2_space bracket_energy"
    and J: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    and P: "predictable_process M F 0 P" and Q: "predictable_process M F 0 Q"
    and versions: "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w \<and> Q t w = K t w"
    and R: "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. P s w * G s w)) R"
    and S: "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. Q s w * H s w)) S"
    and C: "AE w in M. \<forall>t\<in>{0..T}. C t w = ito_cross_prefix H G t w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w * K t w = R t w + S t w + C t w"
proof -
  let ?cut = "ito_horizon_cut T"
  obtain L N where L: "local_ito_integral_rep M F X A (?cut H) L"
    and N: "local_ito_integral_rep M F X A (?cut G) N"
    using ito_horizon_cut_local_integral_exists[OF H] ito_horizon_cut_local_integral_exists[OF G] by blast
  have compareL: "AE w in M. \<forall>t\<in>{0..T}. L t w = J t w"
    by (rule ito_horizon_cut_local_integral_compare[OF H L _ J(2)], erule J(1))
  have compareN: "AE w in M. \<forall>t\<in>{0..T}. N t w = K t w"
    by (rule ito_horizon_cut_local_integral_compare[OF G N _ K(2)], erule K(1))
  let ?U = "\<lambda>s w. H s w + G s w"
  let ?V = "\<lambda>s w. H s w - G s w"
  let ?Lp = "\<lambda>s w. L s w + N s w"
  let ?Lm = "\<lambda>s w. L s w - N s w"
  note U = predictable_process.add_predictable[OF H(1) G(1)]
  note V = predictable_process.diff_predictable[OF H(1) G(1)]
  have U2: "case_prod ?U \<in> ito_L2_space bracket_energy"
    and V2: "case_prod ?V \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF H(2) G(2)] spaceN_diff[OF H(2) G(2)]
    by (simp_all add: case_prod_unfold plus_fun_def minus_fun_def)
  have cutp: "?cut ?U = (\<lambda>s w. ?cut H s w + ?cut G s w)"
    and cutm: "?cut ?V = (\<lambda>s w. ?cut H s w - ?cut G s w)"
    by (intro ext; simp add: ito_horizon_cut_def)+
  have Lp: "local_ito_integral_rep M F X A (?cut ?U) ?Lp"
    using bracket.local_ito_integral_rep_linear[OF L N, where c=1 and d=1]
    unfolding cutp by simp
  have Lm: "local_ito_integral_rep M F X A (?cut ?V) ?Lm"
    using bracket.local_ito_integral_rep_linear[OF L N, where c=1 and d="-1"]
    unfolding cutm by simp
  obtain Dp Ip where Dp: "predictable_process M F 0 Dp" "AE w in M. \<forall>s\<ge>0. Dp s w = 2 * ?Lp s w"
    and Ip: "local_ito_integral_rep M F X A (\<lambda>s w. Dp s w * ?cut ?U s w) Ip"
    and squarep: "AE w in M. \<forall>t\<in>{0..T}. (?Lp t w)^2 = Ip t w + ito_cross_prefix ?U ?U t w"
    by (rule ito_horizon_cut_square_formula[OF U U2 Lp]) blast
  obtain Dm Im where Dm: "predictable_process M F 0 Dm" "AE w in M. \<forall>s\<ge>0. Dm s w = 2 * ?Lm s w"
    and Im: "local_ito_integral_rep M F X A (\<lambda>s w. Dm s w * ?cut ?V s w) Im"
    and squarem: "AE w in M. \<forall>t\<in>{0..T}. (?Lm t w)^2 = Im t w + ito_cross_prefix ?V ?V t w"
    by (rule ito_horizon_cut_square_formula[OF V V2 Lm]) blast
  let ?a = "\<lambda>s w. (1/4) * (Dp s w * ?cut ?U s w) + (-1/4) * (Dm s w * ?cut ?V s w)"
  let ?b = "\<lambda>s w. ?cut (\<lambda>s w. P s w * G s w) s w + ?cut (\<lambda>s w. Q s w * H s w) s w"
  let ?W = "\<lambda>t w. (1/4) * Ip t w + (-1/4) * Im t w"
  have a: "local_ito_integral_rep M F X A ?a ?W"
    by (rule bracket.local_ito_integral_rep_linear[OF Ip Im])
  have b: "local_ito_integral_rep M F X A ?b (\<lambda>t w. R t w + S t w)"
    using bracket.local_ito_integral_rep_linear[OF R S, where c=1 and d=1] by simp
  have mult_pred: "predictable_process M F 0 (\<lambda>s w. B s w * E s w)"
    if "predictable_process M F 0 B" "predictable_process M F 0 E" for B E :: "real \<Rightarrow> 'a \<Rightarrow> real"
  proof -
    have "case_prod (\<lambda>s w. B s w * E s w) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF that(1)] predictable_process.predictable[OF that(2)]
      unfolding case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have pred_a: "predictable_process M F 0 ?a"
  proof -
    have "case_prod ?a \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF Dp(1)] predictable_process.predictable[OF Dm(1)]
        predictable_process.predictable[OF predictable_ito_horizon_cut[OF U]]
        predictable_process.predictable[OF predictable_ito_horizon_cut[OF V]]
      unfolding case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have pred_b: "predictable_process M F 0 ?b"
    by (intro predictable_process.add_predictable predictable_ito_horizon_cut mult_pred P Q H(1) G(1))
  have agree: "AE w in M. \<forall>s>0. ?a s w = ?b s w"
    using compareL compareN versions Dp(2) Dm(2)
  proof eventually_elim
    fix w assume l: "\<forall>t\<in>{0..T}. L t w = J t w" and n: "\<forall>t\<in>{0..T}. N t w = K t w"
      and v: "\<forall>t\<in>{0..T}. P t w = J t w \<and> Q t w = K t w"
      and dp: "\<forall>s\<ge>0. Dp s w = 2 * ?Lp s w" and dm: "\<forall>s\<ge>0. Dm s w = 2 * ?Lm s w"
    show "\<forall>s>0. ?a s w = ?b s w"
    proof (intro allI impI)
      fix s :: real assume s: "0 < s"
      show "?a s w = ?b s w"
      proof (cases "s \<le> T")
        case True
        then have t: "s \<in> {0..T}" using s by simp
        have s0: "0 \<le> s" using s by simp
        show ?thesis using s True bspec[OF l t] bspec[OF n t] bspec[OF v t]
          unfolding dp[rule_format, OF s0] dm[rule_format, OF s0]
          by (simp add: ito_horizon_cut_def algebra_simps; linarith)
      qed (simp add: ito_horizon_cut_def)
    qed
  qed
  have transported: "local_ito_integral_rep M F X A ?b ?W"
    by (rule bracket.local_ito_integral_rep_input_cong[OF pred_a pred_b agree a])
  note sum = bracket.local_ito_integral_rep_unique[OF transported b]
  note polar = ito_cross_prefix_polarization[OF H G]
  from compareL compareN squarep squarem sum polar C show ?thesis
  proof eventually_elim
    fix w assume l: "\<forall>t\<in>{0..T}. L t w = J t w" and n: "\<forall>t\<in>{0..T}. N t w = K t w"
      and p: "\<forall>t\<in>{0..T}. (?Lp t w)^2 = Ip t w + ito_cross_prefix ?U ?U t w"
      and m: "\<forall>t\<in>{0..T}. (?Lm t w)^2 = Im t w + ito_cross_prefix ?V ?V t w"
      and sum: "\<forall>t\<ge>0. ?W t w = R t w + S t w"
      and polar: "\<forall>t\<in>{0..T}. (ito_cross_prefix ?U ?U t w - ito_cross_prefix ?V ?V t w) / 4 = ito_cross_prefix H G t w"
      and c: "\<forall>t\<in>{0..T}. C t w = ito_cross_prefix H G t w"
    show "\<forall>t\<in>{0..T}. J t w * K t w = R t w + S t w + C t w"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      have t0: "0 \<le> t" using t by simp
      have "(J t w + K t w)^2 - (J t w - K t w)^2 = 4 * (J t w * K t w)"
        by (simp add: power2_eq_square algebra_simps; linarith)
      with bspec[OF p t, unfolded bspec[OF l t] bspec[OF n t]] bspec[OF m t, unfolded bspec[OF l t] bspec[OF n t]]
        sum[rule_format, OF t0] bspec[OF polar t] bspec[OF c t]
      show "J t w * K t w = R t w + S t w + C t w" by (simp add: field_simps; linarith)
    qed
  qed
qed

lemma ito_integral_product_rule_finite:
  assumes H: "predictable_process M F 0 H" "case_prod H \<in> ito_L2_space bracket_energy"
    and G: "predictable_process M F 0 G" "case_prod G \<in> ito_L2_space bracket_energy"
    and J: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and K: "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod G) t"
      "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    and P: "predictable_process M F 0 P" and Q: "predictable_process M F 0 Q"
    and versions: "AE w in M. \<forall>t\<in>{0..T}. P t w = J t w \<and> Q t w = K t w"
    and PG: "case_prod (\<lambda>s w. P s w * G s w) \<in> ito_L2_space bracket_energy"
    and QH: "case_prod (\<lambda>s w. Q s w * H s w) \<in> ito_L2_space bracket_energy"
    and C: "AE w in M. \<forall>t\<in>{0..T}. C t w = ito_cross_prefix H G t w"
  obtains R S where
    "R 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> R u = R T"
    "progressive_process M F 0 R" "AE w in M. continuous_on {0..} (\<lambda>t. R t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> R t \<in> ito_integral_at (case_prod (\<lambda>s w. P s w * G s w)) t"
    "S 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> S u = S T"
    "progressive_process M F 0 S" "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> S t \<in> ito_integral_at (case_prod (\<lambda>s w. Q s w * H s w)) t"
    "AE w in M. \<forall>t\<in>{0..T}. J t w * K t w = R t w + S t w + C t w"

proof -
  have pred_PG: "predictable_process M F 0 (\<lambda>s w. P s w * G s w)"
    and pred_QH: "predictable_process M F 0 (\<lambda>s w. Q s w * H s w)"
  proof -
    have pred_mult: "predictable_process M F 0 (\<lambda>s w. B s w * E s w)"
      if "predictable_process M F 0 B" "predictable_process M F 0 E" for B E :: "real \<Rightarrow> 'a \<Rightarrow> real"
    proof -
      have "case_prod (\<lambda>s w. B s w * E s w) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
        using predictable_process.predictable[OF that(1)] predictable_process.predictable[OF that(2)]
        unfolding case_prod_unfold by measurable
      then show ?thesis by unfold_locales
    qed
    show "predictable_process M F 0 (\<lambda>s w. P s w * G s w)"
      by (rule pred_mult[OF P G(1)])
    show "predictable_process M F 0 (\<lambda>s w. Q s w * H s w)"
      by (rule pred_mult[OF Q H(1)])
  qed
  obtain L where L: "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. P s w * G s w)) L"
    using ito_horizon_cut_local_integral_exists[OF pred_PG PG] by blast
  obtain N where N: "local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. Q s w * H s w)) N"
    using ito_horizon_cut_local_integral_exists[OF pred_QH QH] by blast
  obtain R where R: "R 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> R u = R T"
    "progressive_process M F 0 R" "AE w in M. continuous_on {0..} (\<lambda>t. R t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> R t \<in> ito_integral_at (case_prod (\<lambda>s w. P s w * G s w)) t"
    "\<And>L. local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. P s w * G s w)) L \<Longrightarrow>
       AE w in M. \<forall>t\<in>{0..T}. L t w = R t w"
    using ito_horizon_cut_local_integral_normalized[OF pred_PG PG] by blast
  obtain S where S: "S 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> S u = S T"
    "progressive_process M F 0 S" "AE w in M. continuous_on {0..} (\<lambda>t. S t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> S t \<in> ito_integral_at (case_prod (\<lambda>s w. Q s w * H s w)) t"
    "\<And>L. local_ito_integral_rep M F X A (ito_horizon_cut T (\<lambda>s w. Q s w * H s w)) L \<Longrightarrow>
       AE w in M. \<forall>t\<in>{0..T}. L t w = S t w"
    using ito_horizon_cut_local_integral_normalized[OF pred_QH QH] by blast
  have prod: "AE w in M. \<forall>t\<in>{0..T}. J t w * K t w = L t w + N t w + C t w"
    by (rule ito_integral_product_rule[OF H G J K P Q versions L N C])
  have cmpR: "AE w in M. \<forall>t\<in>{0..T}. L t w = R t w"
    by (rule R(6)[OF L])
  have cmpS: "AE w in M. \<forall>t\<in>{0..T}. N t w = S t w"
    by (rule S(6)[OF N])
  have identity: "AE w in M. \<forall>t\<in>{0..T}. J t w * K t w = R t w + S t w + C t w"
    using prod cmpR cmpS by eventually_elim auto
  show thesis
    by (rule that[OF R(1) R(2) R(3) R(4) R(5) S(1) S(2) S(3) S(4) S(5) identity])
qed

end

end
