theory Ito_Picard_Vector
  imports Ito_S2_Vector Ito_Multi_Formula_Local
begin

section \<open>Strong solutions of vector stochastic differential equations\<close>

text \<open>The state space is a Euclidean space @{typ "'v::euclidean_space"}.  There is a
  finite family of scalar drivers @{term "X i"} with brackets @{term "A i"}; the
  diffusion is a matrix given by its columns @{term "\<sigma> i"}, one per driver, and the
  drift is @{term b}.  On a finite horizon each coordinate of the stochastic term
  against each driver has a horizon witness as in the scalar
  @{const ito_sde_integral_witness}, so the definition is the scalar
  @{const ito_strong_solution_on} read coordinatewise; for \<open>'v = real\<close> and
  \<open>'i = unit\<close> the two agree (@{text ito_strong_solution_md_on_real}).  On all
  nonnegative times a solution has a stochastic term given by the vector local
  integral @{const ito_vec_integral_rep} (@{text brownian_md_solution_vec_integral}).\<close>

definition ito_strong_solution_md_on ::
  "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> ('a \<Rightarrow> 'v::euclidean_space) \<Rightarrow>
    (real \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> bool" where
  "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y \<longleftrightarrow>
    (\<forall>i. ito_horizon M F (X i) (A i) T) \<and> \<xi> \<in> borel_measurable (F 0) \<and>
    adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
    (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
    (\<exists>P J. (\<forall>i. \<forall>c\<in>Basis.
        ito_sde_integral_witness M F (X i) (A i) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)))"

definition ito_strong_solution_md where
  "ito_strong_solution_md M F X A \<xi> b \<sigma> Y \<longleftrightarrow>
    (\<forall>T\<ge>0. ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y)"

text \<open>With one driver (\<open>'i = unit\<close>) the witnesses are indexed by the basis only.\<close>

lemma ito_strong_solution_md_on_single:
  "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_. A) T \<xi> b (\<lambda>_. \<sigma>) Y \<longleftrightarrow>
    ito_horizon M F X A T \<and> \<xi> \<in> borel_measurable (F 0) \<and>
    adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
    (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
    (\<exists>P J. (\<forall>c\<in>Basis. ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)))"
  (is "?L \<longleftrightarrow> ?R")
proof
  assume ?L
  then obtain P J where h: "\<forall>i::unit. ito_horizon M F X A T" and rest: "\<xi> \<in> borel_measurable (F 0)"
    "adapted_on {0..T} F Y borel" "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and w: "\<forall>i::unit. \<forall>c\<in>Basis. ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P i c) (J i c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>(UNIV::unit set). J i c t w) *\<^sub>R c)"
    unfolding ito_strong_solution_md_on_def by blast
  show ?R
    using h rest w eq by (intro conjI exI[of _ "P ()"] exI[of _ "J ()"]) (auto simp: UNIV_unit)
next
  assume ?R
  then obtain P J where h: "ito_horizon M F X A T" and rest: "\<xi> \<in> borel_measurable (F 0)"
    "adapted_on {0..T} F Y borel" "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and w: "\<forall>c\<in>Basis. ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
    by blast
  show ?L unfolding ito_strong_solution_md_on_def
    using h rest w eq by (intro conjI exI[of _ "\<lambda>_. P"] exI[of _ "\<lambda>_. J"] allI) (auto simp: UNIV_unit)
qed

subsection \<open>Restriction, congruence and integer horizons\<close>

lemma (in ito_horizon) ito_sde_integral_witness_restrict:
  assumes J: "ito_sde_integral_witness M F X A T \<sigma> Y P J" and S: "0 \<le> S" "S \<le> T"
  obtains I where "ito_sde_integral_witness M F X A S \<sigma> Y P I" "AE w in M. \<forall>t\<in>{0..S}. J t w = I t w"
proof -
  interpret small: ito_horizon M F X A S by unfold_locales (rule S(1))
  have sub: "{0..S} \<subseteq> {0..T}" using S by auto
  note j = ito_sde_integral_witnessD[OF J]
  have pred: "predictable_process M F 0 P" using J unfolding ito_sde_integral_witness_def by blast
  have agree: "AE w in M. \<forall>s\<in>{0..S}. P s w = \<sigma> s (Y s w)"
    using j(1) by eventually_elim (use sub in blast)
  obtain I where I: "ito_sde_integral_witness M F X A S \<sigma> Y P I"
    by (rule small.ito_sde_integral_witness_exists[where \<sigma>=\<sigma> and Y=Y,
          OF pred agree horizon_input_L2[OF S j(2)]]) blast
  note i = small.ito_sde_integral_witnessD[OF I]
  have "AE w in M. \<forall>t\<in>{0..S}. J t w = I t w"
  proof (rule ito_integral_process_restrict_horizon[OF S j(2) j(7) i(7)])
    show "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
      using j(6) by eventually_elim (auto intro: continuous_on_subset)
    show "AE w in M. continuous_on {0..S} (\<lambda>t. I t w)"
      using i(6) by eventually_elim (auto intro: continuous_on_subset)
  qed
  then show thesis by (rule that[OF I])
qed

lemma ito_sde_integral_witness_state_cong:
  assumes J: "ito_sde_integral_witness M F X A T \<sigma> Y P J"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  shows "ito_sde_integral_witness M F X A T \<sigma> Z P J"
proof -
  have "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    using J unfolding ito_sde_integral_witness_def by blast
  then have "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Z s w)"
    using eq by eventually_elim auto
  then show ?thesis using J unfolding ito_sde_integral_witness_def by blast
qed

lemma ito_strong_solution_md_on_restrict:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes Y: "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y" and S: "0 \<le> S" "S \<le> T"
  shows "ito_strong_solution_md_on M F X A S \<xi> b \<sigma> Y"
proof -
  obtain P J where h: "\<forall>i. ito_horizon M F (X i) (A i) T" and init: "\<xi> \<in> borel_measurable (F 0)"
    and ad: "adapted_on {0..T} F Y borel" and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and J: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (A i) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    using Y unfolding ito_strong_solution_md_on_def by blast
  have sub: "{0..S} \<subseteq> {0..T}" using S by auto
  have "\<forall>ic. \<exists>I. snd ic \<in> Basis \<longrightarrow>
      ito_sde_integral_witness M F (X (fst ic)) (A (fst ic)) S (\<lambda>s x. \<sigma> (fst ic) s x \<bullet> snd ic) Y
        (P (fst ic) (snd ic)) I \<and> (AE w in M. \<forall>t\<in>{0..S}. J (fst ic) (snd ic) t w = I t w)"
  proof
    fix ic :: "'i \<times> 'v"
    show "\<exists>I. snd ic \<in> Basis \<longrightarrow>
      ito_sde_integral_witness M F (X (fst ic)) (A (fst ic)) S (\<lambda>s x. \<sigma> (fst ic) s x \<bullet> snd ic) Y
        (P (fst ic) (snd ic)) I \<and> (AE w in M. \<forall>t\<in>{0..S}. J (fst ic) (snd ic) t w = I t w)"
    proof (cases "snd ic \<in> Basis")
      case True
      obtain I where "ito_sde_integral_witness M F (X (fst ic)) (A (fst ic)) S (\<lambda>s x. \<sigma> (fst ic) s x \<bullet> snd ic) Y
          (P (fst ic) (snd ic)) I" "AE w in M. \<forall>t\<in>{0..S}. J (fst ic) (snd ic) t w = I t w"
        by (rule ito_horizon.ito_sde_integral_witness_restrict[OF h[rule_format] J[rule_format, OF True] S]) blast
      then show ?thesis by blast
    qed simp
  qed
  from choice[OF this] obtain I where I: "\<forall>ic. snd ic \<in> Basis \<longrightarrow>
      ito_sde_integral_witness M F (X (fst ic)) (A (fst ic)) S (\<lambda>s x. \<sigma> (fst ic) s x \<bullet> snd ic) Y
        (P (fst ic) (snd ic)) (I ic) \<and> (AE w in M. \<forall>t\<in>{0..S}. J (fst ic) (snd ic) t w = I ic t w)"
    by blast
  have hS: "ito_horizon M F (X i) (A i) S" for i
  proof -
    interpret ito_horizon M F "X i" "A i" T by (rule h[rule_format])
    show ?thesis by unfold_locales (rule S(1))
  qed
  have JI: "AE w in M. \<forall>i\<in>UNIV. \<forall>c\<in>Basis. \<forall>t\<in>{0..S}. J i c t w = I (i, c) t w"
  proof (rule AE_finite_allI, simp, rule AE_finite_allI[OF finite_Basis])
    fix i :: 'i and c :: 'v assume "c \<in> Basis"
    then show "AE w in M. \<forall>t\<in>{0..S}. J i c t w = I (i, c) t w" using I by auto
  qed
  have ad': "adapted_on {0..S} F Y borel" by (rule adapted_on_mono[OF ad sub])
  have cont': "AE w in M. continuous_on {0..S} (\<lambda>t. Y t w)"
    using cont by eventually_elim (rule continuous_on_subset[OF _ sub])
  have drift': "AE w in M. set_integrable lborel {0<..S} (\<lambda>s. b s (Y s w))"
    using drift by eventually_elim (rule set_integrable_subset, use S in auto)
  define I' where "I' i c = I (i, c)" for i c
  have W: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (A i) S (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (I' i c)"
    using I by (auto simp: I'_def)
  have E: "AE w in M. \<forall>t\<in>{0..S}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I' i c t w) *\<^sub>R c)"
    using eq JI by eventually_elim (use sub in \<open>auto 0 3 simp: I'_def\<close>)
  show ?thesis unfolding ito_strong_solution_md_on_def
    using hS init ad' cont' drift' W E by blast
qed

lemma ito_strong_solution_md_on_cong:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and Y Z :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes Y: "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y"
    and Z: "adapted_on {0..T} F Z borel"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  shows "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Z"
proof -
  obtain P J where h: "\<forall>i. ito_horizon M F (X i) (A i) T" and init: "\<xi> \<in> borel_measurable (F 0)"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and J: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (A i) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and sol: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    using Y unfolding ito_strong_solution_md_on_def by blast
  have W: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (A i) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Z (P i c) (J i c)"
    using J by (blast intro: ito_sde_integral_witness_state_cong[OF _ eq])
  have rest: "(AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)) \<and>
      (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c))"
  proof (intro conjI)
    show "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
      using cont eq by eventually_elim (subst continuous_on_cong[where g="\<lambda>t. Y t w"], auto)
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))"
      using drift eq by eventually_elim (subst set_integrable_cong[where f'="\<lambda>s. b s (Y s w)"], auto)
    show "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      using sol eq
    proof eventually_elim
      fix w assume sol: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
        and eq: "\<forall>t\<in>{0..T}. Y t w = Z t w"
      show "\<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(LINT s:{0<..t}|lborel. b s (Z s w)) = (LINT s:{0<..t}|lborel. b s (Y s w))"
          by (rule set_lebesgue_integral_cong) (use t eq in auto)
        then show "Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
          using sol eq t by simp
      qed
    qed
  qed
  show ?thesis unfolding ito_strong_solution_md_on_def
    using h init Z rest W by blast
qed

lemma ito_strong_solution_mdD:
  assumes "ito_strong_solution_md M F X A \<xi> b \<sigma> Y" "0 \<le> T"
  shows "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y"
  using assms unfolding ito_strong_solution_md_def by blast

lemma ito_strong_solution_md_iff_integer_horizons:
  "ito_strong_solution_md M F X A \<xi> b \<sigma> Y \<longleftrightarrow>
    (\<forall>n::nat. ito_strong_solution_md_on M F X A (real n) \<xi> b \<sigma> Y)"
proof
  assume "ito_strong_solution_md M F X A \<xi> b \<sigma> Y"
  then show "\<forall>n::nat. ito_strong_solution_md_on M F X A (real n) \<xi> b \<sigma> Y"
    by (intro allI ito_strong_solution_mdD) simp_all
next
  assume Y: "\<forall>n::nat. ito_strong_solution_md_on M F X A (real n) \<xi> b \<sigma> Y"
  show "ito_strong_solution_md M F X A \<xi> b \<sigma> Y"
    unfolding ito_strong_solution_md_def
  proof (intro allI impI)
    fix T :: real assume T: "0 \<le> T"
    obtain n :: nat where n: "T \<le> real n" using real_arch_simple by blast
    show "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y"
      by (rule ito_strong_solution_md_on_restrict[OF Y[rule_format] T n])
  qed
qed

lemma ito_strong_solution_md_adapted:
  assumes Y: "ito_strong_solution_md M F X A \<xi> b \<sigma> Y"
  shows "adapted F Y borel"
  unfolding adapted_def adapted_on_def
proof (intro ballI)
  fix t :: real assume "t \<in> {0..}"
  then have t: "0 \<le> t" "t \<in> {0..t}" by simp_all
  have "adapted_on {0..t} F Y borel"
    using ito_strong_solution_mdD[OF Y t(1)] unfolding ito_strong_solution_md_on_def by blast
  then show "Y t \<in> borel_measurable (F t)" by (rule adapted_onD[OF _ t(2)])
qed

lemma ito_strong_solution_md_continuous:
  assumes Y: "ito_strong_solution_md M F X A \<xi> b \<sigma> Y"
  shows "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
proof -
  have "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>t. Y t w)" for k :: nat
    using ito_strong_solution_mdD[OF Y, of "real (Suc k)"] unfolding ito_strong_solution_md_on_def by simp
  then have "AE w in M. \<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>t. Y t w)"
    unfolding AE_all_countable by blast
  then show ?thesis
    by eventually_elim (rule continuous_on_nonneg_integer_horizons, blast)
qed

subsection \<open>Comparison with the local vector It\^o integral\<close>

context ito_horizon
begin

lemma ito_sde_integral_witness_integrand_energy:
  assumes K: "ito_sde_integral_witness M F X A T \<sigma> Y P K"
    and G: "predictable_process M F 0 G"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. G s w = \<sigma> s (Y s w)"
  shows "case_prod G \<in> ito_L2_space bracket_energy"
    "AE w in M. bracket.ito_path_energy G T w < top"
proof -
  note k = ito_sde_integral_witnessD[OF K]
  have P: "predictable_process M F 0 P" using K unfolding ito_sde_integral_witness_def by blast
  have PG: "AE w in M. \<forall>s\<in>{0..T}. P s w = G s w"
    using k(1) agree by eventually_elim auto
  show L2: "case_prod G \<in> ito_L2_space bracket_energy"
    using k(2) predictable_L2_cong_on_horizon[OF P G PG] by blast
  show "AE w in M. bracket.ito_path_energy G T w < top"
    by (rule predictable_L2_imp_AE_path_energy_finite[OF G L2])
qed

lemma ito_sde_integral_witness_local_compare:
  assumes K: "ito_sde_integral_witness M F X A T \<sigma> Y P K"
    and G: "predictable_process M F 0 G"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. G s w = \<sigma> s (Y s w)"
    and L: "local_ito_integral_rep M F X A G L"
  shows "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
proof -
  note k = ito_sde_integral_witnessD[OF K]
  have P: "predictable_process M F 0 P" using K unfolding ito_sde_integral_witness_def by blast
  obtain Lc where Lc: "local_ito_integral_rep M F X A (ito_horizon_cut T P) Lc"
    using ito_horizon_cut_local_integral_exists[OF P k(2)] by blast
  have K_cont: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using k(6) by eventually_elim (auto intro: continuous_on_subset)
  have LcK: "AE w in M. \<forall>t\<in>{0..T}. Lc t w = K t w"
    by (rule ito_horizon_cut_local_integral_compare[OF P k(2) Lc k(7) K_cont])
  have GP: "AE w in M. \<forall>s\<in>{0<..T}. G s w = ito_horizon_cut T P s w"
    using k(1) agree by eventually_elim (auto simp: ito_horizon_cut_def)
  have LLc: "AE w in M. \<forall>t\<in>{0..T}. L t w = Lc t w"
    by (rule bracket.local_ito_integral_rep_compare_horizon[OF L Lc G predictable_ito_horizon_cut[OF P]
          horizon_nonnegative GP])
  show ?thesis using LLc LcK by eventually_elim auto
qed

end

lemma ito_strong_solution_md_vec_integral:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and \<sigma> :: "'i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes sol: "ito_strong_solution_md M F X A \<xi> b \<sigma> Y"
    and joint: "\<And>i. (\<lambda>(t, x). if t \<in> {0..} then \<sigma> i t x else 0) \<in> borel_measurable borel"
  obtains H J where "ito_vec_integrable M F A H" "ito_vec_integral_rep M F X A H J"
    "AE w in M. \<forall>t\<ge>0. \<forall>i. H i t w = \<sigma> i t (Y t w)"
    "AE w in M. \<forall>t\<ge>0. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
proof -
  have hor: "ito_horizon M F (X i) (A i) T" if "0 \<le> T" for i T
    using ito_strong_solution_mdD[OF sol that] unfolding ito_strong_solution_md_on_def by blast
  interpret H0: ito_horizon M F "X undefined" "A undefined" 0 by (rule hor) simp
  have drivers: "ito_local_driver M F (X i) (A i)" for i
  proof -
    interpret Hi: ito_horizon M F "X i" "A i" 0 by (rule hor) simp
    show ?thesis by (rule Hi.ito_driver_imp_ito_local_driver)
  qed
  obtain Y' where Y': "predictable_process M F 0 Y'" and YY: "AE w in M. \<forall>t\<ge>0. Y' t w = Y t w"
    by (rule H0.AE_continuous_adapted_predictable_version[OF ito_strong_solution_md_adapted[OF sol]
          ito_strong_solution_md_continuous[OF sol]]) blast
  define g where "g i t x = (if t \<in> {0..} then \<sigma> i t x else 0)" for i t x
  define H where "H i s w = g i s (Y' s w)" for i s w
  have Hc: "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)" for i c
  proof -
    have "(\<lambda>p. (\<lambda>(t, x). if t \<in> {0..} then \<sigma> i t x else 0) p \<bullet> c) \<in> borel_measurable borel"
      by (rule borel_measurable_inner[OF joint[of i] borel_measurable_const])
    then have "case_prod (\<lambda>t x. g i t x \<bullet> c) \<in> borel_measurable borel" by (simp add: g_def case_prod_beta')
    from predictable_process.compose_predictable[OF Y' H0.afp.measurable_predictable_sigma_fst' this]
    show ?thesis unfolding H_def .
  qed
  have HY: "AE w in M. \<forall>t\<ge>0. \<forall>i. H i t w = \<sigma> i t (Y t w)"
    using YY by eventually_elim (simp add: H_def g_def)
  have HYc: "AE w in M. \<forall>s\<in>{0..T}. H i s w \<bullet> c = \<sigma> i s (Y s w) \<bullet> c" for i c T
    using HY by eventually_elim auto
  have integrable: "ito_vec_integrable M F A H"
    unfolding ito_vec_integrable_def
  proof (intro allI ballI conjI)
    fix i and c :: 'v and n :: nat assume c: "c \<in> Basis"
    show "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)" by (rule Hc)
    obtain P K where "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (A i) (real (Suc n))
        (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (K i c)"
      using ito_strong_solution_mdD[OF sol, of "real (Suc n)"] unfolding ito_strong_solution_md_on_def by auto
    then have K: "ito_sde_integral_witness M F (X i) (A i) (real (Suc n)) (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (K i c)"
      using c by blast
    interpret Hn: ito_horizon M F "X i" "A i" "real (Suc n)" by (rule hor) simp
    show "AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> c) (real (Suc n)) w < top"
    proof -
      have hc: "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)" by (rule Hc)
      have hyc: "AE w in M. \<forall>s\<in>{0..real (Suc n)}. H i s w \<bullet> c = \<sigma> i s (Y s w) \<bullet> c" by (rule HYc)
      show ?thesis using Hn.ito_sde_integral_witness_integrand_energy(2)[OF K hc hyc] .
    qed
  qed
  obtain J where J: "ito_vec_integral_rep M F X A H J"
    by (rule ito_vec_integral_rep_exists[OF drivers integrable])
  obtain I where I: "\<And>i c. c \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> c) (I i c)"
    and Jeq: "\<And>t w. J t w = (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I i c t w) *\<^sub>R c)"
    by (rule ito_vec_integral_repE[OF J]) blast
  have prefix: "AE w in M. \<forall>t\<in>{0..real n}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    for n :: nat
  proof -
    obtain P K where K: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (A i) (real n)
        (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (K i c)"
      and eq: "AE w in M. \<forall>t\<in>{0..real n}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. K i c t w) *\<^sub>R c)"
      using ito_strong_solution_mdD[OF sol, of "real n"] unfolding ito_strong_solution_md_on_def by auto
    have IK: "AE w in M. \<forall>t\<in>{0..real n}. I i c t w = K i c t w" if c: "c \<in> Basis" for i c
    proof -
      interpret Hn: ito_horizon M F "X i" "A i" "real n" by (rule hor) simp
      have Kic: "ito_sde_integral_witness M F (X i) (A i) (real n) (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (K i c)"
        using K c by blast
      have hc: "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)" by (rule Hc)
      have hyc: "AE w in M. \<forall>s\<in>{0..real n}. H i s w \<bullet> c = \<sigma> i s (Y s w) \<bullet> c" by (rule HYc)
      show ?thesis by (rule Hn.ito_sde_integral_witness_local_compare[OF Kic hc hyc I[OF c]])
    qed
    have "AE w in M. \<forall>i\<in>UNIV. \<forall>c\<in>Basis. \<forall>t\<in>{0..real n}. I i c t w = K i c t w"
      by (rule AE_finite_allI, simp, rule AE_finite_allI[OF finite_Basis], rule IK)
    then show ?thesis using eq by eventually_elim (simp add: Jeq)
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    unfolding AE_all_countable by (rule allI prefix)+
  then have "AE w in M. \<forall>t\<ge>0. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
  proof eventually_elim
    fix w assume w: "\<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    show "\<forall>t\<ge>0. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain n :: nat where "t \<le> real n" using real_arch_simple by blast
      with t w show "Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w" by auto
    qed
  qed
  then show thesis by (rule that[OF integrable J HY])
qed

subsection \<open>Coefficients\<close>

lemma ito_coefficient_joint_borel_on_vec:
  fixes c :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'w::euclidean_space"
  assumes time: "\<And>x. (\<lambda>t. c t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. t \<in> S \<Longrightarrow> norm (c t x - c t y) \<le> L * norm (x - y)"
    and L: "0 \<le> L" and S: "S \<in> sets borel"
  shows "(\<lambda>(t,x). if t \<in> S then c t x else 0) \<in> borel_measurable borel"
proof (rule ito_coefficient_joint_borel[where c="\<lambda>t x. if t \<in> S then c t x else 0"])
  show "(\<lambda>t. if t \<in> S then c t x else 0) \<in> borel_measurable borel" for x
    using time S by measurable
  fix t
  have "continuous_on UNIV (c t)" if t: "t \<in> S"
    by (rule lipschitz_on_continuous_on[of L], rule lipschitz_onI)
      (use lipschitz[OF t] L in \<open>simp_all add: dist_norm\<close>)
  then show "continuous_on UNIV (\<lambda>x. if t \<in> S then c t x else 0)"
    by (cases "t \<in> S") (auto intro: continuous_on_const)
qed

context filtered_probability_space
begin

lemma ito_predictable_state_on_vec:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::{second_countable_topology,banach}"
  assumes T: "0 \<le> T" and Y: "adapted_on {0..T} F Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
  obtains V where "predictable_process M F 0 V" "AE w in M. \<forall>t\<in>{0..T}. V t w = Y t w"
proof -
  let ?Y = "\<lambda>t. Y (min t T)"
  have a: "adapted F ?Y borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    then have t: "min t T \<in> {0..T}" by (simp add: T)
    show "?Y t \<in> borel_measurable (F t)"
      by (rule measurable_F_mono[OF min.cobounded1 adapted_onD[OF Y t]])
  qed
  have c: "AE w in M. continuous_on {0..} (\<lambda>t. ?Y t w)"
    using cont
  proof eventually_elim
    fix w assume "continuous_on {0..T} (\<lambda>t. Y t w)"
    then show "continuous_on {0..} (\<lambda>t. ?Y t w)"
      by (rule continuous_on_compose2) (intro continuous_intros, auto simp: T)
  qed
  obtain V where V: "predictable_process M F 0 V" and eq: "AE w in M. \<forall>t\<ge>0. V t w = ?Y t w"
    by (rule AE_continuous_adapted_predictable_version[OF a c]) blast
  show thesis by (rule that[OF V]) (use eq in \<open>eventually_elim, auto simp: min.absorb1\<close>)
qed

lemma ito_predictable_coefficient_on_vec:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space" and g :: "real \<Rightarrow> 'v \<Rightarrow> real"
  assumes T: "0 \<le> T" and Y: "adapted_on {0..T} F Y borel"
    and cont: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and joint: "case_prod g \<in> borel_measurable borel"
  obtains G where "predictable_process M F 0 G" "AE w in M. \<forall>t\<in>{0..T}. G t w = g t (Y t w)"
proof -
  obtain V where V: "predictable_process M F 0 V" and eq: "AE w in M. \<forall>t\<in>{0..T}. V t w = Y t w"
    by (rule ito_predictable_state_on_vec[OF T Y cont]) blast
  show thesis
    by (rule that[OF predictable_process.compose_predictable[OF V afp.measurable_predictable_sigma_fst' joint]])
      (use eq in \<open>eventually_elim, auto\<close>)
qed

end

lemma summable_sqrt_exp_series:
  fixes x B :: real
  assumes x: "0 \<le> x" and B: "0 \<le> B"
  shows "summable (\<lambda>n. sqrt (B * x^n / fact n))"
proof (rule summable_comparison_test'[where g="\<lambda>n. (B * (inverse (fact n) * (2*x)^n) + (1/2)^n) / 2"])
  show "summable (\<lambda>n. (B * (inverse (fact n) * (2*x)^n) + (1/2)^n) / 2)"
    by (intro summable_divide summable_add summable_mult summable_exp summable_geometric) simp
  fix n :: nat
  have eq: "B * x^n / fact n = (B * (inverse (fact n) * (2*x)^n)) * (1/2)^n"
    by (simp add: power_mult_distrib field_simps)
  have "sqrt (B * x^n / fact n) \<le> (B * (inverse (fact n) * (2*x)^n) + (1/2)^n) / 2"
    unfolding eq by (rule arith_geo_mean_sqrt) (use x B in simp_all)
  then show "norm (sqrt (B * x^n / fact n)) \<le> (B * (inverse (fact n) * (2*x)^n) + (1/2)^n) / 2"
    by (simp only: real_norm_def abs_of_nonneg[OF real_sqrt_ge_zero[OF divide_nonneg_nonneg[OF
          mult_nonneg_nonneg[OF B zero_le_power[OF x]] fact_ge_zero]]])
qed

subsection \<open>The Picard map with Brownian noise\<close>

locale brownian_picard_md = brownian_horizon W F T
  for W :: "(real, 'a, real) stochastic_process" and F T +
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "real \<Rightarrow> 'v \<Rightarrow> 'v" and L K :: real
  assumes initial_measurable: "\<xi> \<in> borel_measurable (F 0)"
    and initial_L2: "integrable (proc_source W) (\<lambda>w. (norm (\<xi> w))^2)"
    and constants_nonnegative: "0 \<le> L" "0 \<le> K"
    and time_borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel" "\<And>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel"
    and state_lipschitz:
      "\<And>t x y. t \<in> {0..T} \<Longrightarrow> norm (b t x - b t y) \<le> L * norm (x - y)"
      "\<And>t x y. t \<in> {0..T} \<Longrightarrow> norm (\<sigma> t x - \<sigma> t y) \<le> L * norm (x - y)"
    and state_growth:
      "\<And>t x. t \<in> {0..T} \<Longrightarrow> norm (b t x) \<le> K * (1 + norm x)"
      "\<And>t x. t \<in> {0..T} \<Longrightarrow> norm (\<sigma> t x) \<le> K * (1 + norm x)"
begin

abbreviation picard_S2v_space where
  "picard_S2v_space \<equiv> filtered_probability_space.ito_S2v_space M F T"

definition brownian_picard_md_rep where
  "brownian_picard_md_rep Y U \<longleftrightarrow>
    (\<exists>B P J. (\<forall>c\<in>Basis. predictable_process M F 0 (B c) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c) \<and>
        ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
      U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. (ito_drift_prefix T (B c) t w + J c t w) *\<^sub>R c)))"

lemma coordinate_lipschitz:
  assumes "t \<in> {0..T}" and c: "c \<in> Basis"
  shows "\<bar>b t x \<bullet> c - b t y \<bullet> c\<bar> \<le> L * norm (x - y)" "\<bar>\<sigma> t x \<bullet> c - \<sigma> t y \<bullet> c\<bar> \<le> L * norm (x - y)"
  using order_trans[OF Basis_le_norm[OF c] state_lipschitz(1)[OF assms(1)]]
    order_trans[OF Basis_le_norm[OF c] state_lipschitz(2)[OF assms(1)]]
  by (simp_all add: inner_diff_left)

lemma coordinate_growth:
  assumes "t \<in> {0..T}" "c \<in> Basis"
  shows "\<bar>b t x \<bullet> c\<bar> \<le> K * (1 + norm x)" "\<bar>\<sigma> t x \<bullet> c\<bar> \<le> K * (1 + norm x)"
  using order_trans[OF Basis_le_norm[OF assms(2)] state_growth(1)[OF assms(1)]]
    order_trans[OF Basis_le_norm[OF assms(2)] state_growth(2)[OF assms(1)]] by simp_all

lemma coordinate_joint_borel:
  assumes c: "c \<in> Basis"
  shows "(\<lambda>(t,x). if t \<in> {0..T} then b t x \<bullet> c else 0) \<in> borel_measurable borel"
    "(\<lambda>(t,x). if t \<in> {0..T} then \<sigma> t x \<bullet> c else 0) \<in> borel_measurable borel"
proof -
  show "(\<lambda>(t,x). if t \<in> {0..T} then b t x \<bullet> c else 0) \<in> borel_measurable borel"
    by (rule ito_coefficient_joint_borel_on_vec[OF _ _ constants_nonnegative(1)])
      (use time_borel(1) coordinate_lipschitz(1)[OF _ c] in auto)
  show "(\<lambda>(t,x). if t \<in> {0..T} then \<sigma> t x \<bullet> c else 0) \<in> borel_measurable borel"
    by (rule ito_coefficient_joint_borel_on_vec[OF _ _ constants_nonnegative(1)])
      (use time_borel(2) coordinate_lipschitz(2)[OF _ c] in auto)
qed

lemma brownian_picard_md_coefficient:
  assumes Y: "Y \<in> picard_S2v_space" and c: "c \<in> Basis"
  obtains B P where "predictable_process M F 0 B" "predictable_process M F 0 P"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w) \<bullet> c \<and> P t w = \<sigma> t (Y t w) \<bullet> c"
proof -
  note ya = ito_S2v_adapted[OF Y] and yc = ito_S2v_continuous[OF Y]
  obtain B where B: "predictable_process M F 0 B"
    "AE w in M. \<forall>t\<in>{0..T}. B t w = (if t \<in> {0..T} then b t (Y t w) \<bullet> c else 0)"
    by (rule ito_predictable_coefficient_on_vec[OF horizon_nonnegative ya yc coordinate_joint_borel(1)[OF c]]) auto
  obtain P where P: "predictable_process M F 0 P"
    "AE w in M. \<forall>t\<in>{0..T}. P t w = (if t \<in> {0..T} then \<sigma> t (Y t w) \<bullet> c else 0)"
    by (rule ito_predictable_coefficient_on_vec[OF horizon_nonnegative ya yc coordinate_joint_borel(2)[OF c]]) auto
  show thesis by (rule that[OF B(1) P(1)]) (use B(2) P(2) in \<open>eventually_elim, auto\<close>)
qed

lemma brownian_picard_md_growth_dominator:
  assumes Y: "Y \<in> picard_S2v_space"
  shows "(\<lambda>w. K * (1 + ito_S2v_sup T Y w)) \<in> ito_L2_space M"
proof -
  have one: "(\<lambda>_::'a. 1) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have "K *\<^sub>R ((\<lambda>_::'a. 1) + ito_S2v_sup T Y) \<in> ito_L2_space M"
    by (intro spaceN_cmult spaceN_add one ito_S2v_sup_L2[OF Y])
  then show ?thesis by (simp add: scaleR_fun_def plus_fun_def)
qed

lemma brownian_picard_md_input_bound:
  assumes Y: "Y \<in> picard_S2v_space"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. H t w = g t (Y t w)"
    and growth: "\<And>t x. t \<in> {0..T} \<Longrightarrow> \<bar>g t x\<bar> \<le> K * (1 + norm x)"
  shows "AE w in M. \<forall>t\<in>{0..T}. \<bar>H t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
proof -
  have le: "AE w in M. \<forall>t\<in>{0..T}. norm (Y t w) \<le> ito_S2v_sup T Y w"
    by (rule ito_S2v_value_le[OF Y]) (use horizon_nonnegative in simp)
  from eq le show ?thesis
proof eventually_elim
  fix w assume eq: "\<forall>t\<in>{0..T}. H t w = g t (Y t w)"
    and le: "\<forall>t\<in>{0..T}. norm (Y t w) \<le> ito_S2v_sup T Y w"
  show "\<forall>t\<in>{0..T}. \<bar>H t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
  proof
    fix t assume t: "t \<in> {0..T}"
    have "\<bar>H t w\<bar> \<le> K * (1 + norm (Y t w))" using bspec[OF eq t] growth[OF t] by simp
    also have "\<dots> \<le> K * (1 + ito_S2v_sup T Y w)"
      by (intro mult_left_mono add_left_mono constants_nonnegative(2) bspec[OF le t])
    finally show "\<bar>H t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)" .
  qed
qed
qed

lemma brownian_picard_md_rep_exists:
  assumes Y: "Y \<in> picard_S2v_space"
  obtains U where "brownian_picard_md_rep Y U"
proof -
  have "\<forall>c. \<exists>BP. c \<in> Basis \<longrightarrow> predictable_process M F 0 (fst BP) \<and> predictable_process M F 0 (snd BP) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. fst BP t w = b t (Y t w) \<bullet> c \<and> snd BP t w = \<sigma> t (Y t w) \<bullet> c)"
  proof
    fix c show "\<exists>BP. c \<in> Basis \<longrightarrow> predictable_process M F 0 (fst BP) \<and> predictable_process M F 0 (snd BP) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. fst BP t w = b t (Y t w) \<bullet> c \<and> snd BP t w = \<sigma> t (Y t w) \<bullet> c)"
    proof (cases "c \<in> Basis")
      case True
      obtain B P where "predictable_process M F 0 B" "predictable_process M F 0 P"
        "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w) \<bullet> c \<and> P t w = \<sigma> t (Y t w) \<bullet> c"
        by (rule brownian_picard_md_coefficient[OF Y True]) blast
      then show ?thesis by (intro exI[of _ "(B, P)"]) simp
    qed simp
  qed
  from choice[OF this] obtain BP where BPall: "\<forall>c. c \<in> Basis \<longrightarrow> predictable_process M F 0 (fst (BP c)) \<and>
      predictable_process M F 0 (snd (BP c)) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. fst (BP c) t w = b t (Y t w) \<bullet> c \<and> snd (BP c) t w = \<sigma> t (Y t w) \<bullet> c)"
    by blast
  note BP = BPall[rule_format, THEN conjunct1] BPall[rule_format, THEN conjunct2, THEN conjunct1]
    BPall[rule_format, THEN conjunct2, THEN conjunct2]
  define B where "B c = fst (BP c)" for c
  define P where "P c = snd (BP c)" for c
  have i: "integrable M (\<lambda>w. (K * (1 + ito_S2v_sup T Y w))^2)"
    using brownian_picard_md_growth_dominator[OF Y] by (simp add: ito_L2_space_iff)
  have "\<forall>c. \<exists>J. c \<in> Basis \<longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) J"
  proof
    fix c show "\<exists>J. c \<in> Basis \<longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) J"
    proof (cases "c \<in> Basis")
      case c: True
      have Pe: "AE w in M. \<forall>t\<in>{0..T}. P c t w = \<sigma> t (Y t w) \<bullet> c"
        using BP(3)[OF c] unfolding P_def by eventually_elim auto
      have L2: "case_prod (P c) \<in> ito_L2_space energy.bracket_energy"
        by (rule brownian_predictable_L2_bound(1)[OF BP(2)[OF c, folded P_def] i
              brownian_picard_md_input_bound[OF Y Pe coordinate_growth(2)[OF _ c]]])
      obtain J where "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) J"
        by (rule energy.ito_sde_integral_witness_exists[where \<sigma>="\<lambda>s x. \<sigma> s x \<bullet> c" and Y=Y,
              OF BP(2)[OF c, folded P_def] Pe L2])
      then show ?thesis by blast
    qed simp
  qed
  from choice[OF this] obtain J where Jall: "\<forall>c. c \<in> Basis \<longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    by blast
  note J = Jall[rule_format]
  show thesis
  proof (rule that[of "\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. (ito_drift_prefix T (B c) t w + J c t w) *\<^sub>R c)"],
      unfold brownian_picard_md_rep_def, rule exI[of _ B], rule exI[of _ P], rule exI[of _ J],
      intro conjI ballI refl)
    fix c :: 'v assume c: "c \<in> Basis"
    show "predictable_process M F 0 (B c)" using BP(1)[OF c] by (simp add: B_def)
    show "AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
      using BP(3)[OF c] unfolding B_def by eventually_elim auto
    show "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)" by (rule J[OF c])
  qed
qed

lemma brownian_picard_md_repE:
  assumes "brownian_picard_md_rep Y U"
  obtains B P J where "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. (ito_drift_prefix T (B c) t w + J c t w) *\<^sub>R c))"
    "\<And>c t w. c \<in> Basis \<Longrightarrow> U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + J c t w"
proof -
  obtain B P J where h: "\<forall>c\<in>Basis. predictable_process M F 0 (B c) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c) \<and>
        ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and U: "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. (ito_drift_prefix T (B c) t w + J c t w) *\<^sub>R c))"
    using assms unfolding brownian_picard_md_rep_def by blast
  show thesis
  proof (rule that[of B P J])
    show "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)" using h by blast
    show "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c" using h by blast
    show "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
      using h by blast
    show "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. (ito_drift_prefix T (B c) t w + J c t w) *\<^sub>R c))" by (rule U)
    show "U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + J c t w" if "c \<in> Basis" for c t w
      using that by (simp add: U inner_add_left inner_Basis_sum_scaleR)
  qed
qed

lemma brownian_picard_md_bound_coordinate:
  assumes Y: "Y \<in> picard_S2v_space" and c: "c \<in> Basis"
    and B: "predictable_process M F 0 B" "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Y t w) \<bullet> c"
  shows "AE w in M. \<forall>t\<in>{0..T}. \<bar>B t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
    and "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B s w)"
proof -
  show bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
    by (rule brownian_picard_md_input_bound[OF Y B(2) coordinate_growth(1)[OF _ c]])
  from ito_predictable_drift_prefix[OF horizon_nonnegative B(1) bd]
  show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B s w)" by eventually_elim blast
qed

lemma ito_S2_add:
  assumes T: "0 \<le> T" and Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "(\<lambda>t w. Y t w + Z t w) \<in> ito_S2_space T"
proof -
  have "(\<lambda>t w. 0 - Z t w) \<in> ito_S2_space T" by (rule ito_S2_diff[OF T ito_S2_zero Z])
  from ito_S2_diff[OF T Y this] show ?thesis by simp
qed

lemma brownian_picard_md_rep_S2:
  assumes Y: "Y \<in> picard_S2v_space" and U: "brownian_picard_md_rep Y U"
  shows "U \<in> picard_S2v_space"
proof -
  obtain B P J where B: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    and J: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and Uc: "\<And>c t w. c \<in> Basis \<Longrightarrow> U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + J c t w"
    by (rule brownian_picard_md_repE[OF U]) blast
  show ?thesis
  proof (rule ito_S2v_spaceI)
    fix c :: 'v assume c: "c \<in> Basis"
    note Jd = energy.ito_sde_integral_witnessD[OF J[OF c]]
    interpret Jc: progressive_process M F 0 "J c" by (rule Jd(5))
    have ja: "adapted F (J c) borel" using Jc.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J c t w)"
      using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
    have j2: "J c \<in> filtered_probability_space.ito_S2_space M F T"
      by (rule energy.ito_integral_process_S2(1)[OF Jd(2) ja Jd(4) Jd(7) jc])
    have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B c t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
      by (rule brownian_picard_md_bound_coordinate(1)[OF Y c B(1)[OF c] B(2)[OF c]])
    have i: "integrable M (\<lambda>w. (K * (1 + ito_S2v_sup T Y w))^2)"
      using brownian_picard_md_growth_dominator[OF Y] by (simp add: ito_L2_space_iff)
    have L2: "case_prod (B c) \<in> ito_L2_space energy.bracket_energy"
      by (rule brownian_predictable_L2_bound(1)[OF B(1)[OF c] i bd])
    have d2: "ito_drift_prefix T (B c) \<in> filtered_probability_space.ito_S2_space M F T"
      by (rule brownian_predictable_drift_moment(1)[OF B(1)[OF c] L2 bd])
    have x2: "(\<lambda>_ w. \<xi> w \<bullet> c) \<in> filtered_probability_space.ito_S2_space M F T"
      by (rule ito_S2_const)
        (use initial_measurable ito_L2_space_inner_Basis[OF measurable_F_imp_M[OF initial_measurable] initial_L2 c]
          in measurable)
    have "(\<lambda>t w. \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + J c t w) \<in> filtered_probability_space.ito_S2_space M F T"
      by (intro ito_S2_add[OF horizon_nonnegative] x2 d2 j2)
    then show "(\<lambda>t w. U t w \<bullet> c) \<in> filtered_probability_space.ito_S2_space M F T"
      by (simp add: Uc[OF c])
  qed
qed


lemma brownian_picard_md_rep_equation:
  assumes Y: "Y \<in> picard_S2v_space" and U: "brownian_picard_md_rep Y U"
  obtains P J where "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
proof -
  obtain B P J where B: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    and J: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and Ueq: "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. (ito_drift_prefix T (B c) t w + J c t w) *\<^sub>R c))"
    by (rule brownian_picard_md_repE[OF U]) blast
  have ae: "AE w in M. \<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and>
      (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
  proof (rule AE_finite_allI[OF finite_Basis])
    fix c :: 'v assume c: "c \<in> Basis"
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and> (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
      using brownian_picard_md_bound_coordinate(2)[OF Y c B(1)[OF c] B(2)[OF c]] B(2)[OF c]
      by eventually_elim auto
  qed
  have coord: "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w) \<bullet> c) \<and>
      (LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) = ito_drift_prefix T (B c) t w"
    if h: "\<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and> (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
      and c: "c \<in> Basis" and t: "t \<in> {0..T}" for w c t
  proof
    have bi: "set_integrable lborel {0<..t} (\<lambda>s. B c s w)"
      by (rule set_integrable_subset[of _ "{0<..T}"]) (use h c t in auto)
    have e: "\<And>s. s \<in> {0<..t} \<Longrightarrow> b s (Y s w) \<bullet> c = B c s w" using h c t by auto
    show "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w) \<bullet> c)"
      using bi set_integrable_cong[of lborel lborel "{0<..t}" "{0<..t}" "\<lambda>s. b s (Y s w) \<bullet> c" "\<lambda>s. B c s w"] e
      by simp
    have "(LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) = (LINT s:{0<..t}|lborel. B c s w)"
      by (rule set_lebesgue_integral_cong) (use e in auto)
    then show "(LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) = ito_drift_prefix T (B c) t w"
      using t by (simp add: ito_drift_prefix_def min.absorb1)
  qed
  show thesis
  proof (rule that[OF J])
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
      using ae by eventually_elim
        (rule set_integrable_Basis_coordinates, use coord horizon_nonnegative in auto)
    show "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
      using ae
    proof eventually_elim
      fix w assume h: "\<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and> (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
      show "\<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
      proof
        fix t assume t: "t \<in> {0..T}"
        have i: "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w))"
          by (rule set_integrable_Basis_coordinates) (use coord[OF h _ t] in blast)
        have "(LINT s:{0<..t}|lborel. b s (Y s w)) = (\<Sum>c\<in>Basis. ((LINT s:{0<..t}|lborel. b s (Y s w)) \<bullet> c) *\<^sub>R c)"
          by (rule euclidean_representation[symmetric])
        also have "\<dots> = (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c)"
          by (intro sum.cong refl) (simp add: set_integral_inner_Basis[OF i] coord[OF h _ t])
        finally show "U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
          by (simp add: Ueq scaleR_add_left sum.distrib add.assoc)
      qed
    qed
  qed
qed

lemma brownian_picard_md_rep_compare:
  assumes P: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and Q: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Z (Q c) (I c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
    and U: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
    and V: "AE w in M. \<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + (\<Sum>c\<in>Basis. I c t w *\<^sub>R c)"
  shows "AE w in M. \<forall>t\<in>{0..T}. U t w = V t w"
proof -
  have j: "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J c t w = I c t w"
  proof (rule AE_finite_allI[OF finite_Basis])
    fix c :: 'v assume c: "c \<in> Basis"
    show "AE w in M. \<forall>t\<in>{0..T}. J c t w = I c t w"
      by (rule energy.ito_sde_integral_witness_unique[OF P[OF c] Q[OF c]]) (use eq in \<open>eventually_elim, simp\<close>)
  qed
  from eq U V j show ?thesis
  proof eventually_elim
    fix w assume eq: "\<forall>t\<in>{0..T}. Y t w = Z t w"
      and U: "\<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
      and V: "\<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + (\<Sum>c\<in>Basis. I c t w *\<^sub>R c)"
      and j: "\<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J c t w = I c t w"
    show "\<forall>t\<in>{0..T}. U t w = V t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "(LINT s:{0<..t}|lborel. b s (Y s w)) = (LINT s:{0<..t}|lborel. b s (Z s w))"
        by (rule set_lebesgue_integral_cong) (use eq t in auto)
      moreover have "(\<Sum>c\<in>Basis. J c t w *\<^sub>R c) = (\<Sum>c\<in>Basis. I c t w *\<^sub>R c)"
        using j t by (intro sum.cong) auto
      ultimately show "U t w = V t w" using bspec[OF U t] bspec[OF V t] by simp
    qed
  qed
qed

lemma brownian_picard_md_fixed_iff:
  assumes Y: "Y \<in> picard_S2v_space" and U: "brownian_picard_md_rep Y U"
  shows "(AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w) \<longleftrightarrow>
    ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
proof -
  obtain P J where J: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and Ueq: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
    by (rule brownian_picard_md_rep_equation[OF Y U]) blast
  show ?thesis unfolding ito_strong_solution_md_on_single
  proof
    assume eq: "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
    show "ito_horizon M F X (\<lambda>t _. t) T \<and> \<xi> \<in> borel_measurable (F 0) \<and>
      adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
      (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
      (\<exists>P J. (\<forall>c\<in>Basis. ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)))"
    proof -
      have "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
        using eq Ueq by eventually_elim auto
      then show ?thesis
        using energy.ito_horizon_axioms initial_measurable ito_S2v_adapted[OF Y] ito_S2v_continuous[OF Y] drift J
        by blast
    qed
  next
    assume "ito_horizon M F X (\<lambda>t _. t) T \<and> \<xi> \<in> borel_measurable (F 0) \<and>
      adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
      (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
      (\<exists>P J. (\<forall>c\<in>Basis. ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)))"
    then obtain Q I where I: "\<forall>c\<in>Basis. ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (Q c) (I c)"
      and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. I c t w *\<^sub>R c)"
      by blast
    show "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
      by (rule brownian_picard_md_rep_compare[OF J _ _ Ueq Yeq]) (use I in auto)
  qed
qed

text \<open>Energy estimate for a family of integrands whose squared Euclidean norm is
  dominated by @{term "L * norm (G t w)"} for a process @{term G} in the vector S2 space.\<close>

lemma brownian_md_energy_estimate:
  fixes G :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H :: "'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes G: "G \<in> picard_S2v_space" and u: "u \<in> {0..T}"
    and H: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (H c)"
    and bd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2"
  shows "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    and "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
    and "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
proof -
  have bh: "brownian_horizon W F T"
    by (intro brownian_horizon.intro relative_brownian_motion_axioms brownian_horizon_axioms.intro horizon_nonnegative)
  note r = brownian_horizon.brownian_sq_energy_estimate[OF bh G u constants_nonnegative(1) H bd]
  show "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    by (rule r(1))
  show "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
    by (rule r(2))
  show "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
    by (rule r(3))
qed

lemma brownian_md_lipschitz_estimates:
  fixes g :: "real \<Rightarrow> 'v \<Rightarrow> 'v" and H :: "'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Y: "Y \<in> picard_S2v_space" and Z: "Z \<in> picard_S2v_space" and u: "u \<in> {0..T}"
    and H: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (H c)"
    and eq: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. H c t w = g t (Y t w) \<bullet> c - g t (Z t w) \<bullet> c"
    and lip: "\<And>t x y. t \<in> {0..T} \<Longrightarrow> norm (g t x - g t y) \<le> L * norm (x - y)"
  shows "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    and "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u (\<lambda>t w. Y t w - Z t w) w"
    and "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))"
proof -
  note g2 = ito_S2v_diff[OF horizon_nonnegative Y Z]
  have eqall: "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. H c t w = g t (Y t w) \<bullet> c - g t (Z t w) \<bullet> c"
    by (rule AE_finite_allI[OF finite_Basis]) (rule eq)
  have bd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (Y t w - Z t w))^2"
    using eqall
  proof eventually_elim
    fix w assume e: "\<forall>c\<in>Basis. \<forall>t\<in>{0..T}. H c t w = g t (Y t w) \<bullet> c - g t (Z t w) \<bullet> c"
    show "\<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (Y t w - Z t w))^2"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "(\<Sum>c\<in>Basis. (H c t w)^2) = (norm (g t (Y t w) - g t (Z t w)))^2"
        unfolding norm_sq_Basis using e t by (intro sum.cong refl) (auto simp: inner_diff_left)
      also have "\<dots> \<le> (L * norm (Y t w - Z t w))^2" by (rule power_mono[OF lip[OF t] norm_ge_zero])
      finally show "(\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (Y t w - Z t w))^2" .
    qed
  qed
  note r = brownian_md_energy_estimate[OF g2 u H bd]
  show "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    by (rule r(1))
  show "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u (\<lambda>t w. Y t w - Z t w) w"
    by (rule r(2))
  show "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))"
    by (rule r(3))
qed


lemma brownian_picard_md_diff_prefix_volterra:
  assumes Y: "Y \<in> picard_S2v_space" and Z: "Z \<in> picard_S2v_space"
    and U: "brownian_picard_md_rep Y U" and V: "brownian_picard_md_rep Z V" and u: "u \<in> {0..T}"
  shows "ito_S2v_moment M u (\<lambda>t w. U t w - V t w) \<le>
    2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))"
proof -
  have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  interpret u: brownian_horizon W F u
    by (rule brownian_horizon.intro[OF brownian_horizon.axioms(1)[OF brownian_horizon_axioms]])
      (rule brownian_horizon_axioms.intro[OF u0])
  obtain B P J where B: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    and J: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and Uc: "\<And>c t w. c \<in> Basis \<Longrightarrow> U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + J c t w"
    by (rule brownian_picard_md_repE[OF U]) blast
  obtain E Q I where E: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (E c)"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. E c t w = b t (Z t w) \<bullet> c"
    and I: "\<And>c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Z (Q c) (I c)"
    and Vc: "\<And>c t w. c \<in> Basis \<Longrightarrow> V t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (E c) t w + I c t w"
    by (rule brownian_picard_md_repE[OF V]) blast
  let ?H = "\<lambda>c t w. B c t w - E c t w"
  let ?P = "\<lambda>c t w. P c t w - Q c t w"
  let ?BE = "ito_horizon.bracket_energy M F (\<lambda>t _. t) u"
  let ?I = "LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w)"
  have Hp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (?H c)"
    by (rule predictable_process.diff_predictable[OF B(1) E(1)])
  have He: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. ?H c t w = b t (Y t w) \<bullet> c - b t (Z t w) \<bullet> c"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    show "AE w in M. \<forall>t\<in>{0..T}. ?H c t w = b t (Y t w) \<bullet> c - b t (Z t w) \<bullet> c"
      using B(2)[OF c] E(2)[OF c] by eventually_elim auto
  qed
  have Pp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (?P c)"
    by (rule predictable_process.diff_predictable) (use J I in \<open>auto simp: ito_sde_integral_witness_def\<close>)
  have Pe: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. ?P c t w = \<sigma> t (Y t w) \<bullet> c - \<sigma> t (Z t w) \<bullet> c"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    show "AE w in M. \<forall>t\<in>{0..T}. ?P c t w = \<sigma> t (Y t w) \<bullet> c - \<sigma> t (Z t w) \<bullet> c"
      using energy.ito_sde_integral_witnessD(1)[OF J[OF c]] energy.ito_sde_integral_witnessD(1)[OF I[OF c]]
      by eventually_elim auto
  qed
  note hb0 = brownian_md_lipschitz_estimates[where H="?H" and g=b, OF Y Z u Hp He state_lipschitz(1)]
  note pb0 = brownian_md_lipschitz_estimates[where H="?P" and g=\<sigma>, OF Y Z u Pp Pe state_lipschitz(2)]
  have hb: "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (?H c) \<in> ito_L2_space ?BE"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>?H c t w\<bar> \<le> L * ito_S2v_sup u (\<lambda>t w. Y t w - Z t w) w"
    "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (?H c) z)^2 \<partial>?BE) \<le> L^2 * ?I"
    by (rule hb0; simp)+
  have pb: "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (?P c) z)^2 \<partial>?BE) \<le> L^2 * ?I"
    by (rule pb0; simp)+
  have U2: "U \<in> picard_S2v_space" by (rule brownian_picard_md_rep_S2[OF Y U])
  have V2: "V \<in> picard_S2v_space" by (rule brownian_picard_md_rep_S2[OF Z V])
  have each: "ito_S2_moment M u (\<lambda>t w. (U t w - V t w) \<bullet> c) \<le>
      2 * (u * (\<integral>z. (case_prod (?H c) z)^2 \<partial>?BE) + 4 * (\<integral>z. (case_prod (?P c) z)^2 \<partial>?BE))"
    if c: "c \<in> Basis" for c
  proof -
    note Jd = energy.ito_sde_integral_witnessD[OF J[OF c]] and Id = energy.ito_sde_integral_witnessD[OF I[OF c]]
    let ?D = "ito_drift_prefix u (?H c)"
    let ?S = "\<lambda>t w. J c t w - I c t w"
    let ?R = "\<lambda>t w. (U t w - V t w) \<bullet> c"
    note d = u.brownian_predictable_drift_moment[OF Hp[OF c] hb(1)[OF c] hb(2)[OF c]]
    have dB: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B c s w)"
      by (rule brownian_picard_md_bound_coordinate(2)[OF Y c B(1)[OF c] B(2)[OF c]])
    have dE: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. E c s w)"
      by (rule brownian_picard_md_bound_coordinate(2)[OF Z c E(1)[OF c] E(2)[OF c]])
    have s2: "?S \<in> filtered_probability_space.ito_S2_space M F u"
      and se: "(\<integral>w. (ito_S2_sup u ?S w)^2 \<partial>M) \<le> 4 * (\<integral>z. ((case_prod (P c) - case_prod (Q c)) z)^2 \<partial>?BE)"
    proof -
      interpret Jc: progressive_process M F 0 "J c" by (rule Jd(5))
      interpret Ic: progressive_process M F 0 "I c" by (rule Id(5))
      have a: "adapted F (J c) borel" "adapted F (I c) borel"
        using Jc.adapted_process_axioms Ic.adapted_process_axioms by (simp_all add: adapted_iff_afp_adapted_process)
      have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J c t w)"
        using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
      have ic: "AE w in M. continuous_on {0..T} (\<lambda>t. I c t w)"
        using Id(6) by eventually_elim (auto intro: continuous_on_subset)
      note bound = energy.ito_integral_process_S2_diff_prefix[OF Jd(2) Id(2) a jc ic Jd(7) Id(7) u]
      show "?S \<in> filtered_probability_space.ito_S2_space M F u" by (rule bound(1))
      show "(\<integral>w. (ito_S2_sup u ?S w)^2 \<partial>M) \<le> 4 * (\<integral>z. ((case_prod (P c) - case_prod (Q c)) z)^2 \<partial>?BE)"
        by (rule bound(2))
    qed
    have bd: "AE w in M. (ito_S2_sup u ?R w)^2 \<le> 2 * ((ito_S2_sup u ?D w)^2 + (ito_S2_sup u ?S w)^2)"
      using dB dE ito_S2_spaceD(2)[OF d(1)] ito_S2_spaceD(2)[OF s2]
    proof eventually_elim
      fix w assume dB: "set_integrable lborel {0<..T} (\<lambda>s. B c s w)"
        and dE: "set_integrable lborel {0<..T} (\<lambda>s. E c s w)"
        and dc: "continuous_on {0..u} (\<lambda>t. ?D t w)"
        and sc: "continuous_on {0..u} (\<lambda>t. ?S t w)"
      let ?d = "ito_S2_sup u ?D w"
      let ?s = "ito_S2_sup u ?S w"
      have "ito_S2_sup u ?R w \<le> ?d + ?s"
      proof (rule ito_S2_sup_le[OF u0 add_nonneg_nonneg[OF ito_S2_sup_nonneg ito_S2_sup_nonneg]])
        fix t assume t: "t \<in> {0..u}"
        have tu: "t \<le> u" using t by simp
        have tT: "t \<le> T" using subsetD[OF sub t] by simp
        have bi: "set_integrable lborel {0<..t} (\<lambda>s. B c s w)" and ei: "set_integrable lborel {0<..t} (\<lambda>s. E c s w)"
          by (rule set_integrable_subset[OF dB], use tT in auto, rule set_integrable_subset[OF dE], use tT in auto)
        have eq: "?R t w = ?D t w + ?S t w"
          unfolding inner_diff_left Uc[OF c] Vc[OF c] ito_drift_prefix_def min.absorb1[OF tu] min.absorb1[OF tT]
            set_integral_diff(2)[OF bi ei]
          by (simp add: algebra_simps)
        show "\<bar>?R t w\<bar> \<le> ?d + ?s" unfolding eq
          by (rule order_trans[OF abs_triangle_ineq add_mono[OF ito_S2_value_le[where Y="?D" and w=w, OF u0 dc t]
                ito_S2_value_le[where Y="?S" and w=w, OF u0 sc t]]])
      qed
      then have "(ito_S2_sup u ?R w)^2 \<le> (?d + ?s)^2" by (rule power_mono[OF _ ito_S2_sup_nonneg])
      also have "\<dots> \<le> 2 * (?d^2 + ?s^2)"
        using zero_le_power2[of "?d - ?s"] by (simp add: power2_eq_square algebra_simps; linarith)
      finally show "(ito_S2_sup u ?R w)^2 \<le> 2 * (?d^2 + ?s^2)" .
    qed
    have r2: "?R \<in> filtered_probability_space.ito_S2_space M F u"
      by (rule ito_S2v_spaceD[OF ito_S2v_space_prefix[OF u ito_S2v_diff[OF horizon_nonnegative U2 V2]] c])
    have iR: "integrable M (\<lambda>w. (ito_S2_sup u ?R w)^2)"
      and iD: "integrable M (\<lambda>w. (ito_S2_sup u ?D w)^2)"
      and iS: "integrable M (\<lambda>w. (ito_S2_sup u ?S w)^2)"
      using ito_S2_spaceD(3)[OF r2] ito_S2_spaceD(3)[OF d(1)] ito_S2_spaceD(3)[OF s2] by (simp_all add: ito_L2_space_iff)
    have "ito_S2_moment M u ?R \<le> (\<integral>w. 2 * ((ito_S2_sup u ?D w)^2 + (ito_S2_sup u ?S w)^2) \<partial>M)"
      unfolding ito_S2_moment_def by (rule integral_mono_AE[OF iR _ bd]) (use iD iS in simp)
    also have "\<dots> = 2 * (ito_S2_moment M u ?D + ito_S2_moment M u ?S)"
      unfolding ito_S2_moment_def by (simp only: Bochner_Integration.integral_mult_right_zero Bochner_Integration.integral_add[OF iD iS])
    also have "\<dots> \<le> 2 * (u * (\<integral>z. (case_prod (?H c) z)^2 \<partial>?BE) + 4 * (\<integral>z. (case_prod (?P c) z)^2 \<partial>?BE))"
      using d(2) se unfolding ito_S2_moment_def by (simp add: case_prod_unfold minus_fun_def)
    finally show ?thesis .
  qed
  have "ito_S2v_moment M u (\<lambda>t w. U t w - V t w) \<le>
      (\<Sum>c\<in>Basis. 2 * (u * (\<integral>z. (case_prod (?H c) z)^2 \<partial>?BE) + 4 * (\<integral>z. (case_prod (?P c) z)^2 \<partial>?BE)))"
    unfolding ito_S2v_moment_def by (rule sum_mono[OF each])
  also have "\<dots> = (\<Sum>c\<in>Basis. 2 * u * (\<integral>z. (case_prod (?H c) z)^2 \<partial>?BE)) +
      (\<Sum>c\<in>Basis. 8 * (\<integral>z. (case_prod (?P c) z)^2 \<partial>?BE))"
    by (simp add: sum.distrib[symmetric] algebra_simps)
  also have "\<dots> = 2 * u * (\<Sum>c\<in>Basis. \<integral>z. (case_prod (?H c) z)^2 \<partial>?BE) + 8 * (\<Sum>c\<in>Basis. \<integral>z. (case_prod (?P c) z)^2 \<partial>?BE)"
    by (simp only: sum_distrib_left)
  also have "\<dots> \<le> 2 * u * (L^2 * ?I) + 8 * (L^2 * ?I)"
    by (intro add_mono mult_left_mono hb(3) pb) (use u0 in auto)
  also have "\<dots> = 2 * L^2 * (u + 4) * ?I" by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma brownian_picard_md_diff_prefix_sup:
  assumes Y: "Y \<in> picard_S2v_space" and Z: "Z \<in> picard_S2v_space"
    and U: "brownian_picard_md_rep Y U" and V: "brownian_picard_md_rep Z V"
  shows "ito_S2v_moment M T (\<lambda>t w. U t w - V t w) \<le>
    2 * L^2 * T * (T + 4) * ito_S2v_moment M T (\<lambda>t w. Y t w - Z t w)"
proof -
  let ?m = "\<lambda>s. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w)"
  note g2 = ito_S2v_diff[OF horizon_nonnegative Y Z]
  have T: "T \<in> {0..T}" using horizon_nonnegative by simp
  interpret R: finite_measure "restrict_space lborel {0..T}"
    by (rule finite_measureI) (simp add: space_restrict_space emeasure_restrict_space horizon_nonnegative)
  have c: "set_integrable lborel {0..T} (\<lambda>_. ?m T)"
    by (simp add: set_integrable_eq R.integrable_const)
  have "(LINT s:{0..T}|lborel. ?m s) \<le> (LINT s:{0..T}|lborel. ?m T)"
  proof (rule set_integral_mono[OF ito_S2v_moment_integrable[OF g2 T] c])
    fix s assume "s \<in> {0..T}"
    then show "?m s \<le> ?m T" by (intro ito_S2v_moment_mono[OF g2 _ T]) auto
  qed
  then have le: "(LINT s:{0..T}|lborel. ?m s) \<le> T * ?m T"
    by (simp add: set_integral_const horizon_nonnegative mult.commute)
  have k: "0 \<le> 2 * L^2 * (T + 4)" using horizon_nonnegative by (intro mult_nonneg_nonneg) auto
  from order_trans[OF brownian_picard_md_diff_prefix_volterra[OF Y Z U V T] mult_left_mono[OF le k]]
  show ?thesis by (simp add: algebra_simps)
qed


subsection \<open>Existence and uniqueness on a finite horizon\<close>

definition brownian_picard_md_step where
  "brownian_picard_md_step Y = (SOME U. brownian_picard_md_rep Y U)"

lemma brownian_picard_md_step:
  assumes Y: "Y \<in> picard_S2v_space"
  shows "brownian_picard_md_rep Y (brownian_picard_md_step Y)"
    "brownian_picard_md_step Y \<in> picard_S2v_space"
proof -
  obtain U where "brownian_picard_md_rep Y U" by (rule brownian_picard_md_rep_exists[OF Y])
  then show r: "brownian_picard_md_rep Y (brownian_picard_md_step Y)"
    unfolding brownian_picard_md_step_def by (rule someI[where P="brownian_picard_md_rep Y"])
  show "brownian_picard_md_step Y \<in> picard_S2v_space" by (rule brownian_picard_md_rep_S2[OF Y r])
qed

definition brownian_picard_md_iterate where
  "brownian_picard_md_iterate n = (brownian_picard_md_step ^^ n) (\<lambda>_. \<xi>)"

lemma brownian_picard_md_iterate_S2: "brownian_picard_md_iterate n \<in> picard_S2v_space"
proof (induction n)
  case 0
  show ?case unfolding brownian_picard_md_iterate_def
    using ito_S2v_const[OF initial_measurable initial_L2] by simp
next
  case (Suc n)
  then show ?case unfolding brownian_picard_md_iterate_def by (simp add: brownian_picard_md_step(2))
qed

lemma brownian_picard_md_iterate_rep:
  "brownian_picard_md_rep (brownian_picard_md_iterate n) (brownian_picard_md_iterate (Suc n))"
  using brownian_picard_md_step(1)[OF brownian_picard_md_iterate_S2[of n]]
  by (simp add: brownian_picard_md_iterate_def)

lemma brownian_strong_solution_md_on_S2_exists:
  obtains Y where "Y \<in> picard_S2v_space"
    "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
proof -
  let ?Y = "brownian_picard_md_iterate"
  let ?C = "2 * L^2 * (T + 4)"
  let ?f = "\<lambda>n u. ito_S2v_moment M u (\<lambda>t w. ?Y (Suc n) t w - ?Y n t w)"
  note S = brownian_picard_md_iterate_S2 and rep = brownian_picard_md_iterate_rep
  note T0 = horizon_nonnegative
  have T: "T \<in> {0..T}" using T0 by simp
  have C: "0 \<le> ?C" using T0 by (intro mult_nonneg_nonneg) auto
  have diffS: "(\<lambda>t w. ?Y (Suc n) t w - ?Y n t w) \<in> picard_S2v_space" for n
    by (rule ito_S2v_diff[OF T0 S S])
  have vol: "?f n u \<le> ?f 0 T * (?C * u)^n / fact n" if u: "u \<in> {0..T}" for n u
  proof (rule ito_volterra_iterate[where f="?f", OF C _ _ _ u])
    show "set_integrable lborel {0..u} (?f n)" if "u \<in> {0..T}" for n u
      by (rule ito_S2v_moment_integrable[OF diffS that])
    show "?f 0 u \<le> ?f 0 T" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_mono[OF diffS that T]) (use that in simp)
    fix n u assume u: "u \<in> {0..T}"
    have nn: "0 \<le> (LINT s:{0..u}|lborel. ?f n s)"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: indicator_def)
    have "?f (Suc n) u \<le> 2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ?f n s)"
      by (rule brownian_picard_md_diff_prefix_volterra[OF S S rep rep u])
    also have "\<dots> \<le> ?C * (LINT s:{0..u}|lborel. ?f n s)"
      by (intro mult_right_mono[OF _ nn] mult_left_mono) (use u in auto)
    finally show "?f (Suc n) u \<le> ?C * (LINT s:{0..u}|lborel. ?f n s)" .
  qed
  have summ: "summable (\<lambda>n. sqrt (?f n T))"
  proof (rule summable_comparison_test'[OF summable_sqrt_exp_series[of "?C * T" "?f 0 T"]])
    show "0 \<le> ?C * T" using C T0 by simp
    show "0 \<le> ?f 0 T" by simp
    fix n :: nat
    show "norm (sqrt (?f n T)) \<le> sqrt (?f 0 T * (?C * T)^n / fact n)"
      using vol[OF T, of n] by (simp add: real_sqrt_le_mono)
  qed
  obtain Z where Z: "Z \<in> picard_S2v_space" and lim: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)) \<longlonglongrightarrow> 0"
    by (rule ito_S2v_summable_limit[OF T0 S summ]) blast
  obtain U where U: "brownian_picard_md_rep Z U" by (rule brownian_picard_md_rep_exists[OF Z])
  note U2 = brownian_picard_md_rep_S2[OF Z U]
  let ?k = "2 * L^2 * T * (T + 4)"
  have limU: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - U t w)) \<longlonglongrightarrow> 0"
  proof (rule tendsto_sandwich[where f="\<lambda>_. 0" and h="\<lambda>n. ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"])
    show "\<forall>\<^sub>F n in sequentially. 0 \<le> ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - U t w)" by simp
    show "\<forall>\<^sub>F n in sequentially. ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - U t w) \<le>
        ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"
    proof (rule always_eventually, rule allI)
      fix n
      have "ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - U t w) = ito_S2v_moment M T (\<lambda>t w. U t w - ?Y (Suc n) t w)"
        by (rule ito_S2v_moment_diff_commute)
      also have "\<dots> \<le> ?k * ito_S2v_moment M T (\<lambda>t w. Z t w - ?Y n t w)"
        by (rule brownian_picard_md_diff_prefix_sup[OF Z S U rep])
      also have "\<dots> = ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"
        by (simp only: ito_S2v_moment_diff_commute)
      finally show "ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - U t w) \<le> ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)" .
    qed
    show "(\<lambda>_. 0) \<longlonglongrightarrow> (0::real)" by simp
    show "(\<lambda>n. ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)) \<longlonglongrightarrow> 0"
      using tendsto_mult_right_zero[OF lim, of ?k] by simp
  qed
  have limZ: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - Z t w)) \<longlonglongrightarrow> 0"
    using LIMSEQ_Suc[OF lim] by simp
  have fixed: "AE w in M. \<forall>t\<in>{0..T}. U t w = Z t w"
    by (rule ito_S2v_limit_unique[OF T0 S U2 Z limU limZ])
  show thesis by (rule that[OF Z brownian_picard_md_fixed_iff[OF Z U, THEN iffD1, OF fixed]])
qed

lemma brownian_strong_solution_md_on_S2_unique:
  assumes Y: "Y \<in> picard_S2v_space" "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
    and Z: "Z \<in> picard_S2v_space" "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  note T0 = horizon_nonnegative
  have T: "T \<in> {0..T}" using T0 by simp
  obtain U where U: "brownian_picard_md_rep Y U" by (rule brownian_picard_md_rep_exists[OF Y(1)])
  obtain V where V: "brownian_picard_md_rep Z V" by (rule brownian_picard_md_rep_exists[OF Z(1)])
  have UY: "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
    using brownian_picard_md_fixed_iff[OF Y(1) U] Y(2) by blast
  have VZ: "AE w in M. \<forall>t\<in>{0..T}. V t w = Z t w"
    using brownian_picard_md_fixed_iff[OF Z(1) V] Z(2) by blast
  let ?C = "2 * L^2 * (T + 4)"
  let ?m = "\<lambda>u. ito_S2v_moment M u (\<lambda>t w. Y t w - Z t w)"
  note YZ = ito_S2v_diff[OF T0 Y(1) Z(1)]
  note UV = ito_S2v_diff[OF T0 brownian_picard_md_rep_S2[OF Y(1) U] brownian_picard_md_rep_S2[OF Z(1) V]]
  have C: "0 \<le> ?C" using T0 by (intro mult_nonneg_nonneg) auto
  have "?m T \<le> 0"
  proof (rule ito_volterra_zero[where f="?m", OF C _ _ _ T])
    show "set_integrable lborel {0..u} ?m" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_integrable[OF YZ that])
    show "?m u \<le> ?m T" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_mono[OF YZ that T]) (use that in simp)
    fix u assume u: "u \<in> {0..T}"
    have nn: "0 \<le> (LINT s:{0..u}|lborel. ?m s)"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: indicator_def)
    have "?m u = ito_S2v_moment M u (\<lambda>t w. U t w - V t w)"
      by (rule ito_S2v_moment_cong_AE[OF YZ UV u]) (use UY VZ in \<open>eventually_elim, use u in auto\<close>)
    also have "\<dots> \<le> 2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ?m s)"
      by (rule brownian_picard_md_diff_prefix_volterra[OF Y(1) Z(1) U V u])
    also have "\<dots> \<le> ?C * (LINT s:{0..u}|lborel. ?m s)"
      by (intro mult_right_mono[OF _ nn] mult_left_mono) (use u in auto)
    finally show "?m u \<le> ?C * (LINT s:{0..u}|lborel. ?m s)" .
  qed
  then have "?m T = 0" using ito_S2v_moment_nonneg[of M T] by (meson antisym)
  then show ?thesis by (rule ito_S2v_moment_zero_iff[OF T0 Y(1) Z(1)])
qed


lemma brownian_strong_solution_md_on_imp_S2:
  assumes sol: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
  shows "Y \<in> picard_S2v_space"
proof -
  obtain P J where ya: "adapted_on {0..T} F Y borel"
    and yc: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and J: "\<forall>c\<in>Basis. ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
    using sol unfolding ito_strong_solution_md_on_single by blast
  note T0 = horizon_nonnegative
  have jcont: "AE w in M. continuous_on {0..T} (\<lambda>t. J c t w)" if c: "c \<in> Basis" for c
    using energy.ito_sde_integral_witnessD(6)[OF J[rule_format, OF c]]
    by eventually_elim (auto intro: continuous_on_subset)
  have j2: "J c \<in> filtered_probability_space.ito_S2_space M F T" if c: "c \<in> Basis" for c
  proof -
    note Jd = energy.ito_sde_integral_witnessD[OF J[rule_format, OF c]]
    interpret Jc: progressive_process M F 0 "J c" by (rule Jd(5))
    have ja: "adapted F (J c) borel" using Jc.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    show ?thesis by (rule energy.ito_integral_process_S2(1)[OF Jd(2) ja Jd(4) Jd(7) jcont[OF c]])
  qed
  have jc: "AE w in M. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>t. J c t w)"
    by (rule AE_finite_allI[OF finite_Basis]) (rule jcont)
  let ?c = "\<lambda>w. 1 + norm (\<xi> w) + (\<Sum>c\<in>Basis. ito_S2_sup T (J c) w)"
  have c0: "0 \<le> ?c w" for w by (intro add_nonneg_nonneg sum_nonneg) simp_all
  have path: "AE w in M. \<forall>t\<in>{0..T}. norm (Y t w) \<le> exp (K * T) * ?c w"
    using yc jc eq drift
  proof eventually_elim
    fix w assume y: "continuous_on {0..T} (\<lambda>t. Y t w)"
      and j: "\<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>t. J c t w)"
      and e: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
      and dr: "set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    show "\<forall>t\<in>{0..T}. norm (Y t w) \<le> exp (K * T) * ?c w"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "1 + norm (Y t w) \<le> ?c w * exp (K * t)"
      proof (rule ito_prefix_gronwall[OF T0 constants_nonnegative(2) _ _ _ _ t])
        show "continuous_on {0..T} (\<lambda>s. 1 + norm (Y s w))" by (intro continuous_intros y)
        show "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>norm (b s (Y s w))\<bar> \<le> K * (1 + norm (Y s w))"
          using state_growth(1) by simp
        show "\<And>s. s \<in> {0..T} \<Longrightarrow> set_integrable lborel {0<..s} (\<lambda>u. norm (b u (Y u w)))"
          by (rule set_integrable_norm, rule set_integrable_subset[OF dr]) auto
        fix s assume s: "s \<in> {0..T}"
        let ?D = "LINT u:{0<..s}|lborel. b u (Y u w)"
        have di: "set_integrable lborel {0<..s} (\<lambda>u. b u (Y u w))"
          by (rule set_integrable_subset[OF dr]) (use s in auto)
        have y1: "norm (Y s w) \<le> norm (\<xi> w) + norm ?D + norm (\<Sum>c\<in>Basis. J c s w *\<^sub>R c)"
          unfolding bspec[OF e s] by (rule order_trans[OF norm_triangle_ineq add_right_mono[OF norm_triangle_ineq]])
        have y2: "norm ?D \<le> \<bar>LINT u:{0<..s}|lborel. norm (b u (Y u w))\<bar>"
          using set_integral_norm_bound[OF di] by simp
        have y3: "norm (\<Sum>c\<in>Basis. J c s w *\<^sub>R c) \<le> (\<Sum>c\<in>Basis. ito_S2_sup T (J c) w)"
        proof (rule order_trans[OF norm_sum sum_mono])
          fix c :: 'v assume c: "c \<in> Basis"
          show "norm (J c s w *\<^sub>R c) \<le> ito_S2_sup T (J c) w"
            using ito_S2_value_le[where Y="J c" and w=w, OF T0 bspec[OF j c] s] c by simp
        qed
        show "1 + norm (Y s w) \<le> ?c w + \<bar>LINT u:{0<..s}|lborel. norm (b u (Y u w))\<bar>"
          using y1 y2 y3 by linarith
      qed
      also have "\<dots> \<le> ?c w * exp (K * T)"
        by (intro mult_left_mono exp_le_cancel_iff[THEN iffD2] c0 mult_left_mono constants_nonnegative(2)) (use t in simp)
      finally show "norm (Y t w) \<le> exp (K * T) * ?c w" by (simp add: mult.commute)
    qed
  qed
  have one: "(\<lambda>_::'a. 1) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have xm: "\<xi> \<in> borel_measurable M" by (rule measurable_F_imp_M[OF initial_measurable])
  have xa: "(\<lambda>w. norm (\<xi> w)) \<in> ito_L2_space M"
  proof -
    have "(\<lambda>w. norm (\<xi> w)) \<in> borel_measurable M" using xm by measurable
    then show ?thesis using initial_L2 by (simp add: ito_L2_space_iff)
  qed
  have "exp (K * T) *\<^sub>R ((\<lambda>_::'a. 1) + (\<lambda>w. norm (\<xi> w)) + (\<Sum>c\<in>Basis. ito_S2_sup T (J c))) \<in> ito_L2_space M"
    by (intro spaceN_cmult spaceN_add one xa spaceN_sum ito_S2_spaceD(3)[OF j2])
  then have g: "(\<lambda>w. exp (K * T) * ?c w) \<in> ito_L2_space M"
    by (simp add: scaleR_fun_def plus_fun_def fun_sum_apply)
  show ?thesis by (rule ito_S2v_spaceI_bound[OF T0 ya yc g path])
qed

corollary brownian_strong_solution_md_on_unique:
  assumes Y: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
    and Z: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  by (rule brownian_strong_solution_md_on_S2_unique[OF brownian_strong_solution_md_on_imp_S2[OF Y] Y
        brownian_strong_solution_md_on_imp_S2[OF Z] Z])

end


subsection \<open>Brownian vector strong solutions on all nonnegative times\<close>

context relative_brownian_motion
begin

lemma brownian_picard_md_on_nonnegative:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes T: "0 \<le> T"
    and init: "\<xi> \<in> borel_measurable (F 0)" "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and constants: "0 \<le> L" "0 \<le> K"
    and borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel"
      "\<And>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (b t x - b t y) \<le> L * norm (x - y)"
      "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (\<sigma> t x - \<sigma> t y) \<le> L * norm (x - y)"
    and growth: "\<And>t x. 0 \<le> t \<Longrightarrow> norm (b t x) \<le> K * (1 + norm x)"
      "\<And>t x. 0 \<le> t \<Longrightarrow> norm (\<sigma> t x) \<le> K * (1 + norm x)"
  shows "brownian_picard_md W F T \<xi> b \<sigma> L K"
proof -
  interpret H: brownian_horizon W F T
    by (intro brownian_horizon.intro relative_brownian_motion_axioms brownian_horizon_axioms.intro T)
  show ?thesis
    by (intro brownian_picard_md.intro[OF H.brownian_horizon_axioms] brownian_picard_md_axioms.intro
        init constants borel lipschitz growth) auto
qed

lemma brownian_strong_solution_md_paste:
  fixes Y :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes sol: "\<And>n::nat. ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> b (\<lambda>_. \<sigma>) (Y n)"
    and cons: "AE w in M. \<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
  obtains U where "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) U"
    "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. U t w = Y n t w"
proof -
  let ?k = "\<lambda>t::real. SOME n::nat. t \<le> real n"
  let ?U = "\<lambda>t. Y (?k t) t"
  have cover: "t \<le> real (?k t)" for t by (rule someI_ex) (use real_arch_simple in blast)
  have ad: "adapted F ?U borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume t: "t \<in> {0..}"
    have "adapted_on {0..real (?k t)} F (Y (?k t)) borel"
      using sol[of "?k t"] unfolding ito_strong_solution_md_on_def by blast
    then show "?U t \<in> borel_measurable (F t)"
      by (rule adapted_onD) (use t cover[of t] in auto)
  qed
  have eq: "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. ?U t w = Y n t w"
    using cons
  proof eventually_elim
    fix w assume pairs: "\<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
    show "\<forall>n::nat. \<forall>t\<in>{0..real n}. ?U t w = Y n t w"
    proof (intro allI ballI)
      fix n :: nat and t assume t: "t \<in> {0..real n}"
      have k: "t \<in> {0..real (?k t)}" using t cover[of t] by auto
      show "?U t w = Y n t w"
      proof (cases "?k t \<le> n")
        case True
        from pairs[rule_format, OF True k] show ?thesis .
      next
        case False
        then have "n \<le> ?k t" by simp
        from pairs[rule_format, OF this t] show ?thesis by (rule sym)
      qed
    qed
  qed
  have "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) ?U"
    unfolding ito_strong_solution_md_iff_integer_horizons
  proof (intro allI)
    fix n :: nat
    show "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> b (\<lambda>_. \<sigma>) ?U"
    proof (rule ito_strong_solution_md_on_cong[OF sol])
      show "adapted_on {0..real n} F ?U borel"
        using ad unfolding adapted_def by (rule adapted_on_mono) auto
      show "AE w in M. \<forall>t\<in>{0..real n}. Y n t w = ?U t w"
        using eq by eventually_elim auto
    qed
  qed
  then show thesis by (rule that[OF _ eq])
qed

text \<open>
  Existence and pathwise uniqueness of global strong solutions of the vector SDE
  \<open>dY = b(t,Y) dt + \<sigma>(t,Y) dX\<close> with state space an arbitrary Euclidean space,
  globally Lipschitz coefficients with linear growth, and square-integrable
  \<open>F 0\<close>-measurable initial value.
\<close>

theorem brownian_strong_solution_md_exists:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes pic: "\<And>n::nat. brownian_picard_md W F (real n) \<xi> b \<sigma> L K"
  obtains Y where "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y"
proof -
  have "\<exists>Y. ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> b (\<lambda>_. \<sigma>) Y" for n :: nat
  proof -
    interpret n: brownian_picard_md W F "real n" \<xi> b \<sigma> L K by (rule pic)
    show ?thesis using n.brownian_strong_solution_md_on_S2_exists by blast
  qed
  then have "\<forall>n. \<exists>Y. ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> b (\<lambda>_. \<sigma>) Y" by blast
  from choice[OF this] obtain Y where
    Y: "\<And>n::nat. ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> b (\<lambda>_. \<sigma>) (Y n)"
    by blast
  have pair: "AE w in M. \<forall>t\<in>{0..real m}. Y m t w = Y n t w" if mn: "m \<le> n" for m n :: nat
  proof -
    interpret m: brownian_picard_md W F "real m" \<xi> b \<sigma> L K by (rule pic)
    have "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real m) \<xi> b (\<lambda>_. \<sigma>) (Y n)"
      by (rule ito_strong_solution_md_on_restrict[OF Y]) (use mn in auto)
    then show ?thesis by (rule m.brownian_strong_solution_md_on_unique[OF Y])
  qed
  have cons: "AE w in M. \<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
    unfolding AE_all_countable by (intro allI impI) (auto intro: pair AE_I2)
  show thesis using brownian_strong_solution_md_paste[OF Y cons] that by blast
qed

theorem brownian_strong_solution_md_unique:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes pic: "\<And>n::nat. brownian_picard_md W F (real n) \<xi> b \<sigma> L K"
    and Y: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y"
    and Z: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Z"
  shows "AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  have prefix: "AE w in M. \<forall>t\<in>{0..real n}. Y t w = Z t w" for n :: nat
  proof -
    interpret n: brownian_picard_md W F "real n" \<xi> b \<sigma> L K by (rule pic)
    show ?thesis by (rule n.brownian_strong_solution_md_on_unique[OF ito_strong_solution_mdD[OF Y]
          ito_strong_solution_mdD[OF Z]]) simp_all
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = Z t w"
    unfolding AE_all_countable by (rule allI prefix)+
  then show ?thesis
  proof eventually_elim
    fix w assume w: "\<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = Z t w"
    show "\<forall>t\<ge>0. Y t w = Z t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain n :: nat where "t \<le> real n" using real_arch_simple by blast
      then have "t \<in> {0..real n}" using t by simp
      from w[rule_format, OF this] show "Y t w = Z t w" .
    qed
  qed
qed

theorem brownian_strong_solution_md_exists_unique:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes init: "\<xi> \<in> borel_measurable (F 0)" "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and constants: "0 \<le> L" "0 \<le> K"
    and borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel"
      "\<And>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (b t x - b t y) \<le> L * norm (x - y)"
      "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (\<sigma> t x - \<sigma> t y) \<le> L * norm (x - y)"
    and growth: "\<And>t x. 0 \<le> t \<Longrightarrow> norm (b t x) \<le> K * (1 + norm x)"
      "\<And>t x. 0 \<le> t \<Longrightarrow> norm (\<sigma> t x) \<le> K * (1 + norm x)"
  shows "\<exists>Y. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y"
    and "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y \<Longrightarrow>
      ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Z \<Longrightarrow>
      AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  have pic: "brownian_picard_md W F (real n) \<xi> b \<sigma> L K" for n :: nat
    by (rule brownian_picard_md_on_nonnegative[OF _ init constants borel lipschitz growth]) simp_all
  show "\<exists>Y. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y"
    by (rule brownian_strong_solution_md_exists[OF pic]) blast
  show "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y \<Longrightarrow>
      ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Z \<Longrightarrow>
      AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
    by (rule brownian_strong_solution_md_unique[OF pic])
qed


theorem brownian_strong_solution_md_vec_integral:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes Y: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> b (\<lambda>_. \<sigma>) Y"
    and constants: "0 \<le> L"
    and borel: "\<And>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (\<sigma> t x - \<sigma> t y) \<le> L * norm (x - y)"
  obtains H J where "ito_vec_integrable M F (\<lambda>_::unit. \<lambda>t _. t) H"
    "ito_vec_integral_rep M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) H J"
    "AE w in M. \<forall>t\<ge>0. H () t w = \<sigma> t (Y t w)"
    "AE w in M. \<forall>t\<ge>0. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
proof -
  have joint: "(\<lambda>(t, x). if t \<in> {0..} then \<sigma> t x else 0) \<in> borel_measurable borel"
    by (rule ito_coefficient_joint_borel_on_vec[OF borel _ constants]) (use lipschitz in auto)
  obtain H J where "ito_vec_integrable M F (\<lambda>_::unit. \<lambda>t _. t) H"
    "ito_vec_integral_rep M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) H J"
    "AE w in M. \<forall>t\<ge>0. \<forall>i. H i t w = \<sigma> t (Y t w)"
    "AE w in M. \<forall>t\<ge>0. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    by (rule ito_strong_solution_md_vec_integral[OF Y]) (use joint in simp)
  then show thesis by (intro that[of H J]) (auto elim!: eventually_mono)
qed

end

subsection \<open>Volterra prefix estimate for the multi-driver Picard map\<close>

context relative_multi_brownian
begin

lemma brownian_sq_energy_estimate_multi:
  fixes G :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and H :: "'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and L :: real
  assumes G: "G \<in> ito_S2v_space T" and u: "u \<in> {0..T}"
    and L0: "0 \<le> L"
    and H: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (H c)"
    and bd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2"
  shows "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    and "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
    and "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
proof -
  have u0: "0 \<le> u" using u by auto
  interpret Ba: brownian_horizon "W (SOME i. True)" F u
    by (intro brownian_horizon.intro component[of "SOME i. True"] brownian_horizon_axioms.intro u0)
  have guBa: "G \<in> Ba.ito_S2v_space u"
    using ito_S2v_space_prefix[OF u G] by (simp add: source)
  have BM: "Ba.M = M" by (simp add: source)
  have uu: "u \<in> {0..u}" using u0 by simp
  have BpBa: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process Ba.M F 0 (H c)"
    using H by (simp add: source)
  have bdU: "AE w in M. \<forall>t\<in>{0..u}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2"
    using bd by eventually_elim (use u in auto)
  have bdBa: "AE w in Ba.M. \<forall>t\<in>{0..u}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (G t w))^2"
    using bdU by (subst source) auto
  have IH: "ito_horizon M F (X (SOME i. True)) (\<lambda>t _. t) u"
    by (intro ito_horizon.intro[OF component_driver[of "SOME i. True"]] ito_horizon_axioms.intro u0)
  have beq: "Ba.energy.bracket_energy = ito_horizon.bracket_energy M F (\<lambda>t _. t) u"
    by (simp add: Ba.energy.bracket_energy_def ito_horizon.bracket_energy_def[OF IH] source)
  show "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    have L2Ba: "case_prod (H c) \<in> ito_L2_space Ba.energy.bracket_energy"
      by (rule Ba.brownian_sq_energy_estimate(1)[where G=G and H=H and L=L and u=u and c=c]; (assumption | rule guBa uu L0 BpBa bdBa c))
    show "case_prod (H c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
      using L2Ba beq by (simp only: beq)
  qed
  show "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    have supBa: "AE w in Ba.M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
      by (rule Ba.brownian_sq_energy_estimate(2)[where G=G and H=H and L=L and u=u and c=c]; (assumption | rule guBa uu L0 BpBa bdBa c))
    show "AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u G w"
      using supBa by (subst BM[symmetric]) (rule supBa)
  qed
  have enBa: "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>Ba.energy.bracket_energy)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment Ba.M s G)"
    by (rule Ba.brownian_sq_energy_estimate(3)[where G=G and H=H and L=L and u=u]; (assumption | rule guBa uu L0 BpBa bdBa))
  show "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
      \<le> L^2 * (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
    using enBa beq BM by (simp only: beq BM)
qed

end

context relative_multi_brownian
begin

lemma brownian_predictable_drift_moment_multi:
  fixes H :: "real \<Rightarrow> 'a \<Rightarrow> real" and C :: "'a \<Rightarrow> real"
  assumes H: "predictable_process M F 0 H" and u: "u \<in> {0..T}"
    and L2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    and bound: "AE w in M. \<forall>s\<in>{0..u}. \<bar>H s w\<bar> \<le> C w"
  shows "ito_drift_prefix u H \<in> ito_S2_space u"
    and "ito_S2_moment M u (ito_drift_prefix u H) \<le> u * (\<integral>z. (case_prod H z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
proof -
  have u0: "0 \<le> u" using u by auto
  interpret Ba: brownian_horizon "W (SOME i. True)" F u
    by (intro brownian_horizon.intro component[of "SOME i. True"] brownian_horizon_axioms.intro u0)
  have BM: "Ba.M = M" by (simp add: source)
  have IH: "ito_horizon M F (X (SOME i. True)) (\<lambda>t _. t) u"
    by (intro ito_horizon.intro[OF component_driver[of "SOME i. True"]] ito_horizon_axioms.intro u0)
  have beq: "Ba.energy.bracket_energy = ito_horizon.bracket_energy M F (\<lambda>t _. t) u"
    by (simp add: Ba.energy.bracket_energy_def ito_horizon.bracket_energy_def[OF IH] source)
  have HBa: "predictable_process Ba.M F 0 H" using H by (simp add: BM)
  have L2Ba: "case_prod H \<in> ito_L2_space Ba.energy.bracket_energy"
    using L2 beq by (simp only: beq)
  have boundBa: "AE w in Ba.M. \<forall>s\<in>{0..u}. \<bar>H s w\<bar> \<le> C w"
    using bound by (subst BM) (rule bound)
  note d = Ba.brownian_predictable_drift_moment[OF HBa L2Ba boundBa]
  show "ito_drift_prefix u H \<in> ito_S2_space u"
    using d(1) by (simp only: BM)
  show "ito_S2_moment M u (ito_drift_prefix u H) \<le> u * (\<integral>z. (case_prod H z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    using d(2) by (simp only: BM beq)
qed

end

context relative_multi_brownian
begin

lemma brownian_multi_picard_md_diff_prefix_volterra:
  fixes S :: "'i set" and G R :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and B :: "'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and P I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and Lb :: real and Lc :: "'i \<Rightarrow> real"
  assumes u: "u \<in> {0..T}" and G: "G \<in> ito_S2v_space T"
    and Lb0: "0 \<le> Lb" and Lc0: "\<And>i. i \<in> S \<Longrightarrow> 0 \<le> Lc i"
    and Bp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    and Pp: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow> predictable_process M F 0 (P i c)"
    and bd: "AE w in M. \<forall>s\<in>{0..T}.
      (\<Sum>c\<in>Basis. (B c s w)^2) \<le> (Lb * norm (G s w))^2"
    and pd: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}.
      (\<Sum>c\<in>Basis. (P i c s w)^2) \<le> (Lc i * norm (G s w))^2"
    and Ia: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow> adapted_on {0..T} F (I i c) borel"
    and Ic: "\<And>i c. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..T} (\<lambda>t. I i c t w)"
    and Iz: "\<And>i c t. i \<in> S \<Longrightarrow> c \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i c t \<in> ito_horizon.ito_integral_at M F (X i) (\<lambda>t _. t) (case_prod (P i c)) t"
    and Ra: "adapted_on {0..T} F R borel"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. \<forall>c\<in>Basis.
      R t w \<bullet> c = ito_drift_prefix T (B c) t w + (\<Sum>i\<in>S. I i c t w)"
  shows R2: "R \<in> ito_S2v_space u"
    and le: "ito_S2v_moment M u R \<le>
      2 * (u * Lb^2 + 4 * (\<Sum>i\<in>S. (Lc i)^2)) *
        (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
proof -
  have u0: "0 \<le> u" and sub: "{0..u} \<subseteq> {0..T}" using u by auto
  (* 'i is a finite type, hence inhabited and S is finite: no extra hypothesis. *)
  have fin: "finite S" by simp
  let ?I = "LINT s:{0..u}|lborel. ito_S2v_moment M s G"
  let ?E = "ito_horizon.bracket_energy M F (\<lambda>t _. t) u"
  let ?D = "\<lambda>t w. \<Sum>c\<in>Basis. ito_drift_prefix u (B c) t w *\<^sub>R c"
  let ?J = "\<lambda>t w. \<Sum>c\<in>Basis. (\<Sum>i\<in>S. I i c t w) *\<^sub>R c"

  have bdU: "AE w in M. \<forall>t\<in>{0..u}. (\<Sum>c\<in>Basis. (B c t w)^2) \<le> (Lb * norm (G t w))^2"
    using bd by eventually_elim (use u in auto)
  have gu: "G \<in> ito_S2v_space u" by (rule ito_S2v_space_prefix[OF u G])
  have uu: "u \<in> {0..u}" using u0 by simp
  have hb1: "\<And>c. c \<in> Basis \<Longrightarrow> case_prod (B c) \<in> ito_L2_space ?E"
    by (rule brownian_sq_energy_estimate_multi(1); (assumption | rule gu uu Lb0 Bp bdU))
  have hb2: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..u}. \<bar>B c t w\<bar> \<le> Lb * ito_S2v_sup u G w"
    by (rule brownian_sq_energy_estimate_multi(2); (assumption | rule gu uu Lb0 Bp bdU))
  have hb3: "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (B c) z)^2 \<partial>?E) \<le> Lb^2 * ?I"
    by (rule brownian_sq_energy_estimate_multi(3)[where G=G and H=B and L=Lb and u=u and T=u]; (assumption | rule gu uu Lb0 Bp bdU))

  have Dco: "ito_drift_prefix u (B c) \<in> ito_S2_space u" if c: "c \<in> Basis" for c
    by (rule brownian_predictable_drift_moment_multi(1)[OF Bp[OF c] u hb1[OF c] hb2[OF c]])
  have Dmo: "ito_S2_moment M u (ito_drift_prefix u (B c))
      \<le> u * (\<integral>z. (case_prod (B c) z)^2 \<partial>?E)" if c: "c \<in> Basis" for c
    by (rule brownian_predictable_drift_moment_multi(2)[OF Bp[OF c] u hb1[OF c] hb2[OF c]])

  have D2: "?D \<in> ito_S2v_space u"
  proof (rule ito_S2v_spaceI)
    fix c :: 'v assume c: "c \<in> Basis"
    have eD: "(\<lambda>t w. ?D t w \<bullet> c) = ito_drift_prefix u (B c)"
      by (rule ext)+ (simp add: inner_Basis_sum_scaleR[OF c])
    show "(\<lambda>t w. ?D t w \<bullet> c) \<in> ito_S2_space u" using Dco[OF c] eD by simp
  qed

  have eqD: "ito_S2_moment M u (\<lambda>t w. ?D t w \<bullet> c)
      = ito_S2_moment M u (ito_drift_prefix u (B c))" if c: "c \<in> Basis" for c
    by (simp add: inner_Basis_sum_scaleR[OF c])

  have drm: "ito_S2v_moment M u ?D \<le> u * Lb^2 * ?I"
  proof -
    have "(\<Sum>c\<in>Basis. ito_S2_moment M u (\<lambda>t w. ?D t w \<bullet> c))
        \<le> (\<Sum>c\<in>Basis. u * (\<integral>z. (case_prod (B c) z)^2 \<partial>?E))"
    proof (rule sum_mono)
      fix c :: 'v assume c: "c \<in> Basis"
      have "ito_S2_moment M u (\<lambda>t w. ?D t w \<bullet> c)
          = ito_S2_moment M u (ito_drift_prefix u (B c))" by (rule eqD[OF c])
      also have "\<dots> \<le> u * (\<integral>z. (case_prod (B c) z)^2 \<partial>?E)" by (rule Dmo[OF c])
      finally show "ito_S2_moment M u (\<lambda>t w. ?D t w \<bullet> c)
          \<le> u * (\<integral>z. (case_prod (B c) z)^2 \<partial>?E)" .
    qed
    also have "\<dots> = u * (\<Sum>c\<in>Basis. \<integral>z. (case_prod (B c) z)^2 \<partial>?E)"
      by (simp add: sum_distrib_left)
    also have "\<dots> \<le> u * (Lb^2 * ?I)" by (rule mult_left_mono[OF hb3 u0])
    also have "\<dots> = u * Lb^2 * ?I" by (simp add: mult.assoc)
    finally show ?thesis unfolding ito_S2v_moment_def .
  qed

  have pdU: "AE w in M. \<forall>t\<in>{0..u}. (\<Sum>c\<in>Basis. (P i c t w)^2) \<le> (Lc i * norm (G t w))^2"
    if i: "i \<in> S" for i
    using pd[OF i] by eventually_elim (use sub in auto)
  have pc: "case_prod (P i c) \<in> ito_L2_space ?E"
    if i: "i \<in> S" and c: "c \<in> Basis" for i c
  proof -
    show ?thesis
      by (rule brownian_sq_energy_estimate_multi(1)[where G=G and H="P i" and L="Lc i" and u=u and T=u and c=c]; (assumption | rule gu uu Lc0[OF i] Pp[OF i] pdU[OF i] c))
  qed
  have pE: "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (P i c) z)^2 \<partial>?E) \<le> (Lc i)^2 * ?I"
    if i: "i \<in> S" for i
    by (rule brownian_sq_energy_estimate_multi(3)[where G=G and H="P i" and L="Lc i" and u=u and T=u]; (assumption | rule gu uu Lc0[OF i] Pp[OF i] pdU[OF i]))

  have adU: "adapted_on {0..u} F (I i c) borel"
    if i: "i \<in> S" and c: "c \<in> Basis" for i c
    by (rule adapted_on_mono[OF Ia[OF i c]]) (use sub in auto)
  have cnU: "AE w in M. continuous_on {0..u} (\<lambda>t. I i c t w)"
    if i: "i \<in> S" and c: "c \<in> Basis" for i c
    using Ic[OF i c] by eventually_elim (rule continuous_on_subset[OF _ sub])
  have clsU: "I i c t \<in> ito_horizon.ito_integral_at M F (X i) (\<lambda>t _. t) (case_prod (P i c)) t"
    if i: "i \<in> S" and c: "c \<in> Basis" and t: "t \<in> {0..u}" for i c t
    using Iz[OF i c] subsetD[OF sub t] by blast
  have coordJ: "?J t w \<bullet> c = (\<Sum>i\<in>S. I i c t w)"
    if c: "c \<in> Basis" and t: "t \<in> {0..u}" for c t w
    by (simp add: inner_Basis_sum_scaleR[OF c])

  have dob: "?J \<in> ito_S2v_space u"
    "ito_S2v_moment M u ?J
      \<le> 4 * (\<Sum>i\<in>S. \<Sum>c\<in>Basis. \<integral>z. (case_prod (P i c) z)^2 \<partial>?E)"
  proof -
    note s = orthogonal.ito_vec_integral_process_prefix_S2
      [where P=P and I=I and J="?J", OF fin u0 pc adU cnU clsU coordJ]
    show "?J \<in> ito_S2v_space u" by (rule s(1))
    show "ito_S2v_moment M u ?J
        \<le> 4 * (\<Sum>i\<in>S. \<Sum>c\<in>Basis. \<integral>z. (case_prod (P i c) z)^2 \<partial>?E)"
      by (rule s(2))
  qed

  have sjm: "ito_S2v_moment M u ?J \<le> 4 * ((\<Sum>i\<in>S. (Lc i)^2) * ?I)"
  proof -
    have "ito_S2v_moment M u ?J
        \<le> 4 * (\<Sum>i\<in>S. \<Sum>c\<in>Basis. \<integral>z. (case_prod (P i c) z)^2 \<partial>?E)"
      by (rule dob(2))
    also have "\<dots> \<le> 4 * (\<Sum>i\<in>S. (Lc i)^2 * ?I)"
    proof (rule mult_left_mono)
      show "(\<Sum>i\<in>S. \<Sum>c\<in>Basis. \<integral>z. (case_prod (P i c) z)^2 \<partial>?E)
          \<le> (\<Sum>i\<in>S. (Lc i)^2 * ?I)" by (rule sum_mono) (rule pE)
      show "(0::real) \<le> 4" by simp
    qed
    also have "\<dots> = 4 * ((\<Sum>i\<in>S. (Lc i)^2) * ?I)" by (simp add: sum_distrib_right)
    finally show ?thesis .
  qed

  have Rsplit: "AE w in M. \<forall>t\<in>{0..u}. R t w = ?D t w + ?J t w"
  proof -
    from eq show ?thesis
    proof eventually_elim
      fix w assume e: "\<forall>t\<in>{0..T}. \<forall>c\<in>Basis.
        R t w \<bullet> c = ito_drift_prefix T (B c) t w + (\<Sum>i\<in>S. I i c t w)"
      show "\<forall>t\<in>{0..u}. R t w = ?D t w + ?J t w"
      proof
        fix t assume t: "t \<in> {0..u}"
        have tu: "t \<le> u" and tT: "t \<le> T" using t sub by auto
        have ec: "R t w \<bullet> c = ito_drift_prefix u (B c) t w + (\<Sum>i\<in>S. I i c t w)"
          if c: "c \<in> Basis" for c
        proof -
          have m: "ito_drift_prefix T (B c) t w = ito_drift_prefix u (B c) t w"
            by (simp add: ito_drift_prefix_def min.absorb1[OF tu] min.absorb1[OF tT])
          show ?thesis using m bspec[OF bspec[OF e subsetD[OF sub t]] c] by simp
        qed
        have "R t w = (\<Sum>c\<in>Basis. (R t w \<bullet> c) *\<^sub>R c)"
          by (rule euclidean_representation[symmetric])
        also have "\<dots> = ?D t w + ?J t w" using ec
          by (simp add: scaleR_add_left sum.distrib)
        finally show "R t w = ?D t w + ?J t w" .
      qed
    qed
  qed

  have contD: "AE w in M. continuous_on {0..u} (\<lambda>t. ?D t w \<bullet> c)" if c: "c \<in> Basis" for c
  proof -
    show ?thesis
      using ito_S2_spaceD(2)[OF Dco[OF c]]
    proof eventually_elim
      fix w assume w: "continuous_on {0..u} (\<lambda>t. ito_drift_prefix u (B c) t w)"
      have ceq: "continuous_on {0..u} (\<lambda>t. ?D t w \<bullet> c) = continuous_on {0..u} (\<lambda>t. ito_drift_prefix u (B c) t w)"
        by (rule continuous_on_cong; (rule refl | rule inner_Basis_sum_scaleR[OF c]))
      show "continuous_on {0..u} (\<lambda>t. ?D t w \<bullet> c)" using ceq w by simp
    qed
  qed

  have contJ: "AE w in M. continuous_on {0..u} (\<lambda>t. ?J t w \<bullet> c)" if c: "c \<in> Basis" for c
  proof -
    have "AE w in M. \<forall>i\<in>S. continuous_on {0..u} (\<lambda>t. I i c t w)"
      by (rule AE_finite_allI[OF fin]) (auto intro: cnU[OF _ c])
    then show ?thesis
    proof eventually_elim
      fix w assume w: "\<forall>i\<in>S. continuous_on {0..u} (\<lambda>t. I i c t w)"
      have csum: "continuous_on {0..u} (\<lambda>t. \<Sum>i\<in>S. I i c t w)"
        by (rule continuous_on_sum) (use w in auto)
      have ceqJ: "continuous_on {0..u} (\<lambda>t. ?J t w \<bullet> c) = continuous_on {0..u} (\<lambda>t. \<Sum>i\<in>S. I i c t w)"
        by (rule continuous_on_cong; (rule refl | rule inner_Basis_sum_scaleR[OF c]))
      show "continuous_on {0..u} (\<lambda>t. ?J t w \<bullet> c)" using ceqJ csum by simp
    qed
  qed

  have contR: "AE w in M. continuous_on {0..u} (\<lambda>t. R t w)"
  proof -
    have "AE w in M. \<forall>c\<in>Basis. continuous_on {0..u} (\<lambda>t. R t w \<bullet> c)"
    proof (rule AE_finite_allI[OF finite_Basis])
      fix c :: 'v assume c: "c \<in> Basis"
      show "AE w in M. continuous_on {0..u} (\<lambda>t. R t w \<bullet> c)"
        using contD[OF c] contJ[OF c] Rsplit
      proof eventually_elim
        fix w assume dc: "continuous_on {0..u} (\<lambda>t. ?D t w \<bullet> c)"
          and jc: "continuous_on {0..u} (\<lambda>t. ?J t w \<bullet> c)"
          and sp: "\<forall>t\<in>{0..u}. R t w = ?D t w + ?J t w"
        have csum: "continuous_on {0..u} (\<lambda>t. ?D t w \<bullet> c + ?J t w \<bullet> c)"
          by (intro continuous_intros dc jc)
        have ceqR: "continuous_on {0..u} (\<lambda>t. R t w \<bullet> c) = continuous_on {0..u} (\<lambda>t. ?D t w \<bullet> c + ?J t w \<bullet> c)"
          by (rule continuous_on_cong; (rule refl | (auto simp: sp inner_add_left)))
        show "continuous_on {0..u} (\<lambda>t. R t w \<bullet> c)" using ceqR csum by simp
      qed
    qed
    then show ?thesis by eventually_elim (subst continuous_on_componentwise, blast)
  qed

  have adR: "adapted_on {0..u} F R borel"
    by (rule adapted_on_mono[OF Ra]) (use sub in auto)
  have gL2: "(\<lambda>w. ito_S2v_sup u ?D w + ito_S2v_sup u ?J w) \<in> ito_L2_space M"
  proof -
    have "(ito_S2v_sup u ?D + ito_S2v_sup u ?J) \<in> ito_L2_space M"
      by (intro spaceN_add ito_S2v_sup_L2[OF D2] ito_S2v_sup_L2[OF dob(1)])
    then show ?thesis by (simp add: plus_fun_def)
  qed
  have dv: "AE w in M. \<forall>t\<in>{0..u}. norm (?D t w) \<le> ito_S2v_sup u ?D w"
    by (rule ito_S2v_value_le[OF D2]) (use u0 in simp)
  have jv: "AE w in M. \<forall>t\<in>{0..u}. norm (?J t w) \<le> ito_S2v_sup u ?J w"
    by (rule ito_S2v_value_le[OF dob(1)]) (use u0 in simp)
  have bdR: "AE w in M. \<forall>t\<in>{0..u}.
      norm (R t w) \<le> ito_S2v_sup u ?D w + ito_S2v_sup u ?J w"
    using Rsplit dv jv
  proof eventually_elim
    fix w assume sp: "\<forall>t\<in>{0..u}. R t w = ?D t w + ?J t w"
      and dle: "\<forall>t\<in>{0..u}. norm (?D t w) \<le> ito_S2v_sup u ?D w"
      and jle: "\<forall>t\<in>{0..u}. norm (?J t w) \<le> ito_S2v_sup u ?J w"
    show "\<forall>t\<in>{0..u}. norm (R t w) \<le> ito_S2v_sup u ?D w + ito_S2v_sup u ?J w"
    proof
      fix t assume t: "t \<in> {0..u}"
      have "norm (R t w) = norm (?D t w + ?J t w)" using sp t by simp
      also have "\<dots> \<le> norm (?D t w) + norm (?J t w)" by (rule norm_triangle_ineq)
      also have "\<dots> \<le> ito_S2v_sup u ?D w + ito_S2v_sup u ?J w"
        by (intro add_mono bspec[OF dle t] bspec[OF jle t])
      finally show "norm (R t w) \<le> ito_S2v_sup u ?D w + ito_S2v_sup u ?J w" .
    qed
  qed

  have R2: "R \<in> ito_S2v_space u"
    by (rule ito_S2v_spaceI_bound[OF u0 adR contR gL2 bdR])

  have perco: "ito_S2_moment M u (\<lambda>t w. R t w \<bullet> c) \<le>
      2 * (ito_S2_moment M u (\<lambda>t w. ?D t w \<bullet> c)
        + ito_S2_moment M u (\<lambda>t w. ?J t w \<bullet> c))" if c: "c \<in> Basis" for c
  proof -
    let ?Rr = "\<lambda>t w. R t w \<bullet> c" and ?Dr = "\<lambda>t w. ?D t w \<bullet> c"
      and ?Jr = "\<lambda>t w. ?J t w \<bullet> c"
    have bd: "AE w in M. (ito_S2_sup u ?Rr w)^2
        \<le> 2 * ((ito_S2_sup u ?Dr w)^2 + (ito_S2_sup u ?Jr w)^2)"
      using Rsplit contD[OF c] contJ[OF c]
    proof eventually_elim
      fix w assume sp: "\<forall>t\<in>{0..u}. R t w = ?D t w + ?J t w"
        and dc: "continuous_on {0..u} (\<lambda>t. ?Dr t w)"
        and jc: "continuous_on {0..u} (\<lambda>t. ?Jr t w)"
      let ?a = "ito_S2_sup u ?Dr w" and ?b = "ito_S2_sup u ?Jr w"
      have "ito_S2_sup u ?Rr w \<le> ?a + ?b"
      proof (rule ito_S2_sup_le[OF u0
          add_nonneg_nonneg[OF ito_S2_sup_nonneg ito_S2_sup_nonneg]])
        fix t assume t: "t \<in> {0..u}"
        have eq: "?Rr t w = ?Dr t w + ?Jr t w" using sp t by (simp add: inner_add_left)
        have dleD: "\<bar>?Dr t w\<bar> \<le> ?a" by (rule Ito_S2.ito_S2_value_le[where Y="\<lambda>t w. ?D t w \<bullet> c" and w=w and t=t, OF u0 dc t])
        have dleJ: "\<bar>?Jr t w\<bar> \<le> ?b" by (rule Ito_S2.ito_S2_value_le[where Y="\<lambda>t w. ?J t w \<bullet> c" and w=w and t=t, OF u0 jc t])
        show "\<bar>?Rr t w\<bar> \<le> ?a + ?b" unfolding eq
          by (rule order_trans[OF abs_triangle_ineq add_mono[OF dleD dleJ]])
      qed
      then have "(ito_S2_sup u ?Rr w)^2 \<le> (?a + ?b)^2"
        by (rule power_mono[OF _ ito_S2_sup_nonneg])
      also have "\<dots> \<le> 2 * (?a^2 + ?b^2)"
        using zero_le_power2[of "?a - ?b"] by (simp add: power2_eq_square algebra_simps; linarith)
      finally show "(ito_S2_sup u ?Rr w)^2
          \<le> 2 * ((ito_S2_sup u ?Dr w)^2 + (ito_S2_sup u ?Jr w)^2)" .
    qed
    have iR: "integrable M (\<lambda>w. (ito_S2_sup u ?Rr w)^2)"
      using ito_S2_spaceD(3)[OF ito_S2v_spaceD[OF R2 c]] by (simp add: ito_L2_space_iff)
    have iD: "integrable M (\<lambda>w. (ito_S2_sup u ?Dr w)^2)"
      using ito_S2_spaceD(3)[OF ito_S2v_spaceD[OF D2 c]] by (simp add: ito_L2_space_iff)
    have iJ: "integrable M (\<lambda>w. (ito_S2_sup u ?Jr w)^2)"
      using ito_S2_spaceD(3)[OF ito_S2v_spaceD[OF dob(1) c]] by (simp add: ito_L2_space_iff)
    have "ito_S2_moment M u ?Rr
        \<le> (\<integral>w. 2 * ((ito_S2_sup u ?Dr w)^2 + (ito_S2_sup u ?Jr w)^2) \<partial>M)"
      unfolding ito_S2_moment_def by (rule integral_mono_AE[OF iR _ bd]) (use iD iJ in simp)
    also have "\<dots> = 2 * (ito_S2_moment M u ?Dr + ito_S2_moment M u ?Jr)"
      unfolding ito_S2_moment_def
      by (simp only: Bochner_Integration.integral_mult_right_zero
          Bochner_Integration.integral_add[OF iD iJ])
    finally show ?thesis .
  qed

  have vmom: "ito_S2v_moment M u R
      \<le> 2 * (ito_S2v_moment M u ?D + ito_S2v_moment M u ?J)"
    unfolding ito_S2v_moment_def
    by (rule order_trans[OF sum_mono[OF perco]]) (simp_all add: sum.distrib flip: sum_distrib_left)

  show "R \<in> ito_S2v_space u" by (rule R2)
  show "ito_S2v_moment M u R \<le>
      2 * (u * Lb^2 + 4 * (\<Sum>i\<in>S. (Lc i)^2)) *
        (LINT s:{0..u}|lborel. ito_S2v_moment M s G)"
  proof -
    have "ito_S2v_moment M u R
        \<le> 2 * (ito_S2v_moment M u ?D + ito_S2v_moment M u ?J)" by (rule vmom)
    also have "\<dots> \<le> 2 * (u * Lb^2 * ?I + 4 * ((\<Sum>i\<in>S. (Lc i)^2) * ?I))"
    proof (rule mult_left_mono)
      show "ito_S2v_moment M u ?D + ito_S2v_moment M u ?J
          \<le> u * Lb^2 * ?I + 4 * ((\<Sum>i\<in>S. (Lc i)^2) * ?I)"
        by (intro add_mono drm sjm)
      show "(0::real) \<le> 2" by simp
    qed
    also have "\<dots> = 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>S. (Lc i)^2)) * ?I"
      by (simp add: algebra_simps)
    finally show ?thesis .
  qed
qed

end

subsection \<open>Picard step for a finite family of Brownian drivers\<close>

locale brownian_multi_picard_md = relative_multi_brownian M F W
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process" +
  fixes T :: real and \<xi> :: "'a \<Rightarrow> 'v::euclidean_space"
    and b :: "real \<Rightarrow> 'v \<Rightarrow> 'v" and \<sigma> :: "'i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v"
    and Lb Kb K\<sigma> :: real and Lc :: "'i \<Rightarrow> real"
  assumes horizon_nonnegative: "0 \<le> T"
    and initial_measurable: "\<xi> \<in> borel_measurable (F 0)"
    and initial_L2: "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and time_borel_drift: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel"
    and time_borel_diffusion: "\<And>i x. (\<lambda>t. \<sigma> i t x) \<in> borel_measurable borel"
    and drift_lipschitz: "\<And>t x y. t \<in> {0..T} \<Longrightarrow> norm (b t x - b t y) \<le> Lb * norm (x - y)"
    and drift_growth: "\<And>t x. t \<in> {0..T} \<Longrightarrow> norm (b t x) \<le> Kb * (1 + norm x)"
    and column_lipschitz: "\<And>i t x y. t \<in> {0..T} \<Longrightarrow> norm (\<sigma> i t x - \<sigma> i t y) \<le> Lc i * norm (x - y)"
    and column_growth: "\<And>t x. t \<in> {0..T} \<Longrightarrow> (\<Sum>i\<in>UNIV. (norm (\<sigma> i t x))^2) \<le> K\<sigma>^2 * (1 + norm x)^2"
    and constants_nonnegative: "0 \<le> Lb" "0 \<le> Kb" "0 \<le> K\<sigma>" "\<And>i. 0 \<le> Lc i"

begin

definition brownian_multi_picard_md_rep where
  "brownian_multi_picard_md_rep Y U \<longleftrightarrow>
    (\<exists>B P J. (\<forall>c\<in>Basis. predictable_process M F 0 (B c) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)) \<and>
      (\<forall>i. \<forall>c\<in>Basis.
        ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)) \<and>
      U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)))"

lemma brownian_multi_picard_md_repE:
  assumes U: "brownian_multi_picard_md_rep Y U"
  obtains B P J where
    "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c))"
    "\<And>c t w. c \<in> Basis \<Longrightarrow> U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
proof -
  obtain B P J where h: "\<forall>c\<in>Basis. predictable_process M F 0 (B c) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
    and w: "\<forall>i. \<forall>c\<in>Basis.
        ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Ueq: "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c))"
    using U unfolding brownian_multi_picard_md_rep_def by blast
  show thesis
  proof (rule that[of B P J])
    show "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)" using h by blast
    show "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c" using h by blast
    show "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
      using w by blast
    show "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c))" by (rule Ueq)
    show "U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
      if "c \<in> Basis" for c t w
      using that by (simp add: Ueq inner_add_left inner_Basis_sum_scaleR)
  qed
qed

lemma multi_drift_coordinate_lipschitz:
  assumes "t \<in> {0..T}" "c \<in> Basis"
  shows "\<bar>b t x \<bullet> c - b t y \<bullet> c\<bar> \<le> Lb * norm (x - y)"
  using order_trans[OF Basis_le_norm[OF assms(2)] drift_lipschitz[OF assms(1)]]
  by (simp add: inner_diff_left)

lemma multi_drift_coordinate_growth:
  assumes "t \<in> {0..T}" "c \<in> Basis"
  shows "\<bar>b t x \<bullet> c\<bar> \<le> Kb * (1 + norm x)"
  using order_trans[OF Basis_le_norm[OF assms(2)] drift_growth[OF assms(1)]] by simp

lemma multi_column_coordinate_lipschitz:
  assumes "t \<in> {0..T}" "c \<in> Basis"
  shows "\<bar>\<sigma> i t x \<bullet> c - \<sigma> i t y \<bullet> c\<bar> \<le> Lc i * norm (x - y)"
  using order_trans[OF Basis_le_norm[OF assms(2)] column_lipschitz[OF assms(1)]]
  by (simp add: inner_diff_left)

lemma multi_column_coordinate_growth:
  assumes "t \<in> {0..T}" "c \<in> Basis"
  shows "\<bar>\<sigma> i t x \<bullet> c\<bar> \<le> K\<sigma> * (1 + norm x)"
proof -
  have sq: "(norm (\<sigma> i t x))^2 \<le> (K\<sigma> * (1 + norm x))^2"
  proof -
    have "norm (\<sigma> i t x)^2 \<le> (\<Sum>j\<in>UNIV. (norm (\<sigma> j t x))^2)"
      by (rule member_le_sum) simp_all
    also have "\<dots> \<le> K\<sigma>^2 * (1 + norm x)^2" by (rule column_growth[OF assms(1)])
    also have "\<dots> = (K\<sigma> * (1 + norm x))^2" by (simp add: power_mult_distrib)
    finally show ?thesis .
  qed
  have le: "norm (\<sigma> i t x) \<le> K\<sigma> * (1 + norm x)"
    by (rule power2_le_imp_le[OF sq]) (use constants_nonnegative(3) in simp)
  show ?thesis using order_trans[OF Basis_le_norm[OF assms(2)] le] .
qed

lemma multi_drift_joint_borel:
  assumes c: "c \<in> Basis"
  shows "(\<lambda>(t,x). if t \<in> {0..T} then b t x \<bullet> c else 0) \<in> borel_measurable borel"
  by (rule ito_coefficient_joint_borel_on_vec[OF _ _ constants_nonnegative(1)])
    (use time_borel_drift multi_drift_coordinate_lipschitz[OF _ c] in auto)

lemma multi_column_joint_borel:
  assumes c: "c \<in> Basis"
  shows "(\<lambda>(t,x). if t \<in> {0..T} then \<sigma> i t x \<bullet> c else 0) \<in> borel_measurable borel"
  by (rule ito_coefficient_joint_borel_on_vec[OF _ _ constants_nonnegative(4)[of i]])
    (use time_borel_diffusion multi_column_coordinate_lipschitz[OF _ c] in auto)

lemma multi_growth_dominator:
  assumes Y: "Y \<in> ito_S2v_space T"
  shows "(\<lambda>w. K * (1 + ito_S2v_sup T Y w)) \<in> ito_L2_space M"
proof -
  have one: "(\<lambda>_::'a. 1) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have "K *\<^sub>R ((\<lambda>_::'a. 1) + ito_S2v_sup T Y) \<in> ito_L2_space M"
    by (intro spaceN_cmult spaceN_add one ito_S2v_sup_L2[OF Y])
  then show ?thesis by (simp add: scaleR_fun_def plus_fun_def)
qed

lemma multi_input_bound:
  assumes Y: "Y \<in> ito_S2v_space T"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. H t w = g t (Y t w)"
    and K: "0 \<le> K"
    and growth: "\<And>t x. t \<in> {0..T} \<Longrightarrow> \<bar>g t x\<bar> \<le> K * (1 + norm x)"
  shows "AE w in M. \<forall>t\<in>{0..T}. \<bar>H t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
proof -
  have le: "AE w in M. \<forall>t\<in>{0..T}. norm (Y t w) \<le> ito_S2v_sup T Y w"
    by (rule ito_S2v_value_le[OF Y]) (use horizon_nonnegative in simp)
  from eq le show ?thesis
  proof eventually_elim
    fix w assume eq: "\<forall>t\<in>{0..T}. H t w = g t (Y t w)"
      and le: "\<forall>t\<in>{0..T}. norm (Y t w) \<le> ito_S2v_sup T Y w"
    show "\<forall>t\<in>{0..T}. \<bar>H t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "\<bar>H t w\<bar> \<le> K * (1 + norm (Y t w))" using bspec[OF eq t] growth[OF t] by simp
      also have "\<dots> \<le> K * (1 + ito_S2v_sup T Y w)"
        by (intro mult_left_mono add_left_mono K bspec[OF le t])
      finally show "\<bar>H t w\<bar> \<le> K * (1 + ito_S2v_sup T Y w)" .
    qed
  qed
qed

lemma brownian_multi_picard_md_rep_exists:
  assumes Y: "Y \<in> ito_S2v_space T"
  obtains U where "brownian_multi_picard_md_rep Y U"
proof -
  obtain V where V: "predictable_process M F 0 V"
    and Veq: "AE w in M. \<forall>t\<in>{0..T}. V t w = Y t w"
    by (rule ito_predictable_state_on_vec[OF horizon_nonnegative ito_S2v_adapted[OF Y] ito_S2v_continuous[OF Y]]) blast
  let ?B = "\<lambda>c t w. if t \<in> {0..T} then b t (V t w) \<bullet> c else 0"
  let ?P = "\<lambda>i c t w. if t \<in> {0..T} then \<sigma> i t (V t w) \<bullet> c else 0"
  have Bp: "predictable_process M F 0 (?B c)" if c: "c \<in> Basis" for c
    by (rule predictable_process.compose_predictable[OF V afp.measurable_predictable_sigma_fst' multi_drift_joint_borel[OF c]])
  have Beq: "AE w in M. \<forall>t\<in>{0..T}. ?B c t w = b t (Y t w) \<bullet> c" if c: "c \<in> Basis" for c
    using Veq
  proof eventually_elim
    fix w assume w: "\<forall>t\<in>{0..T}. V t w = Y t w"
    show "\<forall>t\<in>{0..T}. ?B c t w = b t (Y t w) \<bullet> c"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "V t w = Y t w" using w t by blast
      then show "?B c t w = b t (Y t w) \<bullet> c" using t by simp
    qed
  qed
  have Pp: "predictable_process M F 0 (?P i c)" if c: "c \<in> Basis" for i c
    by (rule predictable_process.compose_predictable[OF V afp.measurable_predictable_sigma_fst' multi_column_joint_borel[OF c]])
  have Peq: "AE w in M. \<forall>t\<in>{0..T}. ?P i c t w = \<sigma> i t (Y t w) \<bullet> c" if c: "c \<in> Basis" for i c
    using Veq
  proof eventually_elim
    fix w assume w: "\<forall>t\<in>{0..T}. V t w = Y t w"
    show "\<forall>t\<in>{0..T}. ?P i c t w = \<sigma> i t (Y t w) \<bullet> c"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "V t w = Y t w" using w t by blast
      then show "?P i c t w = \<sigma> i t (Y t w) \<bullet> c" using t by simp
    qed
  qed
  have Bbd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>?B c t w\<bar> \<le> Kb * (1 + ito_S2v_sup T Y w)" if c: "c \<in> Basis" for c
    by (rule multi_input_bound[OF Y Beq[OF c] constants_nonnegative(2) multi_drift_coordinate_growth[OF _ c]])
  have Pbd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>?P i c t w\<bar> \<le> K\<sigma> * (1 + ito_S2v_sup T Y w)" if c: "c \<in> Basis" for i c
    by (rule multi_input_bound[OF Y Peq[OF c] constants_nonnegative(3) multi_column_coordinate_growth[OF _ c]])
  have KbL2: "integrable M (\<lambda>w. (Kb * (1 + ito_S2v_sup T Y w))^2)"
    using multi_growth_dominator[OF Y, of Kb] by (simp add: ito_L2_space_iff)
  have KsL2: "integrable M (\<lambda>w. (K\<sigma> * (1 + ito_S2v_sup T Y w))^2)"
    using multi_growth_dominator[OF Y, of K\<sigma>] by (simp add: ito_L2_space_iff)
  have wit: "\<forall>i. \<exists>J. \<forall>c. c \<in> Basis \<longrightarrow>
      ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) (J c)"
  proof
    fix i
    interpret Wi: brownian_horizon "W i" F T
      by (intro brownian_horizon.intro[OF component[of i]] brownian_horizon_axioms.intro horizon_nonnegative)
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    have Mi: "Wi.M = M" by (simp add: source)
    have beq: "Wi.energy.bracket_energy = ito_horizon.bracket_energy M F (\<lambda>t _. t) T"
      by (simp add: Wi.energy.bracket_energy_def ito_horizon.bracket_energy_def[OF Hi.ito_horizon_axioms] source)
    have PpW: "predictable_process Wi.M F 0 (?P i c)" if c: "c \<in> Basis" for c
      by (subst Mi) (rule Pp[OF c])
    have KsW: "integrable Wi.M (\<lambda>w. (K\<sigma> * (1 + ito_S2v_sup T Y w))^2)" by (subst Mi) (rule KsL2)
    have PbdW: "AE w in Wi.M. \<forall>t\<in>{0..T}. \<bar>?P i c t w\<bar> \<le> K\<sigma> * (1 + ito_S2v_sup T Y w)" if c: "c \<in> Basis" for c
      by (subst Mi) (rule Pbd[OF c])
    have L2W: "case_prod (?P i c) \<in> ito_L2_space Wi.energy.bracket_energy" if c: "c \<in> Basis" for c
      by (rule Wi.brownian_predictable_L2_bound(1)[OF PpW[OF c] KsW PbdW[OF c]])
    have L2: "case_prod (?P i c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)" if c: "c \<in> Basis" for c
      by (subst beq[symmetric]) (rule L2W[OF c])
    have h: "\<forall>c. \<exists>J. c \<in> Basis \<longrightarrow>
        ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) J"
    proof
      fix c
      show "\<exists>J. c \<in> Basis \<longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) J"
      proof (cases "c \<in> Basis")
        case True
        obtain J where J: "ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) J"
          by (rule Hi.ito_sde_integral_witness_exists[where \<sigma>="\<lambda>s x. \<sigma> i s x \<bullet> c" and P="?P i c",
                OF Pp[OF True] Peq[OF True] L2[OF True]])
        show ?thesis by (intro exI[of _ J] impI) (rule J)
      next
        case False
        show ?thesis by (intro exI[of _ "\<lambda>_ _. 0"] impI) (use False in simp)
      qed
    qed
    from choice[OF h] obtain J where J: "\<forall>c. c \<in> Basis \<longrightarrow>
        ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) (J c)" by blast
    show "\<exists>J. \<forall>c. c \<in> Basis \<longrightarrow>
        ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) (J c)"
      by (rule exI[of _ J]) (rule J)
  qed
  from choice[OF wit] obtain J where Jall: "\<forall>i c. c \<in> Basis \<longrightarrow>
      ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) (J i c)" by blast
  show ?thesis
  proof (rule that[of "\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. ito_drift_prefix T (?B c) t w *\<^sub>R c) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"],
      unfold brownian_multi_picard_md_rep_def,
      rule exI[of _ ?B], rule exI[of _ ?P], rule exI[of _ J],
      intro conjI ballI allI refl)
    show "predictable_process M F 0 (?B c)" if "c \<in> Basis" for c using that by (rule Bp)
    show "AE w in M. \<forall>t\<in>{0..T}. ?B c t w = b t (Y t w) \<bullet> c" if "c \<in> Basis" for c using that by (rule Beq)
    show "ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (?P i c) (J i c)"
      if "c \<in> Basis" for i c using Jall that by blast
  qed
qed

lemma multi_ito_S2_add:
  assumes Y: "Y \<in> ito_S2_space T" and Z: "Z \<in> ito_S2_space T"
  shows "(\<lambda>t w. Y t w + Z t w) \<in> ito_S2_space T"
proof -
  have "(\<lambda>t w. 0 - Z t w) \<in> ito_S2_space T"
    by (rule ito_S2_diff[OF horizon_nonnegative ito_S2_zero Z])
  from ito_S2_diff[OF horizon_nonnegative Y this] show ?thesis by simp
qed

lemma brownian_multi_picard_md_rep_S2:
  assumes Y: "Y \<in> ito_S2v_space T" and U: "brownian_multi_picard_md_rep Y U"
  shows "U \<in> ito_S2v_space T"
proof -
  obtain B P J where Bp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    and Beq: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    and Jw: "\<And>i c. c \<in> Basis \<Longrightarrow>
      ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Uc: "\<And>c t w. c \<in> Basis \<Longrightarrow>
      U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
    by (rule brownian_multi_picard_md_repE[OF U]) blast
  let ?D = "\<lambda>t w. \<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c"
  let ?N = "\<lambda>t w. \<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c"
  have Tin: "T \<in> {0..T}" using horizon_nonnegative by simp
  have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B c t w\<bar> \<le> Kb * (1 + ito_S2v_sup T Y w)" if c: "c \<in> Basis" for c
    by (rule multi_input_bound[OF Y Beq[OF c] constants_nonnegative(2) multi_drift_coordinate_growth[OF _ c]])
  have KbL2: "integrable M (\<lambda>w. (Kb * (1 + ito_S2v_sup T Y w))^2)"
    using multi_growth_dominator[OF Y, of Kb] by (simp add: ito_L2_space_iff)
  interpret Ba: brownian_horizon "W (SOME i. True)" F T
    by (intro brownian_horizon.intro[OF component[of "SOME i. True"]] brownian_horizon_axioms.intro horizon_nonnegative)
  interpret Ha: ito_horizon M F "X (SOME i. True)" "\<lambda>t _. t" T
    by (intro ito_horizon.intro[OF component_driver[of "SOME i. True"]] ito_horizon_axioms.intro horizon_nonnegative)
  have Ma: "Ba.M = M" by (simp add: source)
  have beq: "Ba.energy.bracket_energy = ito_horizon.bracket_energy M F (\<lambda>t _. t) T"
    by (simp add: Ba.energy.bracket_energy_def ito_horizon.bracket_energy_def[OF Ha.ito_horizon_axioms] source)
  have BL2: "case_prod (B c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)"
    if c: "c \<in> Basis" for c
  proof -
    have p: "predictable_process Ba.M F 0 (B c)" by (subst Ma) (rule Bp[OF c])
    have i: "integrable Ba.M (\<lambda>w. (Kb * (1 + ito_S2v_sup T Y w))^2)" by (subst Ma) (rule KbL2)
    have b: "AE w in Ba.M. \<forall>t\<in>{0..T}. \<bar>B c t w\<bar> \<le> Kb * (1 + ito_S2v_sup T Y w)"
      by (subst Ma) (rule bd[OF c])
    have h: "case_prod (B c) \<in> ito_L2_space Ba.energy.bracket_energy"
      by (rule Ba.brownian_predictable_L2_bound(1)[OF p i b])
    show ?thesis by (subst beq[symmetric]) (rule h)
  qed
  have d2: "ito_drift_prefix T (B c) \<in> ito_S2_space T" if c: "c \<in> Basis" for c
    by (rule brownian_predictable_drift_moment_multi(1)[OF Bp[OF c] Tin BL2[OF c] bd[OF c]])
  have D2: "?D \<in> ito_S2v_space T"
  proof (rule ito_S2v_spaceI)
    fix c :: 'v assume c: "c \<in> Basis"
    have e: "(\<lambda>t w. ?D t w \<bullet> c) = ito_drift_prefix T (B c)"
      by (rule ext)+ (simp add: inner_Basis_sum_scaleR[OF c])
    show "(\<lambda>t w. ?D t w \<bullet> c) \<in> ito_S2_space T" by (subst e) (rule d2[OF c])
  qed
  have en: "case_prod (P i c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)"
    if "i \<in> (UNIV::'i set)" and c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note d = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    show ?thesis using d(2) by simp
  qed
  have ad: "adapted_on {0..T} F (J i c) borel" if "i \<in> (UNIV::'i set)" and c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note d = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    interpret Jp: progressive_process M F 0 "J i c" by (rule d(5))
    have ja: "adapted F (J i c) borel" using Jp.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    show ?thesis
    proof (rule adapted_on_mono[where J="{0..}"])
      show "adapted_on {0..} F (J i c) borel" by (subst adapted_def[symmetric]) (rule ja)
      show "{0..T} \<subseteq> {0..}" using horizon_nonnegative by auto
    qed
  qed
  have cont: "AE w in M. continuous_on {0..T} (\<lambda>t. J i c t w)"
    if "i \<in> (UNIV::'i set)" and c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note d = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    show ?thesis using d(6) by eventually_elim (auto intro: continuous_on_subset)
  qed
  have cls: "J i c t \<in> ito_horizon.ito_integral_at M F (X i) (\<lambda>t _. t) (case_prod (P i c)) t"
    if "i \<in> (UNIV::'i set)" and c: "c \<in> Basis" and t: "t \<in> {0..T}" for i c t
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note d = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    show ?thesis using d(7)[OF t] .
  qed
  have coord: "?N t w \<bullet> c = (\<Sum>i\<in>(UNIV::'i set). J i c t w)"
    if c: "c \<in> Basis" and t: "t \<in> {0..T}" for c t w
    by (simp add: inner_Basis_sum_scaleR[OF c])
  have fin: "finite (UNIV::'i set)" by simp
  have N2: "?N \<in> ito_S2v_space T"
    by (rule orthogonal.ito_vec_integral_process_prefix_S2
      [where S=UNIV and u=T and P=P and I=J and J="?N", OF fin horizon_nonnegative en ad cont cls coord])
  show ?thesis
  proof (rule ito_S2v_spaceI)
    fix c :: 'v assume c: "c \<in> Basis"
    have x2: "(\<lambda>_ w. \<xi> w \<bullet> c) \<in> ito_S2_space T"
      by (rule ito_S2_const)
        (use initial_measurable ito_L2_space_inner_Basis[OF measurable_F_imp_M[OF initial_measurable] initial_L2 c]
          in measurable)
    have n2: "(\<lambda>t w. \<Sum>i\<in>UNIV. J i c t w) \<in> ito_S2_space T"
    proof -
      have e: "(\<lambda>t w. ?N t w \<bullet> c) = (\<lambda>t w. \<Sum>i\<in>UNIV. J i c t w)"
        by (rule ext)+ (simp add: inner_Basis_sum_scaleR[OF c])
      have h: "(\<lambda>t w. ?N t w \<bullet> c) \<in> ito_S2_space T" by (rule ito_S2v_spaceD[OF N2 c])
      show ?thesis by (subst e[symmetric]) (rule h)
    qed
    have xd: "(\<lambda>t w. \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w) \<in> ito_S2_space T"
      by (rule multi_ito_S2_add[OF x2 d2[OF c]])
    have hsum: "(\<lambda>t w. \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)) \<in> ito_S2_space T"
      by (rule multi_ito_S2_add[OF xd n2])
    have eqU: "(\<lambda>t w. U t w \<bullet> c) =
        (\<lambda>t w. \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w))"
      by (rule ext)+ (simp add: Uc[OF c])
    show "(\<lambda>t w. U t w \<bullet> c) \<in> ito_S2_space T" by (subst eqU) (rule hsum)
  qed
qed
definition brownian_multi_picard_md_step where
  "brownian_multi_picard_md_step Y = (SOME U. brownian_multi_picard_md_rep Y U)"

lemma brownian_multi_picard_md_step:
  assumes Y: "Y \<in> ito_S2v_space T"
  shows "brownian_multi_picard_md_rep Y (brownian_multi_picard_md_step Y)"
    "brownian_multi_picard_md_step Y \<in> ito_S2v_space T"
proof -
  obtain U where "brownian_multi_picard_md_rep Y U"
    by (rule brownian_multi_picard_md_rep_exists[OF Y])
  then show r: "brownian_multi_picard_md_rep Y (brownian_multi_picard_md_step Y)"
    unfolding brownian_multi_picard_md_step_def by (rule someI[where P="brownian_multi_picard_md_rep Y"])
  show "brownian_multi_picard_md_step Y \<in> ito_S2v_space T"
    by (rule brownian_multi_picard_md_rep_S2[OF Y r])
qed

lemma brownian_multi_picard_md_rep_initial:
  assumes U: "brownian_multi_picard_md_rep Y U"
  shows "U 0 w = \<xi> w"
proof -
  obtain B P J where Jw: "\<And>i c. c \<in> Basis \<Longrightarrow>
      ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Uc: "\<And>c t w. c \<in> Basis \<Longrightarrow>
      U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
    by (rule brownian_multi_picard_md_repE[OF U]) blast
  have zj: "J i c 0 w = 0" if c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note d = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    show ?thesis using d(3) by simp
  qed
  have eqc: "U 0 w \<bullet> c = \<xi> w \<bullet> c" if c: "c \<in> Basis" for c
  proof -
    have "U 0 w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) 0 w + (\<Sum>i\<in>UNIV. J i c 0 w)"
      using Uc[OF c] .
    then show ?thesis using zj[OF c] by simp
  qed
  have "U 0 w = (\<Sum>c\<in>Basis. (U 0 w \<bullet> c) *\<^sub>R c)"
    by (rule euclidean_representation[symmetric])
  also have "\<dots> = (\<Sum>c\<in>Basis. (\<xi> w \<bullet> c) *\<^sub>R c)" by (intro sum.cong refl) (simp add: eqc)
  also have "\<dots> = \<xi> w" by (rule euclidean_representation)
  finally show ?thesis .
qed

lemma brownian_multi_picard_md_rep_zero_horizon:
  assumes T0: "T = 0" and U: "brownian_multi_picard_md_rep Y U" and t: "0 \<le> t"
  shows "U t w = \<xi> w"
proof -
  obtain B P J where Jw: "\<And>i c. c \<in> Basis \<Longrightarrow>
      ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Uc: "\<And>c t w. c \<in> Basis \<Longrightarrow>
      U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
    by (rule brownian_multi_picard_md_repE[OF U]) blast
  have mt: "min t T = 0" using T0 t by simp
  have zj: "J i c t w = 0" if c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note d = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    have h1: "J i c t = J i c T" by (rule d(4)) (use T0 t in simp)
    have h3: "J i c 0 w = 0" using d(3) by simp
    show ?thesis using h1 T0 h3 by simp
  qed
  have eqc: "U t w \<bullet> c = \<xi> w \<bullet> c" if c: "c \<in> Basis" for c
  proof -
    have "U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
      using Uc[OF c] .
    then show ?thesis using mt zj[OF c] by (simp add: ito_drift_prefix_def set_lebesgue_integral_def)
  qed
  have "U t w = (\<Sum>c\<in>Basis. (U t w \<bullet> c) *\<^sub>R c)"
    by (rule euclidean_representation[symmetric])
  also have "\<dots> = (\<Sum>c\<in>Basis. (\<xi> w \<bullet> c) *\<^sub>R c)" by (intro sum.cong refl) (simp add: eqc)
  also have "\<dots> = \<xi> w" by (rule euclidean_representation)
  finally show ?thesis .
qed

lemma brownian_multi_picard_md_rep_diff_prefix_volterra:
  assumes Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T"
    and Urep: "brownian_multi_picard_md_rep Y U"
    and Vrep: "brownian_multi_picard_md_rep Z V"
    and u: "u \<in> {0..T}"
  shows "(\<lambda>t w. U t w - V t w) \<in> ito_S2v_space u"
    and "ito_S2v_moment M u (\<lambda>t w. U t w - V t w)
      \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) *
        (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))"
proof -
  (* representative data of U (drift B, diffusion P, integral J) *)
  obtain B P J where
    Bp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    and Beq: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    and Jw: "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T
      (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Uc: "\<And>c t w. c \<in> Basis \<Longrightarrow>
      U t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w)"
    by (rule brownian_multi_picard_md_repE[OF Urep]) blast
  (* representative data of V (drift E, diffusion Q, integral K) *)
  obtain E Q K where
    Ep: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (E c)"
    and Eeq: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. E c t w = b t (Z t w) \<bullet> c"
    and Kw: "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T
      (\<lambda>s x. \<sigma> i s x \<bullet> c) Z (Q i c) (K i c)"
    and Vc: "\<And>c t w. c \<in> Basis \<Longrightarrow>
      V t w \<bullet> c = \<xi> w \<bullet> c + ito_drift_prefix T (E c) t w + (\<Sum>i\<in>UNIV. K i c t w)"
    by (rule brownian_multi_picard_md_repE[OF Vrep]) blast
  let ?G = "\<lambda>t w. Y t w - Z t w"
  let ?R = "\<lambda>t w. U t w - V t w"
  let ?H = "\<lambda>c t w. B c t w - E c t w"                 (* drift difference      *)
  let ?S = "\<lambda>i c t w. P i c t w - Q i c t w"         (* diffusion difference  *)
  let ?Df = "\<lambda>i c t w. J i c t w - K i c t w"        (* integral difference   *)
  let ?Int = "(LINT s:{0..u}|lborel. ito_S2v_moment M s ?G)"

  (* (1) the input difference is in the vector S2 space; this is what turns the
     state Lipschitz bounds into cell bounds for the difference coefficients. *)
  have g2: "?G \<in> ito_S2v_space T"
    by (rule ito_S2v_diff[OF horizon_nonnegative Y Z])

  (* (2) difference coefficients stay predictable. *)
  have Hp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (?H c)"
    by (rule predictable_process.diff_predictable[OF Bp Ep])
  have Sp: "\<And>i c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (?S i c)"
    by (rule predictable_process.diff_predictable)
      (use Jw Kw in \<open>auto simp: ito_sde_integral_witness_def\<close>)

  (* (3) Basis Lipschitz: per-column drift differences. *)
  have eqB: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}.
      ?H c t w = b t (Y t w) \<bullet> c - b t (Z t w) \<bullet> c"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    show "AE w in M. \<forall>t\<in>{0..T}.
        ?H c t w = b t (Y t w) \<bullet> c - b t (Z t w) \<bullet> c"
      using Beq[OF c] Eeq[OF c] by eventually_elim auto
  qed
  have bd: "AE w in M. \<forall>t\<in>{0..T}.
      (\<Sum>c\<in>Basis. (?H c t w)^2) \<le> (Lb * norm (?G t w))^2"
  proof -
    have all: "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}.
        ?H c t w = b t (Y t w) \<bullet> c - b t (Z t w) \<bullet> c"
      by (rule AE_finite_allI[OF finite_Basis]) (rule eqB)
    from all show ?thesis
    proof eventually_elim
      fix w assume e: "\<forall>c\<in>Basis. \<forall>t\<in>{0..T}.
        ?H c t w = b t (Y t w) \<bullet> c - b t (Z t w) \<bullet> c"
      show "\<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (?H c t w)^2) \<le> (Lb * norm (?G t w))^2"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(\<Sum>c\<in>Basis. (?H c t w)^2) = (norm (b t (Y t w) - b t (Z t w)))^2"
          unfolding norm_sq_Basis using e t by (intro sum.cong refl) (auto simp: inner_diff_left)
        also have "\<dots> \<le> (Lb * norm (?G t w))^2"
          by (rule power_mono[OF drift_lipschitz[OF t] norm_ge_zero])
        finally show "(\<Sum>c\<in>Basis. (?H c t w)^2) \<le> (Lb * norm (?G t w))^2" .
      qed
    qed
  qed

  (* (4) Basis Lipschitz: per-driver, per-column diffusion differences. *)
  have eqS: "\<And>i c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}.
      ?S i c t w = \<sigma> i t (Y t w) \<bullet> c - \<sigma> i t (Z t w) \<bullet> c"
  proof -
    fix i :: 'i and c :: 'v assume c: "c \<in> Basis"
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro
          horizon_nonnegative)
    show "AE w in M. \<forall>t\<in>{0..T}.
        ?S i c t w = \<sigma> i t (Y t w) \<bullet> c - \<sigma> i t (Z t w) \<bullet> c"
      using Hi.ito_sde_integral_witnessD(1)[OF Jw[OF c]]
        Hi.ito_sde_integral_witnessD(1)[OF Kw[OF c]]
      by eventually_elim auto
  qed
  have pd: "\<And>i. AE w in M. \<forall>t\<in>{0..T}.
      (\<Sum>c\<in>Basis. (?S i c t w)^2) \<le> (Lc i * norm (?G t w))^2"
  proof -
    fix i :: 'i
    have all: "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}.
        ?S i c t w = \<sigma> i t (Y t w) \<bullet> c - \<sigma> i t (Z t w) \<bullet> c"
      by (rule AE_finite_allI[OF finite_Basis]) (rule eqS)
    from all show "AE w in M. \<forall>t\<in>{0..T}.
        (\<Sum>c\<in>Basis. (?S i c t w)^2) \<le> (Lc i * norm (?G t w))^2"
    proof eventually_elim
      fix w assume e: "\<forall>c\<in>Basis. \<forall>t\<in>{0..T}.
        ?S i c t w = \<sigma> i t (Y t w) \<bullet> c - \<sigma> i t (Z t w) \<bullet> c"
      show "\<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (?S i c t w)^2) \<le> (Lc i * norm (?G t w))^2"
      proof
        fix t assume t: "t \<in> {0..T}"
        have "(\<Sum>c\<in>Basis. (?S i c t w)^2)
            = (norm (\<sigma> i t (Y t w) - \<sigma> i t (Z t w)))^2"
          unfolding norm_sq_Basis using e t by (intro sum.cong refl) (auto simp: inner_diff_left)
        also have "\<dots> \<le> (Lc i * norm (?G t w))^2"
          by (rule power_mono[OF column_lipschitz[OF t] norm_ge_zero])
        finally show "(\<Sum>c\<in>Basis. (?S i c t w)^2) \<le> (Lc i * norm (?G t w))^2" .
      qed
    qed
  qed

  (* (5) ACTUAL scalar path integrability of both drift coordinate processes on
     {0<..T}. Obtained from predictability + the real compact bound, i.e. from
     ito_predictable_drift_prefix, NOT from any S2v membership of U or V (that
     would be circular: rep_S2 is what we are about to feed). *)
  have dBint: "\<And>c. c \<in> Basis \<Longrightarrow>
      AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B c s w)"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    have bnd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B c t w\<bar> \<le> Kb * (1 + ito_S2v_sup T Y w)"
      by (rule multi_input_bound[OF Y Beq[OF c] constants_nonnegative(2)
            multi_drift_coordinate_growth[OF _ c]])
    from ito_predictable_drift_prefix[OF horizon_nonnegative Bp[OF c] bnd]
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B c s w)"
      by eventually_elim blast
  qed
  have dEint: "\<And>c. c \<in> Basis \<Longrightarrow>
      AE w in M. set_integrable lborel {0<..T} (\<lambda>s. E c s w)"
  proof -
    fix c :: 'v assume c: "c \<in> Basis"
    have bnd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>E c t w\<bar> \<le> Kb * (1 + ito_S2v_sup T Z w)"
      by (rule multi_input_bound[OF Z Eeq[OF c] constants_nonnegative(2)
            multi_drift_coordinate_growth[OF _ c]])
    from ito_predictable_drift_prefix[OF horizon_nonnegative Ep[OF c] bnd]
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. E c s w)"
      by eventually_elim blast
  qed
  (* one common simultaneous compact event over all basis columns *)
  have pintB: "AE w in M. \<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w)"
    by (rule AE_finite_allI[OF finite_Basis]) (rule dBint)
  have pintE: "AE w in M. \<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. E c s w)"
    by (rule AE_finite_allI[OF finite_Basis]) (rule dEint)

  (* (6) drift linearity: prefix of the difference = difference of prefixes.
     Same clock T and same driver index i; set_integrable_subset restricts the
     path integrability from {0<..T} to {0<..t}, t <= T. *)
  have eqR: "AE w in M. \<forall>t\<in>{0..T}. \<forall>c\<in>Basis.
      ?R t w \<bullet> c = ito_drift_prefix T (?H c) t w + (\<Sum>i\<in>UNIV. ?Df i c t w)"
    using pintB pintE
  proof eventually_elim
    fix w assume iB: "\<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w)"
      and iE: "\<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. E c s w)"
    show "\<forall>t\<in>{0..T}. \<forall>c\<in>Basis.
        ?R t w \<bullet> c = ito_drift_prefix T (?H c) t w + (\<Sum>i\<in>UNIV. ?Df i c t w)"
    proof
      fix t assume t: "t \<in> {0..T}"
      show "\<forall>c\<in>Basis.
          ?R t w \<bullet> c = ito_drift_prefix T (?H c) t w + (\<Sum>i\<in>UNIV. ?Df i c t w)"
      proof
        fix c :: 'v assume c: "c \<in> Basis"
        have tT: "t \<le> T" using t by simp
        have bi: "set_integrable lborel {0<..t} (\<lambda>s. B c s w)"
          by (rule set_integrable_subset[OF iB[rule_format, OF c]], use tT in auto)
        have ei: "set_integrable lborel {0<..t} (\<lambda>s. E c s w)"
          by (rule set_integrable_subset[OF iE[rule_format, OF c]], use tT in auto)
        (* drift prefix of the coefficient difference *)
        have lin: "ito_drift_prefix T (?H c) t w
            = ito_drift_prefix T (B c) t w - ito_drift_prefix T (E c) t w"
        proof -
          have int: "(LINT s:{0<..t}|lborel. B c s w - E c s w)
              = (LINT s:{0<..t}|lborel. B c s w) - (LINT s:{0<..t}|lborel. E c s w)"
            by (rule set_integral_diff(2)[OF bi ei])
          then show ?thesis
            unfolding ito_drift_prefix_def min.absorb1[OF tT] minus_fun_def
            by (simp only: int)
        qed
        (* subtract the two representative coordinate equations *)
        have split: "?R t w \<bullet> c
            = ((\<xi> w \<bullet> c) + ito_drift_prefix T (B c) t w + (\<Sum>i\<in>UNIV. J i c t w))
              - ((\<xi> w \<bullet> c) + ito_drift_prefix T (E c) t w + (\<Sum>i\<in>UNIV. K i c t w))"
          by (simp add: inner_diff_left Uc[OF c] Vc[OF c])
        also have "\<dots> = ito_drift_prefix T (?H c) t w + (\<Sum>i\<in>UNIV. ?Df i c t w)"
          by (simp add: lin sum_subtractf minus_fun_def algebra_simps)
        finally show "?R t w \<bullet> c
            = ito_drift_prefix T (?H c) t w + (\<Sum>i\<in>UNIV. ?Df i c t w)" .
      qed
    qed
  qed

  (* (7) the difference integral is in the SAME actual prefix class of the SAME
     component horizon X i: ito_integral_at_input_linear at 1 and -1. Both
     witness energies (clause 2 of ito_sde_integral_witnessD) and both prefix
     class memberships (clause 7) are supplied per component. *)
  have clsD: "\<And>i c t. c \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      ?Df i c t \<in> ito_horizon.ito_integral_at M F (X i) (\<lambda>t _. t)
        (case_prod (?S i c)) t"
  proof -
    fix i :: 'i and bc :: 'v and t :: real
    assume bc: "bc \<in> Basis" and t: "t \<in> {0..T}"
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro
          horizon_nonnegative)
    note Jd = Hi.ito_sde_integral_witnessD[OF Jw[OF bc]]
    note Kd = Hi.ito_sde_integral_witnessD[OF Kw[OF bc]]
    have lin: "(\<lambda>w. 1 * J i bc t w + -1 * K i bc t w)
        \<in> Hi.ito_integral_at
            (\<lambda>z. 1 * case_prod (P i bc) z + -1 * case_prod (Q i bc) z) t"
      by (rule Hi.ito_integral_at_input_linear[where c=1 and d="-1",
            OF t Jd(2) Kd(2) Jd(7)[OF t] Kd(7)[OF t]])
    show "?Df i bc t \<in> ito_horizon.ito_integral_at M F (X i) (\<lambda>t _. t)
        (case_prod (?S i bc)) t"
      using lin by (simp add: minus_fun_def case_prod_unfold)
  qed
  (* adaptedness of the difference: progressive -> adapted -> adapted_real_diff ->
     adapted_on {0..T} *)
  have adD: "\<And>i c. c \<in> Basis \<Longrightarrow> adapted_on {0..T} F (?Df i c) borel"
  proof -
    fix i :: 'i and c :: 'v assume c: "c \<in> Basis"
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro
          horizon_nonnegative)
    note Jd = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    note Kd = Hi.ito_sde_integral_witnessD[OF Kw[OF c]]
    interpret Jp: progressive_process M F 0 "J i c" by (rule Jd(5))
    interpret Kp: progressive_process M F 0 "K i c" by (rule Kd(5))
    have ja: "adapted F (J i c) borel"
      using Jp.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    have ka: "adapted F (K i c) borel"
      using Kp.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    have d: "adapted F (\<lambda>t w. J i c t w - K i c t w) borel"
      by (rule adapted_real_diff[OF ja ka])
    show "adapted_on {0..T} F (?Df i c) borel"
    proof (rule adapted_on_mono[where J="{0..}"])
      show "adapted_on {0..} F (\<lambda>t w. J i c t w - K i c t w) borel"
        by (subst adapted_def[symmetric]) (rule d)
      show "{0..T} \<subseteq> {0..}" using horizon_nonnegative by auto
    qed
  qed
  (* AE continuity of the difference on the prefix *)
  have cnD: "\<And>i c. c \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..T} (\<lambda>t. ?Df i c t w)"
  proof -
    fix i :: 'i and c :: 'v assume c: "c \<in> Basis"
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro
          horizon_nonnegative)
    note Jd = Hi.ito_sde_integral_witnessD[OF Jw[OF c]]
    note Kd = Hi.ito_sde_integral_witnessD[OF Kw[OF c]]
    have jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J i c t w)"
      using Jd(6) by eventually_elim (auto intro: continuous_on_subset)
    have kc: "AE w in M. continuous_on {0..T} (\<lambda>t. K i c t w)"
      using Kd(6) by eventually_elim (auto intro: continuous_on_subset)
    show "AE w in M. continuous_on {0..T} (\<lambda>t. ?Df i c t w)"
      using jc kc
    proof eventually_elim
      fix w assume a: "continuous_on {0..T} (\<lambda>t. J i c t w)"
        and b: "continuous_on {0..T} (\<lambda>t. K i c t w)"
      show "continuous_on {0..T} (\<lambda>t. J i c t w - K i c t w)"
        by (intro continuous_intros a b)
    qed
  qed

  (* (8) adaptedness of the vector difference R. This is the only place where
     the landed rep_S2 is used, and exactly for its raw adapted_on {0..T}
     destructor: the locale's rep gives no F0/adapted data on its own. *)
  have U2: "U \<in> ito_S2v_space T" by (rule brownian_multi_picard_md_rep_S2[OF Y Urep])
  have V2: "V \<in> ito_S2v_space T" by (rule brownian_multi_picard_md_rep_S2[OF Z Vrep])
  have R2T: "?R \<in> ito_S2v_space T"
    by (rule ito_S2v_diff[OF horizon_nonnegative U2 V2])
  have Ra: "adapted_on {0..T} F ?R borel" by (rule ito_S2v_adapted[OF R2T])

  (* (9) instantiate the checked prefix Volterra estimate with S = UNIV. *)
  note vol = brownian_multi_picard_md_diff_prefix_volterra
    [where S=UNIV and G="?G" and R="?R" and B="?H" and P="?S" and I="?Df"]
  note v1 = vol(1)[OF u g2 constants_nonnegative(1) constants_nonnegative(4)
    Hp Sp bd pd adD cnD clsD Ra eqR]
  note v2 = vol(2)[OF u g2 constants_nonnegative(1) constants_nonnegative(4)
    Hp Sp bd pd adD cnD clsD Ra eqR]
  show "(\<lambda>t w. U t w - V t w) \<in> ito_S2v_space u" by (rule v1)
  show "ito_S2v_moment M u (\<lambda>t w. U t w - V t w)
      \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * ?Int"
    by (rule v2)
qed

lemma brownian_multi_picard_md_step_diff_prefix_volterra:
  assumes Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T"
    and u: "u \<in> {0..T}"
  shows "(\<lambda>t w. brownian_multi_picard_md_step Y t w - brownian_multi_picard_md_step Z t w)
      \<in> ito_S2v_space u"
    and "ito_S2v_moment M u
        (\<lambda>t w. brownian_multi_picard_md_step Y t w - brownian_multi_picard_md_step Z t w)
      \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) *
        (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))"
proof -
  have stepY: "brownian_multi_picard_md_rep Y (brownian_multi_picard_md_step Y)"
    by (rule brownian_multi_picard_md_step(1)[OF Y])
  have stepZ: "brownian_multi_picard_md_rep Z (brownian_multi_picard_md_step Z)"
    by (rule brownian_multi_picard_md_step(1)[OF Z])
  note d = brownian_multi_picard_md_rep_diff_prefix_volterra[OF Y Z stepY stepZ u]
  show "(\<lambda>t w. brownian_multi_picard_md_step Y t w - brownian_multi_picard_md_step Z t w)
      \<in> ito_S2v_space u" by (rule d(1))
  show "ito_S2v_moment M u
        (\<lambda>t w. brownian_multi_picard_md_step Y t w - brownian_multi_picard_md_step Z t w)
      \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) *
        (LINT s:{0..u}|lborel. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w))"
    by (rule d(2))
qed

(* MD.5 unit 1: iterate closure and prefix factorial bound (ASCII input, verified) *)
definition brownian_multi_picard_md_iterate where
  "brownian_multi_picard_md_iterate n =
    (brownian_multi_picard_md_step ^^ n) (\<lambda>_. \<xi>)"

lemma brownian_multi_picard_md_iterate_S2:
  "brownian_multi_picard_md_iterate n \<in> ito_S2v_space T"
proof (induction n)
  case 0
  show ?case unfolding brownian_multi_picard_md_iterate_def
    using ito_S2v_const[OF initial_measurable initial_L2] by simp
next
  case (Suc n)
  then show ?case unfolding brownian_multi_picard_md_iterate_def
    by (simp add: brownian_multi_picard_md_step(2))
qed

lemma brownian_multi_picard_md_iterate_factorial:
  assumes u: "u \<in> {0..T}"
  shows "ito_S2v_moment M u
      (\<lambda>t w. brownian_multi_picard_md_iterate (Suc n) t w -
        brownian_multi_picard_md_iterate n t w)
    \<le> ito_S2v_moment M T
      (\<lambda>t w. brownian_multi_picard_md_iterate 1 t w -
        brownian_multi_picard_md_iterate 0 t w) *
      (2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * u)^n / fact n"
proof -
  let ?Y = "brownian_multi_picard_md_iterate"
  let ?C = "2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2))"
  let ?f = "\<lambda>n u. ito_S2v_moment M u (\<lambda>t w. ?Y (Suc n) t w - ?Y n t w)"
  note S = brownian_multi_picard_md_iterate_S2
  have T0: "0 \<le> T" by (rule horizon_nonnegative)
  have T: "T \<in> {0..T}" using T0 by simp
  have sum0: "0 \<le> (\<Sum>i\<in>UNIV. (Lc i)^2)" by (rule sum_nonneg) simp
  have C: "0 \<le> ?C" using T0 sum0
    by (intro mult_nonneg_nonneg) (auto simp: zero_le_power2)
  have diffS: "(\<lambda>t w. ?Y (Suc n) t w - ?Y n t w) \<in> ito_S2v_space T" for n
    by (rule ito_S2v_diff[OF T0 S S])
  have intg: "set_integrable lborel {0..u} (?f n)" if "u \<in> {0..T}" for n u
    by (rule ito_S2v_moment_integrable[OF diffS that])
  have basef: "?f 0 u \<le> ?f 0 T" if "u \<in> {0..T}" for u
    by (rule ito_S2v_moment_mono[OF diffS that T]) (use that in simp)
  have recur: "?f (Suc n) u \<le> ?C * (LINT s:{0..u}|lborel. ?f n s)"
    if u: "u \<in> {0..T}" for n u
  proof -
    have nn: "0 \<le> (LINT s:{0..u}|lborel. ?f n s)"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: indicator_def)
    have rec: "?f (Suc n) u \<le>
        2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * (LINT s:{0..u}|lborel. ?f n s)"
    proof -
      have eq: "?f (Suc n) u = ito_S2v_moment M u
          (\<lambda>t w. brownian_multi_picard_md_step (?Y (Suc n)) t w -
            brownian_multi_picard_md_step (?Y n) t w)"
        by (simp add: brownian_multi_picard_md_iterate_def)
      have le: "ito_S2v_moment M u
            (\<lambda>t w. brownian_multi_picard_md_step (?Y (Suc n)) t w -
              brownian_multi_picard_md_step (?Y n) t w)
          \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) *
            (LINT s:{0..u}|lborel. ito_S2v_moment M s
              (\<lambda>t w. ?Y (Suc n) t w - ?Y n t w))"
        by (rule brownian_multi_picard_md_step_diff_prefix_volterra(2)[OF S S u])
      show ?thesis using eq le by simp
    qed
    have kC: "2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) \<le> ?C"
    proof -
      have b0: "0 \<le> Lb^2" by simp
      have le: "u * Lb^2 \<le> T * Lb^2" using u b0 by (intro mult_right_mono) auto
      have le2: "u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)
          \<le> T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)" by (rule add_right_mono[OF le])
      show ?thesis
      proof (rule mult_left_mono[OF le2])
        show "0 \<le> (2::real)" by simp
      qed
    qed
    show ?thesis
    proof (rule order_trans[OF rec])
      show "2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * (LINT s:{0..u}|lborel. ?f n s)
          \<le> ?C * (LINT s:{0..u}|lborel. ?f n s)"
        by (rule mult_right_mono[OF kC nn])
    qed
  qed
  have one: "(1::nat) = Suc 0" by simp
  show ?thesis
    unfolding one
    by (rule ito_volterra_iterate[where f="?f", OF C intg basef recur u])
qed

lemma brownian_multi_picard_md_iterate_initial:
  "brownian_multi_picard_md_iterate (Suc n) 0 w = \<xi> w"
proof (rule brownian_multi_picard_md_rep_initial)
  show "brownian_multi_picard_md_rep (brownian_multi_picard_md_iterate n)
      (brownian_multi_picard_md_iterate (Suc n))"
    using brownian_multi_picard_md_step(1)[OF brownian_multi_picard_md_iterate_S2]
    by (simp add: brownian_multi_picard_md_iterate_def)
qed

lemma brownian_multi_picard_md_iterate_zero_horizon:
  assumes T0: "T = 0" and t: "0 \<le> t"
  shows "brownian_multi_picard_md_iterate n t w = \<xi> w"
proof (induction n)
  case 0
  show ?case unfolding brownian_multi_picard_md_iterate_def by simp
next
  case (Suc n)
  show ?case
  proof (rule brownian_multi_picard_md_rep_zero_horizon[OF T0])
    show "brownian_multi_picard_md_rep (brownian_multi_picard_md_iterate n)
        (brownian_multi_picard_md_iterate (Suc n))"
      using brownian_multi_picard_md_step(1)[OF brownian_multi_picard_md_iterate_S2]
      by (simp add: brownian_multi_picard_md_iterate_def)
    show "0 \<le> t" by (rule t)
  qed
qed

(* MD.5 unit 2: actual S2v limit and compact-AE fixedness *)
lemma brownian_multi_picard_md_iterate_limit:
  obtains Z where
    "Z \<in> ito_S2v_space T"
    "(\<lambda>n. ito_S2v_moment M T
      (\<lambda>t w. brownian_multi_picard_md_iterate n t w - Z t w))
      \<longlonglongrightarrow> 0"
proof -
  let ?Y = "brownian_multi_picard_md_iterate"
  let ?C = "2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2))"
  let ?f = "\<lambda>n u. ito_S2v_moment M u (\<lambda>t w. ?Y (Suc n) t w - ?Y n t w)"
  note S = brownian_multi_picard_md_iterate_S2
  have T0: "0 \<le> T" by (rule horizon_nonnegative)
  have T: "T \<in> {0..T}" using T0 by simp
  have sum0: "0 \<le> (\<Sum>i\<in>UNIV. (Lc i)^2)" by (rule sum_nonneg) simp
  have C: "0 \<le> ?C" using T0 sum0
    by (intro mult_nonneg_nonneg) (auto simp: zero_le_power2)
  have summ: "summable (\<lambda>n. sqrt (?f n T))"
  proof (rule summable_comparison_test'[OF summable_sqrt_exp_series[of "?C * T" "?f 0 T"]])
    show "0 \<le> ?C * T" using C T0 by simp
    show "0 \<le> ?f 0 T" by simp
    fix n :: nat
    show "norm (sqrt (?f n T)) \<le> sqrt (?f 0 T * (?C * T)^n / fact n)"
      using brownian_multi_picard_md_iterate_factorial[OF T, of n]
      by (simp add: real_sqrt_le_mono)
  qed
  obtain Z where Zin: "Z \<in> ito_S2v_space T"
    and lim: "(\<lambda>n. ito_S2v_moment M T
      (\<lambda>t w. brownian_multi_picard_md_iterate n t w - Z t w)) \<longlonglongrightarrow> 0"
    by (rule ito_S2v_summable_limit[OF T0 S summ]) blast
  show ?thesis by (rule that[OF Zin lim])
qed

lemma brownian_multi_picard_md_step_diff_prefix_sup:
  assumes Y: "Y \<in> ito_S2v_space T" and Z: "Z \<in> ito_S2v_space T"
  shows "ito_S2v_moment M T
      (\<lambda>t w. brownian_multi_picard_md_step Y t w - brownian_multi_picard_md_step Z t w)
    \<le> 2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * T *
      ito_S2v_moment M T (\<lambda>t w. Y t w - Z t w)"
proof -
  let ?m = "\<lambda>s. ito_S2v_moment M s (\<lambda>t w. Y t w - Z t w)"
  let ?k = "2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2))"
  note g2 = ito_S2v_diff[OF horizon_nonnegative Y Z]
  have T: "T \<in> {0..T}" using horizon_nonnegative by simp
  have sum0: "0 \<le> (\<Sum>i\<in>UNIV. (Lc i)^2)" by (rule sum_nonneg) simp
  interpret R: finite_measure "restrict_space lborel {0..T}"
    by (rule finite_measureI) (simp add: space_restrict_space emeasure_restrict_space horizon_nonnegative)
  have c: "set_integrable lborel {0..T} (\<lambda>_. ?m T)"
    by (simp add: set_integrable_eq R.integrable_const)
  have "(LINT s:{0..T}|lborel. ?m s) \<le> (LINT s:{0..T}|lborel. ?m T)"
  proof (rule set_integral_mono[OF ito_S2v_moment_integrable[OF g2 T] c])
    fix s assume "s \<in> {0..T}"
    then show "?m s \<le> ?m T" by (intro ito_S2v_moment_mono[OF g2 _ T]) auto
  qed
  then have le: "(LINT s:{0..T}|lborel. ?m s) \<le> T * ?m T"
    by (simp add: set_integral_const horizon_nonnegative mult.commute)
  have k: "0 \<le> ?k" using horizon_nonnegative sum0
    by (intro mult_nonneg_nonneg) (auto simp: zero_le_power2)
  from order_trans[OF brownian_multi_picard_md_step_diff_prefix_volterra(2)[OF Y Z T]
    mult_left_mono[OF le k]]
  show ?thesis by (simp add: algebra_simps)
qed

lemma brownian_multi_picard_md_iterate_limit_fixed:
  assumes Z: "Z \<in> ito_S2v_space T"
    and lim: "(\<lambda>n. ito_S2v_moment M T
      (\<lambda>t w. brownian_multi_picard_md_iterate n t w - Z t w))
      \<longlonglongrightarrow> 0"
  shows "AE w in M. \<forall>t\<in>{0..T}. brownian_multi_picard_md_step Z t w = Z t w"
proof -
  let ?Y = "brownian_multi_picard_md_iterate"
  let ?k = "2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * T"
  note S = brownian_multi_picard_md_iterate_S2
  have T0: "0 \<le> T" by (rule horizon_nonnegative)
  have U2: "brownian_multi_picard_md_step Z \<in> ito_S2v_space T"
    by (rule brownian_multi_picard_md_step(2)[OF Z])
  have limU: "(\<lambda>n. ito_S2v_moment M T
      (\<lambda>t w. ?Y (Suc n) t w - brownian_multi_picard_md_step Z t w))
      \<longlonglongrightarrow> 0"
  proof (rule tendsto_sandwich[where f="\<lambda>_. 0"
      and h="\<lambda>n. ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"])
    show "\<forall>\<^sub>F n in sequentially. 0 \<le> ito_S2v_moment M T
        (\<lambda>t w. ?Y (Suc n) t w - brownian_multi_picard_md_step Z t w)"
      by simp
    show "\<forall>\<^sub>F n in sequentially. ito_S2v_moment M T
        (\<lambda>t w. ?Y (Suc n) t w - brownian_multi_picard_md_step Z t w)
        \<le> ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"
    proof (rule always_eventually, rule allI)
      fix n
      have eq: "?Y (Suc n) = brownian_multi_picard_md_step (?Y n)"
        by (simp add: brownian_multi_picard_md_iterate_def)
      have step: "ito_S2v_moment M T
            (\<lambda>t w. brownian_multi_picard_md_step (?Y n) t w - brownian_multi_picard_md_step Z t w)
          \<le> ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"
        by (rule brownian_multi_picard_md_step_diff_prefix_sup[OF S Z])
      show "ito_S2v_moment M T
          (\<lambda>t w. ?Y (Suc n) t w - brownian_multi_picard_md_step Z t w)
          \<le> ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w)"
        using step eq by simp
    qed
    show "(\<lambda>_. 0) \<longlonglongrightarrow> (0::real)" by simp
    show "(\<lambda>n. ?k * ito_S2v_moment M T (\<lambda>t w. ?Y n t w - Z t w))
        \<longlonglongrightarrow> 0"
      using tendsto_mult_right_zero[OF lim, of ?k] by simp
  qed
  have limZ: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. ?Y (Suc n) t w - Z t w))
      \<longlonglongrightarrow> 0"
    using LIMSEQ_Suc[OF lim] by simp
  show ?thesis by (rule ito_S2v_limit_unique[OF T0 S U2 Z limU limZ])
qed

subsection \<open>Strong solutions on a finite horizon\<close>

lemma brownian_multi_picard_md_rep_equation:
  assumes Y: "Y \<in> ito_S2v_space T" and U: "brownian_multi_picard_md_rep Y U"
  obtains P J where
    "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
proof -
  obtain B P J where Bp: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)"
    and Beq: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c"
    and J: "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Ueq: "U = (\<lambda>t w. \<xi> w + (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c))"
    by (rule brownian_multi_picard_md_repE[OF U]) blast
  have bd: "AE w in M. \<forall>t\<in>{0..T}. \<bar>B c t w\<bar> \<le> Kb * (1 + ito_S2v_sup T Y w)" if c: "c \<in> Basis" for c
    by (rule multi_input_bound[OF Y Beq[OF c] constants_nonnegative(2) multi_drift_coordinate_growth[OF _ c]])
  have bi: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B c s w)" if c: "c \<in> Basis" for c
    using ito_predictable_drift_prefix[OF horizon_nonnegative Bp[OF c] bd[OF c]] by eventually_elim blast
  have ae: "AE w in M. \<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and>
      (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
  proof (rule AE_finite_allI[OF finite_Basis])
    fix c :: 'v assume c: "c \<in> Basis"
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and> (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
      using bi[OF c] Beq[OF c] by eventually_elim auto
  qed
  have coord: "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w) \<bullet> c) \<and>
      (LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) = ito_drift_prefix T (B c) t w"
    if h: "\<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and> (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
      and c: "c \<in> Basis" and t: "t \<in> {0..T}" for w c t
  proof
    have bi: "set_integrable lborel {0<..t} (\<lambda>s. B c s w)"
      by (rule set_integrable_subset[of _ "{0<..T}"]) (use h c t in auto)
    have e: "\<And>s. s \<in> {0<..t} \<Longrightarrow> b s (Y s w) \<bullet> c = B c s w" using h c t by auto
    show "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w) \<bullet> c)"
      using bi set_integrable_cong[of lborel lborel "{0<..t}" "{0<..t}" "\<lambda>s. b s (Y s w) \<bullet> c" "\<lambda>s. B c s w"] e
      by simp
    have "(LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) = (LINT s:{0<..t}|lborel. B c s w)"
      by (rule set_lebesgue_integral_cong) (use e in auto)
    then show "(LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) = ito_drift_prefix T (B c) t w"
      using t by (simp add: ito_drift_prefix_def min.absorb1)
  qed
  show thesis
  proof (rule that[OF J])
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
      using ae by eventually_elim
        (rule set_integrable_Basis_coordinates, use coord horizon_nonnegative in auto)
    show "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      using ae
    proof eventually_elim
      fix w assume h: "\<forall>c\<in>Basis. set_integrable lborel {0<..T} (\<lambda>s. B c s w) \<and> (\<forall>t\<in>{0..T}. B c t w = b t (Y t w) \<bullet> c)"
      show "\<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      proof
        fix t assume t: "t \<in> {0..T}"
        have i: "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w))"
          by (rule set_integrable_Basis_coordinates) (use coord[OF h _ t] in blast)
        have "(LINT s:{0<..t}|lborel. b s (Y s w)) = (\<Sum>c\<in>Basis. ((LINT s:{0<..t}|lborel. b s (Y s w)) \<bullet> c) *\<^sub>R c)"
          by (rule euclidean_representation[symmetric])
        also have "\<dots> = (\<Sum>c\<in>Basis. ito_drift_prefix T (B c) t w *\<^sub>R c)"
          by (intro sum.cong refl) (simp add: set_integral_inner_Basis[OF i] coord[OF h _ t])
        finally show "U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
          by (simp add: Ueq)
      qed
    qed
  qed
qed

lemma brownian_multi_picard_md_rep_compare:
  assumes P: "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and Q: "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Z (Q i c) (I i c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
    and U: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    and V: "AE w in M. \<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I i c t w) *\<^sub>R c)"
  shows "AE w in M. \<forall>t\<in>{0..T}. U t w = V t w"
proof -
  have fin_UNIV: "finite (UNIV::'i set)" by simp
  have j: "AE w in M. \<forall>i\<in>UNIV. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J i c t w = I i c t w"
  proof (rule AE_finite_allI[OF fin_UNIV])
    fix i :: 'i
    show "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J i c t w = I i c t w"
    proof (rule AE_finite_allI[OF finite_Basis])
      fix c :: 'v assume c: "c \<in> Basis"
      interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
        by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
      show "AE w in M. \<forall>t\<in>{0..T}. J i c t w = I i c t w"
        by (rule Hi.ito_sde_integral_witness_unique[OF P[OF c] Q[OF c]]) (use eq in \<open>eventually_elim, simp\<close>)
    qed
  qed
  from eq U V j show ?thesis
  proof eventually_elim
    fix w assume eq: "\<forall>t\<in>{0..T}. Y t w = Z t w"
      and U: "\<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      and V: "\<forall>t\<in>{0..T}. V t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I i c t w) *\<^sub>R c)"
      and j: "\<forall>i\<in>UNIV. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. J i c t w = I i c t w"
    show "\<forall>t\<in>{0..T}. U t w = V t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "(LINT s:{0<..t}|lborel. b s (Y s w)) = (LINT s:{0<..t}|lborel. b s (Z s w))"
        by (rule set_lebesgue_integral_cong) (use eq t in auto)
      moreover have "(\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c) = (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I i c t w) *\<^sub>R c)"
        using j t by (intro sum.cong) auto
      ultimately show "U t w = V t w" using bspec[OF U t] bspec[OF V t] by simp
    qed
  qed
qed

lemma brownian_multi_picard_md_fixed_iff:
  assumes Y: "Y \<in> ito_S2v_space T" and U: "brownian_multi_picard_md_rep Y U"
  shows "(AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w) \<longleftrightarrow> ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
proof -
  obtain P J where J: "\<And>i c. c \<in> Basis \<Longrightarrow> ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and Ueq: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    by (rule brownian_multi_picard_md_rep_equation[OF Y U]) blast
  have hor: "\<forall>i. ito_horizon M F (X i) (\<lambda>t _. t) T"
  proof
    fix i :: 'i
    show "ito_horizon M F (X i) (\<lambda>t _. t) T"
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
  qed
  show ?thesis unfolding ito_strong_solution_md_on_def
  proof
    assume eq: "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
    have "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      using eq Ueq by eventually_elim auto
    then show "(\<forall>i. ito_horizon M F (X i) (\<lambda>t _. t) T) \<and> \<xi> \<in> borel_measurable (F 0) \<and>
      adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
      (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
      (\<exists>P J. (\<forall>i. \<forall>c\<in>Basis.
          ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)))"
      using hor initial_measurable ito_S2v_adapted[OF Y] ito_S2v_continuous[OF Y] drift J
      by blast
  next
    assume "(\<forall>i. ito_horizon M F (X i) (\<lambda>t _. t) T) \<and> \<xi> \<in> borel_measurable (F 0) \<and>
      adapted_on {0..T} F Y borel \<and> (AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)) \<and>
      (AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))) \<and>
      (\<exists>P J. (\<forall>i. \<forall>c\<in>Basis.
          ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)) \<and>
        (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
          (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)))"
    then obtain Q I where I: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (Q i c) (I i c)"
      and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. I i c t w) *\<^sub>R c)"
      by blast
    show "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
      by (rule brownian_multi_picard_md_rep_compare[OF J _ _ Ueq Yeq]) (use I in auto)
  qed
qed

lemma brownian_multi_strong_solution_md_on_S2_exists:
  obtains Y where "Y \<in> ito_S2v_space T" "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
proof -
  obtain Z where Z: "Z \<in> ito_S2v_space T"
    and lim: "(\<lambda>n. ito_S2v_moment M T (\<lambda>t w. brownian_multi_picard_md_iterate n t w - Z t w))
      \<longlonglongrightarrow> 0"
    by (rule brownian_multi_picard_md_iterate_limit)
  have fixed: "AE w in M. \<forall>t\<in>{0..T}. brownian_multi_picard_md_step Z t w = Z t w"
    by (rule brownian_multi_picard_md_iterate_limit_fixed[OF Z lim])
  show thesis
    by (rule that[OF Z brownian_multi_picard_md_fixed_iff[OF Z brownian_multi_picard_md_step(1)[OF Z], THEN iffD1, OF fixed]])
qed

lemma brownian_multi_strong_solution_md_on_S2_unique:
  assumes Y: "Y \<in> ito_S2v_space T" "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
    and Z: "Z \<in> ito_S2v_space T" "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  note T0 = horizon_nonnegative
  have T: "T \<in> {0..T}" using T0 by simp
  obtain U where U: "brownian_multi_picard_md_rep Y U" by (rule brownian_multi_picard_md_rep_exists[OF Y(1)])
  obtain V where V: "brownian_multi_picard_md_rep Z V" by (rule brownian_multi_picard_md_rep_exists[OF Z(1)])
  have UY: "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
    using brownian_multi_picard_md_fixed_iff[OF Y(1) U] Y(2) by blast
  have VZ: "AE w in M. \<forall>t\<in>{0..T}. V t w = Z t w"
    using brownian_multi_picard_md_fixed_iff[OF Z(1) V] Z(2) by blast
  let ?C = "2 * (T * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2))"
  let ?m = "\<lambda>u. ito_S2v_moment M u (\<lambda>t w. Y t w - Z t w)"
  note YZ = ito_S2v_diff[OF T0 Y(1) Z(1)]
  note UV = ito_S2v_diff[OF T0 brownian_multi_picard_md_rep_S2[OF Y(1) U] brownian_multi_picard_md_rep_S2[OF Z(1) V]]
  have sum0: "0 \<le> (\<Sum>i\<in>UNIV. (Lc i)^2)" by (rule sum_nonneg) simp
  have C: "0 \<le> ?C" using T0 sum0 by (intro mult_nonneg_nonneg) (auto simp: zero_le_power2)
  have "?m T \<le> 0"
  proof (rule ito_volterra_zero[where f="?m", OF C _ _ _ T])
    show "set_integrable lborel {0..u} ?m" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_integrable[OF YZ that])
    show "?m u \<le> ?m T" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_mono[OF YZ that T]) (use that in simp)
    fix u assume u: "u \<in> {0..T}"
    have nn: "0 \<le> (LINT s:{0..u}|lborel. ?m s)"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: indicator_def)
    have "?m u = ito_S2v_moment M u (\<lambda>t w. U t w - V t w)"
      by (rule ito_S2v_moment_cong_AE[OF YZ UV u]) (use UY VZ in \<open>eventually_elim, use u in auto\<close>)
    also have "\<dots> \<le> 2 * (u * Lb^2 + 4 * (\<Sum>i\<in>UNIV. (Lc i)^2)) * (LINT s:{0..u}|lborel. ?m s)"
      by (rule brownian_multi_picard_md_rep_diff_prefix_volterra(2)[OF Y(1) Z(1) U V u])
    also have "\<dots> \<le> ?C * (LINT s:{0..u}|lborel. ?m s)"
      by (intro mult_right_mono[OF _ nn] mult_left_mono add_right_mono mult_right_mono) (use u in auto)
    finally show "?m u \<le> ?C * (LINT s:{0..u}|lborel. ?m s)" .
  qed
  then have "?m T = 0" using ito_S2v_moment_nonneg[of M T] by (meson antisym)
  then show ?thesis by (rule ito_S2v_moment_zero_iff[OF T0 Y(1) Z(1)])
qed

lemma brownian_multi_strong_solution_md_on_imp_S2:
  assumes sol: "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Y"
  shows "Y \<in> ito_S2v_space T"
proof -
  obtain P J where ya: "adapted_on {0..T} F Y borel"
    and yc: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and drift: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and J: "\<forall>i. \<forall>c\<in>Basis. ito_sde_integral_witness M F (X i) (\<lambda>t _. t) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    using sol unfolding ito_strong_solution_md_on_def by blast
  note T0 = horizon_nonnegative
  have fin_UNIV: "finite (UNIV::'i set)" by simp
  have jcont: "AE w in M. continuous_on {0..T} (\<lambda>t. J i c t w)" if c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    show ?thesis
      using Hi.ito_sde_integral_witnessD(6)[OF J[rule_format, OF c]]
      by eventually_elim (auto intro: continuous_on_subset)
  qed
  have j2: "J i c \<in> filtered_probability_space.ito_S2_space M F T" if c: "c \<in> Basis" for i c
  proof -
    interpret Hi: ito_horizon M F "X i" "\<lambda>t _. t" T
      by (intro ito_horizon.intro[OF component_driver[of i]] ito_horizon_axioms.intro horizon_nonnegative)
    note Jd = Hi.ito_sde_integral_witnessD[OF J[rule_format, OF c]]
    interpret Jc: progressive_process M F 0 "J i c" by (rule Jd(5))
    have ja: "adapted F (J i c) borel" using Jc.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
    show ?thesis by (rule Hi.ito_integral_process_S2(1)[OF Jd(2) ja Jd(4) Jd(7) jcont[OF c]])
  qed
  have jc: "AE w in M. \<forall>i\<in>UNIV. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>t. J i c t w)"
    by (rule AE_finite_allI[OF fin_UNIV], rule AE_finite_allI[OF finite_Basis]) (rule jcont)
  let ?c = "\<lambda>w. 1 + norm (\<xi> w) + (\<Sum>c\<in>Basis. \<Sum>i\<in>UNIV. ito_S2_sup T (J i c) w)"
  have c0: "0 \<le> ?c w" for w by (intro add_nonneg_nonneg sum_nonneg) simp_all
  have path: "AE w in M. \<forall>t\<in>{0..T}. norm (Y t w) \<le> exp (Kb * T) * ?c w"
    using yc jc eq drift
  proof eventually_elim
    fix w assume y: "continuous_on {0..T} (\<lambda>t. Y t w)"
      and j: "\<forall>i\<in>UNIV. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>t. J i c t w)"
      and e: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
        (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
      and dr: "set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    show "\<forall>t\<in>{0..T}. norm (Y t w) \<le> exp (Kb * T) * ?c w"
    proof
      fix t assume t: "t \<in> {0..T}"
      have "1 + norm (Y t w) \<le> ?c w * exp (Kb * t)"
      proof (rule ito_prefix_gronwall[OF T0 constants_nonnegative(2) _ _ _ _ t])
        show "continuous_on {0..T} (\<lambda>s. 1 + norm (Y s w))" by (intro continuous_intros y)
        show "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>norm (b s (Y s w))\<bar> \<le> Kb * (1 + norm (Y s w))"
          using drift_growth by simp
        show "\<And>s. s \<in> {0..T} \<Longrightarrow> set_integrable lborel {0<..s} (\<lambda>u. norm (b u (Y u w)))"
          by (rule set_integrable_norm, rule set_integrable_subset[OF dr]) auto
        fix s assume s: "s \<in> {0..T}"
        let ?D = "LINT u:{0<..s}|lborel. b u (Y u w)"
        have di: "set_integrable lborel {0<..s} (\<lambda>u. b u (Y u w))"
          by (rule set_integrable_subset[OF dr]) (use s in auto)
        have y1: "norm (Y s w) \<le> norm (\<xi> w) + norm ?D + norm (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c s w) *\<^sub>R c)"
          unfolding bspec[OF e s] by (rule order_trans[OF norm_triangle_ineq add_right_mono[OF norm_triangle_ineq]])
        have y2: "norm ?D \<le> \<bar>LINT u:{0<..s}|lborel. norm (b u (Y u w))\<bar>"
          using set_integral_norm_bound[OF di] by simp
        have y3: "norm (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c s w) *\<^sub>R c) \<le> (\<Sum>c\<in>Basis. \<Sum>i\<in>UNIV. ito_S2_sup T (J i c) w)"
        proof (rule order_trans[OF norm_sum sum_mono])
          fix c :: 'v assume c: "c \<in> Basis"
          have "norm ((\<Sum>i\<in>UNIV. J i c s w) *\<^sub>R c) = \<bar>\<Sum>i\<in>UNIV. J i c s w\<bar>" using c by simp
          also have "\<dots> \<le> (\<Sum>i\<in>UNIV. \<bar>J i c s w\<bar>)" by (rule sum_abs)
          also have "\<dots> \<le> (\<Sum>i\<in>UNIV. ito_S2_sup T (J i c) w)"
          proof (rule sum_mono)
            fix i :: 'i
            show "\<bar>J i c s w\<bar> \<le> ito_S2_sup T (J i c) w"
              using ito_S2_value_le[where Y="J i c" and w=w, OF T0 j[rule_format, OF UNIV_I c] s] by simp
          qed
          finally show "norm ((\<Sum>i\<in>UNIV. J i c s w) *\<^sub>R c) \<le> (\<Sum>i\<in>UNIV. ito_S2_sup T (J i c) w)" .
        qed
        show "1 + norm (Y s w) \<le> ?c w + \<bar>LINT u:{0<..s}|lborel. norm (b u (Y u w))\<bar>"
          using y1 y2 y3 by linarith
      qed
      also have "\<dots> \<le> ?c w * exp (Kb * T)"
        by (intro mult_left_mono exp_le_cancel_iff[THEN iffD2] c0 mult_left_mono constants_nonnegative(2)) (use t in simp)
      finally show "norm (Y t w) \<le> exp (Kb * T) * ?c w" by (simp add: mult.commute)
    qed
  qed
  have one: "(\<lambda>_::'a. 1) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have xm: "\<xi> \<in> borel_measurable M" by (rule measurable_F_imp_M[OF initial_measurable])
  have xa: "(\<lambda>w. norm (\<xi> w)) \<in> ito_L2_space M"
  proof -
    have "(\<lambda>w. norm (\<xi> w)) \<in> borel_measurable M" using xm by measurable
    then show ?thesis using initial_L2 by (simp add: ito_L2_space_iff)
  qed
  have "exp (Kb * T) *\<^sub>R ((\<lambda>_::'a. 1) + (\<lambda>w. norm (\<xi> w)) + (\<Sum>c\<in>Basis. \<Sum>i\<in>UNIV. ito_S2_sup T (J i c))) \<in> ito_L2_space M"
    by (intro spaceN_cmult spaceN_add one xa spaceN_sum ito_S2_spaceD(3)[OF j2]) 
  then have g: "(\<lambda>w. exp (Kb * T) * ?c w) \<in> ito_L2_space M"
    by (simp add: scaleR_fun_def plus_fun_def fun_sum_apply)
  show ?thesis by (rule ito_S2v_spaceI_bound[OF T0 ya yc g path])
qed

corollary brownian_multi_strong_solution_md_on_unique:
  assumes Y: "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Y" and Z: "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
  by (rule brownian_multi_strong_solution_md_on_S2_unique[OF brownian_multi_strong_solution_md_on_imp_S2[OF Y] Y
        brownian_multi_strong_solution_md_on_imp_S2[OF Z] Z])

end

subsection \<open>Strong solutions for several Brownian drivers on all nonnegative times\<close>

lemma ito_strong_solution_md_paste:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and Y :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes sol: "\<And>n::nat. ito_strong_solution_md_on M F X A (real n) \<xi> b \<sigma> (Y n)"
    and cons: "AE w in M. \<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
  obtains U where "ito_strong_solution_md M F X A \<xi> b \<sigma> U"
    "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. U t w = Y n t w"
proof -
  let ?k = "\<lambda>t::real. SOME n::nat. t \<le> real n"
  let ?U = "\<lambda>t. Y (?k t) t"
  have cover: "t \<le> real (?k t)" for t by (rule someI_ex) (use real_arch_simple in blast)
  have ad: "adapted F ?U borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix t :: real assume t: "t \<in> {0..}"
    have "adapted_on {0..real (?k t)} F (Y (?k t)) borel"
      using sol[of "?k t"] unfolding ito_strong_solution_md_on_def by blast
    then show "?U t \<in> borel_measurable (F t)"
      by (rule adapted_onD) (use t cover[of t] in auto)
  qed
  have eq: "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. ?U t w = Y n t w"
    using cons
  proof eventually_elim
    fix w assume pairs: "\<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
    show "\<forall>n::nat. \<forall>t\<in>{0..real n}. ?U t w = Y n t w"
    proof (intro allI ballI)
      fix n :: nat and t assume t: "t \<in> {0..real n}"
      have k: "t \<in> {0..real (?k t)}" using t cover[of t] by auto
      show "?U t w = Y n t w"
      proof (cases "?k t \<le> n")
        case True
        from pairs[rule_format, OF True k] show ?thesis .
      next
        case False
        then have "n \<le> ?k t" by simp
        from pairs[rule_format, OF this t] show ?thesis by (rule sym)
      qed
    qed
  qed
  have "ito_strong_solution_md M F X A \<xi> b \<sigma> ?U"
    unfolding ito_strong_solution_md_iff_integer_horizons
  proof (intro allI)
    fix n :: nat
    show "ito_strong_solution_md_on M F X A (real n) \<xi> b \<sigma> ?U"
    proof (rule ito_strong_solution_md_on_cong[OF sol])
      show "adapted_on {0..real n} F ?U borel"
        using ad unfolding adapted_def by (rule adapted_on_mono) auto
      show "AE w in M. \<forall>t\<in>{0..real n}. Y n t w = ?U t w"
        using eq by eventually_elim auto
    qed
  qed
  then show thesis by (rule that[OF _ eq])
qed

context relative_multi_brownian
begin

lemma brownian_multi_picard_md_on_nonnegative:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<sigma> :: "'i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v" and Lc :: "'i \<Rightarrow> real"
  assumes T: "0 \<le> T"
    and init: "\<xi> \<in> borel_measurable (F 0)" "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel"
      "\<And>i x. (\<lambda>t. \<sigma> i t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (b t x - b t y) \<le> Lb * norm (x - y)"
      "\<And>i t x y. 0 \<le> t \<Longrightarrow> norm (\<sigma> i t x - \<sigma> i t y) \<le> Lc i * norm (x - y)"
    and growth: "\<And>t x. 0 \<le> t \<Longrightarrow> norm (b t x) \<le> Kb * (1 + norm x)"
      "\<And>t x. 0 \<le> t \<Longrightarrow> (\<Sum>i\<in>UNIV. (norm (\<sigma> i t x))^2) \<le> K\<sigma>^2 * (1 + norm x)^2"
    and constants: "0 \<le> Lb" "0 \<le> Kb" "0 \<le> K\<sigma>" "\<And>i. 0 \<le> Lc i"
  shows "brownian_multi_picard_md M F W T \<xi> b \<sigma> Lb Kb K\<sigma> Lc"
proof -
  interpret H: brownian_horizon "W (SOME i. True)" F T
    by (intro brownian_horizon.intro[OF component[of "SOME i. True"]] brownian_horizon_axioms.intro T)
  show ?thesis
    by (intro brownian_multi_picard_md.intro[OF relative_multi_brownian_axioms]
        brownian_multi_picard_md_axioms.intro T init constants borel lipschitz growth) auto
qed

theorem brownian_multi_strong_solution_md_exists:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<sigma> :: "'i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v" and Lc :: "'i \<Rightarrow> real"
  assumes pic: "\<And>n::nat. brownian_multi_picard_md M F W (real n) \<xi> b \<sigma> Lb Kb K\<sigma> Lc"
  obtains Y where "ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
proof -
  have "\<exists>Y. ito_strong_solution_md_on M F X (\<lambda>_ t _. t) (real n) \<xi> b \<sigma> Y" for n :: nat
  proof -
    interpret n: brownian_multi_picard_md M F W "real n" \<xi> b \<sigma> Lb Kb K\<sigma> Lc by (rule pic)
    show ?thesis using n.brownian_multi_strong_solution_md_on_S2_exists by blast
  qed
  then have "\<forall>n. \<exists>Y. ito_strong_solution_md_on M F X (\<lambda>_ t _. t) (real n) \<xi> b \<sigma> Y" by blast
  from choice[OF this] obtain Y where
    Y: "\<And>n::nat. ito_strong_solution_md_on M F X (\<lambda>_ t _. t) (real n) \<xi> b \<sigma> (Y n)"
    by blast
  have pair: "AE w in M. \<forall>t\<in>{0..real m}. Y m t w = Y n t w" if mn: "m \<le> n" for m n :: nat
  proof -
    interpret m: brownian_multi_picard_md M F W "real m" \<xi> b \<sigma> Lb Kb K\<sigma> Lc by (rule pic)
    have "ito_strong_solution_md_on M F X (\<lambda>_ t _. t) (real m) \<xi> b \<sigma> (Y n)"
      by (rule ito_strong_solution_md_on_restrict[OF Y]) (use mn in auto)
    then show ?thesis by (rule m.brownian_multi_strong_solution_md_on_unique[OF Y])
  qed
  have cons: "AE w in M. \<forall>m n::nat. m \<le> n \<longrightarrow> (\<forall>t\<in>{0..real m}. Y m t w = Y n t w)"
    unfolding AE_all_countable by (intro allI impI) (auto intro: pair AE_I2)
  show thesis using ito_strong_solution_md_paste[OF Y cons] that by blast
qed

theorem brownian_multi_strong_solution_md_unique:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<sigma> :: "'i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v" and Lc :: "'i \<Rightarrow> real"
  assumes pic: "\<And>n::nat. brownian_multi_picard_md M F W (real n) \<xi> b \<sigma> Lb Kb K\<sigma> Lc"
    and Y: "ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
    and Z: "ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  have prefix: "AE w in M. \<forall>t\<in>{0..real n}. Y t w = Z t w" for n :: nat
  proof -
    interpret n: brownian_multi_picard_md M F W "real n" \<xi> b \<sigma> Lb Kb K\<sigma> Lc by (rule pic)
    show ?thesis by (rule n.brownian_multi_strong_solution_md_on_unique[OF ito_strong_solution_mdD[OF Y]
          ito_strong_solution_mdD[OF Z]]) simp_all
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = Z t w"
    unfolding AE_all_countable by (rule allI prefix)+
  then show ?thesis
  proof eventually_elim
    fix w assume w: "\<forall>n::nat. \<forall>t\<in>{0..real n}. Y t w = Z t w"
    show "\<forall>t\<ge>0. Y t w = Z t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain n :: nat where "t \<le> real n" using real_arch_simple by blast
      then have "t \<in> {0..real n}" using t by simp
      from w[rule_format, OF this] show "Y t w = Z t w" .
    qed
  qed
qed

theorem brownian_multi_strong_solution_md_exists_unique:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<sigma> :: "'i \<Rightarrow> real \<Rightarrow> 'v \<Rightarrow> 'v" and Lc :: "'i \<Rightarrow> real"
  assumes init: "\<xi> \<in> borel_measurable (F 0)" "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and borel: "\<And>x. (\<lambda>t. b t x) \<in> borel_measurable borel"
      "\<And>i x. (\<lambda>t. \<sigma> i t x) \<in> borel_measurable borel"
    and lipschitz: "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (b t x - b t y) \<le> Lb * norm (x - y)"
      "\<And>i t x y. 0 \<le> t \<Longrightarrow> norm (\<sigma> i t x - \<sigma> i t y) \<le> Lc i * norm (x - y)"
    and growth: "\<And>t x. 0 \<le> t \<Longrightarrow> norm (b t x) \<le> Kb * (1 + norm x)"
      "\<And>t x. 0 \<le> t \<Longrightarrow> (\<Sum>i\<in>UNIV. (norm (\<sigma> i t x))^2) \<le> K\<sigma>^2 * (1 + norm x)^2"
    and constants: "0 \<le> Lb" "0 \<le> Kb" "0 \<le> K\<sigma>" "\<And>i. 0 \<le> Lc i"
  shows "\<exists>Y. ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
    and "ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Y \<Longrightarrow>
      ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Z \<Longrightarrow>
      AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  have pic: "brownian_multi_picard_md M F W (real n) \<xi> b \<sigma> Lb Kb K\<sigma> Lc" for n :: nat
    by (rule brownian_multi_picard_md_on_nonnegative[OF _ init borel lipschitz growth constants]) simp_all
  show "\<exists>Y. ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Y"
    by (rule brownian_multi_strong_solution_md_exists[OF pic]) blast
  show "ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Y \<Longrightarrow>
      ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> b \<sigma> Z \<Longrightarrow>
      AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
    by (rule brownian_multi_strong_solution_md_unique[OF pic])
qed

lemma brownian_multi_picard_md_lipschitz:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space"
    and b :: "'v \<Rightarrow> 'v" and \<sigma> :: "'i \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes T: "0 \<le> T"
    and init: "\<xi> \<in> borel_measurable (F 0)"
      "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and b: "L-lipschitz_on UNIV b"
    and s: "\<And>i. L-lipschitz_on UNIV (\<sigma> i)"
  shows "brownian_multi_picard_md M F W T \<xi>
    (\<lambda>_. b) (\<lambda>i _. \<sigma> i) L (L + norm (b 0))
    (sqrt (\<Sum>i\<in>UNIV. (L + norm (\<sigma> i 0))^2)) (\<lambda>_. L)"
proof -
  have L0: "0 \<le> L" using b by (rule lipschitz_on_nonneg)
  let ?Kb = "L + norm (b 0)"
  let ?Kc = "\<lambda>i. L + norm (\<sigma> i 0)"
  let ?K\<sigma> = "sqrt (\<Sum>i\<in>UNIV. (?Kc i)^2)"
  have lip: "norm (f x - f y) \<le> L * norm (x - y)"
    if "L-lipschitz_on UNIV f" for f :: "'v \<Rightarrow> 'v" and x y
    using lipschitz_onD[OF that, of x y] by (simp add: dist_norm)
  have growth: "norm (f x) \<le> (L + norm (f 0)) * (1 + norm x)"
    if f: "L-lipschitz_on UNIV f" for f :: "'v \<Rightarrow> 'v" and x
  proof -
    have "norm (f x) \<le> norm (f 0) + L * norm x"
      using lip[OF f, of x 0] norm_triangle_ineq2[of "f x" "f 0"] by simp
    also have "\<dots> \<le> (L + norm (f 0)) * (1 + norm x)"
      using L0 by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have gc: "(\<Sum>i\<in>UNIV. (norm (\<sigma> i x))^2) \<le> ?K\<sigma>^2 * (1 + norm x)^2" for x
  proof -
    have "(\<Sum>i\<in>UNIV. (norm (\<sigma> i x))^2) \<le>
        (\<Sum>i\<in>UNIV. (?Kc i * (1 + norm x))^2)"
      by (intro sum_mono power_mono norm_ge_zero growth[OF s])
    also have "\<dots> = (\<Sum>i\<in>UNIV. (?Kc i)^2) * (1 + norm x)^2"
      by (simp add: power_mult_distrib sum_distrib_right)
    also have "\<dots> = ?K\<sigma>^2 * (1 + norm x)^2"
      by (simp add: real_sqrt_pow2 sum_nonneg)
    finally show ?thesis .
  qed
  have bor1: "\<And>x. (\<lambda>t::real. b x) \<in> borel_measurable borel" by simp
  have bor2: "\<And>i x. (\<lambda>t::real. \<sigma> i x) \<in> borel_measurable borel" by simp
  have lipb: "\<And>t x y. 0 \<le> t \<Longrightarrow> norm (b x - b y) \<le> L * norm (x - y)"
    by (rule lip[OF b])
  have lips: "\<And>i t x y. 0 \<le> t \<Longrightarrow> norm (\<sigma> i x - \<sigma> i y) \<le> L * norm (x - y)"
    by (rule lip[OF s])
  have grb: "\<And>t x. 0 \<le> t \<Longrightarrow> norm (b x) \<le> ?Kb * (1 + norm x)"
    by (rule growth[OF b])
  have grc: "\<And>t x. 0 \<le> t \<Longrightarrow>
      (\<Sum>i\<in>UNIV. (norm (\<sigma> i x))^2) \<le> ?K\<sigma>^2 * (1 + norm x)^2"
    by (rule gc)
  have c1: "0 \<le> ?Kb" using L0 by simp
  have c2: "0 \<le> ?K\<sigma>" by (rule real_sqrt_ge_zero) (intro sum_nonneg, simp)
  show ?thesis
    by (rule brownian_multi_picard_md_on_nonnegative[where b="\<lambda>_. b"
          and \<sigma>="\<lambda>i _. \<sigma> i" and Lb=L and Kb="?Kb" and K\<sigma>="?K\<sigma>"
          and Lc="\<lambda>_. L", OF T init bor1 bor2 lipb lips grb grc L0 c1 c2 L0])
qed

end

lemma (in brownian_multi_picard_md) multi_column_nn_integral_finite:
  assumes Y: "Y \<in> ito_S2v_space T" and c: "c \<in> Basis"
  shows "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w.
    ennreal ((\<sigma> i s (Y s w) \<bullet> c)^2) \<partial>M)
    \<partial>restrict_space lborel {0<..T}) < \<infinity>"
proof -
  let ?H = "\<lambda>s w. \<sigma> i s (Y s w) \<bullet> c"
  let ?g = "\<lambda>w. K\<sigma> * (1 + ito_S2v_sup T Y w)"
  have eq: "AE w in M. \<forall>s\<in>{0..T}. ?H s w = \<sigma> i s (Y s w) \<bullet> c" by simp
  have bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?H s w\<bar> \<le> ?g w"
    by (rule multi_input_bound[OF Y eq constants_nonnegative(3)
          multi_column_coordinate_growth[OF _ c]])
  have gi: "integrable M (\<lambda>w. (?g w)^2)"
    using multi_growth_dominator[OF Y, of "K\<sigma>"] by (simp add: ito_L2_space_iff)
  let ?C = "\<integral>\<^sup>+w. ennreal ((?g w)^2) \<partial>M"
  have fin: "?C < \<infinity>" using nn_integral_eq_integral[OF gi] by simp
  have "(\<integral>\<^sup>+s. (\<integral>\<^sup>+w. ennreal ((?H s w)^2) \<partial>M)
      \<partial>restrict_space lborel {0<..T}) \<le>
      (\<integral>\<^sup>+s. ?C \<partial>restrict_space lborel {0<..T})"
  proof (rule nn_integral_mono)
    fix s assume "s \<in> space (restrict_space lborel {0<..T})"
    then have s: "s \<in> {0..T}" by (auto simp: space_restrict_space)
    show "(\<integral>\<^sup>+w. ennreal ((?H s w)^2) \<partial>M) \<le> ?C"
    proof (rule nn_integral_mono_AE)
      show "AE w in M. ennreal ((?H s w)^2) \<le> ennreal ((?g w)^2)"
        using bd
      proof eventually_elim
        fix w assume "\<forall>s\<in>{0..T}. \<bar>?H s w\<bar> \<le> ?g w"
        then have "\<bar>?H s w\<bar> \<le> ?g w" using s by blast
        then have "(?H s w)^2 \<le> (?g w)^2"
          by (metis abs_ge_zero abs_le_square_iff abs_of_nonneg order_trans)
        then show "ennreal ((?H s w)^2) \<le> ennreal ((?g w)^2)"
          by (rule ennreal_leI)
      qed
    qed
  qed
  also have "\<dots> = ?C * ennreal T"
    using horizon_nonnegative
    by (simp add: nn_integral_const emeasure_restrict_space space_restrict_space)
  also have "\<dots> < \<infinity>" using fin by (simp add: ennreal_mult_less_top)
  finally show ?thesis .
qed

end
