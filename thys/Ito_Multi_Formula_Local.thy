theory Ito_Multi_Formula_Local
  imports Ito_Multi_Formula Ito_Dynkin
begin

section \<open>The local multivariate Itô formula for one driver\<close>

text \<open>The finite-horizon formula @{thm [source] ito_horizon.md_ito_formula_finite}
  is localised as in @{thm [source] ito_bracket.scalar_ito_formula_local}: one
  sequence of stages is common to all coordinates of the integrand and to the
  integrand of the formula; on each stage the state is clipped
  coordinatewise; the stage identities are pasted over integer horizons.\<close>

subsection \<open>Auxiliary facts\<close>

lemma continuous_on_nonneg_integer_horizons:
  fixes f :: "real \<Rightarrow> 'b::metric_space"
  assumes c: "\<And>k::nat. continuous_on {0..real (Suc k)} f"
  shows "continuous_on {0..} f"
proof (rule continuous_onI)
  fix s e :: real assume s: "s \<in> {0..}" and e: "0 < e"
  obtain k :: nat where k: "s < real k" using reals_Archimedean2 by blast
  have "s \<in> {0..real (Suc k)}" using s k by simp
  from continuous_onE[OF c this e] obtain d where d: "0 < d"
    and near: "\<And>u. u \<in> {0..real (Suc k)} \<Longrightarrow> dist u s \<le> d \<Longrightarrow> dist (f u) (f s) < e" by blast
  show "\<exists>d>0. \<forall>u\<in>{0..}. dist u s < d \<longrightarrow> dist (f u) (f s) \<le> e"
  proof (intro exI[of _ "min d (real (Suc k) - s)"] conjI ballI impI)
    show "0 < min d (real (Suc k) - s)" using d k by simp
    fix u assume u: "u \<in> {0..}" and dist: "dist u s < min d (real (Suc k) - s)"
    have "u \<in> {0..real (Suc k)}" using u dist by (auto simp: dist_real_def)
    then show "dist (f u) (f s) \<le> e" by (rule less_imp_le[OF near]) (use dist in simp)
  qed
qed

text \<open>Coordinates determine measurability, continuity and the value at zero.\<close>
lemma local_ito_integral_rep_coordinates:
  fixes J H :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
  shows "J 0 = (\<lambda>_. 0)" "\<And>t. 0 \<le> t \<Longrightarrow> J t \<in> borel_measurable (F t)"
    "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
proof -
  have p: "progressive_process M F 0 (\<lambda>t w. J t w \<bullet> b)" and z: "(\<lambda>w. J 0 w \<bullet> b) = 0"
    and c: "AE w in M. continuous_on {0..} (\<lambda>t. J t w \<bullet> b)" if "b \<in> Basis" for b
    using J[OF that] unfolding local_ito_integral_rep_def by blast+
  show "J 0 = (\<lambda>_. 0)"
  proof
    fix w show "J 0 w = 0" by (rule euclidean_eqI) (use z in \<open>simp add: fun_eq_iff\<close>)
  qed
  show "J t \<in> borel_measurable (F t)" if t: "0 \<le> t" for t
  proof (subst borel_measurable_euclidean_space, intro ballI)
    fix b :: 'v assume b: "b \<in> Basis"
    interpret Jb: progressive_process M F 0 "\<lambda>t w. J t w \<bullet> b" by (rule p[OF b])
    show "(\<lambda>w. J t w \<bullet> b) \<in> borel_measurable (F t)"
      using Jb.adapted[OF t] by simp
  qed
  have "AE w in M. \<forall>b\<in>Basis. continuous_on {0..} (\<lambda>t. J t w \<bullet> b)"
    by (rule AE_finite_allI) (use c in auto)
  then show "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    by eventually_elim (subst continuous_on_componentwise, assumption)
qed

context ito_bracket
begin

lemma predictable_norm_Basis:
  fixes H :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
  shows "predictable_process M F 0 (\<lambda>s w. norm (H s w))"
proof -
  have eq: "(\<lambda>z. norm (case_prod H z)) = (\<lambda>z. sqrt (\<Sum>b\<in>Basis. (case_prod (\<lambda>s w. H s w \<bullet> b) z)^2))"
    by (simp add: fun_eq_iff case_prod_unfold norm_square_Basis[symmetric])
  have "(\<lambda>z. sqrt (\<Sum>b\<in>Basis. (case_prod (\<lambda>s w. H s w \<bullet> b) z)^2)) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    using predictable_process.predictable[OF H] by measurable
  then have "case_prod (\<lambda>s w. norm (H s w)) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    by (simp only: case_prod_unfold eq[unfolded case_prod_unfold])
  then show ?thesis by unfold_locales
qed

lemma ito_path_energy_clamped:
  assumes T: "0 \<le> T"
  shows "ito_path_energy G T w =
    (\<integral>\<^sup>+s. ennreal ((G (max 0 (min T s)) w)^2) \<partial>ito_bracket_prefix.bracket_kernel M A T w)"
proof -
  interpret T: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  show ?thesis unfolding ito_path_energy_def
    by (intro nn_integral_cong_AE)
      (use T.AE_bracket_kernel_horizon in \<open>eventually_elim, simp add: min.absorb2 max.absorb2\<close>)
qed

lemma ito_path_energy_norm_Basis:
  fixes H :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and T: "0 \<le> T" and w: "w \<in> space M"
  shows "ito_path_energy (\<lambda>s w. norm (H s w)) T w = (\<Sum>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w)"
proof -
  interpret T: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  have m: "(\<lambda>s. ennreal ((H (max 0 (min T s)) w \<bullet> b)^2)) \<in> borel_measurable (T.bracket_kernel w)"
    if b: "b \<in> Basis" for b
    by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
      (use predictable_clamped_slice[OF H[OF b] T w] in \<open>simp cong: measurable_cong_sets\<close>)
  have "ito_path_energy (\<lambda>s w. norm (H s w)) T w =
      (\<integral>\<^sup>+s. (\<Sum>b\<in>Basis. ennreal ((H (max 0 (min T s)) w \<bullet> b)^2)) \<partial>T.bracket_kernel w)"
    unfolding ito_path_energy_clamped[OF T]
    by (intro nn_integral_cong) (simp add: norm_square_Basis sum_ennreal)
  also have "\<dots> = (\<Sum>b\<in>Basis. \<integral>\<^sup>+s. ennreal ((H (max 0 (min T s)) w \<bullet> b)^2) \<partial>T.bracket_kernel w)"
    by (rule nn_integral_sum) (rule m)
  also have "\<dots> = (\<Sum>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w)"
    unfolding ito_path_energy_clamped[OF T] ..
  finally show ?thesis .
qed

lemma ito_path_energy_dominated:
  fixes G H :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes T: "0 \<le> T" and w: "w \<in> space M" and H: "predictable_process M F 0 H"
    and dom: "\<And>s. s \<in> {0<..T} \<Longrightarrow> \<bar>G s w\<bar> \<le> c * \<bar>H s w\<bar>"
  shows "ito_path_energy G T w \<le> ennreal (c^2) * ito_path_energy H T w"
proof -
  interpret T: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  let ?h = "\<lambda>s. ennreal ((H (max 0 (min T s)) w)^2)"
  have meas: "?h \<in> borel_measurable (T.bracket_kernel w)"
    by (rule measurable_compose[OF _ measurable_ennreal], rule borel_measurable_power)
      (use predictable_clamped_slice[OF H T w] in \<open>simp cong: measurable_cong_sets\<close>)
  have "ito_path_energy G T w \<le> (\<integral>\<^sup>+s. ennreal (c^2) * ?h s \<partial>T.bracket_kernel w)"
    unfolding ito_path_energy_def
  proof (rule nn_integral_mono_AE, use T.AE_bracket_kernel_horizon in eventually_elim)
    fix s assume s: "s \<in> {0<..T}"
    have "(G s w)^2 \<le> (c * \<bar>H s w\<bar>)^2"
      using dom[OF s] by (metis abs_ge_zero order_trans power2_abs power_mono)
    then have "(G s w)^2 \<le> c^2 * (H s w)^2" by (simp add: power_mult_distrib)
    then show "ennreal ((G s w)^2) \<le> ennreal (c^2) * ?h s"
      using s by (simp add: ennreal_mult[symmetric] min.absorb2 max.absorb2)
  qed
  also have "\<dots> = ennreal (c^2) * ito_path_energy H T w"
    unfolding nn_integral_cmult[OF meas] ito_path_energy_clamped[OF T] ..
  finally show ?thesis .
qed

subsection \<open>Predictable integrand of the local formula\<close>

text \<open>The integrand of the formula is the inner product of a predictable
  version of the gradient with the integrand.\<close>
lemma md_ito_formula_predictable_weight:
  fixes Df :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V J H :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and fin: "\<And>b k. b \<in> Basis \<Longrightarrow> AE w in M. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    and Ja: "\<And>t. 0 \<le> t \<Longrightarrow> J t \<in> borel_measurable (F t)"
    and Jc: "AE w in M. continuous_on {0..} (\<lambda>s. J s w)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
  obtains Q where "predictable_process M F 0 Q"
    "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    "AE w in M. \<forall>T\<ge>0. ito_path_energy Q T w < top"
proof -
  let ?Y = "\<lambda>s w. y w + V s w + J s w"
  let ?G = "\<lambda>s w. \<Sum>b\<in>Basis. Df s (?Y s w) b *\<^sub>R b"
  have Gb: "?G s w \<bullet> b = Df s (?Y s w) b" if "b \<in> Basis" for s w b
    by (rule inner_Basis_sum_scaleR[OF that])
  have Gnorm: "norm (?G s w) \<le> real DIM('v) * norm (Df s (?Y s w))" for s w
  proof -
    have "norm (?G s w) \<le> (\<Sum>b\<in>Basis. norm (Df s (?Y s w) b *\<^sub>R b))" by (rule norm_sum)
    also have "\<dots> \<le> (\<Sum>b\<in>(Basis::'v set). norm (Df s (?Y s w)))"
    proof (rule sum_mono)
      fix b :: 'v assume b: "b \<in> Basis"
      show "norm (Df s (?Y s w) b *\<^sub>R b) \<le> norm (Df s (?Y s w))"
        using norm_blinfun[of "Df s (?Y s w)" b] by (simp add: norm_Basis[OF b])
    qed
    finally show ?thesis by simp
  qed
  have Ym: "?Y s \<in> borel_measurable (F s)" if s: "0 \<le> s" for s
    by (intro borel_measurable_add measurable_F_mono[OF s y] adaptedD[OF V] Ja s)
  have Dcont: "continuous_on UNIV (Df s)" if s: "0 \<le> s" for s
    by (intro continuous_at_imp_continuous_on ballI has_derivative_continuous[OF dxx[OF s]])
  have G: "adapted F ?G borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix s :: real assume "s \<in> {0..}"
    then have s: "0 \<le> s" by simp
    have "continuous_on UNIV (\<lambda>x. \<Sum>b\<in>Basis. Df s x b *\<^sub>R b)"
      by (intro continuous_intros blinfun.continuous_on Dcont[OF s])
    then show "?G s \<in> borel_measurable (F s)" by (rule borel_measurable_continuous_on[OF _ Ym[OF s]])
  qed
  have vpath: "AE w in M. \<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    unfolding AE_all_countable by (rule allI, rule paths)
  have Yc: "AE w in M. continuous_on {0..} (\<lambda>s. ?Y s w)"
    using vpath Jc
  proof eventually_elim
    fix w assume v: "\<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
      and j: "continuous_on {0..} (\<lambda>s. J s w)"
    have "continuous_on {0..} (\<lambda>s. V s w)" by (rule continuous_on_nonneg_integer_horizons) (use v in blast)
    then show "continuous_on {0..} (\<lambda>s. ?Y s w)" using j by (intro continuous_intros)
  qed
  have Dpath: "continuous_on {0..T} (\<lambda>s. Df s (?Y s w))"
    if c: "continuous_on {0..} (\<lambda>s. ?Y s w)" and T: "0 \<le> T" for w T
  proof -
    have cT: "continuous_on {0..T} (\<lambda>s. ?Y s w)" by (rule continuous_on_subset[OF c]) auto
    obtain R where R: "(\<lambda>s. ?Y s w) ` {0..T} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF cT])
    show ?thesis by (rule continuous_on_path_weight[OF cT R cx[OF T compact_cball]])
  qed
  have gpath: "AE w in M. continuous_on {0..} (\<lambda>s. ?G s w)"
    using Yc
  proof eventually_elim
    fix w assume c: "continuous_on {0..} (\<lambda>s. ?Y s w)"
    show "continuous_on {0..} (\<lambda>s. ?G s w)"
      by (rule continuous_on_nonneg_integer_horizons)
        (intro continuous_intros blinfun.continuous_on Dpath[OF c], simp_all)
  qed
  obtain P where P: "predictable_process M F 0 P" and eq: "AE w in M. \<forall>s\<ge>0. P s w = ?G s w"
    by (rule AE_continuous_adapted_predictable_version[OF G gpath]) blast
  let ?Q = "\<lambda>s w. P s w \<bullet> H s w"
  have Q: "predictable_process M F 0 ?Q"
  proof -
    have Pb: "(\<lambda>z. case_prod P z \<bullet> b) \<in> borel_measurable afp.\<Sigma>\<^sub>P" for b
      using predictable_process.predictable[OF P] by measurable
    have eq: "case_prod ?Q = (\<lambda>z. \<Sum>b\<in>Basis. (case_prod P z \<bullet> b) * case_prod (\<lambda>s w. H s w \<bullet> b) z)"
      by (rule ext, subst euclidean_inner) (simp add: case_prod_unfold)
    have "case_prod ?Q \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      unfolding eq by (intro borel_measurable_sum borel_measurable_times Pb predictable_process.predictable[OF H])
    then show ?thesis by unfold_locales
  qed
  have Qeq: "AE w in M. \<forall>s\<ge>0. ?Q s w = Df s (?Y s w) (H s w)"
    using eq
  proof eventually_elim
    fix w assume e: "\<forall>s\<ge>0. P s w = ?G s w"
    show "\<forall>s\<ge>0. ?Q s w = Df s (?Y s w) (H s w)"
    proof (intro allI impI)
      fix s :: real assume "0 \<le> s"
      then have "?Q s w = (\<Sum>b\<in>Basis. (H s w \<bullet> b) * (?G s w \<bullet> b))"
        using e by (subst euclidean_inner) (simp add: mult.commute)
      also have "\<dots> = Df s (?Y s w) (H s w)"
        by (simp add: Gb blinfun_linear_Basis[of "Df s (?Y s w)" "H s w"])
      finally show "?Q s w = Df s (?Y s w) (H s w)" .
    qed
  qed
  have Hn: "predictable_process M F 0 (\<lambda>s w. norm (H s w))" by (rule predictable_norm_Basis[OF H])
  have hfin: "AE w in M. \<forall>k::nat. \<forall>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    unfolding AE_all_countable by (intro allI AE_finite_allI fin) simp_all
  have energy: "AE w in M. \<forall>T\<ge>0. ito_path_energy ?Q T w < top"
    using eq Yc hfin AE_space
  proof eventually_elim
    fix w assume e: "\<forall>s\<ge>0. P s w = ?G s w" and c: "continuous_on {0..} (\<lambda>s. ?Y s w)"
      and f: "\<forall>k::nat. \<forall>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
      and w: "w \<in> space M"
    show "\<forall>T\<ge>0. ito_path_energy ?Q T w < top"
    proof (intro allI impI)
      fix T :: real assume T: "0 \<le> T"
      obtain c0 where c0: "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (Df s (?Y s w)) \<le> c0"
        by (rule continuous_on_compact_bound[OF compact_Icc Dpath[OF c T]]) blast
      have dom: "\<bar>?Q s w\<bar> \<le> (real DIM('v) * c0) * \<bar>norm (H s w)\<bar>" if s: "s \<in> {0<..T}" for s
      proof -
        have "\<bar>?Q s w\<bar> \<le> norm (P s w) * norm (H s w)" by (rule Cauchy_Schwarz_ineq2)
        also have "norm (P s w) \<le> real DIM('v) * c0"
          using e s Gnorm[of s w] c0[of s] by (auto intro: order_trans mult_left_mono)
        then have "norm (P s w) * norm (H s w) \<le> (real DIM('v) * c0) * norm (H s w)"
          by (rule mult_right_mono) simp
        finally show ?thesis by simp
      qed
      obtain k :: nat where k: "T \<in> {0..real (Suc k)}" by (rule ito_integer_horizon[OF T]) blast
      have "ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w < top" if b: "b \<in> Basis" for b
        by (rule path_energy_prefix_regular(1)[OF H[OF b] _ w _ k]) (use f b in auto)
      moreover have "ito_path_energy (\<lambda>s w. norm (H s w)) T w =
          (\<Sum>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w)"
        by (rule ito_path_energy_norm_Basis[OF _ T w]) (rule H)
      ultimately have "ito_path_energy (\<lambda>s w. norm (H s w)) T w < top"
        by (simp add: ennreal_sum_less_top)
      then have fin_bound: "ennreal ((real DIM('v) * c0)^2) * ito_path_energy (\<lambda>s w. norm (H s w)) T w < top"
        by (simp add: ennreal_mult_less_top)
      show "ito_path_energy ?Q T w < top"
        by (rule le_less_trans[OF ito_path_energy_dominated[where G="\<lambda>s w. P s w \<bullet> H s w", OF T w Hn dom] fin_bound])
    qed
  qed
  show thesis by (rule that[OF Q Qeq energy])
qed

end

subsection \<open>Common stages for the coordinates and the formula integrand\<close>

context ito_bracket
begin

text \<open>One sequence of stages serves every coordinate of the integrand and
  the integrand of the formula. It is the scalar construction with the norm
  of the integrand as the energy monitor and the norms of the integral and of
  the drift increment as the path monitor.\<close>
lemma md_ito_formula_common_stages:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and H V J :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and Q :: "real \<Rightarrow> 'a \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real" and y :: "'a \<Rightarrow> 'v"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)" and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and fin: "\<And>b k. b \<in> Basis \<Longrightarrow> AE w in M. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and vc: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and Q: "predictable_process M F 0 Q"
    and Qeq: "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
  obtains \<tau> U B where
    "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_stages M F X A (\<lambda>s w. H s w \<bullet> b) \<tau> U B"
    "local_ito_integral_stages M F X A Q \<tau> U B"
    "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J s w) \<le> real (Suc n)) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
proof -
  let ?r = "\<lambda>n. real (Suc n)"
  let ?c = "\<lambda>w. y w + V 0 w"
  let ?W = "\<lambda>s w. V s w - V 0 w"
  let ?Hn = "\<lambda>s w. norm (H s w)"
  let ?L = "\<lambda>s w. norm (J s w) + norm (?W s w)"
  let ?S = "\<lambda>t w. SUP s\<in>{0..t}. ?L s w"
  let ?K = "\<lambda>t w. enn2real (ito_path_energy ?Hn t w)"
  let ?D = "\<lambda>t w. A t w + ?K t w + ?S t w"
  note Jv = local_ito_integral_rep_coordinates[OF J]
  have J0: "J 0 = (\<lambda>_. 0)" by (rule Jv(1))
  have Ja: "\<And>t. 0 \<le> t \<Longrightarrow> J t \<in> borel_measurable (F t)" by (rule Jv(2))
  have Jc: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)" by (rule Jv(3))
  have Hn: "predictable_process M F 0 ?Hn" by (rule predictable_norm_Basis[OF H])
  have hfin: "AE w in M. ito_path_energy ?Hn (real (Suc k)) w < top" for k
  proof -
    have "AE w in M. \<forall>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
      by (rule AE_finite_allI) (use fin in auto)
    then show ?thesis using AE_space
    proof eventually_elim
      fix w assume f: "\<forall>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
        and w: "w \<in> space M"
      have "ito_path_energy ?Hn (real (Suc k)) w =
          (\<Sum>b\<in>Basis. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w)"
        by (rule ito_path_energy_norm_Basis[OF _ _ w]) (auto intro: H)
      then show "ito_path_energy ?Hn (real (Suc k)) w < top" using f by (simp add: ennreal_sum_less_top)
    qed
  qed
  have vc_all: "AE w in M. \<forall>k::nat. continuous_on {0..?r k} (\<lambda>s. V s w)"
    unfolding AE_all_countable by (intro allI vc)
  have Vc: "AE w in M. continuous_on {0..} (\<lambda>s. V s w)"
    using vc_all by eventually_elim (rule continuous_on_nonneg_integer_horizons, blast)
  have lc: "AE w in M. continuous_on {0..} (\<lambda>t. ?L t w)"
    using Vc Jc by eventually_elim (intro continuous_intros)
  obtain k G where km: "\<And>q. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> k q \<in> borel_measurable (F q)"
    and aeG: "AE w in M. w \<in> G" and good: "\<And>w. w \<in> G \<Longrightarrow> w \<in> bracket_good"
    and k: "\<And>q w. q \<in> \<rat> \<Longrightarrow> 0 \<le> q \<Longrightarrow> w \<in> G \<Longrightarrow> k q w = ito_path_energy ?Hn q w"
    and Kfin: "\<And>t w. 0 \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ito_path_energy ?Hn t w < top"
    and Km: "\<And>s t w. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> w \<in> G \<Longrightarrow> ?K s w \<le> ?K t w"
    and Kc: "\<And>w. w \<in> G \<Longrightarrow> continuous_on {0..} (\<lambda>t. ?K t w)"
    by (rule path_energy_rational_versions[OF Hn hfin]) blast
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
      by (rule measurable_F_mono[OF s'(2) Ja[OF s'(1)]],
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
  let ?\<tau> = "\<lambda>n w. if norm (?c w) \<le> ?r n then R n w else 0"
  have stop: "ito_stopping_time M F (?\<tau> n)" for n
    unfolding ito_stopping_time_def
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    let ?E = "{w \<in> space M. norm (?c w) \<le> ?r n}"
    have c: "(\<lambda>w. norm (?c w)) \<in> borel_measurable (F t)"
    proof (rule measurable_F_mono[OF t])
      have V0: "V 0 \<in> borel_measurable (F 0)" by (rule adaptedD[OF V]) simp
      show "(\<lambda>w. norm (?c w)) \<in> borel_measurable (F 0)" using y V0 by measurable
    qed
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
      obtain j where j: "norm (?c w) < ?r j" using ito_integer_horizon_gt by blast
      have "ennreal t < R (max i j) w" by (rule less_le_trans[OF i monoD[OF R(2)]]) simp
      moreover have "norm (?c w) \<le> ?r (max i j)" using j by linarith
      ultimately show "\<exists>n. ennreal t < ?\<tau> n w" by (intro exI[of _ "max i j"]) simp
    qed
  qed
  have stopped: "ito_stop (?\<tau> n) t w = (if norm (?c w) \<le> ?r n then ito_stop (R n) t w else 0)" for n t w
    by (auto simp: ito_stop_def)
  have control: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow>
      A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy ?Hn (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
    using aeG lc Re
  proof eventually_elim
    fix w assume w: "w \<in> G" and lw: "continuous_on {0..} (\<lambda>t. ?L t w)"
      and re: "(\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
        (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
    show "\<forall>n t. 0 \<le> t \<longrightarrow>
      A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy ?Hn (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
    proof (intro allI impI)
      fix n :: nat and t :: real assume t: "0 \<le> t"
      let ?u = "ito_stop (?\<tau> n) t w"
      have d: "?D ?u w \<le> ?r n"
      proof (cases "norm (?c w) \<le> ?r n")
        case True
        have "?D (ito_stop (R n) t w) w \<le> ?r n" using re t by blast
        then show ?thesis by (simp only: stopped True if_True)
      next
        case False
        show ?thesis unfolding stopped by (simp only: False if_False D0[OF w])
      qed
      have le: "?L s w \<le> ?S ?u w" if s: "s \<in> {0..?u}" for s
        using s by (intro order_trans[OF continuous_running_sup(3)[OF lw] mono_onD[OF continuous_running_sup(2)[OF lw]]]) auto
      have sn: "0 \<le> ?S ?u w" using le[of 0] by (smt (verit) atLeastAtMost_iff ito_stop_nonneg norm_ge_zero)
      have an: "0 \<le> A ?u w" by (rule An[OF ito_stop_nonneg w])
      have a: "A ?u w \<le> ?r n" and h: "?K ?u w \<le> ?r n" and l: "?S ?u w \<le> ?r n"
        using d sn an enn2real_nonneg[of "ito_path_energy ?Hn ?u w"] by linarith+
      have "ito_path_energy ?Hn ?u w = ennreal (?K ?u w)"
        by (rule ennreal_enn2real[symmetric], rule Kfin[OF ito_stop_nonneg w])
      also have "\<dots> \<le> ennreal (?r n)" by (rule ennreal_leI[OF h])
      finally have "ito_path_energy ?Hn ?u w \<le> ennreal (?r n)" .
      with a le l show "A ?u w \<le> ?r n \<and> ito_path_energy ?Hn ?u w \<le> ennreal (?r n) \<and> (\<forall>s\<in>{0..?u}. ?L s w \<le> ?r n)"
        by (blast intro: order_trans)
    qed
  qed
  have bd: "AE w in M. (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. norm (J s w) \<le> ?r n) \<and>
      (0 < ito_stop (?\<tau> n) T w \<longrightarrow> norm (?c w) \<le> ?r n \<and>
        (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. norm (?W s w) \<le> ?r n))" if T: "0 \<le> T" for n T
    using control
  proof eventually_elim
    fix w assume ctl: "\<forall>n t. 0 \<le> t \<longrightarrow>
      A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy ?Hn (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
    let ?u = "ito_stop (?\<tau> n) T w"
    have init: "0 < ?u \<Longrightarrow> norm (?c w) \<le> ?r n" unfolding stopped by (auto split: if_splits)
    have b: "norm (J s w) \<le> ?r n" "norm (?W s w) \<le> ?r n" if "s \<in> {0..?u}" for s
    proof -
      have "?L s w \<le> ?r n" using ctl that T by blast
      then show "norm (J s w) \<le> ?r n" "norm (?W s w) \<le> ?r n"
        using norm_ge_zero[of "J s w"] norm_ge_zero[of "?W s w"] by linarith+
    qed
    show "(\<forall>s\<in>{0..?u}. norm (J s w) \<le> ?r n) \<and> (0 < ?u \<longrightarrow> norm (?c w) \<le> ?r n \<and> (\<forall>s\<in>{0..?u}. norm (?W s w) \<le> ?r n))"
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
  have L2: "\<And>b. b \<in> Basis \<Longrightarrow> case_prod (\<lambda>s w. H s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (B n) T)"
    "case_prod Q \<in> ito_L2_space (ito_horizon.bracket_energy M F (B n) T)" if T: "0 \<le> T" for n T
  proof -
    interpret S: ito_horizon M F "U n" "B n" T
      by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro T)
    interpret T: ito_bracket_prefix M F A T
      by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
    let ?box = "{0..?r n} \<times> cball (0::'v) (2 * ?r n)"
    have cbox: "continuous_on ?box (case_prod Df)" by (rule cx) simp_all
    obtain bb where box: "\<And>z. z \<in> ?box \<Longrightarrow> norm (case_prod Df z) \<le> bb"
      by (rule continuous_on_compact_bound[OF compact_Times[OF compact_Icc compact_cball] cbox]) blast
    have path: "AE w in M. S.bracket.ito_path_energy ?Hn T w \<le> ennreal (?r n) \<and>
      S.bracket.ito_path_energy Q T w \<le> ennreal (bb^2) * ennreal (?r n)"
      using eq aeG S.bracket.bracket_good_properties[THEN conjunct2, THEN conjunct1] control Qeq AE_space
    proof eventually_elim
      fix w assume eq: "\<forall>n t. 0 \<le> t \<longrightarrow> U n t w = X (ito_stop (?\<tau> n) t w) w - X 0 w \<and> B n t w = A (ito_stop (?\<tau> n) t w) w"
        and G: "w \<in> G" and B: "w \<in> S.bracket.bracket_good" and w: "w \<in> space M"
        and ctl: "\<forall>n t. 0 \<le> t \<longrightarrow> A (ito_stop (?\<tau> n) t w) w \<le> ?r n \<and> ito_path_energy ?Hn (ito_stop (?\<tau> n) t w) w \<le> ennreal (?r n) \<and>
          (\<forall>s\<in>{0..ito_stop (?\<tau> n) t w}. ?L s w \<le> ?r n)"
        and q: "\<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
      let ?u = "ito_stop (?\<tau> n) T w"
      have cut: "S.bracket.ito_path_energy G' T w = ito_path_energy G' ?u w" for G'
        by (rule T.stopped_path_energy[OF S.bracket.ito_bracket_axioms good[OF G] B]) (use eq in blast)
      have uh: "ito_path_energy ?Hn ?u w \<le> ennreal (?r n)" using ctl T by blast
      have uc: "?u \<le> ?r n" by (subst ito_stop_sublevel[OF _ T]) (use cap in auto)
      have us: "0 \<le> ?u" by (rule ito_stop_nonneg)
      have weight: "\<bar>Q s w\<bar> \<le> bb * \<bar>?Hn s w\<bar>" if s: "s \<in> {0<..?u}" for s
      proof -
        have "norm (?c w) \<le> ?r n" using s unfolding stopped by (auto split: if_splits)
        moreover have "?L s w \<le> ?r n"
        proof -
          have "s \<in> {0..?u}" using s by auto
          with ctl T show ?thesis by blast
        qed
        moreover have "y w + V s w + J s w = ?c w + ?W s w + J s w" by simp
        ultimately have "norm (y w + V s w + J s w) \<le> 2 * ?r n"
          using norm_triangle_ineq[of "?c w + ?W s w" "J s w"] norm_triangle_ineq[of "?c w" "?W s w"]
          by (smt (verit))
        then have inbox: "(s, y w + V s w + J s w) \<in> ?box" using s uc by auto
        have "\<bar>Q s w\<bar> = \<bar>Df s (y w + V s w + J s w) (H s w)\<bar>" using q s by auto
        also have "\<dots> \<le> norm (Df s (y w + V s w + J s w)) * norm (H s w)"
          using norm_blinfun[of "Df s (y w + V s w + J s w)" "H s w"] by simp
        also have "\<dots> \<le> bb * norm (H s w)"
          by (rule mult_right_mono) (use box[OF inbox] in simp_all)
        finally show ?thesis by simp
      qed
      have "ito_path_energy Q ?u w \<le> ennreal (bb^2) * ito_path_energy ?Hn ?u w"
        by (rule ito_path_energy_dominated[where G=Q, OF us w Hn weight])
      also have "\<dots> \<le> ennreal (bb^2) * ennreal (?r n)" by (rule mult_left_mono[OF uh]) simp
      finally show "S.bracket.ito_path_energy ?Hn T w \<le> ennreal (?r n) \<and>
        S.bracket.ito_path_energy Q T w \<le> ennreal (bb^2) * ennreal (?r n)" unfolding cut using uh by simp
    qed
    have l2: "case_prod G' \<in> ito_L2_space S.bracket_energy" if G': "predictable_process M F 0 G'"
      and bd: "AE w in M. S.bracket.ito_path_energy G' T w \<le> L" and L: "L < top" for G' L
    proof -
      have m: "case_prod G' \<in> borel_measurable S.bracket_energy" by (rule S.predictable_bracket_energy_square(1)[OF G'])
      have "(\<integral>\<^sup>+z. ennreal ((case_prod G' z)^2) \<partial>S.bracket_energy) \<le> L"
        unfolding S.predictable_bracket_energy_square(2)[OF G']
        using nn_integral_mono_AE[OF bd] by (simp add: emeasure_space_1)
      then have "integrable S.bracket_energy (\<lambda>z. (case_prod G' z)^2)"
        unfolding integrable_iff_bounded using m L by (auto simp: real_norm_def intro: le_less_trans)
      then show ?thesis using m by (simp add: ito_L2_space_iff)
    qed
    show "case_prod (\<lambda>s w. H s w \<bullet> b) \<in> ito_L2_space S.bracket_energy" if b: "b \<in> Basis" for b
    proof (rule l2[OF H[OF b]])
      show "AE w in M. S.bracket.ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w \<le> ennreal 1 * ennreal (?r n)"
        using path AE_space
      proof eventually_elim
        fix w assume p: "S.bracket.ito_path_energy ?Hn T w \<le> ennreal (?r n) \<and>
          S.bracket.ito_path_energy Q T w \<le> ennreal (bb^2) * ennreal (?r n)" and w: "w \<in> space M"
        have "S.bracket.ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w \<le> ennreal (1^2) * S.bracket.ito_path_energy ?Hn T w"
          by (rule S.bracket.ito_path_energy_dominated[OF T w Hn]) (simp add: Basis_le_norm[OF b])
        then show "S.bracket.ito_path_energy (\<lambda>s w. H s w \<bullet> b) T w \<le> ennreal 1 * ennreal (?r n)"
          using p by (auto intro: order_trans)
      qed
    qed simp
    show "case_prod Q \<in> ito_L2_space S.bracket_energy"
      by (rule l2[OF Q, of "ennreal (bb^2) * ennreal (?r n)"])
        (use path in \<open>eventually_elim, simp\<close>, simp add: ennreal_mult_less_top)
  qed
  have "local_ito_integral_stages M F X A (\<lambda>s w. H s w \<bullet> b) ?\<tau> U B" if "b \<in> Basis" for b
    unfolding local_ito_integral_stages_def using stop inc exhaustion D eq L2(1)[OF _ that] by blast
  moreover have "local_ito_integral_stages M F X A Q ?\<tau> U B"
    unfolding local_ito_integral_stages_def using stop inc exhaustion D eq L2(2) by blast
  ultimately show thesis by (rule that[OF _ _ bd])
qed

end

subsection \<open>The formula on a bounded stage\<close>

definition md_clip :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v" where
  "md_clip r x = (\<Sum>b\<in>Basis. max (-r) (min r (x \<bullet> b)) *\<^sub>R b)"

lemma md_clip_inner: "b \<in> Basis \<Longrightarrow> md_clip r x \<bullet> b = max (-r) (min r (x \<bullet> b))"
  unfolding md_clip_def by (rule inner_Basis_sum_scaleR)

lemma md_clip_id:
  fixes x :: "'v::euclidean_space"
  assumes "norm x \<le> r"
  shows "md_clip r x = x"
proof (rule euclidean_eqI)
  fix b :: 'v assume b: "b \<in> Basis"
  have "\<bar>x \<bullet> b\<bar> \<le> r" using Basis_le_norm[OF b, of x] assms by linarith
  then show "md_clip r x \<bullet> b = x \<bullet> b" by (simp add: md_clip_inner[OF b] abs_le_iff min.absorb2 max.absorb2)
qed

lemma md_clip_norm:
  fixes x :: "'v::euclidean_space"
  assumes r: "0 \<le> r"
  shows "norm (md_clip r x) \<le> real DIM('v) * r"
proof -
  have "norm (md_clip r x) \<le> (\<Sum>b\<in>(Basis::'v set). norm (max (-r) (min r (x \<bullet> b)) *\<^sub>R b))"
    unfolding md_clip_def by (rule norm_sum)
  also have "\<dots> \<le> (\<Sum>b\<in>(Basis::'v set). r)"
    by (rule sum_mono) (use r in \<open>auto simp: abs_le_iff\<close>)
  finally show ?thesis by simp
qed

lemma continuous_md_clip [continuous_intros]:
  "continuous_on S f \<Longrightarrow> continuous_on S (\<lambda>x. md_clip r (f x))"
  unfolding md_clip_def by (intro continuous_intros)

lemma borel_measurable_md_clip_fun [measurable]: "md_clip r \<in> borel_measurable (borel :: 'v::euclidean_space measure)"
proof (rule borel_measurable_continuous_onI)
  have "continuous_on UNIV (\<lambda>x::'v. md_clip r x)" by (intro continuous_intros)
  then show "continuous_on UNIV (md_clip r :: 'v \<Rightarrow> 'v)" by simp
qed

lemma borel_measurable_md_clip [measurable]:
  "f \<in> borel_measurable N \<Longrightarrow> (\<lambda>x. md_clip r (f x)) \<in> borel_measurable N"
  for f :: "'b \<Rightarrow> 'v::euclidean_space"
  by (rule measurable_compose[OF _ borel_measurable_md_clip_fun])

context ito_bracket
begin

text \<open>The integral, the initial value and the drift increment are clipped
  coordinatewise; on the stage they are unchanged, and the clipped state stays
  in a compact set, which bounds the first derivative.\<close>
lemma md_ito_formula_local_stage:
  fixes f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V J H Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and Q I :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes T: "0 \<le> T" and r: "0 \<le> r"
    and H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and Q: "predictable_process M F 0 Q"
    and Qeq: "AE w in M. \<forall>s\<in>{0..T}. Q s w = Df s (Y s w) (H s w)"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and I: "local_ito_integral_rep M F X A Q I"
    and stages: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_stages M F X A (\<lambda>s w. H s w \<bullet> b) \<tau> U B"
      "local_ito_integral_stages M F X A Q \<tau> U B"
    and Bnd: "AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. norm (J s w) \<le> r) \<and>
      (0 < ito_stop (\<tau> i) T w \<longrightarrow> norm (y w + V 0 w) \<le> r \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. norm (V s w - V 0 w) \<le> r))"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  shows "AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> i) T w}. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. D2f s (Y s w) (H s w) (H s w)) / 2"
proof -
  let ?\<tau> = "\<tau> i"
  let ?a = "\<lambda>w. ito_stop ?\<tau> T w"
  note stage = local_ito_integral_stagesD[OF stages(2)]
  interpret D: ito_horizon M F "U i" "B i" T
    by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro T)
  interpret A: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro T)
  have L2b: "case_prod (\<lambda>s w. H s w \<bullet> b) \<in> ito_L2_space D.bracket_energy" if b: "b \<in> Basis" for b
    by (rule local_ito_integral_stagesD(6)[OF stages(1)[OF b] T])
  have "\<forall>b\<in>Basis. \<exists>L. progressive_process M F 0 L \<and> (AE w in M. continuous_on {0..T} (\<lambda>s. L s w)) \<and>
      (\<forall>s\<in>{0..T}. L s \<in> D.ito_integral_at (case_prod (\<lambda>s w. H s w \<bullet> b)) s)"
  proof
    fix b :: 'v assume b: "b \<in> Basis"
    obtain L K where "progressive_process M F 0 L"
      and "\<And>s. s \<in> {0..T} \<Longrightarrow> L s \<in> D.ito_integral_at (case_prod (\<lambda>s w. H s w \<bullet> b)) s"
      and LK: "ito_driver M F L K"
      by (rule D.ito_integral_process_bracket_exists[OF H[OF b] L2b[OF b]]) blast
    moreover have "AE w in M. continuous_on {0..T} (\<lambda>s. L s w)"
      using ito_driver.X_continuous[OF LK] by eventually_elim (auto intro: continuous_on_subset)
    ultimately show "\<exists>L. progressive_process M F 0 L \<and> (AE w in M. continuous_on {0..T} (\<lambda>s. L s w)) \<and>
      (\<forall>s\<in>{0..T}. L s \<in> D.ito_integral_at (case_prod (\<lambda>s w. H s w \<bullet> b)) s)" by blast
  qed
  from bchoice[OF this] obtain Lb where Lb: "\<forall>b\<in>Basis. progressive_process M F 0 (Lb b) \<and>
      (AE w in M. continuous_on {0..T} (\<lambda>s. Lb b s w)) \<and>
      (\<forall>s\<in>{0..T}. Lb b s \<in> D.ito_integral_at (case_prod (\<lambda>s w. H s w \<bullet> b)) s)" ..
  let ?L = "\<lambda>s w. \<Sum>b\<in>Basis. Lb b s w *\<^sub>R b"
  have Lin: "?L s w \<bullet> b = Lb b s w" if "b \<in> Basis" for s w b by (rule inner_Basis_sum_scaleR[OF that])
  have Lm: "Lb b s \<in> borel_measurable (F s)" if b: "b \<in> Basis" and s: "0 \<le> s" for b s
  proof -
    interpret Lp: progressive_process M F 0 "Lb b" using Lb b by blast
    show ?thesis by (rule Lp.adapted[OF s])
  qed
  have La: "adapted_on {0..T} F ?L borel"
    unfolding adapted_on_def by (intro ballI borel_measurable_sum borel_measurable_scaleR Lm) auto
  have Lc: "AE w in M. continuous_on {0..T} (\<lambda>s. ?L s w)"
  proof -
    have "AE w in M. \<forall>b\<in>Basis. continuous_on {0..T} (\<lambda>s. Lb b s w)"
      by (rule AE_finite_allI) (use Lb in auto)
    then show ?thesis by eventually_elim (intro continuous_intros, auto)
  qed
  have Lrep: "(\<lambda>w. ?L t w \<bullet> b) \<in> D.ito_integral_at (\<lambda>(s, w). H s w \<bullet> b) t"
    if b: "b \<in> Basis" and t: "t \<in> {0..T}" for b t
    using Lb b t by (simp add: Lin[OF b] case_prod_unfold)
  have LJ: "AE w in M. \<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = ?L s w"
  proof -
    have each: "AE w in M. \<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w \<bullet> b = Lb b s w" if b: "b \<in> Basis" for b
      by (rule local_ito_integral_rep_stopped_horizon[OF J[OF b] stages(1)[OF b] T, of "Lb b"])
        (use Lb b in auto)
    have "AE w in M. \<forall>b\<in>Basis. \<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w \<bullet> b = Lb b s w"
      by (rule AE_finite_allI) (use each in auto)
    then show ?thesis
    proof eventually_elim
      fix w assume e: "\<forall>b\<in>Basis. \<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w \<bullet> b = Lb b s w"
      show "\<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = ?L s w"
      proof (intro ballI, rule euclidean_eqI)
        fix s and b :: 'v assume s: "s \<in> {0..T}" and b: "b \<in> Basis"
        show "J (ito_stop ?\<tau> s w) w \<bullet> b = ?L s w \<bullet> b"
          unfolding Lin[OF b] by (rule e[rule_format, OF b s])
      qed
    qed
  qed
  let ?y = "\<lambda>w. md_clip r (y w + V 0 w)"
  let ?W = "\<lambda>s w. md_clip r (V s w - V 0 w)"
  let ?Z = "\<lambda>s w. ?y w + ?W s w + ?L s w"
  have V0: "V 0 \<in> borel_measurable (F 0)" by (rule adapted_onD[OF V]) (simp add: T)
  have y': "?y \<in> borel_measurable (F 0)" using y V0 by measurable
  have W: "adapted_on {0..T} F ?W borel"
  proof (unfold adapted_on_def, intro ballI)
    fix s assume s: "s \<in> {0..T}"
    have "V 0 \<in> borel_measurable (F s)" using s by (auto intro!: measurable_F_mono[OF _ V0])
    then show "?W s \<in> borel_measurable (F s)" using adapted_onD[OF V s] by measurable
  qed
  have Wpaths: "AE w in M. continuous_on {0..T} (\<lambda>s. ?W s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. ?W s w \<bullet> b) T)"
    using paths
  proof eventually_elim
    fix w assume p: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    have c: "continuous_on {0..T} (\<lambda>s. ?W s w)" using p by (intro continuous_intros) simp
    have "ito_bounded_variation (\<lambda>s. ?W s w \<bullet> b) T" if b: "b \<in> Basis" for b
    proof -
      let ?h = "\<lambda>x. max (-r) (min r (x - V 0 w \<bullet> b))"
      have "ito_bounded_variation (?h \<circ> (\<lambda>s. V s w \<bullet> b)) T"
        by (rule ito_bounded_variation_compose_nonexpansive) (use p b in \<open>auto simp: min_def max_def abs_if\<close>)
      then show ?thesis by (simp add: comp_def md_clip_inner[OF b] inner_diff_left)
    qed
    then show "continuous_on {0..T} (\<lambda>s. ?W s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. ?W s w \<bullet> b) T)"
      using c by blast
  qed
  let ?R = "2 * (real DIM('v) * r) + r"
  have Zrange: "AE w in M. \<forall>s\<in>{0..T}. ?Z s w \<in> cball 0 ?R"
    using LJ Bnd
  proof eventually_elim
    fix w assume lj: "\<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = ?L s w"
      and bd: "(\<forall>s\<in>{0..?a w}. norm (J s w) \<le> r) \<and>
        (0 < ?a w \<longrightarrow> norm (y w + V 0 w) \<le> r \<and> (\<forall>s\<in>{0..?a w}. norm (V s w - V 0 w) \<le> r))"
    show "\<forall>s\<in>{0..T}. ?Z s w \<in> cball 0 ?R"
    proof
      fix s assume s: "s \<in> {0..T}"
      then have "ito_stop ?\<tau> s w \<le> ?a w" by (auto intro: monoD[OF ito_stop_mono])
      then have cap: "ito_stop ?\<tau> s w \<in> {0..?a w}" by simp
      have "norm (?L s w) \<le> r" using bd[THEN conjunct1, rule_format, OF cap] unfolding lj[rule_format, OF s] .
      then have "norm (?Z s w) \<le> ?R"
        using md_clip_norm[OF r, of "y w + V 0 w"] md_clip_norm[OF r, of "V s w - V 0 w"]
          norm_triangle_ineq[of "?y w" "?W s w"] norm_triangle_ineq[of "?y w + ?W s w" "?L s w"] by linarith
      then show "?Z s w \<in> cball 0 ?R" by (simp add: mem_cball_0)
    qed
  qed
  have bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. norm (Df s (?Z s w)) \<le> B"
  proof -
    obtain b where b: "\<And>x. x \<in> {0..T} \<times> cball 0 ?R \<Longrightarrow> norm (case_prod Df x) \<le> b"
      by (rule continuous_on_compact_bound[OF compact_Times[OF compact_Icc compact_cball] cx[OF compact_cball]]) blast
    have "AE w in M. \<forall>s\<in>{0..T}. norm (Df s (?Z s w)) \<le> max 0 b"
      using Zrange
    proof eventually_elim
      fix w assume z: "\<forall>s\<in>{0..T}. ?Z s w \<in> cball 0 ?R"
      show "\<forall>s\<in>{0..T}. norm (Df s (?Z s w)) \<le> max 0 b"
      proof
        fix s assume s: "s \<in> {0..T}"
        have "(s, ?Z s w) \<in> {0..T} \<times> cball 0 ?R" using s z by blast
        from b[OF this] show "norm (Df s (?Z s w)) \<le> max 0 b" by simp
      qed
    qed
    then show ?thesis by (intro exI[of _ "max 0 b"]) simp
  qed
  obtain Q' R where Q': "predictable_process M F 0 Q'" "AE w in M. \<forall>s\<in>{0..T}. Q' s w = Df s (?Z s w) (H s w)"
    and R: "AE w in M. continuous_on {0..} (\<lambda>s. R s w)"
      "\<And>s. s \<in> {0..T} \<Longrightarrow> R s \<in> D.ito_integral_at (case_prod Q') s"
    and form: "AE w in M. \<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
      (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t) + R t w +
      (LINT s:{0<..t}|D.bracket_kernel w. D2f s (?Z s w) (H s w) (H s w)) / 2"
  proof (rule D.md_ito_formula_finite[where y="?y" and V="?W" and J="?L" and H=H, OF H L2b Lrep La Lc y' W Wpaths dt dx dxx ct cx cxx bound])
    fix Q' R assume q: "predictable_process M F 0 Q'" "AE w in M. \<forall>s\<in>{0..T}. Q' s w = Df s (?Z s w) (H s w)"
      and c: "AE w in M. continuous_on {0..} (\<lambda>t. R t w)"
      and cls: "\<And>t. t \<in> {0..T} \<Longrightarrow> R t \<in> D.ito_integral_at (case_prod Q') t"
      and formula: "AE w in M. \<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
        (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t) + R t w +
        (LINT s:{0<..t}|D.bracket_kernel w. D2f s (?Z s w) (H s w) (H s w)) / 2"
    show thesis by (rule that[OF q c cls formula])
  qed (assumption+)
  have unstopped: "ito_stop ?\<tau> s w = s" if s: "s \<in> {0..?a w}" for s w
  proof -
    have "0 \<le> s" "s \<le> T" using s ito_stop_le[OF T, of ?\<tau> w] by auto
    then show ?thesis using s by (simp only: ito_stop_cap[symmetric] atLeastAtMost_iff min.absorb1)
  qed
  have clip_ag: "AE w in M. 0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    using LJ Bnd
  proof eventually_elim
    fix w assume lj: "\<forall>s\<in>{0..T}. J (ito_stop ?\<tau> s w) w = ?L s w"
      and bd: "(\<forall>s\<in>{0..?a w}. norm (J s w) \<le> r) \<and>
        (0 < ?a w \<longrightarrow> norm (y w + V 0 w) \<le> r \<and> (\<forall>s\<in>{0..?a w}. norm (V s w - V 0 w) \<le> r))"
    show "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    proof (intro impI ballI)
      fix s assume pos: "0 < ?a w" and s: "s \<in> {0..?a w}"
      have sT: "s \<in> {0..T}" using s ito_stop_le[OF T, of ?\<tau> w] by simp
      have l: "?L s w = J s w" using lj[rule_format, OF sT] unstopped[OF s] by simp
      from bd[THEN conjunct2, rule_format, OF pos] have a: "norm (y w + V 0 w) \<le> r"
        and b: "norm (V s w - V 0 w) \<le> r" using s by auto
      show "?Z s w = Y s w \<and> ?W s w = V s w - V 0 w"
        unfolding Y_def by (simp add: md_clip_id[OF a] md_clip_id[OF b] l)
    qed
  qed
  have agree: "AE w in M. \<forall>s\<in>{0<..?a w}. Q s w = Q' s w"
    using Qeq Q'(2) clip_ag
  proof eventually_elim
    fix w assume p: "\<forall>s\<in>{0..T}. Q s w = Df s (Y s w) (H s w)"
      and q: "\<forall>s\<in>{0..T}. Q' s w = Df s (?Z s w) (H s w)"
      and z: "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    show "\<forall>s\<in>{0<..?a w}. Q s w = Q' s w"
    proof
      fix s assume s: "s \<in> {0<..?a w}"
      have sT: "s \<in> {0..T}" using s ito_stop_le[OF T, of ?\<tau> w] by simp
      have a: "0 < ?a w" and sA: "s \<in> {0..?a w}" using s by auto
      have "?Z s w = Y s w" by (rule z[rule_format, OF a sA, THEN conjunct1])
      then show "Q s w = Q' s w" by (simp add: p[rule_format, OF sT] q[rule_format, OF sT])
    qed
  qed
  have eq: "AE w in M. \<forall>t\<ge>0. B i t w = A (ito_stop ?\<tau> t w) w"
    using stage(5) by eventually_elim blast
  have int_eq: "D.ito_integral_at (case_prod Q) s = D.ito_integral_at (case_prod Q') s" if "s \<in> {0..T}" for s
    by (rule A.stopped_bracket_support_integral_cong(2)[OF stage(4) eq Q Q'(1) agree stage(6)[OF T] that])
  have R': "R s \<in> D.ito_integral_at (case_prod Q) s" if "s \<in> {0..T}" for s
    unfolding int_eq[OF that] by (rule R(2)[OF that])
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
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t) + R t w +
        (LINT s:{0<..t}|D.bracket_kernel w. D2f s (?Z s w) (H s w) (H s w)) / 2"
      and ag: "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
      and ri: "\<forall>s\<in>{0..T}. I (ito_stop ?\<tau> s w) w = R s w"
      and eq: "\<forall>t\<ge>0. B i t w = A (ito_stop ?\<tau> t w) w"
      and good: "w \<in> bracket_good" "w \<in> D.bracket_good"
    show "\<forall>t\<in>{0..?a w}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
      (LINT s:{0<..t}|A.bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..?a w}"
      show "f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
        (LINT s:{0<..t}|A.bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
      proof (cases "t = 0")
        case True
        then show ?thesis by (simp add: T zero set_lebesgue_integral_def signed_stieltjes_integral_zero)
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
        have drift: "signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t =
            signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t" for b
        proof (rule signed_stieltjes_integral_cong_prefix[OF _ T])
          show "0 \<le> t" using t by simp
          show "Df s (?Z s w) b = Df s (Y s w) b" if "s \<in> {0..t}" for s by (simp only: z[OF that])
          show "?W u w \<bullet> b - ?W s w \<bullet> b = V u w \<bullet> b - V s w \<bullet> b" if "s \<in> {0..t}" "u \<in> {0..t}" for s u
            unfolding v[OF that(1)] v[OF that(2)] by (simp add: inner_diff_left)
        qed
        have density: "D.bracket_kernel w = density (A.bracket_kernel w) (indicator {..?a w})"
          by (rule A.stopped_bracket_prefix_kernel[OF D.bracket.ito_bracket_axioms good], rule eq[rule_format])
        have bracket: "(LINT s:{0<..t}|D.bracket_kernel w. D2f s (?Z s w) (H s w) (H s w)) =
          (LINT s:{0<..t}|A.bracket_kernel w. D2f s (Y s w) (H s w) (H s w))"
          unfolding density
        proof (subst set_lebesgue_integral_density_indicator_superset)
          show "{0<..t} \<subseteq> {..?a w}" using t by auto
          show "{0<..t} \<in> sets (A.bracket_kernel w)" "{..?a w} \<in> sets (A.bracket_kernel w)" by simp_all
          show "(LINT s:{0<..t}|A.bracket_kernel w. D2f s (?Z s w) (H s w) (H s w)) =
              (LINT s:{0<..t}|A.bracket_kernel w. D2f s (Y s w) (H s w) (H s w))"
            by (rule set_lebesgue_integral_cong) (simp, intro allI impI, subst z', assumption, rule refl)
        qed
        have zt: "?Z t w = Y t w" and z0: "?Z 0 w = Y 0 w" by (rule z, use t in simp)+
        have "I t w = R t w" using ri[rule_format, OF tT] by (simp only: stop)
        with form[rule_format, OF tT] show ?thesis by (simp only: zt z0 time drift bracket)
      qed
    qed
  qed
qed

text \<open>The stage identities on integer horizons are pasted on one full
  event; signed prefix consistency of each coordinate drift integral then gives
  every real horizon.\<close>
lemma md_ito_formula_from_bounded_stages:
  fixes f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V J H Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and Q I :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and Q: "predictable_process M F 0 Q"
    and Qeq: "AE w in M. \<forall>s\<ge>0. Q s w = Df s (Y s w) (H s w)"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and I: "local_ito_integral_rep M F X A Q I"
    and stages: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_stages M F X A (\<lambda>s w. H s w \<bullet> b) \<tau> U B"
      "local_ito_integral_stages M F X A Q \<tau> U B"
    and r: "\<And>i. 0 \<le> r i"
    and bd: "\<And>i T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. norm (J s w) \<le> r i) \<and>
      (0 < ito_stop (\<tau> i) T w \<longrightarrow> norm (y w + V 0 w) \<le> r i \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> i) T w}. norm (V s w - V 0 w) \<le> r i))"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  shows "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. D2f s (Y s w) (H s w) (H s w)) / 2"
proof -
  let ?G = "\<lambda>T t w. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. D2f s (Y s w) (H s w) (H s w)) / 2"
  have finite: "AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> i) (real (Suc k)) w}. ?G (real (Suc k)) t w" for i k
  proof -
    let ?T = "real (Suc k)"
    have T: "0 \<le> ?T" by simp
    have p: "AE w in M. \<forall>s\<in>{0..?T}. Q s w = Df s (Y s w) (H s w)" using Qeq by eventually_elim auto
    have v: "adapted_on {0..?T} F V borel" using V unfolding adapted_def by (rule adapted_on_mono) auto
    show ?thesis unfolding Y_def
      by (rule md_ito_formula_local_stage[OF T r[of i] H Q p[unfolded Y_def] J I stages bd[OF T, of i] y v paths[of k]
          _ _ _ ct[OF T] cx[OF T] cxx[OF T]]) (auto intro: dt dx dxx)
  qed
  have joint: "AE w in M. \<forall>i k. \<forall>t\<in>{0..ito_stop (\<tau> i) (real (Suc k)) w}. ?G (real (Suc k)) t w"
    unfolding AE_all_countable by (rule allI finite)+
  have vpath: "AE w in M. \<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
    (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    unfolding AE_all_countable by (rule allI, rule paths)
  have jpath: "AE w in M. continuous_on {0..} (\<lambda>s. J s w)" by (rule local_ito_integral_rep_coordinates(3)[OF J])
  show ?thesis using joint vpath jpath local_ito_integral_stagesD(3)[OF stages(2)]
  proof eventually_elim
    fix w assume g: "\<forall>i k. \<forall>t\<in>{0..ito_stop (\<tau> i) (real (Suc k)) w}. ?G (real (Suc k)) t w"
      and v: "\<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
        (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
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
        and Vb: "\<And>b. b \<in> Basis \<Longrightarrow> ito_bounded_variation (\<lambda>s. V s w \<bullet> b) ?L" by simp_all
      have Yc: "continuous_on {0..?L} (\<lambda>s. Y s w)" unfolding Y_def using Jc Vc by (intro continuous_intros)
      obtain R where R: "(\<lambda>s. Y s w) ` {0..?L} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF Yc])
      have Dc: "continuous_on {0..?L} (\<lambda>s. Df s (Y s w))"
        by (rule continuous_on_path_weight[OF Yc R cx[OF L compact_cball]])
      have drift: "signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t =
          signed_stieltjes_integral ?L (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t" if b: "b \<in> Basis" for b
      proof (rule signed_stieltjes_integral_restrict_prefix[OF t k])
        show "continuous_on {0..?L} (\<lambda>s. Df s (Y s w) b)"
          by (intro blinfun.continuous_on continuous_on_const Dc)
        show "continuous_on {0..?L} (\<lambda>s. V s w \<bullet> b)" by (intro continuous_intros Vc)
        show "ito_bounded_variation (\<lambda>s. V s w \<bullet> b) ?L" by (rule Vb[OF b])
      qed
      interpret L: ito_bracket_prefix M F A ?L
        by (intro ito_bracket_prefix.intro[OF ito_bracket_axioms] ito_bracket_prefix_axioms.intro L)
      have br: "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. D2f s (Y s w) (H s w) (H s w)) =
        (LINT s:{0<..t}|L.bracket_kernel w. D2f s (Y s w) (H s w) (H s w))"
        unfolding L.bracket_kernel_restrict_prefix[OF T k]
        by (rule set_lebesgue_integral_density_indicator_superset) (simp only: L.sets_bracket_kernel, simp, simp only: L.sets_bracket_kernel, simp, use t in auto)
      have ds: "(\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) =
          (\<Sum>b\<in>Basis. signed_stieltjes_integral ?L (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t)"
        by (rule sum.cong[OF refl drift])
      from g[rule_format, OF tL] show "?G T t w" unfolding ds br .
    qed
  qed
qed

text \<open>The local multivariate formula for one driver. The state is
  @{text "y + V + J"} in a Euclidean space; each coordinate of @{text J} is
  the local integral of the matching coordinate of @{text H}, and @{text V}
  is continuous with coordinates of bounded variation on bounded horizons.
  The integrand of the formula is the derivative in the direction of the
  integrand; its local integral uses the actual representative.\<close>
theorem md_ito_formula_local:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and H V J :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and f ft :: "real \<Rightarrow> 'v \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real" and y :: "'a \<Rightarrow> 'v"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)" and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and fin: "\<And>b k. b \<in> Basis \<Longrightarrow> AE w in M. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  obtains Q I where "predictable_process M F 0 Q"
    "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    "AE w in M. \<forall>T\<ge>0. ito_path_energy Q T w < top"
    "local_ito_integral_rep M F X A Q I"
    "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (y w + V s w + J s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
proof -
  have vc: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)" for k
    using paths[of k] by eventually_elim simp
  note Jv = local_ito_integral_rep_coordinates[OF J]
  obtain Q where Q: "predictable_process M F 0 Q"
    and eq: "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    and en: "AE w in M. \<forall>T\<ge>0. ito_path_energy Q T w < top"
    by (rule md_ito_formula_predictable_weight[OF H fin Jv(2) Jv(3) y V vc dxx cx]) blast
  obtain \<tau> U B where st: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_stages M F X A (\<lambda>s w. H s w \<bullet> b) \<tau> U B"
    "local_ito_integral_stages M F X A Q \<tau> U B"
    and bd: "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J s w) \<le> real (Suc n)) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
    by (rule md_ito_formula_common_stages[OF Xc stops mono exhaust Y C Ye Ce H fin J y V vc Q eq cx]) blast+
  obtain I where I: "local_ito_integral_rep M F X A Q I"
    by (rule local_ito_integral_rep_from_stages[OF st(2)]) blast
  show thesis
    by (rule that[OF Q eq en I], rule md_ito_formula_from_bounded_stages[OF H Q eq J I st _ bd y V paths dt dx dxx ct cx cxx]) simp_all
qed

text \<open>The drift in \<open>dt\<close> form: each coordinate of @{text V} is the Lebesgue
  integral of the matching coordinate of a predictable integrand with
  continuous paths. The Stieltjes drift terms become one time integral.\<close>
corollary md_ito_formula_local_dt:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and H J \<beta> V :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and f ft :: "real \<Rightarrow> 'v \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real" and y :: "'a \<Rightarrow> 'v"
    and \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  defines "V \<equiv> \<lambda>s w. \<Sum>c\<in>Basis. (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) *\<^sub>R c"
  assumes Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and stops: "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    and mono: "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    and Y: "\<And>n. martingale M F 0 (Y n)" and C: "\<And>n. martingale M F 0 (C n)"
    and Ye: "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    and Ce: "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    and H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and fin: "\<And>b k. b \<in> Basis \<Longrightarrow> AE w in M. ito_path_energy (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)"
    and \<beta>: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. \<beta> s w \<bullet> b)"
    and \<beta>c: "AE w in M. continuous_on {0..} (\<lambda>s. \<beta> s w)"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  obtains Q I where "predictable_process M F 0 Q"
    "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    "AE w in M. \<forall>T\<ge>0. ito_path_energy Q T w < top"
    "local_ito_integral_rep M F X A Q I"
    "AE w in M. \<forall>t\<ge>0. f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w) + Df s (y w + V s w + J s w) (\<beta> s w)) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A t w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
proof -
  have Vin: "V s w \<bullet> c = (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c)" if "c \<in> Basis" for s w c
    unfolding V_def by (rule inner_Basis_sum_scaleR[OF that])
  have V: "adapted F V borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix s :: real assume "s \<in> {0..}"
    then have s: "0 \<le> s" by simp
    have "(\<lambda>w. LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) \<in> borel_measurable (F s)" if c: "c \<in> Basis" for c
    proof -
      have "ito_drift_prefix s (\<lambda>u w. \<beta> u w \<bullet> c) s \<in> borel_measurable (F s)"
        by (rule adaptedD[OF ito_predictable_drift_adapted[OF s \<beta>[OF c]]]) (use s in simp)
      moreover have "ito_drift_prefix s (\<lambda>u w. \<beta> u w \<bullet> c) s = (\<lambda>w. LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c)"
        by (rule ext) (simp add: ito_drift_prefix_def)
      ultimately show ?thesis by simp
    qed
    then show "V s \<in> borel_measurable (F s)"
      unfolding V_def by (intro borel_measurable_sum borel_measurable_scaleR) auto
  qed
  have hc: "continuous_on {0..T} (\<lambda>u. \<beta> u w \<bullet> c)" if "continuous_on {0..} (\<lambda>s. \<beta> s w)" for T w c
    by (intro continuous_intros continuous_on_subset[OF that]) auto
  have g0: "continuous_on {0..T} (\<lambda>_::real. 0::real)" for T by simp
  have Vpath: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>c\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T)"
    if bc: "continuous_on {0..} (\<lambda>s. \<beta> s w)" and T: "0 \<le> T" for T w
  proof
    note ds = ito_drift_stieltjes[OF T hc[OF bc] g0]
    show "continuous_on {0..T} (\<lambda>s. V s w)" unfolding V_def using ds(1) by (intro continuous_intros) auto
    show "\<forall>c\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T"
      using ds(2) by (simp add: Vin)
  qed
  have paths: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))" for k
    using \<beta>c by eventually_elim (rule Vpath, simp_all)
  obtain Q I where Q: "predictable_process M F 0 Q"
    "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    "AE w in M. \<forall>T\<ge>0. ito_path_energy Q T w < top"
    and I: "local_ito_integral_rep M F X A Q I"
    and form: "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (y w + V s w + J s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
    by (rule md_ito_formula_local[OF Xc stops mono exhaust Y C Ye Ce H fin J y V paths dt dx dxx ct cx cxx]) blast
  have Jc: "AE w in M. continuous_on {0..} (\<lambda>s. J s w)" by (rule local_ito_integral_rep_coordinates(3)[OF J])
  have "AE w in M. \<forall>t\<ge>0. f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w) + Df s (y w + V s w + J s w) (\<beta> s w)) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A t w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
    using form \<beta>c Jc
  proof eventually_elim
    fix w assume fw: "\<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (y w + V s w + J s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
      and bc: "continuous_on {0..} (\<lambda>s. \<beta> s w)" and jc: "continuous_on {0..} (\<lambda>s. J s w)"
    show "\<forall>t\<ge>0. f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w) + Df s (y w + V s w + J s w) (\<beta> s w)) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A t w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      let ?Y = "\<lambda>s. y w + V s w + J s w"
      have Yc: "continuous_on {0..t} ?Y"
        using Vpath[OF bc t] continuous_on_subset[OF jc, of "{0..t}"] by (intro continuous_intros) auto
      obtain R where R: "?Y ` {0..t} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF Yc])
      have Dc: "continuous_on {0..t} (\<lambda>s. Df s (?Y s))"
        by (rule continuous_on_path_weight[OF Yc R cx[OF t compact_cball]])
      have ftc: "continuous_on {0..t} (\<lambda>s. ft s (?Y s))"
        by (rule continuous_on_path_weight[OF Yc R ct[OF t compact_cball]])
      have gc: "continuous_on {0..t} (\<lambda>s. Df s (?Y s) c)" for c
        by (intro blinfun.continuous_on continuous_on_const Dc)
      have pc: "continuous_on {0..t} (\<lambda>s. Df s (?Y s) c * (\<beta> s w \<bullet> c))" for c
        by (intro continuous_intros gc hc[OF bc])
      have int: "set_integrable lborel {0<..t} (\<lambda>s. Df s (?Y s) c * (\<beta> s w \<bullet> c))" for c
        by (rule ito_continuous_set_integrable[OF pc]) (use t in auto)
      have drift: "signed_stieltjes_integral t (\<lambda>s. Df s (?Y s) c) (\<lambda>s. V s w \<bullet> c) t =
          (LINT s:{0<..t}|lborel. Df s (?Y s) c * (\<beta> s w \<bullet> c))" if c: "c \<in> Basis" for c
        using ito_drift_stieltjes(3)[OF t hc[OF bc] gc, of t] t by (simp add: Vin[OF c])
      have sum: "(\<Sum>c\<in>Basis. signed_stieltjes_integral t (\<lambda>s. Df s (?Y s) c) (\<lambda>s. V s w \<bullet> c) t) =
          (LINT s:{0<..t}|lborel. Df s (?Y s) (\<beta> s w))"
      proof -
        have "(\<Sum>c\<in>Basis. signed_stieltjes_integral t (\<lambda>s. Df s (?Y s) c) (\<lambda>s. V s w \<bullet> c) t) =
            (\<Sum>c\<in>Basis. LINT s:{0<..t}|lborel. Df s (?Y s) c * (\<beta> s w \<bullet> c))"
          by (rule sum.cong[OF refl drift])
        also have "\<dots> = (LINT s:{0<..t}|lborel. (\<Sum>c\<in>Basis. Df s (?Y s) c * (\<beta> s w \<bullet> c)))"
          by (rule set_integral_finite_sum(2)[symmetric]) (simp_all add: int)
        also have "\<dots> = (LINT s:{0<..t}|lborel. Df s (?Y s) (\<beta> s w))"
          by (rule arg_cong[where f="set_lebesgue_integral lborel {0<..t}"], rule ext)
            (simp add: blinfun_linear_Basis[of "Df _ _" "\<beta> _ w"] mult.commute)
        finally show ?thesis .
      qed
      have tint: "set_integrable lborel {0<..t} (\<lambda>s. ft s (?Y s))"
        by (rule ito_continuous_set_integrable[OF ftc]) (use t in auto)
      have dint: "set_integrable lborel {0<..t} (\<lambda>s. Df s (?Y s) (\<beta> s w))"
      proof (rule ito_continuous_set_integrable)
        have "continuous_on {0..t} (\<lambda>s. \<beta> s w)" by (rule continuous_on_subset[OF bc]) auto
        then show "continuous_on {0..t} (\<lambda>s. Df s (?Y s) (\<beta> s w))"
          by (intro blinfun.continuous_on Dc)
      qed (use t in auto)
      have add: "(LINT s:{0<..t}|lborel. ft s (?Y s) + Df s (?Y s) (\<beta> s w)) =
          (LINT s:{0<..t}|lborel. ft s (?Y s)) + (LINT s:{0<..t}|lborel. Df s (?Y s) (\<beta> s w))"
        by (rule set_integral_add(2)[OF tint dint])
      show "f t (?Y t) - f 0 (?Y 0) =
        (LINT s:{0<..t}|lborel. ft s (?Y s) + Df s (?Y s) (\<beta> s w)) + I t w +
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A t w. D2f s (?Y s) (H s w) (H s w)) / 2"
        using fw[rule_format, OF t, of t] t unfolding add sum by simp
    qed
  qed
  then show thesis by (rule that[OF Q I])
qed

end

subsection \<open>Local drivers\<close>

lemma ito_local_driver_witnesses:
  assumes driver: "ito_local_driver M F X A"
  obtains \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  where "ito_bracket M F A" "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    "\<And>n. martingale M F 0 (Y n)" "\<And>n. martingale M F 0 (C n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
proof -
  let ?D = "\<lambda>t w. X t w - X 0 w"
  let ?C = "\<lambda>t w. (?D t w)^2 - A t w"
  from driver have bracket: "ito_bracket M F A"
    and Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and centered: "ito_raw_local_martingale_witness M F ?D"
    and compensated: "ito_raw_local_martingale_witness M F ?C"
    unfolding ito_local_driver_def by blast+
  obtain \<rho> U where D: "\<And>n::nat. ito_stopping_time M F (\<rho> n)" "\<And>w. mono (\<lambda>n. \<rho> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "\<And>n. martingale M F 0 (U n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U n t w = ?D (ito_stop (\<rho> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF centered]) blast
  obtain \<tau> W where C: "\<And>n::nat. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w" "\<And>n. martingale M F 0 (W n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. W n t w = ?C (ito_stop (\<tau> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF compensated]) blast
  show thesis by (rule that[OF bracket Xc D(1) C(1) D(2) C(2) D(3) C(3) D(4) C(4) D(5) C(5)])
qed

text \<open>A vector integral against one driver (@{typ unit}-indexed) has the
  coordinate integrals used above.\<close>
lemma ito_vec_integral_rep_single_coordinates:
  fixes X A :: "real \<Rightarrow> 'a \<Rightarrow> real" and H J :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes J: "ito_vec_integral_rep M F (\<lambda>_::unit. X) (\<lambda>_. A) (\<lambda>_. H) J" and b: "b \<in> Basis"
  shows "local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
proof -
  obtain I :: "unit \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (I i b)"
    and "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    and e: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    by (rule ito_vec_integral_repE[OF J]) (rule that; assumption)
  have "(\<lambda>t w. J t w \<bullet> b) = I () b" using e[OF b] by (simp add: fun_eq_iff UNIV_unit)
  with I[OF b, of "()"] show ?thesis by simp
qed

text \<open>The same formula for a local driver; the localising data of the
  driver are taken from its definition.\<close>
corollary md_ito_formula_local_driver:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and H V J :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and f ft :: "real \<Rightarrow> 'v \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real" and y :: "'a \<Rightarrow> 'v"
  assumes driver: "ito_local_driver M F X A"
    and H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and fin: "\<And>b k. b \<in> Basis \<Longrightarrow> AE w in M. ito_bracket.ito_path_energy M A (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  obtains Q I where "predictable_process M F 0 Q"
    "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    "AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M A Q T w < top"
    "local_ito_integral_rep M F X A Q I"
    "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f t (y w + V t w + J t w) - f 0 (y w + V 0 w + J 0 w) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + J s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (y w + V s w + J s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w.
        D2f s (y w + V s w + J s w) (H s w) (H s w)) / 2"
proof -
  obtain \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Y C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    where W: "ito_bracket M F A" "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    "\<And>n. martingale M F 0 (Y n)" "\<And>n. martingale M F 0 (C n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. Y n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    by (rule ito_local_driver_witnesses[OF driver]) (rule that; assumption)
  interpret B: ito_bracket M F A by (rule W(1))
  show thesis
    by (rule B.md_ito_formula_local[OF W(2-12) H fin J y V paths dt dx dxx ct cx cxx]) (assumption | rule that)+
qed

section \<open>The generator of a vector diffusion\<close>

text \<open>The library Fréchet derivative packaged as a bounded-linear function. The
  selector is total, but its derivative interpretation requires differentiability.\<close>
definition blinfun_frechet_derivative ::
  "('v::real_normed_vector \<Rightarrow> 'w::real_normed_vector) \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'w" where
  "blinfun_frechet_derivative f v = Blinfun (frechet_derivative f (at v))"

lemma blinfun_frechet_derivative_eq:
  assumes "(f has_derivative blinfun_apply D) (at v)"
  shows "blinfun_frechet_derivative f v = D"
  unfolding blinfun_frechet_derivative_def frechet_derivative_at[OF assms, symmetric]
  by (rule blinfun.blinfun_apply_inverse)

text \<open>@{text f} is \<open>C\<^sup>2\<close> on @{text S} with Fréchet derivatives @{text Df} and
  @{text D2f}.\<close>
definition ito_c2_on_md ::
  "'v::euclidean_space set \<Rightarrow> ('v \<Rightarrow> real) \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real) \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real) \<Rightarrow> bool" where
  "ito_c2_on_md S f Df D2f \<longleftrightarrow>
    (\<forall>x\<in>S. (f has_derivative blinfun_apply (Df x)) (at x) \<and> (Df has_derivative blinfun_apply (D2f x)) (at x)) \<and>
    continuous_on S D2f"

lemma ito_c2_on_mdD:
  assumes "ito_c2_on_md S f Df D2f"
  shows "\<And>x. x \<in> S \<Longrightarrow> (f has_derivative blinfun_apply (Df x)) (at x)"
    "\<And>x. x \<in> S \<Longrightarrow> (Df has_derivative blinfun_apply (D2f x)) (at x)"
    "continuous_on S D2f"
  using assms unfolding ito_c2_on_md_def by blast+

lemma ito_c2_on_md_continuous_on:
  assumes "ito_c2_on_md S f Df D2f"
  shows "continuous_on S f" "continuous_on S Df"
  using ito_c2_on_mdD[OF assms]
  by (auto intro!: continuous_at_imp_continuous_on has_derivative_continuous)

text \<open>The generator for a drift @{text b} and a diffusion matrix given by
  its columns @{text "\<sigma> i"}, one for each driver.\<close>
definition ito_generator_md ::
  "('v::euclidean_space \<Rightarrow> 'v) \<Rightarrow> ('i::finite \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real) \<Rightarrow>
    ('v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real) \<Rightarrow> 'v \<Rightarrow> real" where
  "ito_generator_md b \<sigma> Df D2f x = Df x (b x) + (\<Sum>i\<in>UNIV. D2f x (\<sigma> i x) (\<sigma> i x)) / 2"

lemma ito_generator_md_single:
  "ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f x = Df x (b x) + D2f x (\<sigma> x) (\<sigma> x) / 2"
  by (simp add: ito_generator_md_def)

lemma continuous_on_ito_generator_md [continuous_intros]:
  assumes "continuous_on S b" "\<And>i. continuous_on S (\<sigma> i)" "continuous_on S Df" "continuous_on S D2f"
  shows "continuous_on S (ito_generator_md b \<sigma> Df D2f)"
  unfolding ito_generator_md_def by (intro continuous_intros blinfun.continuous_on assms) simp

text \<open>The scalar notions are the instances on the real line, with the
  derivatives as multiplications.\<close>
lemma ito_c2_on_md_real:
  assumes f: "ito_c2_on S f f' f''"
  shows "ito_c2_on_md S f (\<lambda>x. blinfun_mult_left (f' x)) (\<lambda>x. blinfun_scaleR_left (blinfun_mult_left (f'' x)))"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x assume x: "x \<in> S"
  have "(f has_derivative (*) (f' x)) (at x)"
    using ito_c2_onD(1)[OF f x] by (simp add: has_field_derivative_def)
  then have "(f has_derivative (\<lambda>h. h * f' x)) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff mult.commute)
  then show "(f has_derivative blinfun_apply (blinfun_mult_left (f' x))) (at x)"
    by (simp add: blinfun_mult_left.rep_eq)
  have d: "(f' has_derivative (\<lambda>h. f'' x * h)) (at x)"
    using ito_c2_onD(2)[OF f x] by (simp add: has_field_derivative_def)
  have "((\<lambda>x. blinfun_mult_left (f' x)) has_derivative (\<lambda>h. blinfun_mult_left (f'' x * h))) (at x)"
    by (rule bounded_linear.has_derivative[OF bounded_linear_blinfun_mult_left d])
  moreover have "blinfun_mult_left (f'' x * h) = blinfun_scaleR_left (blinfun_mult_left (f'' x)) h" for h
    by (rule blinfun_eqI) (simp add: blinfun_mult_left.rep_eq blinfun_scaleR_left.rep_eq blinfun.scaleR_left)
  ultimately show "((\<lambda>x. blinfun_mult_left (f' x)) has_derivative
      blinfun_apply (blinfun_scaleR_left (blinfun_mult_left (f'' x)))) (at x)"
    by simp
next
  show "continuous_on S (\<lambda>x. blinfun_scaleR_left (blinfun_mult_left (f'' x)))"
    by (intro bounded_linear.continuous_on[OF bounded_linear_blinfun_scaleR_left]
        bounded_linear.continuous_on[OF bounded_linear_blinfun_mult_left] ito_c2_onD(3)[OF f])
qed

lemma ito_c2_on_md_imp_real:
  assumes c2: "ito_c2_on_md S f D D2"
  shows "ito_c2_on S f (\<lambda>v. D v 1) (\<lambda>v. D2 v 1 1)"
  unfolding ito_c2_on_def
proof (intro conjI ballI)
  fix v assume v: "v \<in> S"
  have real_blinfun: "A h = h *\<^sub>R A 1" for A :: "real \<Rightarrow>\<^sub>L 'w::real_normed_vector" and h
  proof -
    have "A (h *\<^sub>R 1) = h *\<^sub>R A 1" by (rule blinfun.scaleR_right)
    then show ?thesis by simp
  qed
  show "(f has_real_derivative D v 1) (at v)"
    unfolding has_real_derivative_iff_has_vector_derivative has_vector_derivative_def
    by (rule has_derivative_eq_rhs[OF ito_c2_on_mdD(1)[OF c2 v]]) (intro ext real_blinfun)
  have d: "((\<lambda>u. D u 1) has_derivative (\<lambda>h. D2 v h 1)) (at v)"
    by (rule bounded_linear.has_derivative[OF blinfun.bounded_linear_left ito_c2_on_mdD(2)[OF c2 v]])
  show "((\<lambda>u. D u 1) has_real_derivative D2 v 1 1) (at v)"
    unfolding has_real_derivative_iff_has_vector_derivative has_vector_derivative_def
  proof (rule has_derivative_eq_rhs[OF d], rule ext)
    fix h
    show "D2 v h 1 = h *\<^sub>R D2 v 1 1"
      by (subst real_blinfun[of "D2 v"]) (simp add: blinfun.scaleR_left)
  qed
next
  show "continuous_on S (\<lambda>v. D2 v 1 1)"
    by (intro blinfun.continuous_on continuous_intros ito_c2_on_mdD(3)[OF c2])
qed

lemma ito_generator_md_real:
  "ito_generator_md b (\<lambda>_::unit. \<sigma>) (\<lambda>x. blinfun_mult_left (f' x))
      (\<lambda>x. blinfun_scaleR_left (blinfun_mult_left (f'' x))) x = ito_generator b \<sigma> f' f'' x"
  by (simp add: ito_generator_md_single ito_generator_def blinfun_mult_left.rep_eq
      blinfun_scaleR_left.rep_eq blinfun.scaleR_left power2_eq_square algebra_simps)

subsection \<open>Proof automation for \<open>C\<^sup>2\<close> goals\<close>

text \<open>Closure rules for @{const ito_c2_on_md} are tagged @{text ito_c2_md_intros}. Each has a
  conclusion @{text "ito_c2_on_md A (\<lambda>v. \<dots>) D D2"} whose function is a higher-order pattern and
  whose derivatives are computed from those of the parts, so that @{text rule} instantiates
  @{text D} and @{text D2}. The method @{text ito_c2} applies them.\<close>

named_theorems ito_c2_md_intros "C2 closure rules for ito_c2_on_md with computed derivatives"

text \<open>The engine @{text Ito_Auto} is a deterministic goal-directed prover, generic over
  its rule set. On each goal, first to last, it tries in order:
  \<^enum> an assumption of the goal;
  \<^enum> @{method measurable}, after unfolding the configured @{text meas_unfold} facts, if it solves
    the goal;
  \<^enum> the first rule among the rules generated for the goal by the configured @{text gen}
    function, the @{text intro} facts and the configured rules that applies, followed by the same
    treatment of each new subgoal;
  \<^enum> @{method simp} with the configured and the @{text simp} facts, if it solves the goal;
  \<^enum> the same @{method simp}, if one of the rules of step 3 then applies to the result;
  \<^enum> @{text continuous_intros} and the @{text open_Collect} rules, after the same @{method simp}
    with the configured @{text topo_unfold} facts, if they solve the goal.

  It commits to the first step that applies and never backtracks. Goals it cannot solve stay in
  place, apart from schematic variables instantiated on the way; it fails only if it changes
  nothing. The nesting of rule applications is bounded by a configuration option (for
  @{text ito_c2}, @{text ito_auto_depth}, default 40); beyond it only the steps that do not
  recurse (1, 2, 4 and 6) are tried. A method built on it takes the arguments
  @{text "intro: thms simp: thms"}; chained facts count as @{text intro} facts. It either works
  on all goals or on the first goal only.\<close>

ML \<open>
structure Ito_Auto =
struct

type config =
  {rules: Proof.context -> thm list,  (* rule set, tried in order after the intro facts *)
   simps: Proof.context -> thm list,  (* extra rules of the simp steps *)
   meas_unfold: thm list,             (* unfolded before measurable *)
   topo_unfold: thm list,             (* unfolded before the topological step *)
   gen: Proof.context -> thm list -> term -> thm list,
     (* rules computed from the goal (with the simp rules of the simp steps), tried first *)
   depth: int Config.T};              (* bound on the nesting of rule applications *)

val depth = Attrib.setup_config_int \<^binding>\<open>ito_auto_depth\<close> (K 40);

(* the first result of a tactic: no backtracking *)
fun first tac st = Option.map fst (Seq.pull (tac st));

val topo_rules = @{thms allI open_Collect_conj open_Collect_disj open_Collect_less
  open_Collect_neq open_Collect_const open_Collect_ex};

(* ctxt with extra simp rules, without duplicate-rule warnings *)
fun simp_ctxt ctxt ths =
  Raw_Simplifier.add_simps ths (Context_Position.set_visible false ctxt)
  |> Context_Position.restore_visible ctxt;

fun tac (cfg: config) ctxt rules simps st0 =
  let
    val sctxt = simp_ctxt ctxt (#simps cfg ctxt @ simps);
    val trules = topo_rules @ Named_Theorems.get ctxt \<^named_theorems>\<open>continuous_intros\<close>;
    val unf = Raw_Simplifier.add_simps (#meas_unfold cfg) (put_simpset HOL_basic_ss ctxt);
    val meas = SELECT_GOAL (TRY (simp_tac unf 1) THEN Measurable.measurable_tac ctxt []);
    val topo = SELECT_GOAL (TRY (asm_full_simp_tac (Raw_Simplifier.add_simps (#topo_unfold cfg) sctxt) 1)
      THEN TRY (DETERM (REPEAT_ALL_NEW (resolve_tac ctxt trules) 1)));
    val simp = asm_full_simp_tac sctxt;
    val max = Config.get ctxt (#depth cfg);
    val n = Thm.nprems_of;
    (* the generated rules for goal i, then the rules *)
    fun rule i st =
      let val gen = #gen cfg ctxt (#simps cfg ctxt @ simps) (Logic.nth_prem (i, Thm.prop_of st))
      in resolve_tac ctxt (gen @ rules) i st end;
    fun simp_rule i st =
      (case first (CHANGED (simp i)) st of
        SOME st' => if n st' = n st then first (rule i) st' else NONE
      | NONE => NONE);
    (* process goal i; the goals that replace it come next *)
    fun goal d i st =
      (case first (FIRST' [assume_tac ctxt, SOLVED' meas] i) st of
        SOME st' => st'
      | NONE =>
        (case if d < max then first (rule i) st else NONE of
          SOME st' => goals (d + 1) i (n st' - n st + 1) st'
        | NONE =>
          (case first (SOLVED' simp i) st of
            SOME st' => st'
          | NONE =>
            (case if d < max then simp_rule i st else NONE of
              SOME st' => goals (d + 1) i (n st' - n st + 1) st'
            | NONE => the_default st (first (SOLVED' topo i) st)))))
    (* process the m goals starting at i, first to last *)
    and goals d i m st =
      if m <= 0 then st
      else let val st' = goal d i st in goals d (i + n st' - n st + 1) (m - 1) st' end;
    val st1 = goals 0 1 (n st0) st0;
  in if Thm.eq_thm (st0, st1) then Seq.empty else Seq.single st1 end;

val section_kw = Scan.lift ((Args.$$$ "intro" || Args.$$$ "simp") --| Args.colon);
val section = section_kw -- Scan.repeat (Scan.unless section_kw Attrib.multi_thm);
fun get k secs = maps (fn (k', ths) => if k = k' then flat ths else []) secs;

(* a method with arguments "intro: thms simp: thms", on all goals or on the first one *)
fun method (cfg: config) all =
  Scan.repeat section >> (fn secs => fn ctxt => METHOD (fn facts =>
    let val t = tac cfg ctxt (facts @ get "intro" secs @ #rules cfg ctxt) (get "simp" secs)
    in if all then t else SELECT_GOAL t 1 end));

(* the configuration of ito_c2 *)
val c2_config: config =
  {rules = fn ctxt => Named_Theorems.get ctxt \<^named_theorems>\<open>ito_c2_md_intros\<close>,
   simps = K [], meas_unfold = [], topo_unfold = [], gen = K (K (K [])), depth = depth};

end
\<close>

method_setup ito_c2 = \<open>Ito_Auto.method Ito_Auto.c2_config false\<close>
  "derivatives of an ito_c2_on_md goal by ito_c2_md_intros (deterministic, first goal)"

text \<open>@{text "ito_c2 intro: thms simp: thms"} computes the derivatives of an
  @{text "ito_c2_on_md A (\<lambda>v. \<dots>) ?D ?D2"} goal, the first goal, with the rules
  @{text ito_c2_md_intros} and the @{text intro} facts (e.g. an instance of
  @{text ito_c2_on_md_compose_on} for a user's scalar function). Where no rule applies, the
  function is simplified with the @{text simp} facts. Side conditions of partial functions
  (@{text "h v \<noteq> 0"}, @{text "0 < h v"}) that @{method simp} does not solve are left as goals.\<close>

lemma ito_c2_on_md_const [ito_c2_md_intros]: "ito_c2_on_md A (\<lambda>v. c) (\<lambda>_. 0) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def by (auto intro!: derivative_eq_intros continuous_intros)

lemma ito_c2_on_md_fst [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::real \<times> 'b::euclidean_space. fst v) (\<lambda>_. fst_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def by (auto simp: fst_blinfun.rep_eq intro!: derivative_eq_intros)

lemma ito_c2_on_md_snd [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::'b::euclidean_space \<times> real. snd v) (\<lambda>_. snd_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def by (auto simp: snd_blinfun.rep_eq intro!: derivative_eq_intros)

lemma ito_c2_on_md_id [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::real. v) (\<lambda>_. id_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def by (auto simp: id_blinfun.rep_eq intro!: derivative_eq_intros)

text \<open>Second-level projections, for states built from nested pairs.\<close>

lemma ito_c2_on_md_fst_snd [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::'a::euclidean_space \<times> (real \<times> 'c::euclidean_space). fst (snd v))
    (\<lambda>_. fst_blinfun o\<^sub>L snd_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def
  by (auto simp: blinfun_apply_blinfun_compose fst_blinfun.rep_eq snd_blinfun.rep_eq comp_def
      intro!: derivative_eq_intros)

lemma ito_c2_on_md_snd_snd [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::'a::euclidean_space \<times> ('b::euclidean_space \<times> real). snd (snd v))
    (\<lambda>_. snd_blinfun o\<^sub>L snd_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def
  by (auto simp: blinfun_apply_blinfun_compose snd_blinfun.rep_eq comp_def
      intro!: derivative_eq_intros)

lemma ito_c2_on_md_fst_fst [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::(real \<times> 'b::euclidean_space) \<times> 'c::euclidean_space. fst (fst v))
    (\<lambda>_. fst_blinfun o\<^sub>L fst_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def
  by (auto simp: blinfun_apply_blinfun_compose fst_blinfun.rep_eq comp_def
      intro!: derivative_eq_intros)

lemma ito_c2_on_md_snd_fst [ito_c2_md_intros]:
  "ito_c2_on_md A (\<lambda>v::('a::euclidean_space \<times> real) \<times> 'c::euclidean_space. snd (fst v))
    (\<lambda>_. snd_blinfun o\<^sub>L fst_blinfun) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def
  by (auto simp: blinfun_apply_blinfun_compose fst_blinfun.rep_eq snd_blinfun.rep_eq comp_def
      intro!: derivative_eq_intros)

lemma ito_c2_on_md_add [ito_c2_md_intros]:
  assumes "ito_c2_on_md A f Df D2f" "ito_c2_on_md A g Dg D2g"
  shows "ito_c2_on_md A (\<lambda>v. f v + g v) (\<lambda>v. Df v + Dg v) (\<lambda>v. D2f v + D2g v)"
  using assms unfolding ito_c2_on_md_def
  by (auto simp: plus_blinfun.rep_eq intro!: has_derivative_add continuous_on_add)

lemma ito_c2_on_md_minus [ito_c2_md_intros]:
  assumes "ito_c2_on_md A f Df D2f" "ito_c2_on_md A g Dg D2g"
  shows "ito_c2_on_md A (\<lambda>v. f v - g v) (\<lambda>v. Df v - Dg v) (\<lambda>v. D2f v - D2g v)"
  using assms unfolding ito_c2_on_md_def
  by (auto simp: minus_blinfun.rep_eq intro!: has_derivative_diff continuous_on_diff)

lemma ito_c2_on_md_cmult [ito_c2_md_intros]:
  assumes "ito_c2_on_md A f Df D2f"
  shows "ito_c2_on_md A (\<lambda>v. c * f v) (\<lambda>v. c *\<^sub>R Df v) (\<lambda>v. c *\<^sub>R D2f v)"
  using assms unfolding ito_c2_on_md_def
  apply (intro conjI ballI)
  subgoal by (auto simp: scaleR_blinfun.rep_eq intro!: derivative_eq_intros)
  subgoal by (auto simp: scaleR_blinfun.rep_eq intro!: derivative_eq_intros)
  by (auto intro!: continuous_intros)

lemma ito_c2_on_md_div_const [ito_c2_md_intros]:
  assumes "ito_c2_on_md A f Df D2f"
  shows "ito_c2_on_md A (\<lambda>v. f v / c) (\<lambda>v. inverse c *\<^sub>R Df v) (\<lambda>v. inverse c *\<^sub>R D2f v)"
  using ito_c2_on_md_cmult[OF assms, of "inverse c"] by (simp add: divide_inverse mult.commute)

named_theorems ito_generator_md_simps "evaluation of ito_generator_md on computed derivatives"

lemmas [ito_generator_md_simps] = ito_generator_md_def blinfun.add_left blinfun.diff_left
  blinfun.scaleR_left blinfun.zero_left blinfun_scaleR_left.rep_eq blinfun_apply_blinfun_compose
  fst_blinfun.rep_eq snd_blinfun.rep_eq id_blinfun.rep_eq plus_blinfun.rep_eq minus_blinfun.rep_eq
  scaleR_blinfun.rep_eq zero_blinfun.rep_eq blinfun.minus_left uminus_blinfun.rep_eq UNIV_unit

text \<open>The scalar generator is the vector one with the derivatives evaluated at @{term 1}.\<close>

lemma ito_generator_md_scalar:
  "ito_generator_md b (\<lambda>_::unit. \<sigma>) D D2 x = ito_generator b \<sigma> (\<lambda>v. D v 1) (\<lambda>v. D2 v 1 1) x"
proof -
  have a: "A h = h * A 1" for A :: "real \<Rightarrow>\<^sub>L real" and h
    using blinfun.scaleR_right[of A h 1] by simp
  have b: "D2 x h = h *\<^sub>R D2 x 1" for h
    using blinfun.scaleR_right[of "D2 x" h 1] by simp
  have c: "D2 x h k = h * k * D2 x 1 1" for h k
  proof -
    have "D2 x h k = h * D2 x 1 k" by (subst b) (simp add: blinfun.scaleR_left)
    also have "D2 x 1 k = k * D2 x 1 1" by (rule a)
    finally show ?thesis by simp
  qed
  show ?thesis
    unfolding ito_generator_md_single ito_generator_def
    by (subst a[of "D x" "b x"], subst c[of "\<sigma> x" "\<sigma> x"]) (simp add: power2_eq_square)
qed

subsection \<open>Dynkin's formula for a vector Itô process driven by a Brownian motion\<close>

context relative_brownian_motion
begin

text \<open>The state is @{text "Y = y + \<integral>\<beta> ds + \<integral>H dW"} in a Euclidean space,
  with drift @{text "\<beta> = b(Y)"} and diffusion @{text "H = \<sigma>(Y)"} after time
  zero. For a \<open>C\<^sup>2\<close> function, @{text "f(Y) - f(Y\<^sub>0)"} minus the time integral of
  the generator is the local integral of @{text "Df(Y)(H)"}. The coefficients
  need only be continuous.\<close>
theorem md_dynkin_formula_local:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and Df :: "'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real" and b \<sigma> :: "'v \<Rightarrow> 'v"
    and y :: "'a \<Rightarrow> 'v" and \<beta> H J Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  defines "Y \<equiv> \<lambda>s w. y w + (\<Sum>c\<in>Basis. (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) *\<^sub>R c) + J s w"
  assumes f: "ito_c2_on_md UNIV f Df D2f"
    and cb: "continuous_on UNIV b" and c\<sigma>: "continuous_on UNIV \<sigma>"
    and H: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> c)"
    and fin: "\<And>c k. c \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (\<lambda>t _. t) (\<lambda>s w. H s w \<bullet> c) (real (Suc k)) w < top"
    and J: "\<And>c. c \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X (\<lambda>t _. t) (\<lambda>s w. H s w \<bullet> c) (\<lambda>t w. J t w \<bullet> c)"
    and y: "y \<in> borel_measurable (F 0)"
    and \<beta>: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. \<beta> s w \<bullet> c)"
    and \<beta>c: "AE w in M. continuous_on {0..} (\<lambda>s. \<beta> s w)"
    and drift: "AE w in M. \<forall>s>0. \<beta> s w = b (Y s w)"
    and diffusion: "AE w in M. \<forall>s>0. H s w = \<sigma> (Y s w)"
  obtains Q I where "predictable_process M F 0 Q"
    "AE w in M. \<forall>s\<ge>0. Q s w = Df (Y s w) (H s w)"
    "local_ito_integral_rep M F X (\<lambda>t _. t) Q I"
    "AE w in M. \<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f (Y s w)) = I t w"
proof -
  have ld: "ito_local_driver M F X (\<lambda>t _. t)"
    by (rule ito_driver.ito_driver_imp_ito_local_driver[OF driver.ito_driver_axioms])
  obtain \<rho> \<sigma>' :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Yw C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    where W: "ito_bracket M F (\<lambda>t _. t)" "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma>' n)"
    "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma>' n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma>' n w"
    "\<And>n. martingale M F 0 (Yw n)" "\<And>n. martingale M F 0 (C n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. Yw n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma>' n) t w) w - X 0 w)^2 - (ito_stop (\<sigma>' n) t w)"
    by (rule ito_local_driver_witnesses[OF ld]) (rule that; assumption)
  have Dfc: "continuous_on UNIV Df" and fc: "continuous_on UNIV f" using ito_c2_on_md_continuous_on[OF f] by blast+
  have D2fc: "continuous_on UNIV D2f" by (rule ito_c2_on_mdD(3)[OF f])
  have dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. (\<lambda>_ x. f x) u x) has_real_derivative (\<lambda>_ _. 0::real) s x) (at s)"
    by simp
  have dx: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>_ x. f x) s has_derivative blinfun_apply ((\<lambda>_. Df) s x)) (at x)"
    using ito_c2_on_mdD(1)[OF f] by simp
  have dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>_. Df) s has_derivative blinfun_apply ((\<lambda>_. D2f) s x)) (at x)"
    using ito_c2_on_mdD(2)[OF f] by simp
  have ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_ _. 0::real))"
    by simp
  have cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_. Df))"
    unfolding case_prod_unfold by (intro continuous_on_compose2[OF Dfc continuous_on_snd]) auto
  have cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_. D2f))"
    unfolding case_prod_unfold by (intro continuous_on_compose2[OF D2fc continuous_on_snd]) auto
  obtain Q I where Q: "predictable_process M F 0 Q" "AE w in M. \<forall>s\<ge>0. Q s w = Df (Y s w) (H s w)"
    and I: "local_ito_integral_rep M F X (\<lambda>t _. t) Q I"
    and form: "AE w in M. \<forall>t\<ge>0. f (Y t w) - f (Y 0 w) =
      (LINT s:{0<..t}|lborel. 0 + Df (Y s w) (\<beta> s w)) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t _. t) t w. D2f (Y s w) (H s w) (H s w)) / 2"
    unfolding Y_def
    by (rule ito_bracket.md_ito_formula_local_dt[OF W(1), where f="\<lambda>_ x. f x" and ft="\<lambda>_ _. 0" and Df="\<lambda>_. Df" and D2f="\<lambda>_. D2f",
          OF W(2-12) H fin J y \<beta> \<beta>c dt dx dxx ct cx cxx]) (assumption | rule that)+
  have Jc: "AE w in M. continuous_on {0..} (\<lambda>s. J s w)" by (rule local_ito_integral_rep_coordinates(3)[OF J])
  have good: "AE w in M. w \<in> ito_bracket.bracket_good M (\<lambda>t _. t)" using ito_bracket.bracket_good_properties[OF W(1)] by blast
  have "AE w in M. \<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f (Y s w)) = I t w"
    using form \<beta>c Jc good drift diffusion
  proof eventually_elim
    fix w assume fw: "\<forall>t\<ge>0. f (Y t w) - f (Y 0 w) =
      (LINT s:{0<..t}|lborel. 0 + Df (Y s w) (\<beta> s w)) + I t w +
      (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t _. t) t w. D2f (Y s w) (H s w) (H s w)) / 2"
      and bc: "continuous_on {0..} (\<lambda>s. \<beta> s w)" and jc: "continuous_on {0..} (\<lambda>s. J s w)"
      and g: "w \<in> ito_bracket.bracket_good M (\<lambda>t _. t)" and dr: "\<forall>s>0. \<beta> s w = b (Y s w)" and di: "\<forall>s>0. H s w = \<sigma> (Y s w)"
    show "\<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f (Y s w)) = I t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have Vc: "continuous_on {0..t} (\<lambda>s. LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c)" for c
      proof -
        have "continuous_on {0..t} (\<lambda>u. \<beta> u w \<bullet> c)"
          by (intro continuous_intros continuous_on_subset[OF bc]) auto
        from ito_drift_stieltjes(1)[OF t this continuous_on_const[of _ 0]] show ?thesis .
      qed
      have Yc: "continuous_on {0..t} (\<lambda>s. Y s w)"
        unfolding Y_def using Vc continuous_on_subset[OF jc, of "{0..t}"] by (intro continuous_intros) auto
      have gen_c: "continuous_on {0..t} (\<lambda>s. Df (Y s w) (b (Y s w)))"
        "continuous_on {0..t} (\<lambda>s. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)))"
        by (intro blinfun.continuous_on continuous_on_compose2[OF Dfc Yc] continuous_on_compose2[OF D2fc Yc]
            continuous_on_compose2[OF cb Yc] continuous_on_compose2[OF c\<sigma> Yc]; simp)+
      have i1: "set_integrable lborel {0<..t} (\<lambda>s. Df (Y s w) (b (Y s w)))"
        by (rule ito_continuous_set_integrable[OF gen_c(1)]) (use t in auto)
      have i2: "set_integrable lborel {0<..t} (\<lambda>s. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)) / 2)"
        by (rule set_integrable_divide, rule ito_continuous_set_integrable[OF gen_c(2)]) (use t in auto)
      have st: "(LINT s:{0<..t}|lborel. 0 + Df (Y s w) (\<beta> s w)) = (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w)))"
        by (rule set_lebesgue_integral_cong) (use dr in auto)
      have bh: "brownian_horizon W F t"
        by (intro brownian_horizon.intro relative_brownian_motion_axioms brownian_horizon_axioms.intro t)
      have br: "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t _. t) t w. D2f (Y s w) (H s w) (H s w)) =
          (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)))"
      proof -
        have "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t _. t) t w. D2f (Y s w) (H s w) (H s w)) =
            (LINT s:{0<..t}|density lborel (indicator {0<..t}). D2f (Y s w) (H s w) (H s w))"
          by (simp only: brownian_horizon.brownian_path_kernel[OF bh g])
        also have "\<dots> = (LINT s:{0<..t}|lborel. D2f (Y s w) (H s w) (H s w))"
          by (rule set_lebesgue_integral_density_indicator_superset) auto
        also have "\<dots> = (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)))"
          by (rule set_lebesgue_integral_cong) (use di in auto)
        finally show ?thesis .
      qed
      have gen: "(LINT s:{0<..t}|lborel. ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f (Y s w)) =
          (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w))) +
          (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w))) / 2"
      proof -
        have "(LINT s:{0<..t}|lborel. ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f (Y s w)) =
            (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w)) + D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)) / 2)"
          by (simp only: ito_generator_md_single)
        also have "\<dots> = (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w))) +
            (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)) / 2)"
          by (rule set_integral_add(2)[OF i1 i2])
        also have "(LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w)) / 2) =
            (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> (Y s w)) (\<sigma> (Y s w))) / 2"
          by (rule set_integral_divide_zero)
        finally show ?thesis .
      qed
      show "f (Y t w) - f (Y 0 w) -
          (LINT s:{0<..t}|lborel. ito_generator_md b (\<lambda>_::unit. \<sigma>) Df D2f (Y s w)) = I t w"
        using fw[rule_format, OF t] unfolding st br gen by simp
    qed
  qed
  then show thesis by (rule that[OF Q I])
qed

end

section \<open>Several orthogonal drivers: the local formula and Dynkin\<close>

text \<open>MD.4 for a finite set @{term S} of orthogonal drivers. Each coordinate of
  @{term "J i"} is a local integral against @{term "X i"}; the state is
  @{text "Y = y + V + (\<Sum>i\<in>S. J i)"}. Design: one common localising sequence over all
  drivers and coordinates (each driver's stages shrunk to the minimum, as in
  @{text local_ito_integral_stages_shrink}); at each stage the stopped drivers form an
  orthogonal family (@{text ito_orthogonal_drivers_stopped}, transferred along the AE
  agreement of the stage drivers), on which the clipped finite formula
  @{text md_multi_ito_formula_finite} holds up to the stage; the stages are then pasted as in
  @{text md_ito_formula_from_bounded_stages}.\<close>

text \<open>Helper facts for the several-driver localisation.\<close>

text \<open>Stages for one integrand, shrunk to a smaller stopping sequence, may be taken
  with any prescribed drivers that stop the original one.\<close>
lemma (in filtered_probability_space) md_stages_shrink_to:
  fixes X A H :: "real \<Rightarrow> 'a \<Rightarrow> real" and a r :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
    and U B W D :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes st: "local_ito_integral_stages M F X A H a U B"
    and stop: "\<And>n. ito_stopping_time M F (r n)"
    and mono: "\<And>w. mono (\<lambda>n. r n w)"
    and exhaust: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < r n w"
    and le: "\<And>n w. r n w \<le> a n w"
    and drv: "\<And>n. ito_driver M F (W n) (D n)"
    and eq: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow>
      W n t w = X (ito_stop (r n) t w) w - X 0 w \<and> D n t w = A (ito_stop (r n) t w) w"
  shows "local_ito_integral_stages M F X A H r W D"
proof -
  note a = local_ito_integral_stagesD[OF st]
  have eqU: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow>
      W n t w = U n (ito_stop (r n) t w) w \<and> D n t w = B n (ito_stop (r n) t w) w"
    using eq a(5)
  proof eventually_elim
    fix w assume e: "\<forall>n t. 0 \<le> t \<longrightarrow>
        W n t w = X (ito_stop (r n) t w) w - X 0 w \<and> D n t w = A (ito_stop (r n) t w) w"
      and a': "\<forall>i t. 0 \<le> t \<longrightarrow>
        U i t w = X (ito_stop (a i) t w) w - X 0 w \<and> B i t w = A (ito_stop (a i) t w) w"
    show "\<forall>n t. 0 \<le> t \<longrightarrow> W n t w = U n (ito_stop (r n) t w) w \<and> D n t w = B n (ito_stop (r n) t w) w"
    proof (intro allI impI)
      fix n :: nat and t :: real assume t: "0 \<le> t"
      have compose: "ito_stop (a n) (ito_stop (r n) t w) w = ito_stop (r n) t w"
        by (rule ito_stop_compose_le) (simp add: le)
      show "W n t w = U n (ito_stop (r n) t w) w \<and> D n t w = B n (ito_stop (r n) t w) w"
        using e[rule_format, OF t] a'[rule_format, of "ito_stop (r n) t w" n] t by (simp add: compose)
    qed
  qed
  have h2: "case_prod H \<in> ito_L2_space (ito_horizon.bracket_energy M F (D i) t)" if t: "0 \<le> t" for i t
  proof -
    interpret U: ito_horizon M F "U i" "B i" t
      by (intro ito_horizon.intro[OF a(4)] ito_horizon_axioms.intro t)
    show ?thesis by (rule U.stopped_bracket_energy_L2[OF stop drv _ a(6)[OF t]])
      (use eqU in \<open>eventually_elim, blast\<close>)
  qed
  show ?thesis
    unfolding local_ito_integral_stages_def using stop mono exhaust drv eq h2 by blast
qed

text \<open>The state is controlled by one stopping sequence: the initial value and the
  increments of @{term V} are bounded up to the stage.\<close>
lemma (in filtered_probability_space) md_state_stopping:
  fixes y :: "'a \<Rightarrow> 'v::euclidean_space" and V :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and vc: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
  obtains \<nu> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where
    "\<And>n. ito_stopping_time M F (\<nu> n)" "\<And>w. mono (\<lambda>n. \<nu> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<nu> n w"
    "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. 0 < ito_stop (\<nu> n) T w \<longrightarrow>
      norm (y w + V 0 w) \<le> real (Suc n) \<and>
      (\<forall>s\<in>{0..ito_stop (\<nu> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n))"
proof -
  let ?r = "\<lambda>n. real (Suc n)"
  let ?c = "\<lambda>w. y w + V 0 w"
  let ?L = "\<lambda>s w. norm (V s w - V 0 w)"
  let ?D = "\<lambda>t w. SUP s\<in>{0..t}. ?L s w"
  have vc_all: "AE w in M. \<forall>k::nat. continuous_on {0..?r k} (\<lambda>s. V s w)"
    unfolding AE_all_countable by (intro allI vc)
  have lc: "AE w in M. continuous_on {0..} (\<lambda>t. ?L t w)"
    using vc_all by eventually_elim (intro continuous_intros continuous_on_nonneg_integer_horizons, blast)
  let ?d = "\<lambda>q w. SUP s\<in>\<rat> \<inter> {0..q}. ennreal (?L s w)"
  have dm: "?d q \<in> borel_measurable (F q)" if q: "q \<in> \<rat>" "0 \<le> q" for q
  proof (intro borel_measurable_SUP)
    show "countable (\<rat> \<inter> {0..q})" by (rule countable_subset[OF _ countable_rat]) auto
    fix s assume s: "s \<in> \<rat> \<inter> {0..q}"
    have s': "0 \<le> s" "s \<le> q" using s by auto
    have "V s \<in> borel_measurable (F q)" "V 0 \<in> borel_measurable (F q)"
      by (rule measurable_F_mono[OF s'(2) adaptedD[OF V s'(1)]],
          rule measurable_F_mono[OF q(2) adaptedD[OF V order_refl]])
    then show "(\<lambda>w. ennreal (?L s w)) \<in> borel_measurable (F q)" by measurable
  qed
  have paths: "AE w in M. ?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
    using lc
  proof eventually_elim
    fix w assume lw: "continuous_on {0..} (\<lambda>t. ?L t w)"
    show "?D 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. ?D t w) \<and> mono_on {0..} (\<lambda>t. ?D t w)"
      by (intro conjI continuous_running_sup(1)[OF lw] continuous_running_sup(2)[OF lw]) simp
  qed
  have obs: "AE w in M. \<forall>q\<in>\<rat> \<inter> {0..}. ?d q w = ennreal (?D q w)"
    using lc by eventually_elim (use ennreal_running_sup_rational in blast)
  have ex: "AE w in M. \<forall>t\<ge>0. \<exists>n::nat. ennreal t < top \<and> ennreal t < top" by simp
  obtain R where R: "\<And>n. ito_stopping_time M F (R n)" "\<And>w. mono (\<lambda>n. R n w)"
    and Re: "AE w in M. (\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
    by (rule ito_raw_monitor_exhaustion[OF dm paths obs ito_stopping_time_const ito_stopping_time_const _ _ ex])
      (auto simp: mono_def)
  let ?\<tau> = "\<lambda>n w. if norm (?c w) \<le> ?r n then R n w else 0"
  have stop: "ito_stopping_time M F (?\<tau> n)" for n
    unfolding ito_stopping_time_def
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    let ?E = "{w \<in> space M. norm (?c w) \<le> ?r n}"
    have c: "(\<lambda>w. norm (?c w)) \<in> borel_measurable (F t)"
    proof (rule measurable_F_mono[OF t])
      have V0: "V 0 \<in> borel_measurable (F 0)" by (rule adaptedD[OF V]) simp
      show "(\<lambda>w. norm (?c w)) \<in> borel_measurable (F 0)" using y V0 by measurable
    qed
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
  have exhaustion: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?\<tau> n w"
    using Re
  proof eventually_elim
    fix w assume re: "(\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
      (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
    show "\<forall>t\<ge>0. \<exists>n. ennreal t < ?\<tau> n w"
    proof (intro allI impI)
      fix t :: real assume "0 \<le> t"
      then obtain i where i: "ennreal t < R i w" using re by blast
      obtain j :: nat where j: "norm (?c w) < real j" using reals_Archimedean2 by blast
      have "ennreal t < R (max i j) w" by (rule less_le_trans[OF i monoD[OF R(2)]]) simp
      moreover have "norm (?c w) \<le> ?r (max i j)" using j by (simp add: le_max_iff_disj)
      ultimately show "\<exists>n. ennreal t < ?\<tau> n w" by (intro exI[of _ "max i j"]) simp
    qed
  qed
  have stopped: "ito_stop (?\<tau> n) t w = (if norm (?c w) \<le> ?r n then ito_stop (R n) t w else 0)" for n t w
    by (auto simp: ito_stop_def)
  show thesis
  proof (rule that[of ?\<tau>])
    show "\<And>n. ito_stopping_time M F (?\<tau> n)" by (rule stop)
    show "\<And>w. mono (\<lambda>n. ?\<tau> n w)" by (rule inc)
    show "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < ?\<tau> n w" by (rule exhaustion)
    fix n and T :: real assume T: "0 \<le> T"
    show "AE w in M. 0 < ito_stop (?\<tau> n) T w \<longrightarrow> norm (?c w) \<le> ?r n \<and>
      (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. norm (V s w - V 0 w) \<le> ?r n)"
      using Re lc
    proof eventually_elim
      fix w assume re: "(\<forall>t\<ge>0. \<exists>n. ennreal t < R n w) \<and>
        (\<forall>n t. 0 \<le> t \<longrightarrow> ?D (ito_stop (R n) t w) w \<le> ?r n)"
        and lw: "continuous_on {0..} (\<lambda>t. ?L t w)"
      show "0 < ito_stop (?\<tau> n) T w \<longrightarrow> norm (?c w) \<le> ?r n \<and>
        (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. norm (V s w - V 0 w) \<le> ?r n)"
      proof (intro impI)
        assume pos: "0 < ito_stop (?\<tau> n) T w"
        then have c: "norm (?c w) \<le> ?r n" using stopped[of n T w] by (auto split: if_splits)
        have eq: "ito_stop (?\<tau> n) T w = ito_stop (R n) T w" using c stopped[of n T w] by simp
        have d: "?D (ito_stop (R n) T w) w \<le> ?r n" using re T by blast
        have "?L s w \<le> ?r n" if s: "s \<in> {0..ito_stop (R n) T w}" for s
          by (rule order_trans[OF order_trans[OF continuous_running_sup(3)[OF lw]
            mono_onD[OF continuous_running_sup(2)[OF lw]]] d]) (use s in auto)
        then show "norm (?c w) \<le> ?r n \<and> (\<forall>s\<in>{0..ito_stop (?\<tau> n) T w}. norm (V s w - V 0 w) \<le> ?r n)"
          using c eq by simp
      qed
    qed
  qed
qed

text \<open>The common stages of @{text md_ito_formula_common_stages} for a local driver:
  the localising data are taken from the definition of the driver.\<close>
lemma md_common_stages_driver:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real" and H V J :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and Q :: "real \<Rightarrow> 'a \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real" and y :: "'a \<Rightarrow> 'v"
    and A :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes driver: "ito_local_driver M F X A"
    and H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and fin: "\<And>b k. b \<in> Basis \<Longrightarrow> AE w in M. ito_bracket.ito_path_energy M A (\<lambda>s w. H s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F X A (\<lambda>s w. H s w \<bullet> b) (\<lambda>t w. J t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and vc: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and Q: "predictable_process M F 0 Q"
    and Qeq: "AE w in M. \<forall>s\<ge>0. Q s w = Df s (y w + V s w + J s w) (H s w)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
  obtains \<tau> U B where
    "\<And>b. b \<in> Basis \<Longrightarrow> local_ito_integral_stages M F X A (\<lambda>s w. H s w \<bullet> b) \<tau> U B"
    "local_ito_integral_stages M F X A Q \<tau> U B"
    "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J s w) \<le> real (Suc n)) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
proof -
  obtain \<rho> \<sigma> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Yw C :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    where W: "ito_bracket M F A" "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    "\<And>n. ito_stopping_time M F (\<rho> n)" "\<And>n. ito_stopping_time M F (\<sigma> n)"
    "\<And>w. mono (\<lambda>n. \<rho> n w)" "\<And>w. mono (\<lambda>n. \<sigma> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<sigma> n w"
    "\<And>n. martingale M F 0 (Yw n)" "\<And>n. martingale M F 0 (C n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. Yw n t w = X (ito_stop (\<rho> n) t w) w - X 0 w"
    "\<And>n. AE w in M. \<forall>t\<ge>0. C n t w = (X (ito_stop (\<sigma> n) t w) w - X 0 w)^2 - A (ito_stop (\<sigma> n) t w) w"
    by (rule ito_local_driver_witnesses[OF driver]) (rule that; assumption)
  show thesis
    by (rule ito_bracket.md_ito_formula_common_stages[OF W(1-12) H fin J y V vc Q Qeq cx]) (assumption | rule that)+
qed

text \<open>The infimum of finitely many stopping times is a stopping time.\<close>
lemma (in filtered_probability_space) md_stopping_time_finite_Inf:
  assumes S: "finite S" and h: "ito_stopping_time M F h"
    and g: "\<And>i. i \<in> S \<Longrightarrow> ito_stopping_time M F (g i)"
  shows "ito_stopping_time M F (\<lambda>w. Inf (insert (h w) ((\<lambda>i. g i w) ` S)))"
  using S g
proof (induction S)
  case empty
  show ?case using h by simp
next
  case (insert x S)
  have "ito_stopping_time M F (\<lambda>w. min (g x w) (Inf (insert (h w) ((\<lambda>i. g i w) ` S))))"
    by (rule ito_stopping_time_min[OF insert.prems[OF insertI1] insert.IH]) (use insert.prems in auto)
  moreover have "\<And>w. min (g x w) (Inf (insert (h w) ((\<lambda>i. g i w) ` S))) =
      Inf (insert (h w) ((\<lambda>i. g i w) ` insert x S))"
    by (simp add: Inf_insert inf_min insert_commute min.left_commute)
  ultimately show ?case by simp
qed

lemma ito_stop_mono_stop:
  assumes "\<tau> w \<le> \<rho> w"
  shows "ito_stop \<tau> t w \<le> ito_stop \<rho> t w"
proof -
  have "ennreal (ito_stop \<tau> t w) \<le> ennreal (ito_stop \<rho> t w)"
    unfolding ennreal_ito_stop by (rule min.mono[OF order_refl assms])
  then show ?thesis by (simp only: ennreal_le_iff[OF ito_stop_nonneg])
qed

text \<open>One sequence of stages for all drivers: each driver in @{term S} contributes its
  own common stages (for the coordinates of its integrand and for its weight, the
  state of the other drivers being absorbed into the drift), the state itself
  contributes a stopping sequence, and the pointwise infimum is the common sequence.
  The stage drivers are the centred stopped drivers, so each stage is an orthogonal
  family.\<close>
lemma (in ito_orthogonal_drivers) md_multi_common_stages:
  fixes S :: "'i set" and Df :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
    and Q :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "finite S"
    and H: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b k. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (\<lambda>t w. J i t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and vc: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and Q: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)"
    and Qeq: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<ge>0. Q i s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
  obtains \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Ux Bx :: "nat \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w"
    "\<And>n. ito_orthogonal_drivers M F (Ux n) (Bx n)"
    "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
    "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_stages M F (X i) (A i) (Q i) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
    "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M.
      (\<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J i s w) \<le> real (Suc n)) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
proof -
  have coord: "(\<forall>t. 0 \<le> t \<longrightarrow> J i t \<in> borel_measurable (F t)) \<and>
      (AE w in M. continuous_on {0..} (\<lambda>t. J i t w))" if i: "i \<in> S" for i
    using local_ito_integral_rep_coordinates[OF J[OF i]] by blast
  have Jc_all: "AE w in M. \<forall>i\<in>S. continuous_on {0..} (\<lambda>t. J i t w)"
    by (rule AE_finite_allI[OF S]) (use coord in blast)
  have per: "\<forall>i\<in>S. \<exists>p. (\<forall>b\<in>Basis. local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b)
        (fst p) (fst (snd p)) (snd (snd p))) \<and>
      local_ito_integral_stages M F (X i) (A i) (Q i) (fst p) (fst (snd p)) (snd (snd p)) \<and>
      (\<forall>n T. 0 \<le> T \<longrightarrow> (AE w in M. \<forall>s\<in>{0..ito_stop (fst p n) T w}. norm (J i s w) \<le> real (Suc n)))"
  proof
    fix i assume i: "i \<in> S"
    interpret Di: ito_driver M F "X i" "A i" by (rule driver)
    let ?V' = "\<lambda>s w. V s w + (\<Sum>j\<in>S - {i}. J j s w)"
    have ld: "ito_local_driver M F (X i) (A i)" by (rule Di.ito_driver_imp_ito_local_driver)
    have V': "adapted F ?V' borel"
      unfolding adapted_def adapted_on_def
    proof (intro ballI)
      fix s :: real assume "s \<in> {0..}"
      then have s: "0 \<le> s" by simp
      show "?V' s \<in> borel_measurable (F s)"
        by (intro borel_measurable_add borel_measurable_sum adaptedD[OF V s]) (use coord s in auto)
    qed
    have vc': "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. ?V' s w)" for k :: nat
      using vc[of k] Jc_all
    proof eventually_elim
      fix w assume v: "continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
        and j: "\<forall>i\<in>S. continuous_on {0..} (\<lambda>t. J i t w)"
      have "\<And>j. j \<in> S - {i} \<Longrightarrow> continuous_on {0..real (Suc k)} (\<lambda>s. J j s w)"
        using j by (auto intro: continuous_on_subset)
      then show "continuous_on {0..real (Suc k)} (\<lambda>s. ?V' s w)"
        using v by (intro continuous_intros continuous_on_sum) auto
    qed
    have Qeq': "AE w in M. \<forall>s\<ge>0. Q i s w = Df s (y w + ?V' s w + J i s w) (H i s w)"
      using Qeq[OF i]
    proof eventually_elim
      fix w assume q: "\<forall>s\<ge>0. Q i s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)"
      show "\<forall>s\<ge>0. Q i s w = Df s (y w + ?V' s w + J i s w) (H i s w)"
      proof (intro allI impI)
        fix s :: real assume s: "0 \<le> s"
        have e: "(\<Sum>j\<in>S. J j s w) = J i s w + (\<Sum>j\<in>S - {i}. J j s w)"
          by (rule sum.remove[OF S i])
        have st: "y w + ?V' s w + J i s w = y w + V s w + (\<Sum>j\<in>S. J j s w)"
          by (simp add: e algebra_simps)
        show "Q i s w = Df s (y w + ?V' s w + J i s w) (H i s w)"
          unfolding st using q[rule_format, OF s] .
      qed
    qed
    obtain \<tau>' U' B' where st1: "\<And>b. b \<in> Basis \<Longrightarrow>
        local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) \<tau>' U' B'"
      and st2: "local_ito_integral_stages M F (X i) (A i) (Q i) \<tau>' U' B'"
      and bd: "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. (\<forall>s\<in>{0..ito_stop (\<tau>' n) T w}. norm (J i s w) \<le> real (Suc n)) \<and>
        (0 < ito_stop (\<tau>' n) T w \<longrightarrow> norm (y w + ?V' 0 w) \<le> real (Suc n) \<and>
          (\<forall>s\<in>{0..ito_stop (\<tau>' n) T w}. norm (?V' s w - ?V' 0 w) \<le> real (Suc n)))"
      by (rule md_common_stages_driver[OF ld H[OF i] fin[OF i] J[OF i] y V' vc' Q[OF i] Qeq' cx]) blast+
    show "\<exists>p. (\<forall>b\<in>Basis. local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b)
        (fst p) (fst (snd p)) (snd (snd p))) \<and>
      local_ito_integral_stages M F (X i) (A i) (Q i) (fst p) (fst (snd p)) (snd (snd p)) \<and>
      (\<forall>n T. 0 \<le> T \<longrightarrow> (AE w in M. \<forall>s\<in>{0..ito_stop (fst p n) T w}. norm (J i s w) \<le> real (Suc n)))"
      by (rule exI[of _ "(\<tau>', U', B')"]) (use st1 st2 bd in \<open>auto elim: AE_mp\<close>)
  qed
  from bchoice[OF per] obtain f where f: "\<And>i. i \<in> S \<Longrightarrow>
      (\<forall>b\<in>Basis. local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b)
        (fst (f i)) (fst (snd (f i))) (snd (snd (f i)))) \<and>
      local_ito_integral_stages M F (X i) (A i) (Q i) (fst (f i)) (fst (snd (f i))) (snd (snd (f i))) \<and>
      (\<forall>n T. 0 \<le> T \<longrightarrow> (AE w in M. \<forall>s\<in>{0..ito_stop (fst (f i) n) T w}. norm (J i s w) \<le> real (Suc n)))"
    by blast
  define \<tau>i where "\<tau>i i = fst (f i)" for i
  define Ui where "Ui i = fst (snd (f i))" for i
  define Bi where "Bi i = snd (snd (f i))" for i
  have fi1: "local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (\<tau>i i) (Ui i) (Bi i)"
    if i: "i \<in> S" and b: "b \<in> Basis" for i b
    unfolding \<tau>i_def Ui_def Bi_def using f[OF i] b by blast
  have fi2: "local_ito_integral_stages M F (X i) (A i) (Q i) (\<tau>i i) (Ui i) (Bi i)" if i: "i \<in> S" for i
    unfolding \<tau>i_def Ui_def Bi_def using f[OF i] by blast
  have fi3: "AE w in M. \<forall>s\<in>{0..ito_stop (\<tau>i i n) T w}. norm (J i s w) \<le> real (Suc n)"
    if i: "i \<in> S" and T: "0 \<le> T" for i T n
    unfolding \<tau>i_def using f[OF i] T by blast
  obtain \<nu> where \<nu>: "\<And>n. ito_stopping_time M F (\<nu> n)" "\<And>w. mono (\<lambda>n. \<nu> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<nu> n w"
    "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M. 0 < ito_stop (\<nu> n) T w \<longrightarrow>
      norm (y w + V 0 w) \<le> real (Suc n) \<and> (\<forall>s\<in>{0..ito_stop (\<nu> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n))"
    by (rule md_state_stopping[OF y V vc]) (assumption | rule that)+
  define \<tau> where "\<tau> n w = Inf (insert (\<nu> n w) ((\<lambda>i. \<tau>i i n w) ` S))" for n w
  have stop: "ito_stopping_time M F (\<tau> n)" for n
    unfolding \<tau>_def
    by (rule md_stopping_time_finite_Inf[OF S \<nu>(1)])
      (use fi2 in \<open>blast intro: local_ito_integral_stagesD(1)\<close>)
  have le_nu: "\<tau> n w \<le> \<nu> n w" for n w
    unfolding \<tau>_def by (rule Inf_lower) simp
  have le_i: "\<tau> n w \<le> \<tau>i i n w" if "i \<in> S" for n w i
    unfolding \<tau>_def by (rule Inf_lower) (use that in \<open>auto simp: image_iff\<close>)
  have mono: "mono (\<lambda>n. \<tau> n w)" for w
  proof (rule monoI)
    fix n m :: nat assume nm: "n \<le> m"
    show "\<tau> n w \<le> \<tau> m w" unfolding \<tau>_def
    proof (rule Inf_mono)
      fix b assume "b \<in> insert (\<nu> m w) ((\<lambda>i. \<tau>i i m w) ` S)"
      then show "\<exists>a\<in>insert (\<nu> n w) ((\<lambda>i. \<tau>i i n w) ` S). a \<le> b"
      proof
        assume "b = \<nu> m w" then show ?thesis using monoD[OF \<nu>(2) nm, of w] by auto
      next
        assume "b \<in> (\<lambda>i. \<tau>i i m w) ` S"
        then obtain i where i: "i \<in> S" "b = \<tau>i i m w" by blast
        have "\<tau>i i n w \<le> \<tau>i i m w"
          by (rule monoD[OF local_ito_integral_stagesD(2)[OF fi2[OF i(1)]] nm])
        then show ?thesis using i by auto
      qed
    qed
  qed
  have exh: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w"
  proof -
    have "AE w in M. \<forall>i\<in>S. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau>i i n w"
      by (rule AE_finite_allI[OF S]) (use fi2 in \<open>blast dest: local_ito_integral_stagesD(3)\<close>)
    then show ?thesis using \<nu>(3)
    proof eventually_elim
      fix w assume a: "\<forall>i\<in>S. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau>i i n w" and b: "\<forall>t\<ge>0. \<exists>n. ennreal t < \<nu> n w"
      show "\<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w"
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        obtain n0 where n0: "ennreal t < \<nu> n0 w" using b t by blast
        have "\<forall>i\<in>S. \<exists>n. ennreal t < \<tau>i i n w" using a t by blast
        from bchoice[OF this] obtain g where g: "\<And>i. i \<in> S \<Longrightarrow> ennreal t < \<tau>i i (g i) w" by blast
        let ?N = "Max (insert n0 (g ` S))"
        have N0: "n0 \<le> ?N" and Ng: "\<And>i. i \<in> S \<Longrightarrow> g i \<le> ?N" using S by (auto intro: Max_ge)
        let ?A = "insert (\<nu> ?N w) ((\<lambda>i. \<tau>i i ?N w) ` S)"
        have "Inf ?A \<in> ?A" by (rule finite_Inf_in) (use S in \<open>auto simp: inf_min min_def\<close>)
        then have "ennreal t < Inf ?A"
        proof
          assume "Inf ?A = \<nu> ?N w"
          then show ?thesis using n0 monoD[OF \<nu>(2) N0, of w] by (auto intro: less_le_trans)
        next
          assume "Inf ?A \<in> (\<lambda>i. \<tau>i i ?N w) ` S"
          then obtain i where i: "i \<in> S" "Inf ?A = \<tau>i i ?N w" by blast
          have "\<tau>i i (g i) w \<le> \<tau>i i ?N w"
            by (rule monoD[OF local_ito_integral_stagesD(2)[OF fi2[OF i(1)]] Ng[OF i(1)]])
          then show ?thesis using g[OF i(1)] i(2) by (auto intro: less_le_trans)
        qed
        then show "\<exists>n. ennreal t < \<tau> n w" unfolding \<tau>_def by blast
      qed
    qed
  qed
  have ex_stage: "\<forall>n. \<exists>P. ito_orthogonal_drivers M F (fst P) (snd P) \<and>
      (\<forall>i. AE w in M. \<forall>t\<ge>0. fst P i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
        snd P i t w = A i (ito_stop (\<tau> n) t w) w)"
  proof
    fix n
    obtain U B where orthU: "ito_orthogonal_drivers M F U B"
      and orthC: "ito_orthogonal_drivers M F (\<lambda>i t w. U i t w - U i 0 w) B"
      and agr: "\<And>i. AE w in M. \<forall>t\<ge>0. U i t w = X i (ito_stop (\<tau> n) t w) w \<and> B i t w = A i (ito_stop (\<tau> n) t w) w"
      by (rule ito_orthogonal_drivers_stopped[OF stop[of n]]) (assumption | rule that)+
    show "\<exists>P. ito_orthogonal_drivers M F (fst P) (snd P) \<and>
      (\<forall>i. AE w in M. \<forall>t\<ge>0. fst P i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
        snd P i t w = A i (ito_stop (\<tau> n) t w) w)"
    proof (rule exI[of _ "(\<lambda>i t w. U i t w - U i 0 w, B)"], intro conjI allI)
      show "ito_orthogonal_drivers M F (fst (\<lambda>i t w. U i t w - U i 0 w, B)) (snd (\<lambda>i t w. U i t w - U i 0 w, B))"
        using orthC by simp
      fix i
      show "AE w in M. \<forall>t\<ge>0. fst (\<lambda>i t w. U i t w - U i 0 w, B) i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
          snd (\<lambda>i t w. U i t w - U i 0 w, B) i t w = A i (ito_stop (\<tau> n) t w) w"
        using agr[of i]
      proof eventually_elim
        fix w assume a: "\<forall>t\<ge>0. U i t w = X i (ito_stop (\<tau> n) t w) w \<and> B i t w = A i (ito_stop (\<tau> n) t w) w"
        have a0: "U i 0 w = X i 0 w" using a[rule_format, of 0] by simp
        show "\<forall>t\<ge>0. fst (\<lambda>i t w. U i t w - U i 0 w, B) i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
          snd (\<lambda>i t w. U i t w - U i 0 w, B) i t w = A i (ito_stop (\<tau> n) t w) w"
          using a a0 by simp
      qed
    qed
  qed
  from choice[OF ex_stage] obtain P where P: "\<And>n. ito_orthogonal_drivers M F (fst (P n)) (snd (P n))"
    "\<And>n i. AE w in M. \<forall>t\<ge>0. fst (P n) i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
      snd (P n) i t w = A i (ito_stop (\<tau> n) t w) w" by blast
  define Ux where "Ux n = fst (P n)" for n
  define Bx where "Bx n = snd (P n)" for n
  have orth: "\<And>n. ito_orthogonal_drivers M F (Ux n) (Bx n)" unfolding Ux_def Bx_def by (rule P(1))
  have eq: "AE w in M. \<forall>n t. 0 \<le> t \<longrightarrow> Ux n i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
      Bx n i t w = A i (ito_stop (\<tau> n) t w) w" for i
  proof -
    have "AE w in M. \<forall>n. \<forall>t\<ge>0. Ux n i t w = X i (ito_stop (\<tau> n) t w) w - X i 0 w \<and>
      Bx n i t w = A i (ito_stop (\<tau> n) t w) w"
      unfolding AE_all_countable Ux_def Bx_def by (intro allI P(2))
    then show ?thesis by simp
  qed
  have drv: "ito_driver M F (Ux n i) (Bx n i)" for n i
    by (rule ito_orthogonal_drivers.driver[OF orth])
  have stages: "local_ito_integral_stages M F (X i) (A i) H' \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
    if i: "i \<in> S" and st: "local_ito_integral_stages M F (X i) (A i) H' (\<tau>i i) (Ui i) (Bi i)" for i H'
    by (rule md_stages_shrink_to[OF st stop mono exh le_i[OF i] drv eq[of i]])
  show thesis
  proof (rule that[of \<tau> Ux Bx])
    show "\<And>n. ito_stopping_time M F (\<tau> n)" by (rule stop)
    show "\<And>w. mono (\<lambda>n. \<tau> n w)" by (rule mono)
    show "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w" by (rule exh)
    show "\<And>n. ito_orthogonal_drivers M F (Ux n) (Bx n)" by (rule orth)
    show "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
      by (rule stages) (use fi1 in blast)+
    show "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_stages M F (X i) (A i) (Q i) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
      by (rule stages) (use fi2 in blast)+
    fix n and T :: real assume T: "0 \<le> T"
    have "AE w in M. \<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau>i i n) T w}. norm (J i s w) \<le> real (Suc n)"
      by (rule AE_finite_allI[OF S]) (use fi3[OF _ T] in blast)
    then show "AE w in M. (\<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J i s w) \<le> real (Suc n)) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
      using \<nu>(4)[OF T]
    proof eventually_elim
      fix w assume a: "\<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau>i i n) T w}. norm (J i s w) \<le> real (Suc n)"
        and b: "0 < ito_stop (\<nu> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
          (\<forall>s\<in>{0..ito_stop (\<nu> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n))"
      have u: "ito_stop (\<tau> n) T w \<le> ito_stop (\<nu> n) T w" by (rule ito_stop_mono_stop[where \<tau>="\<tau> n" and \<rho>="\<nu> n"], rule le_nu)
      show "(\<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J i s w) \<le> real (Suc n)) \<and>
        (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
          (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
      proof (intro conjI ballI impI)
        fix i s assume i: "i \<in> S" and s: "s \<in> {0..ito_stop (\<tau> n) T w}"
        have "ito_stop (\<tau> n) T w \<le> ito_stop (\<tau>i i n) T w" by (rule ito_stop_mono_stop[where \<tau>="\<tau> n" and \<rho>="\<tau>i i n"], rule le_i[OF i])
        then show "norm (J i s w) \<le> real (Suc n)" using a[rule_format, OF i, of s] s by auto
      next
        assume pos: "0 < ito_stop (\<tau> n) T w"
        then show "norm (y w + V 0 w) \<le> real (Suc n)" using b u by auto
        fix s assume s: "s \<in> {0..ito_stop (\<tau> n) T w}"
        show "norm (V s w - V 0 w) \<le> real (Suc n)" using b u pos s by auto
      qed
    qed
  qed
qed

text \<open>Each driver of an orthogonal family has a bracket.\<close>
lemma (in ito_orthogonal_drivers) md_multi_bracket: "ito_bracket M F (A i)"
proof -
  interpret Di: ito_driver M F "X i" "A i" by (rule driver)
  show ?thesis
    by (intro ito_bracket.intro ito_bracket_axioms.intro filtered_probability_space_axioms
        Di.A_predictable Di.A_paths)
qed

text \<open>The weights of the formula, one for each driver, for the common state.\<close>
lemma (in ito_orthogonal_drivers) md_multi_weights:
  fixes S :: "'i set" and Df :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes S: "finite S"
    and H: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b k. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (\<lambda>t w. J i t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and vc: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
  obtains Q :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<ge>0. Q i s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) (Q i) T w < top"
proof -
  have coord: "(\<forall>t. 0 \<le> t \<longrightarrow> J i t \<in> borel_measurable (F t)) \<and>
      (AE w in M. continuous_on {0..} (\<lambda>t. J i t w))" if i: "i \<in> S" for i
    using local_ito_integral_rep_coordinates[OF J[OF i]] by blast
  have Ja: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>s w. \<Sum>j\<in>S. J j s w) t \<in> borel_measurable (F t)"
    by (intro borel_measurable_sum) (use coord in auto)
  have Jc: "AE w in M. continuous_on {0..} (\<lambda>s. \<Sum>j\<in>S. J j s w)"
  proof -
    have "AE w in M. \<forall>j\<in>S. continuous_on {0..} (\<lambda>t. J j t w)"
      by (rule AE_finite_allI[OF S]) (use coord in blast)
    then show ?thesis by eventually_elim (intro continuous_intros continuous_on_sum, auto)
  qed
  have ex: "\<forall>i\<in>S. \<exists>Qi. predictable_process M F 0 Qi \<and>
      (AE w in M. \<forall>s\<ge>0. Qi s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)) \<and>
      (AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) Qi T w < top)"
  proof
    fix i assume i: "i \<in> S"
    interpret Bi: ito_bracket M F "A i" by (rule md_multi_bracket)
    show "\<exists>Qi. predictable_process M F 0 Qi \<and>
      (AE w in M. \<forall>s\<ge>0. Qi s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)) \<and>
      (AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) Qi T w < top)"
      by (rule Bi.md_ito_formula_predictable_weight[where H="H i" and J="\<lambda>s w. \<Sum>j\<in>S. J j s w",
            OF H[OF i] fin[OF i] Ja Jc y V vc dxx cx]) (assumption | (rule exI, intro conjI, assumption+))+
  qed
  from bchoice[OF ex] obtain Q where Q: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i) \<and>
      (AE w in M. \<forall>s\<ge>0. Q i s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)) \<and>
      (AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) (Q i) T w < top)" by blast
  show thesis by (rule that[OF Q[THEN conjunct1] Q[THEN conjunct2, THEN conjunct1] Q[THEN conjunct2, THEN conjunct2]])
qed

text \<open>A bracket integral over a stage horizon equals the one of the original bracket
  on the stopped prefix.\<close>
lemma md_bracket_cut:
  fixes g g' :: "real \<Rightarrow> real"
  assumes A: "ito_bracket M F A" and B: "ito_bracket M F B" and T: "0 \<le> T"
    and wA: "w \<in> ito_bracket.bracket_good M A" and wB: "w \<in> ito_bracket.bracket_good M B"
    and eq: "\<And>t. 0 \<le> t \<Longrightarrow> B t w = A (ito_stop \<tau> t w) w"
    and t: "t \<in> {0..ito_stop \<tau> T w}" and gg: "\<And>s. s \<in> {0<..t} \<Longrightarrow> g s = g' s"
  shows "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M B T w. g s) =
    (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M A T w. g' s)"
proof -
  interpret A: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF A] ito_bracket_prefix_axioms.intro T)
  have density: "ito_bracket_prefix.bracket_kernel M B T w =
      density (A.bracket_kernel w) (indicator {..ito_stop \<tau> T w})"
    by (rule A.stopped_bracket_prefix_kernel[OF B wA wB eq])
  show ?thesis unfolding density
  proof (subst set_lebesgue_integral_density_indicator_superset)
    show "{0<..t} \<subseteq> {..ito_stop \<tau> T w}" using t by auto
    show "{0<..t} \<in> sets (A.bracket_kernel w)" "{..ito_stop \<tau> T w} \<in> sets (A.bracket_kernel w)" by simp_all
    show "(LINT s:{0<..t}|A.bracket_kernel w. g s) = (LINT s:{0<..t}|A.bracket_kernel w. g' s)"
      by (rule set_lebesgue_integral_cong) (use gg in auto)
  qed
qed

text \<open>The local integral of a weight on a stage is the finite-horizon integral of any
  predictable version of the weight on the stopped prefix.\<close>
lemma md_stage_integral_identify:
  fixes Q Q' R I :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and U B :: "nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes br: "ito_bracket M F A" and T: "0 \<le> T"
    and I: "local_ito_integral_rep M F X A Q I"
    and stages: "local_ito_integral_stages M F X A Q \<tau> U B"
    and Qp: "predictable_process M F 0 Q" and Q'p: "predictable_process M F 0 Q'"
    and agree: "AE w in M. \<forall>s\<in>{0<..ito_stop (\<tau> n) T w}. Q s w = Q' s w"
    and R: "\<And>s. s \<in> {0..T} \<Longrightarrow> R s \<in> ito_horizon.ito_integral_at M F (U n) (B n) (case_prod Q') s"
    and Rc: "AE w in M. continuous_on {0..T} (\<lambda>s. R s w)"
  shows "AE w in M. \<forall>s\<in>{0..T}. I (ito_stop (\<tau> n) s w) w = R s w"
proof -
  interpret ito_bracket M F A by (rule br)
  interpret A: ito_bracket_prefix M F A T
    by (intro ito_bracket_prefix.intro[OF br] ito_bracket_prefix_axioms.intro T)
  note stage = local_ito_integral_stagesD[OF stages]
  have eq: "AE w in M. \<forall>t\<ge>0. B n t w = A (ito_stop (\<tau> n) t w) w"
    using stage(5) by eventually_elim blast
  interpret D: ito_horizon M F "U n" "B n" T
    by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro T)
  have int_eq: "D.ito_integral_at (case_prod Q) s = D.ito_integral_at (case_prod Q') s" if "s \<in> {0..T}" for s
    by (rule A.stopped_bracket_support_integral_cong(2)[OF stage(4) eq Qp Q'p agree stage(6)[OF T] that])
  have R': "R s \<in> D.ito_integral_at (case_prod Q) s" if "s \<in> {0..T}" for s
    unfolding int_eq[OF that] by (rule R[OF that])
  show ?thesis by (rule local_ito_integral_rep_stopped_horizon[OF I stages T _ Rc]) (rule R', assumption)
qed

text \<open>The formula on a bounded stage for several orthogonal drivers: the stage drivers
  form an orthogonal family, on which the clipped finite formula holds; it is
  identified with the formula for the state up to the stage.\<close>
lemma (in ito_orthogonal_drivers) md_multi_ito_formula_local_stage:
  fixes S :: "'i set" and n :: nat
    and f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
    and Q I :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
    and Ux Bx :: "nat \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + (\<Sum>i\<in>S. J i s w)"
  assumes S: "finite S" and T: "0 \<le> T" and r: "0 \<le> r"
    and H: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and Q: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)"
    and Qeq: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. Q i s w = Df s (Y s w) (H i s w)"
    and J: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (\<lambda>t w. J i t w \<bullet> b)"
    and I: "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (Q i) (I i)"
    and orth: "ito_orthogonal_drivers M F (Ux n) (Bx n)"
    and stages: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
      "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_stages M F (X i) (A i) (Q i) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
    and Bnd: "AE w in M. (\<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J i s w) \<le> r) \<and>
      (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> r \<and>
        (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> r))"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  shows "AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> n) T w}. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
    (\<Sum>i\<in>S. I i t w) +
    (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      D2f s (Y s w) (H i s w) (H i s w)) / 2"
proof -
  let ?a = "\<lambda>w. ito_stop (\<tau> n) T w"
  interpret St: ito_orthogonal_drivers M F "Ux n" "Bx n" by (rule orth)
  have brA: "\<And>i. ito_bracket M F (A i)" by (rule md_multi_bracket)
  have brB: "\<And>i. ito_bracket M F (Bx n i)" by (rule St.md_multi_bracket)
  have dr: "\<And>i. ito_driver M F (Ux n i) (Bx n i)" by (rule St.driver)
  have L2b: "case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (Bx n i) T)"
    if i: "i \<in> S" and b: "b \<in> Basis" for i b
    by (rule local_ito_integral_stagesD(6)[OF stages(1)[OF i b] T])
  have exLb: "\<forall>k\<in>S \<times> (Basis :: 'v set). \<exists>L. progressive_process M F 0 L \<and>
      (AE w in M. continuous_on {0..T} (\<lambda>s. L s w)) \<and>
      (\<forall>s\<in>{0..T}. L s \<in> ito_horizon.ito_integral_at M F (Ux n (fst k)) (Bx n (fst k))
        (case_prod (\<lambda>s w. H (fst k) s w \<bullet> snd k)) s)"
  proof
    fix k assume k: "k \<in> S \<times> (Basis :: 'v set)"
    then have i: "fst k \<in> S" and b: "snd k \<in> Basis" by auto
    interpret D: ito_horizon M F "Ux n (fst k)" "Bx n (fst k)" T
      by (intro ito_horizon.intro[OF dr] ito_horizon_axioms.intro T)
    obtain L K where "progressive_process M F 0 L"
      and "\<And>s. s \<in> {0..T} \<Longrightarrow> L s \<in> D.ito_integral_at (case_prod (\<lambda>s w. H (fst k) s w \<bullet> snd k)) s"
      and LK: "ito_driver M F L K"
      by (rule D.ito_integral_process_bracket_exists[OF H[OF i b] L2b[OF i b]]) blast
    moreover have "AE w in M. continuous_on {0..T} (\<lambda>s. L s w)"
      using ito_driver.X_continuous[OF LK] by eventually_elim (auto intro: continuous_on_subset)
    ultimately show "\<exists>L. progressive_process M F 0 L \<and> (AE w in M. continuous_on {0..T} (\<lambda>s. L s w)) \<and>
      (\<forall>s\<in>{0..T}. L s \<in> ito_horizon.ito_integral_at M F (Ux n (fst k)) (Bx n (fst k))
        (case_prod (\<lambda>s w. H (fst k) s w \<bullet> snd k)) s)" by blast
  qed
  from bchoice[OF exLb] obtain Lk where Lk: "\<forall>k\<in>S \<times> (Basis :: 'v set). progressive_process M F 0 (Lk k) \<and>
      (AE w in M. continuous_on {0..T} (\<lambda>s. Lk k s w)) \<and>
      (\<forall>s\<in>{0..T}. Lk k s \<in> ito_horizon.ito_integral_at M F (Ux n (fst k)) (Bx n (fst k))
        (case_prod (\<lambda>s w. H (fst k) s w \<bullet> snd k)) s)" ..
  define Lb where "Lb i b = Lk (i, b)" for i b
  have Lb: "progressive_process M F 0 (Lb i b)" "AE w in M. continuous_on {0..T} (\<lambda>s. Lb i b s w)"
    "\<And>s. s \<in> {0..T} \<Longrightarrow> Lb i b s \<in> ito_horizon.ito_integral_at M F (Ux n i) (Bx n i)
        (case_prod (\<lambda>s w. H i s w \<bullet> b)) s"
    if i: "i \<in> S" and b: "b \<in> Basis" for i b
    using Lk i b unfolding Lb_def by auto
  let ?L = "\<lambda>i s w. \<Sum>b\<in>Basis. Lb i b s w *\<^sub>R b"
  have Lin: "?L i s w \<bullet> b = Lb i b s w" if "b \<in> Basis" for i s w b by (rule inner_Basis_sum_scaleR[OF that])
  have Lm: "Lb i b s \<in> borel_measurable (F s)" if i: "i \<in> S" and b: "b \<in> Basis" and s: "0 \<le> s" for i b s
  proof -
    interpret Lp: progressive_process M F 0 "Lb i b" using Lb(1)[OF i b] .
    show ?thesis by (rule Lp.adapted[OF s])
  qed
  have La: "adapted_on {0..T} F (?L i) borel" if i: "i \<in> S" for i
    unfolding adapted_on_def by (intro ballI borel_measurable_sum borel_measurable_scaleR Lm[OF i]) auto
  have Lc: "AE w in M. continuous_on {0..T} (\<lambda>s. ?L i s w)" if i: "i \<in> S" for i
  proof -
    have "AE w in M. \<forall>b\<in>Basis. continuous_on {0..T} (\<lambda>s. Lb i b s w)"
      by (rule AE_finite_allI) (use Lb(2)[OF i] in auto)
    then show ?thesis by eventually_elim (intro continuous_intros, auto)
  qed
  have Lrep: "(\<lambda>w. ?L i t w \<bullet> b) \<in> ito_horizon.ito_integral_at M F (Ux n i) (Bx n i) (\<lambda>(s, w). H i s w \<bullet> b) t"
    if i: "i \<in> S" and b: "b \<in> Basis" and t: "t \<in> {0..T}" for i b t
    using Lb(3)[OF i b t] by (simp add: Lin[OF b] case_prod_unfold)
  have LJ: "AE w in M. \<forall>i\<in>S. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w = ?L i s w"
  proof (rule AE_finite_allI[OF S])
    fix i assume i: "i \<in> S"
    have each: "AE w in M. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w \<bullet> b = Lb i b s w" if b: "b \<in> Basis" for b
      by (rule ito_bracket.local_ito_integral_rep_stopped_horizon[OF brA J[OF i b] stages(1)[OF i b] T,
          where i=n and K="Lb i b"]) (use Lb[OF i b] in auto)
    have "AE w in M. \<forall>b\<in>Basis. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w \<bullet> b = Lb i b s w"
      by (rule AE_finite_allI) (use each in auto)
    then show "AE w in M. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w = ?L i s w"
    proof eventually_elim
      fix w assume e: "\<forall>b\<in>Basis. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w \<bullet> b = Lb i b s w"
      show "\<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w = ?L i s w"
      proof (intro ballI, rule euclidean_eqI)
        fix s and b :: 'v assume s: "s \<in> {0..T}" and b: "b \<in> Basis"
        show "J i (ito_stop (\<tau> n) s w) w \<bullet> b = ?L i s w \<bullet> b"
          unfolding Lin[OF b] by (rule e[rule_format, OF b s])
      qed
    qed
  qed
  let ?y = "\<lambda>w. md_clip r (y w + V 0 w)"
  let ?W = "\<lambda>s w. md_clip r (V s w - V 0 w)"
  let ?Z = "\<lambda>s w. ?y w + ?W s w + (\<Sum>i\<in>S. ?L i s w)"
  have V0: "V 0 \<in> borel_measurable (F 0)" by (rule adapted_onD[OF V]) (simp add: T)
  have y': "?y \<in> borel_measurable (F 0)" using y V0 by measurable
  have W: "adapted_on {0..T} F ?W borel"
  proof (unfold adapted_on_def, intro ballI)
    fix s assume s: "s \<in> {0..T}"
    have "V 0 \<in> borel_measurable (F s)" using s by (auto intro!: measurable_F_mono[OF _ V0])
    then show "?W s \<in> borel_measurable (F s)" using adapted_onD[OF V s] by measurable
  qed
  have Wpaths: "AE w in M. continuous_on {0..T} (\<lambda>s. ?W s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. ?W s w \<bullet> b) T)"
    using paths
  proof eventually_elim
    fix w assume p: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    have c: "continuous_on {0..T} (\<lambda>s. ?W s w)" using p by (intro continuous_intros) simp
    have "ito_bounded_variation (\<lambda>s. ?W s w \<bullet> b) T" if b: "b \<in> Basis" for b
    proof -
      let ?h = "\<lambda>x. max (-r) (min r (x - V 0 w \<bullet> b))"
      have "ito_bounded_variation (?h \<circ> (\<lambda>s. V s w \<bullet> b)) T"
        by (rule ito_bounded_variation_compose_nonexpansive) (use p b in \<open>auto simp: min_def max_def abs_if\<close>)
      then show ?thesis by (simp add: comp_def md_clip_inner[OF b] inner_diff_left)
    qed
    then show "continuous_on {0..T} (\<lambda>s. ?W s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. ?W s w \<bullet> b) T)"
      using c by blast
  qed
  let ?R = "2 * (real DIM('v) * r) + real (card S) * r"
  have Zrange: "AE w in M. \<forall>s\<in>{0..T}. ?Z s w \<in> cball 0 ?R"
    using LJ Bnd
  proof eventually_elim
    fix w assume lj: "\<forall>i\<in>S. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w = ?L i s w"
      and bd: "(\<forall>i\<in>S. \<forall>s\<in>{0..?a w}. norm (J i s w) \<le> r) \<and>
        (0 < ?a w \<longrightarrow> norm (y w + V 0 w) \<le> r \<and> (\<forall>s\<in>{0..?a w}. norm (V s w - V 0 w) \<le> r))"
    show "\<forall>s\<in>{0..T}. ?Z s w \<in> cball 0 ?R"
    proof
      fix s assume s: "s \<in> {0..T}"
      then have "ito_stop (\<tau> n) s w \<le> ?a w" by (auto intro: monoD[OF ito_stop_mono])
      then have cap: "ito_stop (\<tau> n) s w \<in> {0..?a w}" by simp
      have Li: "norm (?L i s w) \<le> r" if i: "i \<in> S" for i
        using bd[THEN conjunct1, rule_format, OF i cap] lj[rule_format, OF i s] by simp
      have "norm (\<Sum>i\<in>S. ?L i s w) \<le> (\<Sum>i\<in>S. norm (?L i s w))" by (rule norm_sum)
      also have "\<dots> \<le> real (card S) * r" by (rule sum_bounded_above) (use Li in blast)
      finally have "norm (?Z s w) \<le> ?R"
        using md_clip_norm[OF r, of "y w + V 0 w"] md_clip_norm[OF r, of "V s w - V 0 w"]
          norm_triangle_ineq[of "?y w + ?W s w" "\<Sum>i\<in>S. ?L i s w"] norm_triangle_ineq[of "?y w" "?W s w"] by linarith
      then show "?Z s w \<in> cball 0 ?R" by (simp add: mem_cball_0)
    qed
  qed
  have bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. norm (Df s (?Z s w)) \<le> B"
  proof -
    obtain b where b: "\<And>x. x \<in> {0..T} \<times> cball 0 ?R \<Longrightarrow> norm (case_prod Df x) \<le> b"
      by (rule continuous_on_compact_bound[OF compact_Times[OF compact_Icc compact_cball] cx[OF compact_cball]]) blast
    have "AE w in M. \<forall>s\<in>{0..T}. norm (Df s (?Z s w)) \<le> max 0 b"
      using Zrange
    proof eventually_elim
      fix w assume z: "\<forall>s\<in>{0..T}. ?Z s w \<in> cball 0 ?R"
      show "\<forall>s\<in>{0..T}. norm (Df s (?Z s w)) \<le> max 0 b"
      proof
        fix s assume s: "s \<in> {0..T}"
        have "(s, ?Z s w) \<in> {0..T} \<times> cball 0 ?R" using s z by blast
        from b[OF this] show "norm (Df s (?Z s w)) \<le> max 0 b" by simp
      qed
    qed
    then show ?thesis by (intro exI[of _ "max 0 b"]) simp
  qed
  obtain Q' R where Q': "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q' i)"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. Q' i s w = Df s (?Z s w) (H i s w)"
    and R: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>s. R i s w)"
      "\<And>i s. i \<in> S \<Longrightarrow> s \<in> {0..T} \<Longrightarrow>
        R i s \<in> ito_horizon.ito_integral_at M F (Ux n i) (Bx n i) (case_prod (Q' i)) s"
    and form: "AE w in M. \<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
      (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t) +
      (\<Sum>i\<in>S. R i t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (Bx n i) T w.
        D2f s (?Z s w) (H i s w) (H i s w)) / 2"
  proof (rule St.md_multi_ito_formula_finite[where y="?y" and V="?W" and J="?L" and H=H,
      OF S T H L2b Lrep La Lc y' W Wpaths dt dx dxx ct cx cxx bound])
    fix Q' R assume q: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q' i)"
      "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. Q' i s w = Df s (?Z s w) (H i s w)"
      and c: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. R i t w)"
      and cls: "\<And>i t. i \<in> S \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        R i t \<in> ito_horizon.ito_integral_at M F (Ux n i) (Bx n i) (case_prod (Q' i)) t"
      and formula: "AE w in M. \<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
        (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t) +
        (\<Sum>i\<in>S. R i t w) +
        (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (Bx n i) T w.
          D2f s (?Z s w) (H i s w) (H i s w)) / 2"
    show thesis by (rule that[OF q(1) q(2) c cls formula])
  qed (assumption+)
  have unstopped: "ito_stop (\<tau> n) s w = s" if s: "s \<in> {0..?a w}" for s w
  proof -
    have "0 \<le> s" "s \<le> T" using s ito_stop_le[OF T, of "\<tau> n" w] by auto
    then show ?thesis using s by (simp only: ito_stop_cap[symmetric] atLeastAtMost_iff min.absorb1)
  qed
  have clip_ag: "AE w in M. 0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    using LJ Bnd
  proof eventually_elim
    fix w assume lj: "\<forall>i\<in>S. \<forall>s\<in>{0..T}. J i (ito_stop (\<tau> n) s w) w = ?L i s w"
      and bd: "(\<forall>i\<in>S. \<forall>s\<in>{0..?a w}. norm (J i s w) \<le> r) \<and>
        (0 < ?a w \<longrightarrow> norm (y w + V 0 w) \<le> r \<and> (\<forall>s\<in>{0..?a w}. norm (V s w - V 0 w) \<le> r))"
    show "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    proof (intro impI ballI)
      fix s assume pos: "0 < ?a w" and s: "s \<in> {0..?a w}"
      have sT: "s \<in> {0..T}" using s ito_stop_le[OF T, of "\<tau> n" w] by simp
      have l: "?L i s w = J i s w" if i: "i \<in> S" for i using lj[rule_format, OF i sT] unstopped[OF s] by simp
      from bd[THEN conjunct2, rule_format, OF pos] have a: "norm (y w + V 0 w) \<le> r"
        and b: "norm (V s w - V 0 w) \<le> r" using s by auto
      have "(\<Sum>i\<in>S. ?L i s w) = (\<Sum>i\<in>S. J i s w)" by (rule sum.cong[OF refl l])
      then show "?Z s w = Y s w \<and> ?W s w = V s w - V 0 w"
        unfolding Y_def by (simp add: md_clip_id[OF a] md_clip_id[OF b])
    qed
  qed
  have agree: "AE w in M. \<forall>s\<in>{0<..?a w}. Q i s w = Q' i s w" if i: "i \<in> S" for i
    using Qeq[OF i] Q'(2)[OF i] clip_ag
  proof eventually_elim
    fix w assume p: "\<forall>s\<in>{0..T}. Q i s w = Df s (Y s w) (H i s w)"
      and q: "\<forall>s\<in>{0..T}. Q' i s w = Df s (?Z s w) (H i s w)"
      and z: "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
    show "\<forall>s\<in>{0<..?a w}. Q i s w = Q' i s w"
    proof
      fix s assume s: "s \<in> {0<..?a w}"
      have sT: "s \<in> {0..T}" using s ito_stop_le[OF T, of "\<tau> n" w] by simp
      have a: "0 < ?a w" and sA: "s \<in> {0..?a w}" using s by auto
      have "?Z s w = Y s w" by (rule z[rule_format, OF a sA, THEN conjunct1])
      then show "Q i s w = Q' i s w" by (simp add: p[rule_format, OF sT] q[rule_format, OF sT])
    qed
  qed
  have RI: "AE w in M. \<forall>s\<in>{0..T}. I i (ito_stop (\<tau> n) s w) w = R i s w" if i: "i \<in> S" for i
  proof (rule md_stage_integral_identify[OF brA T I[OF i] stages(2)[OF i] Q[OF i] Q'(1)[OF i] agree[OF i] R(2)[OF i]])
    show "AE w in M. continuous_on {0..T} (\<lambda>s. R i s w)"
      using R(1)[OF i] by eventually_elim (auto intro: continuous_on_subset)
  qed
  have RI_all: "AE w in M. \<forall>i\<in>S. \<forall>s\<in>{0..T}. I i (ito_stop (\<tau> n) s w) w = R i s w"
    by (rule AE_finite_allI[OF S]) (rule RI)
  have eqB: "AE w in M. \<forall>i\<in>S. \<forall>t\<ge>0. Bx n i t w = A i (ito_stop (\<tau> n) t w) w"
  proof (rule AE_finite_allI[OF S])
    fix i assume i: "i \<in> S"
    show "AE w in M. \<forall>t\<ge>0. Bx n i t w = A i (ito_stop (\<tau> n) t w) w"
      using local_ito_integral_stagesD(5)[OF stages(2)[OF i]] by eventually_elim blast
  qed
  have good_all: "AE w in M. \<forall>i\<in>S. w \<in> ito_bracket.bracket_good M (A i) \<and> w \<in> ito_bracket.bracket_good M (Bx n i)"
  proof (rule AE_finite_allI[OF S])
    fix i
    show "AE w in M. w \<in> ito_bracket.bracket_good M (A i) \<and> w \<in> ito_bracket.bracket_good M (Bx n i)"
      using ito_bracket.bracket_good_properties[OF brA[of i]] ito_bracket.bracket_good_properties[OF brB[of i]]
      by (auto elim!: eventually_mono)
  qed
  have zero: "I i 0 = 0" if i: "i \<in> S" for i using I[OF i] unfolding local_ito_integral_rep_def by blast
  show ?thesis
    using form clip_ag RI_all eqB good_all
  proof eventually_elim
    fix w assume form: "\<forall>t\<in>{0..T}. f t (?Z t w) - f 0 (?Z 0 w) =
        (LINT s:{0<..t}|lborel. ft s (?Z s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t) +
        (\<Sum>i\<in>S. R i t w) +
        (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (Bx n i) T w.
          D2f s (?Z s w) (H i s w) (H i s w)) / 2"
      and ag: "0 < ?a w \<longrightarrow> (\<forall>s\<in>{0..?a w}. ?Z s w = Y s w \<and> ?W s w = V s w - V 0 w)"
      and ri: "\<forall>i\<in>S. \<forall>s\<in>{0..T}. I i (ito_stop (\<tau> n) s w) w = R i s w"
      and eq: "\<forall>i\<in>S. \<forall>t\<ge>0. Bx n i t w = A i (ito_stop (\<tau> n) t w) w"
      and good: "\<forall>i\<in>S. w \<in> ito_bracket.bracket_good M (A i) \<and> w \<in> ito_bracket.bracket_good M (Bx n i)"
    show "\<forall>t\<in>{0..?a w}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>S. I i t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w. D2f s (Y s w) (H i s w) (H i s w)) / 2"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..?a w}"
      show "f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
        (\<Sum>i\<in>S. I i t w) +
        (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w. D2f s (Y s w) (H i s w) (H i s w)) / 2"
      proof (cases "t = 0")
        case True
        have "(\<Sum>i\<in>S. I i 0 w) = 0" by (rule sum.neutral) (use zero in auto)
        then show ?thesis using True by (simp add: T set_lebesgue_integral_def signed_stieltjes_integral_zero)
      next
        case False
        with t have a: "0 < ?a w" by auto
        have tT: "t \<in> {0..T}" using t ito_stop_le[OF T, of "\<tau> n" w] by simp
        have stop: "ito_stop (\<tau> n) t w = t" by (rule unstopped[OF t])
        have za: "?Z s w = Y s w \<and> ?W s w = V s w - V 0 w" if "s \<in> {0..t}" for s
          by (rule ag[rule_format, OF a]) (use t that in auto)
        note z = za[THEN conjunct1] and v = za[THEN conjunct2]
        have z': "?Z s w = Y s w" if "s \<in> {0<..t}" for s by (rule z) (use that in auto)
        have time: "(LINT s:{0<..t}|lborel. ft s (?Z s w)) = (LINT s:{0<..t}|lborel. ft s (Y s w))"
          by (rule set_lebesgue_integral_cong) (simp, intro allI impI, subst z', assumption, rule refl)
        have drift: "signed_stieltjes_integral T (\<lambda>s. Df s (?Z s w) b) (\<lambda>s. ?W s w \<bullet> b) t =
            signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t" for b
        proof (rule signed_stieltjes_integral_cong_prefix[OF _ T])
          show "0 \<le> t" using t by simp
          show "Df s (?Z s w) b = Df s (Y s w) b" if "s \<in> {0..t}" for s by (simp only: z[OF that])
          show "?W u w \<bullet> b - ?W s w \<bullet> b = V u w \<bullet> b - V s w \<bullet> b" if "s \<in> {0..t}" "u \<in> {0..t}" for s u
            unfolding v[OF that(1)] v[OF that(2)] by (simp add: inner_diff_left)
        qed
        have bracket: "(\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (Bx n i) T w.
              D2f s (?Z s w) (H i s w) (H i s w)) =
            (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              D2f s (Y s w) (H i s w) (H i s w))"
        proof (rule sum.cong[OF refl])
          fix i assume i: "i \<in> S"
          show "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (Bx n i) T w. D2f s (?Z s w) (H i s w) (H i s w)) =
              (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w. D2f s (Y s w) (H i s w) (H i s w))"
            by (rule md_bracket_cut[OF brA brB T good[rule_format, OF i, THEN conjunct1]
                good[rule_format, OF i, THEN conjunct2] eq[rule_format, OF i] t]) (assumption, subst z', assumption, rule refl)
        qed
        have zt: "?Z t w = Y t w" and z0: "?Z 0 w = Y 0 w" by (rule z, use t in simp)+
        have "(\<Sum>i\<in>S. I i t w) = (\<Sum>i\<in>S. R i t w)"
        proof (rule sum.cong[OF refl])
          fix i assume i: "i \<in> S"
          have "I i (ito_stop (\<tau> n) t w) w = R i t w" using ri i tT by blast
          then show "I i t w = R i t w" by (simp only: stop)
        qed
        with form[rule_format, OF tT] show ?thesis by (simp only: zt z0 time drift bracket)
      qed
    qed
  qed
qed

text \<open>The stage identities on integer horizons are pasted on one full event; signed
  prefix consistency of each coordinate drift integral then gives every real horizon.\<close>
lemma (in ito_orthogonal_drivers) md_multi_ito_formula_from_bounded_stages:
  fixes S :: "'i set"
    and f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
    and I :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + (\<Sum>i\<in>S. J i s w)"
  assumes S: "finite S"
    and Jc: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>s. J i s w)"
    and exh: "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and stage: "\<And>n k. AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> n) (real (Suc k)) w}.
      f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral (real (Suc k)) (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>S. I i t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) (real (Suc k)) w.
        D2f s (Y s w) (H i s w) (H i s w)) / 2"
  shows "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
    (\<Sum>i\<in>S. I i t w) +
    (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      D2f s (Y s w) (H i s w) (H i s w)) / 2"
proof -
  let ?G = "\<lambda>T t w. f t (Y t w) - f 0 (Y 0 w) =
    (LINT s:{0<..t}|lborel. ft s (Y s w)) +
    (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
    (\<Sum>i\<in>S. I i t w) +
    (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      D2f s (Y s w) (H i s w) (H i s w)) / 2"
  have joint: "AE w in M. \<forall>n k. \<forall>t\<in>{0..ito_stop (\<tau> n) (real (Suc k)) w}. ?G (real (Suc k)) t w"
    unfolding AE_all_countable by (rule allI stage)+
  have vpath: "AE w in M. \<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
    (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    unfolding AE_all_countable by (rule allI, rule paths)
  have jpath: "AE w in M. \<forall>i\<in>S. continuous_on {0..} (\<lambda>s. J i s w)"
    by (rule AE_finite_allI[OF S]) (rule Jc)
  show ?thesis using joint vpath jpath exh
  proof eventually_elim
    fix w assume g: "\<forall>n k. \<forall>t\<in>{0..ito_stop (\<tau> n) (real (Suc k)) w}. ?G (real (Suc k)) t w"
      and v: "\<forall>k::nat. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
        (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
      and j: "\<forall>i\<in>S. continuous_on {0..} (\<lambda>s. J i s w)"
      and e: "\<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w"
    show "\<forall>T\<ge>0. \<forall>t\<in>{0..T}. ?G T t w"
    proof (intro allI impI ballI)
      fix T t :: real assume T: "0 \<le> T" and t: "t \<in> {0..T}"
      obtain k :: nat where "T < real k" using reals_Archimedean2 by blast
      then have k: "T \<le> real (Suc k)" by simp
      let ?L = "real (Suc k)"
      have L: "0 \<le> ?L" by simp
      obtain i where i: "ennreal ?L < \<tau> i w" using e[rule_format, OF L] by blast
      have "ito_stop (\<tau> i) ?L w = ?L" by (rule ito_stop_unreached[OF L], rule less_imp_le[OF i])
      then have tL: "t \<in> {0..ito_stop (\<tau> i) ?L w}" using t k by simp
      have Jc: "continuous_on {0..?L} (\<lambda>s. \<Sum>i\<in>S. J i s w)"
      proof (rule continuous_on_sum)
        fix i assume i: "i \<in> S"
        show "continuous_on {0..?L} (\<lambda>s. J i s w)" by (rule continuous_on_subset[OF j[rule_format, OF i]]) auto
      qed
      from v[rule_format, of k] have Vc: "continuous_on {0..?L} (\<lambda>s. V s w)"
        and Vb: "\<And>b. b \<in> Basis \<Longrightarrow> ito_bounded_variation (\<lambda>s. V s w \<bullet> b) ?L" by simp_all
      have Yc: "continuous_on {0..?L} (\<lambda>s. Y s w)" unfolding Y_def
        by (rule continuous_on_add[OF continuous_on_add[OF continuous_on_const Vc] Jc])
      obtain R where R: "(\<lambda>s. Y s w) ` {0..?L} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF Yc])
      have Dc: "continuous_on {0..?L} (\<lambda>s. Df s (Y s w))"
        by (rule continuous_on_path_weight[OF Yc R cx[OF L compact_cball]])
      have drift: "signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t =
          signed_stieltjes_integral ?L (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t" if b: "b \<in> Basis" for b
      proof (rule signed_stieltjes_integral_restrict_prefix[OF t k])
        show "continuous_on {0..?L} (\<lambda>s. Df s (Y s w) b)"
          by (intro blinfun.continuous_on continuous_on_const Dc)
        show "continuous_on {0..?L} (\<lambda>s. V s w \<bullet> b)" by (intro continuous_intros Vc)
        show "ito_bounded_variation (\<lambda>s. V s w \<bullet> b) ?L" by (rule Vb[OF b])
      qed
      have br: "(\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w. D2f s (Y s w) (H i s w) (H i s w)) =
        (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) ?L w. D2f s (Y s w) (H i s w) (H i s w))"
      proof (rule sum.cong[OF refl])
        fix i assume i: "i \<in> S"
        interpret L: ito_bracket_prefix M F "A i" ?L
          by (intro ito_bracket_prefix.intro[OF md_multi_bracket] ito_bracket_prefix_axioms.intro L)
        show "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w. D2f s (Y s w) (H i s w) (H i s w)) =
          (LINT s:{0<..t}|L.bracket_kernel w. D2f s (Y s w) (H i s w) (H i s w))"
          unfolding L.bracket_kernel_restrict_prefix[OF T k]
          by (rule set_lebesgue_integral_density_indicator_superset) (simp only: L.sets_bracket_kernel, simp, simp only: L.sets_bracket_kernel, simp, use t in auto)
      qed
      have ds: "(\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) =
          (\<Sum>b\<in>Basis. signed_stieltjes_integral ?L (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t)"
        by (rule sum.cong[OF refl drift])
      from g[rule_format, OF tL] show "?G T t w" unfolding ds br .
    qed
  qed
qed

text \<open>The path kernel of the identity clock is Lebesgue measure on the horizon, as seen
  from one Brownian component.\<close>
lemma (in relative_multi_brownian) md_multi_brownian_kernel:
  assumes T: "0 \<le> T" and w: "w \<in> ito_bracket.bracket_good M (\<lambda>t (_::'a). t)"
  shows "ito_bracket_prefix.bracket_kernel M (\<lambda>t (_::'a). t) T w = density lborel (indicator {0<..T})"
proof -
  obtain i :: 'i where True by simp
  interpret Wi: relative_brownian_motion "W i" F by (rule component)
  have bh: "brownian_horizon (W i) F T"
    by (intro brownian_horizon.intro Wi.relative_brownian_motion_axioms brownian_horizon_axioms.intro T)
  show ?thesis
    using brownian_horizon.brownian_path_kernel[OF bh] w by (simp add: source)
qed

theorem (in ito_orthogonal_drivers) md_multi_ito_formula_local:
  fixes S :: "'i set"
    and f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + (\<Sum>i\<in>S. J i s w)"
  assumes S: "finite S"
    and H: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b k. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) (real (Suc k)) w < top"
    and J: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (\<lambda>t w. J i t w \<bullet> b)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted F V borel"
    and paths: "\<And>k::nat. AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))"
    and dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. 0 \<le> s \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
  obtains Q I where
    "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<ge>0. Q i s w = Df s (Y s w) (H i s w)"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) (Q i) T w < top"
    "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (Q i) (I i)"
    "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>S. I i t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
        D2f s (Y s w) (H i s w) (H i s w)) / 2"
proof -
  have vc: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w)" for k :: nat
    using paths[of k] by eventually_elim simp
  have coord: "AE w in M. continuous_on {0..} (\<lambda>t. J i t w)" if i: "i \<in> S" for i
    using local_ito_integral_rep_coordinates(3)[OF J[OF i]] .
  obtain Q where Q1: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)"
    and Q2: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<ge>0. Q i s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)"
    and Q3: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) (Q i) T w < top"
    by (rule md_multi_weights[OF S H fin J y V vc dxx cx]) blast+
  obtain \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" and Ux Bx :: "nat \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    where st: "\<And>n. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
      "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w"
      "\<And>n. ito_orthogonal_drivers M F (Ux n) (Bx n)"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
        local_ito_integral_stages M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
      "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_stages M F (X i) (A i) (Q i) \<tau> (\<lambda>n. Ux n i) (\<lambda>n. Bx n i)"
      "\<And>n T. 0 \<le> T \<Longrightarrow> AE w in M.
        (\<forall>i\<in>S. \<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (J i s w) \<le> real (Suc n)) \<and>
        (0 < ito_stop (\<tau> n) T w \<longrightarrow> norm (y w + V 0 w) \<le> real (Suc n) \<and>
          (\<forall>s\<in>{0..ito_stop (\<tau> n) T w}. norm (V s w - V 0 w) \<le> real (Suc n)))"
    by (rule md_multi_common_stages[OF S H fin J y V vc Q1 Q2 cx]) blast+
  have Iex: "\<forall>i\<in>S. \<exists>Ii. local_ito_integral_rep M F (X i) (A i) (Q i) Ii"
  proof
    fix i assume i: "i \<in> S"
    show "\<exists>Ii. local_ito_integral_rep M F (X i) (A i) (Q i) Ii"
      by (rule ito_bracket.local_ito_integral_rep_from_stages[OF md_multi_bracket st(6)[OF i]]) blast
  qed
  from bchoice[OF Iex] obtain I where I: "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (Q i) (I i)" by blast
  have stageK: "AE w in M. \<forall>t\<in>{0..ito_stop (\<tau> n) (real (Suc k)) w}.
      f t (y w + V t w + (\<Sum>i\<in>S. J i t w)) - f 0 (y w + V 0 w + (\<Sum>i\<in>S. J i 0 w)) =
      (LINT s:{0<..t}|lborel. ft s (y w + V s w + (\<Sum>i\<in>S. J i s w))) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral (real (Suc k)) (\<lambda>s. Df s (y w + V s w + (\<Sum>i\<in>S. J i s w)) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>S. I i t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) (real (Suc k)) w.
        D2f s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w) (H i s w)) / 2" for n k
  proof -
    let ?T = "real (Suc k)"
    have T: "0 \<le> ?T" by simp
    have qe: "AE w in M. \<forall>s\<in>{0..?T}. Q i s w = Df s (y w + V s w + (\<Sum>j\<in>S. J j s w)) (H i s w)" if i: "i \<in> S" for i
      using Q2[OF i] by eventually_elim auto
    have v: "adapted_on {0..?T} F V borel" using V unfolding adapted_def by (rule adapted_on_mono) auto
    show ?thesis
      by (rule md_multi_ito_formula_local_stage[where r="real (Suc n)" and n=n, OF S T _ H Q1 qe J I st(4) st(5) st(6) st(7)[OF T] y v paths[of k]
          _ _ _ ct[OF T] cx[OF T] cxx[OF T]])
        (auto intro: dt dx dxx)
  qed
  show thesis
  proof (rule that[of Q I])
    show "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)" by (rule Q1)
    show "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<ge>0. Q i s w = Df s (Y s w) (H i s w)"
      unfolding Y_def by (rule Q2)
    show "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>T\<ge>0. ito_bracket.ito_path_energy M (A i) (Q i) T w < top" by (rule Q3)
    show "\<And>i. i \<in> S \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (Q i) (I i)" by (rule I)
    show "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>S. I i t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
        D2f s (Y s w) (H i s w) (H i s w)) / 2"
      unfolding Y_def
      by (rule md_multi_ito_formula_from_bounded_stages[OF S coord st(3) paths cx stageK])
  qed
qed

context relative_multi_brownian
begin

text \<open>The state is @{text "Y = y + \<integral>\<beta> ds + \<Sum>\<^sub>i \<integral>H\<^sub>i dW\<^sub>i"}, with drift
  @{text "\<beta> = b(Y)"} and diffusion columns @{text "H\<^sub>i = \<sigma>\<^sub>i(Y)"} after time zero.\<close>
theorem md_multi_dynkin_formula_local:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and Df :: "'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real" and b :: "'v \<Rightarrow> 'v" and \<sigma> :: "'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and y :: "'a \<Rightarrow> 'v" and \<beta> Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  defines "Y \<equiv> \<lambda>s w. y w + (\<Sum>c\<in>Basis. (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) *\<^sub>R c) +
    (\<Sum>i\<in>UNIV. J i s w)"
  assumes f: "ito_c2_on_md UNIV f Df D2f"
    and cb: "continuous_on UNIV b" and c\<sigma>: "\<And>i. continuous_on UNIV (\<sigma> i)"
    and H: "\<And>i c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)"
    and fin: "\<And>i c k. c \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (\<lambda>t _. t) (\<lambda>s w. H i s w \<bullet> c) (real (Suc k)) w < top"
    and J: "\<And>i c. c \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (\<lambda>t _. t) (\<lambda>s w. H i s w \<bullet> c) (\<lambda>t w. J i t w \<bullet> c)"
    and y: "y \<in> borel_measurable (F 0)"
    and \<beta>: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. \<beta> s w \<bullet> c)"
    and \<beta>c: "AE w in M. continuous_on {0..} (\<lambda>s. \<beta> s w)"
    and drift: "AE w in M. \<forall>s>0. \<beta> s w = b (Y s w)"
    and diffusion: "AE w in M. \<forall>i. \<forall>s>0. H i s w = \<sigma> i (Y s w)"
  obtains Q I where "\<And>i. predictable_process M F 0 (Q i)"
    "\<And>i. AE w in M. \<forall>s\<ge>0. Q i s w = Df (Y s w) (H i s w)"
    "\<And>i. local_ito_integral_rep M F (X i) (\<lambda>t _. t) (Q i) (I i)"
    "AE w in M. \<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) = (\<Sum>i\<in>UNIV. I i t w)"
proof -
  have fU: "finite (UNIV :: 'i set)" by simp
  define V where "V s w = (\<Sum>c\<in>Basis. (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) *\<^sub>R c)" for s w
  have Y_V: "Y s w = y w + V s w + (\<Sum>i\<in>UNIV. J i s w)" for s w unfolding Y_def V_def by simp
  have Vin: "V s w \<bullet> c = (LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c)" if "c \<in> Basis" for s w c
    unfolding V_def by (rule inner_Basis_sum_scaleR[OF that])
  have Vad: "adapted F V borel"
    unfolding adapted_def adapted_on_def
  proof (intro ballI)
    fix s :: real assume "s \<in> {0..}"
    then have s: "0 \<le> s" by simp
    have "(\<lambda>w. LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c) \<in> borel_measurable (F s)" if c: "c \<in> Basis" for c
    proof -
      have "ito_drift_prefix s (\<lambda>u w. \<beta> u w \<bullet> c) s \<in> borel_measurable (F s)"
        by (rule adaptedD[OF ito_predictable_drift_adapted[OF s \<beta>[OF c]]]) (use s in simp)
      moreover have "ito_drift_prefix s (\<lambda>u w. \<beta> u w \<bullet> c) s = (\<lambda>w. LINT u:{0<..s}|lborel. \<beta> u w \<bullet> c)"
        by (rule ext) (simp add: ito_drift_prefix_def)
      ultimately show ?thesis by simp
    qed
    then show "V s \<in> borel_measurable (F s)"
      unfolding V_def by (intro borel_measurable_sum borel_measurable_scaleR) auto
  qed
  have hc: "continuous_on {0..T} (\<lambda>u. \<beta> u w \<bullet> c)" if "continuous_on {0..} (\<lambda>s. \<beta> s w)" for T w c
    by (intro continuous_intros continuous_on_subset[OF that]) auto
  have g0: "continuous_on {0..T} (\<lambda>_::real. 0::real)" for T by simp
  have Vpath: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>c\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T)"
    if bc: "continuous_on {0..} (\<lambda>s. \<beta> s w)" and T: "0 \<le> T" for T w
  proof
    note ds = ito_drift_stieltjes[OF T hc[OF bc] g0]
    show "continuous_on {0..T} (\<lambda>s. V s w)" unfolding V_def using ds(1) by (intro continuous_intros) auto
    show "\<forall>c\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T"
      using ds(2) by (simp add: Vin)
  qed
  have paths: "AE w in M. continuous_on {0..real (Suc k)} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) (real (Suc k)))" for k
    using \<beta>c by eventually_elim (rule Vpath, simp_all)
  have Dfc: "continuous_on UNIV Df" and fc: "continuous_on UNIV f" using ito_c2_on_md_continuous_on[OF f] by blast+
  have D2fc: "continuous_on UNIV D2f" by (rule ito_c2_on_mdD(3)[OF f])
  have dt: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>u. (\<lambda>_ x. f x) u x) has_real_derivative (\<lambda>_ _. 0::real) s x) (at s)"
    by simp
  have dx: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>_ x. f x) s has_derivative blinfun_apply ((\<lambda>_. Df) s x)) (at x)"
    using ito_c2_on_mdD(1)[OF f] by simp
  have dxx: "\<And>s x. 0 \<le> s \<Longrightarrow> ((\<lambda>_. Df) s has_derivative blinfun_apply ((\<lambda>_. D2f) s x)) (at x)"
    using ito_c2_on_mdD(2)[OF f] by simp
  have ct: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_ _. 0::real))"
    by simp
  have cx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_. Df))"
    unfolding case_prod_unfold by (intro continuous_on_compose2[OF Dfc continuous_on_snd]) auto
  have cxx: "\<And>T K. 0 \<le> T \<Longrightarrow> compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod (\<lambda>_. D2f))"
    unfolding case_prod_unfold by (intro continuous_on_compose2[OF D2fc continuous_on_snd]) auto
  have H': "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> c)" by (rule H)
  have fin': "\<And>i c k. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (\<lambda>t (_::'a). t) (\<lambda>s w. H i s w \<bullet> c) (real (Suc k)) w < top"
    by (rule fin)
  have J': "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (\<lambda>t (_::'a). t) (\<lambda>s w. H i s w \<bullet> c) (\<lambda>t w. J i t w \<bullet> c)"
    by (rule J)
  obtain Q I where Q: "\<And>i. i \<in> UNIV \<Longrightarrow> predictable_process M F 0 (Q i)"
    "\<And>i. i \<in> UNIV \<Longrightarrow> AE w in M. \<forall>s\<ge>0. Q i s w = Df (y w + V s w + (\<Sum>j\<in>UNIV. J j s w)) (H i s w)"
    and I: "\<And>i. i \<in> UNIV \<Longrightarrow> local_ito_integral_rep M F (X i) (\<lambda>t (_::'a). t) (Q i) (I i)"
    and form: "AE w in M. \<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f (y w + V t w + (\<Sum>i\<in>UNIV. J i t w)) - f (y w + V 0 w + (\<Sum>i\<in>UNIV. J i 0 w)) =
      (LINT s:{0<..t}|lborel. 0) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df (y w + V s w + (\<Sum>i\<in>UNIV. J i s w)) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>UNIV. I i t w) +
      (\<Sum>i\<in>UNIV. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t (_::'a). t) T w.
        D2f (y w + V s w + (\<Sum>j\<in>UNIV. J j s w)) (H i s w) (H i s w)) / 2"
    by (rule orthogonal.md_multi_ito_formula_local[where S=UNIV and f="\<lambda>_ x. f x" and ft="\<lambda>_ _. 0" and Df="\<lambda>_. Df"
          and D2f="\<lambda>_. D2f" and V=V and y=y and H=H and J=J, OF fU H' fin' J' y Vad paths dt dx dxx ct cx cxx])
      (assumption | rule that)+
  have Jc: "AE w in M. \<forall>i\<in>UNIV. continuous_on {0..} (\<lambda>s. J i s w)"
    by (rule AE_finite_allI[OF fU]) (rule local_ito_integral_rep_coordinates(3)[OF J])
  have good: "AE w in M. w \<in> ito_bracket.bracket_good M (\<lambda>t (_::'a). t)"
    using ito_bracket.bracket_good_properties[OF orthogonal.md_multi_bracket] by blast
  have gen_ae: "AE w in M. \<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) = (\<Sum>i\<in>UNIV. I i t w)"
    using form \<beta>c Jc good drift diffusion
  proof eventually_elim
    fix w assume fw: "\<forall>T\<ge>0. \<forall>t\<in>{0..T}.
      f (y w + V t w + (\<Sum>i\<in>UNIV. J i t w)) - f (y w + V 0 w + (\<Sum>i\<in>UNIV. J i 0 w)) =
      (LINT s:{0<..t}|lborel. 0) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df (y w + V s w + (\<Sum>i\<in>UNIV. J i s w)) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>UNIV. I i t w) +
      (\<Sum>i\<in>UNIV. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t (_::'a). t) T w.
        D2f (y w + V s w + (\<Sum>j\<in>UNIV. J j s w)) (H i s w) (H i s w)) / 2"
      and bc: "continuous_on {0..} (\<lambda>s. \<beta> s w)" and jc: "\<forall>i\<in>UNIV. continuous_on {0..} (\<lambda>s. J i s w)"
      and g: "w \<in> ito_bracket.bracket_good M (\<lambda>t (_::'a). t)"
      and dr: "\<forall>s>0. \<beta> s w = b (Y s w)" and di: "\<forall>i. \<forall>s>0. H i s w = \<sigma> i (Y s w)"
    show "\<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
        (LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) = (\<Sum>i\<in>UNIV. I i t w)"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have Vc: "continuous_on {0..t} (\<lambda>s. V s w)" using Vpath[OF bc t] by blast
      have Yc: "continuous_on {0..t} (\<lambda>s. Y s w)"
        unfolding Y_V
      proof (rule continuous_on_add[OF continuous_on_add[OF continuous_on_const Vc]])
        show "continuous_on {0..t} (\<lambda>s. \<Sum>i\<in>UNIV. J i s w)"
        proof (rule continuous_on_sum)
          fix i :: 'i
          show "continuous_on {0..t} (\<lambda>s. J i s w)" by (rule continuous_on_subset[OF jc[rule_format, OF UNIV_I]]) auto
        qed
      qed
      have gc: "continuous_on {0..t} (\<lambda>s. Df (Y s w))" "\<And>i. continuous_on {0..t} (\<lambda>s. D2f (Y s w))"
        by (intro continuous_on_compose2[OF Dfc Yc] continuous_on_compose2[OF D2fc Yc]; simp)+
      have gen_c: "continuous_on {0..t} (\<lambda>s. Df (Y s w) (b (Y s w)))"
        "\<And>i. continuous_on {0..t} (\<lambda>s. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))"
        by (intro blinfun.continuous_on continuous_on_compose2[OF Dfc Yc] continuous_on_compose2[OF D2fc Yc]
            continuous_on_compose2[OF cb Yc] continuous_on_compose2[OF c\<sigma> Yc]; simp)+
      have i1: "set_integrable lborel {0<..t} (\<lambda>s. Df (Y s w) (b (Y s w)))"
        by (rule ito_continuous_set_integrable[OF gen_c(1)]) (use t in auto)
      have i2: "set_integrable lborel {0<..t} (\<lambda>s. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))" for i
        by (rule ito_continuous_set_integrable[OF gen_c(2)]) (use t in auto)
      have i2s: "set_integrable lborel {0<..t} (\<lambda>s. (\<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w))) / 2)"
      proof (rule set_integrable_divide)
        show "set_integrable lborel {0<..t} (\<lambda>s. \<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))"
          by (rule set_integral_finite_sum(1)) (simp_all add: i2)
      qed
      have hcb: "continuous_on {0..t} (\<lambda>u. \<beta> u w \<bullet> c)" for c by (rule hc[OF bc])
      have Dcc: "continuous_on {0..t} (\<lambda>s. Df (Y s w) c)" for c
        by (intro blinfun.continuous_on continuous_on_compose2[OF Dfc Yc]; simp)
      have drift: "signed_stieltjes_integral t (\<lambda>s. Df (Y s w) c) (\<lambda>s. V s w \<bullet> c) t =
          (LINT s:{0<..t}|lborel. Df (Y s w) c * (\<beta> s w \<bullet> c))" if c: "c \<in> Basis" for c
        using ito_drift_stieltjes(3)[OF t hcb Dcc, of t] t by (simp add: Vin[OF c])
      have pc: "continuous_on {0..t} (\<lambda>s. Df (Y s w) c * (\<beta> s w \<bullet> c))" for c
        by (intro continuous_intros Dcc hcb)
      have int: "set_integrable lborel {0<..t} (\<lambda>s. Df (Y s w) c * (\<beta> s w \<bullet> c))" for c
        by (rule ito_continuous_set_integrable[OF pc]) (use t in auto)
      have sum: "(\<Sum>c\<in>Basis. signed_stieltjes_integral t (\<lambda>s. Df (Y s w) c) (\<lambda>s. V s w \<bullet> c) t) =
          (LINT s:{0<..t}|lborel. Df (Y s w) (\<beta> s w))"
      proof -
        have "(\<Sum>c\<in>Basis. signed_stieltjes_integral t (\<lambda>s. Df (Y s w) c) (\<lambda>s. V s w \<bullet> c) t) =
            (\<Sum>c\<in>Basis. LINT s:{0<..t}|lborel. Df (Y s w) c * (\<beta> s w \<bullet> c))"
          by (rule sum.cong[OF refl drift])
        also have "\<dots> = (LINT s:{0<..t}|lborel. (\<Sum>c\<in>Basis. Df (Y s w) c * (\<beta> s w \<bullet> c)))"
          by (rule set_integral_finite_sum(2)[symmetric]) (simp_all add: int)
        also have "\<dots> = (LINT s:{0<..t}|lborel. Df (Y s w) (\<beta> s w))"
          by (rule arg_cong[where f="set_lebesgue_integral lborel {0<..t}"], rule ext)
            (simp add: blinfun_linear_Basis[of "Df _" "\<beta> _ w"] mult.commute)
        finally show ?thesis .
      qed
      have st: "(LINT s:{0<..t}|lborel. Df (Y s w) (\<beta> s w)) = (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w)))"
        by (rule set_lebesgue_integral_cong) (use dr in auto)
      have br: "(\<Sum>i\<in>UNIV. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t (_::'a). t) t w.
            D2f (Y s w) (H i s w) (H i s w)) =
          (\<Sum>i\<in>UNIV. LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))"
      proof (rule sum.cong[OF refl])
        fix i :: 'i
        have "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t (_::'a). t) t w. D2f (Y s w) (H i s w) (H i s w)) =
            (LINT s:{0<..t}|density lborel (indicator {0<..t}). D2f (Y s w) (H i s w) (H i s w))"
          by (simp only: md_multi_brownian_kernel[OF t g])
        also have "\<dots> = (LINT s:{0<..t}|lborel. D2f (Y s w) (H i s w) (H i s w))"
          by (rule set_lebesgue_integral_density_indicator_superset) auto
        also have "\<dots> = (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))"
          by (rule set_lebesgue_integral_cong) (use di in auto)
        finally show "(LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t (_::'a). t) t w. D2f (Y s w) (H i s w) (H i s w)) =
            (LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))" .
      qed
      have gen: "(LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) =
          (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w))) +
          (\<Sum>i\<in>UNIV. LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w))) / 2"
      proof -
        have "(LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) =
            (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w)) + (\<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w))) / 2)"
          by (simp only: ito_generator_md_def)
        also have "\<dots> = (LINT s:{0<..t}|lborel. Df (Y s w) (b (Y s w))) +
            (LINT s:{0<..t}|lborel. (\<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w))) / 2)"
          by (rule set_integral_add(2)[OF i1 i2s])
        also have "(LINT s:{0<..t}|lborel. (\<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w))) / 2) =
            (LINT s:{0<..t}|lborel. (\<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))) / 2"
          by (rule set_integral_divide_zero)
        also have "(LINT s:{0<..t}|lborel. (\<Sum>i\<in>UNIV. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))) =
            (\<Sum>i\<in>UNIV. LINT s:{0<..t}|lborel. D2f (Y s w) (\<sigma> i (Y s w)) (\<sigma> i (Y s w)))"
          by (rule set_integral_finite_sum(2)) (simp_all add: i2)
        finally show ?thesis .
      qed
      have tt: "t \<in> {0..t}" using t by simp
      from fw[rule_format, OF t tt] show "f (Y t w) - f (Y 0 w) -
          (LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) = (\<Sum>i\<in>UNIV. I i t w)"
        unfolding Y_V[symmetric] gen sum st br by simp
    qed
  qed
  show thesis
  proof (rule that[of Q I])
    show "\<And>i. predictable_process M F 0 (Q i)" by (rule Q(1)[OF UNIV_I])
    show "\<And>i. AE w in M. \<forall>s\<ge>0. Q i s w = Df (Y s w) (H i s w)"
      using Q(2)[OF UNIV_I] by (simp add: Y_V)
    show "\<And>i. local_ito_integral_rep M F (X i) (\<lambda>t (_::'a). t) (Q i) (I i)" by (rule I[OF UNIV_I])
    show "AE w in M. \<forall>t\<ge>0. f (Y t w) - f (Y 0 w) -
      (LINT s:{0<..t}|lborel. ito_generator_md b \<sigma> Df D2f (Y s w)) = (\<Sum>i\<in>UNIV. I i t w)" by (rule gen_ae)
  qed
qed

end

end
