theory Ito_Local_Lipschitz_SDE_Vector
  imports Ito_Picard_Vector Ito_Local_Lipschitz_SDE Ito_Local_Flow
begin

section \<open>Locally Lipschitz vector stochastic differential equations\<close>

text \<open>The state space is a Euclidean space @{typ "'v::euclidean_space"}.  This theory
  generalises @{theory Ito_Integral.Ito_Local_Lipschitz_SDE} to vector states: agreement
  of two solutions while the coefficients agree, cut-off coefficients, gluing, and
  existence and uniqueness up to explosion or exit from an open domain.  The generic
  parts (exhaustion, gluing, exit times) are those of the scalar theory, which are stated
  for normed or metric state spaces.\<close>

subsection \<open>Auxiliary facts\<close>

lemma set_integrable_inner_left_md:
  fixes f :: "'b \<Rightarrow> 'v::euclidean_space"
  assumes "set_integrable M S f"
  shows "set_integrable M S (\<lambda>x. f x \<bullet> c)"
  using integrable_inner_left[OF assms[unfolded set_integrable_def], of c]
  unfolding set_integrable_def by (simp add: inner_scaleR_left)

lemma inner_sum_Basis_coordinate:
  fixes c :: "'v::euclidean_space"
  assumes "c \<in> Basis"
  shows "(\<Sum>d\<in>Basis. f d *\<^sub>R d) \<bullet> c = f c"
  using assms by (simp add: inner_sum_left inner_Basis if_distrib sum.delta cong: if_cong)

lemma (in ito_horizon) ito_sde_integral_witness_local:
  assumes K: "ito_sde_integral_witness M F X A T \<sigma> Y P K"
  obtains L where "local_ito_integral_rep M F X A (ito_horizon_cut T P) L"
    "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
proof -
  note k = ito_sde_integral_witnessD[OF K]
  have P: "predictable_process M F 0 P" using K unfolding ito_sde_integral_witness_def by blast
  obtain L where L: "local_ito_integral_rep M F X A (ito_horizon_cut T P) L"
    using ito_horizon_cut_local_integral_exists[OF P k(2)] by blast
  have K_cont: "AE w in M. continuous_on {0..T} (\<lambda>t. K t w)"
    using k(6) by eventually_elim (auto intro: continuous_on_subset)
  have "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
    by (rule ito_horizon_cut_local_integral_compare[OF P k(2) L k(7) K_cont])
  with L show thesis by (rule that)
qed

subsection \<open>Stopped differences of scalar coordinates\<close>

context brownian_horizon
begin

text \<open>The equation for the stopped difference of two scalar processes, each given as an
  initial value plus a drift integral plus a local It\^o integral.  This is the process-level
  core of @{thm [source] brownian_picard.lsde_stopped_difference_equation}; it is applied to
  each coordinate of vector solutions.\<close>

lemma lsde_stopped_coordinate_equation:
  fixes \<rho> \<tau> :: "'a \<Rightarrow> ennreal" and d :: real
    and y z fy fz B E P Q Q' J I :: "real \<Rightarrow> 'a \<Rightarrow> real" and x0 :: "'a \<Rightarrow> real"
  assumes \<rho>: "ito_stopping_time M F \<rho>" and \<rho>\<tau>: "\<forall>w\<in>space M. \<rho> w \<le> \<tau> w"
    and yint: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. fy s w)"
    and yeq: "AE w in M. \<forall>t\<in>{0..T}. y t w = x0 w + (LINT s:{0<..t}|lborel. fy s w) + J t w"
    and P: "predictable_process M F 0 P"
    and J: "local_ito_integral_rep M F X (\<lambda>t _. t) (ito_horizon_cut T P) J"
    and zint: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. fz s w)"
    and zeq: "AE w in M. \<forall>t\<in>{0..T}. z t w = x0 w + (LINT s:{0<..t}|lborel. fz s w) + I t w"
    and Q': "predictable_process M F 0 Q'"
    and I: "local_ito_integral_rep M F X (\<lambda>t _. t) (ito_horizon_cut T Q') I"
    and B: "predictable_process M F 0 B" "AE w in M. \<forall>s\<in>{0..T}. B s w = fy s w"
    and E: "predictable_process M F 0 E" "AE w in M. \<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow> E s w = fz s w"
    and Q: "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow> Q' s w = Q s w"
    and bB: "AE w in M. \<forall>s\<in>{0..T}. \<bar>lsde_cut \<rho> B s w\<bar> \<le> d"
    and bE: "AE w in M. \<forall>s\<in>{0..T}. \<bar>lsde_cut \<rho> E s w\<bar> \<le> d"
    and bP: "AE w in M. \<forall>s\<in>{0..T}. \<bar>lsde_cut \<rho> P s w\<bar> \<le> d"
    and bQ: "AE w in M. \<forall>s\<in>{0..T}. \<bar>lsde_cut \<rho> Q s w\<bar> \<le> d"
  obtains V where "adapted F V borel" "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> energy.ito_integral_at
      (case_prod (\<lambda>s w. lsde_cut \<rho> P s w - lsde_cut \<rho> Q s w)) t"
    "AE w in M. \<forall>t\<in>{0..T}. y (ito_stop \<rho> t w) w - z (ito_stop \<rho> t w) w =
      (LINT s:{0<..t}|lborel. lsde_cut \<rho> B s w - lsde_cut \<rho> E s w) + V t w"
proof -
  let ?C = "lsde_cut \<rho>"
  have diff_bound: "\<And>x y d :: real. \<bar>x\<bar> \<le> d \<Longrightarrow> \<bar>y\<bar> \<le> d \<Longrightarrow> \<bar>x - y\<bar> \<le> 2 * d"
    by (metis abs_triangle_ineq4 add_mono mult_2 order_trans)
  have dP: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C P s w - ?C Q s w\<bar> \<le> 2 * d"
    using bP bQ by eventually_elim (use diff_bound in blast)
  note cP = lsde_const_sq[OF lsde_cut_predictable[OF \<rho> P] bP]
  note cQ = lsde_const_sq[OF lsde_cut_predictable[OF \<rho> Q(1)] bQ]
  note cD = lsde_const_sq[OF predictable_process.diff_predictable[OF lsde_cut_predictable[OF \<rho> P]
    lsde_cut_predictable[OF \<rho> Q(1)]] dP]
  have aeQ: "AE w in M. \<forall>s\<in>{0<..T}. ennreal s \<noteq> \<tau> w \<longrightarrow> ?C Q' s w = ?C Q s w"
    using AE_space Q(2)
  proof eventually_elim
    fix w assume w: "w \<in> space M" and q: "\<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow> Q' s w = Q s w"
    show "\<forall>s\<in>{0<..T}. ennreal s \<noteq> \<tau> w \<longrightarrow> ?C Q' s w = ?C Q s w"
    proof (intro ballI impI)
      fix s assume s: "s \<in> {0<..T}" and ne: "ennreal s \<noteq> \<tau> w"
      show "?C Q' s w = ?C Q s w"
      proof (cases "ennreal s \<le> \<rho> w")
        case True
        then have "ennreal s < \<tau> w" using bspec[OF \<rho>\<tau> w] ne by (meson dual_order.trans le_less)
        then show ?thesis using q s True by (simp add: lsde_cut_apply[OF w])
      next
        case False
        then show ?thesis using s by (simp add: lsde_cut_apply[OF w])
      qed
    qed
  qed
  have eAE: "AE z in energy.bracket_energy. case_prod (?C Q') z = case_prod (?C Q) z"
    by (rule lsde_energy_AE[OF lsde_cut_predictable[OF \<rho> Q'] lsde_cut_predictable[OF \<rho> Q(1)] aeQ])
  have L2Q': "case_prod (?C Q') \<in> ito_L2_space energy.bracket_energy"
  proof -
    have mQ: "case_prod (?C Q') \<in> borel_measurable energy.bracket_energy"
      by (rule energy.predictable_bracket_energy_square(1)[OF lsde_cut_predictable[OF \<rho> Q']])
    have "integrable energy.bracket_energy (\<lambda>z. (case_prod (?C Q) z)^2)"
      using cQ(2) by (simp add: ito_L2_space_iff)
    then have "integrable energy.bracket_energy (\<lambda>z. (case_prod (?C Q') z)^2)"
      by (rule integrable_cong_AE_imp[OF _ borel_measurable_power[OF mQ]])
        (use eAE in \<open>eventually_elim, simp\<close>)
    then show ?thesis using mQ by (simp add: ito_L2_space_iff)
  qed
  obtain U where U: "AE w in M. continuous_on {0..} (\<lambda>t. U t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> U t \<in> energy.ito_integral_at (case_prod (?C P)) t"
    "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop \<rho> t w) w = U t w"
    by (rule energy.local_ito_integral_rep_cutoff_finite[OF predictable_ito_horizon_cut[OF P] J \<rho> cP(2)]) blast
  obtain W where W: "AE w in M. continuous_on {0..} (\<lambda>t. W t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> W t \<in> energy.ito_integral_at (case_prod (?C Q')) t"
    "AE w in M. \<forall>t\<in>{0..T}. I (ito_stop \<rho> t w) w = W t w"
    by (rule energy.local_ito_integral_rep_cutoff_finite[OF predictable_ito_horizon_cut[OF Q'] I \<rho> L2Q']) blast
  obtain W' where W': "AE w in M. continuous_on {0..} (\<lambda>t. W' t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> W' t \<in> energy.ito_integral_at (case_prod (?C Q)) t"
    by (rule energy.ito_integral_process_progressive_exists[OF cQ(2)]) blast
  have WW': "AE w in M. \<forall>t\<in>{0..T}. W t w = W' t w"
  proof (rule energy.ito_integral_process_cong_energy_AE[OF L2Q' cQ(2) eAE W(2) W'(2)])
    show "AE w in M. continuous_on {0..T} (\<lambda>t. W t w)"
      using W(1) by eventually_elim (auto intro: continuous_on_subset)
    show "AE w in M. continuous_on {0..T} (\<lambda>t. W' t w)"
      using W'(1) by eventually_elim (auto intro: continuous_on_subset)
  qed
  have diff_class: "(\<lambda>w. U t w - W' t w) \<in> energy.ito_integral_at (case_prod (\<lambda>s w. ?C P s w - ?C Q s w)) t"
    if t: "t \<in> {0..T}" for t
  proof -
    have bounds: "0 \<le> t" "t \<le> T" using t by auto
    interpret prefix: ito_horizon M F X "\<lambda>s _. s" t by unfold_locales (rule bounds(1))
    note l2 = energy.horizon_input_L2[OF bounds cP(2)] energy.horizon_input_L2[OF bounds cQ(2)]
    have uw: "U t \<in> ito_L2_space M" "W' t \<in> ito_L2_space M"
      using U(2)[OF t] W'(2)[OF t]
      unfolding prefix.ito_terminal_integral_rep[OF l2(1)] prefix.ito_terminal_integral_rep[OF l2(2)]
        prefix.ito_terminal_approx_def by blast+
    have "energy.ito_integral_at (case_prod (?C P) - case_prod (?C Q)) t = ito_L2_class M (U t - W' t)"
      using prefix.ito_terminal_integral_linear[OF l2 U(2)[OF t] W'(2)[OF t], of 1 "-1"] by simp
    then show ?thesis using spaceN_diff[OF uw] by (simp add: ito_L2_class_def case_prod_unfold minus_fun_def)
  qed
  obtain V where V: "V 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> V u = V T"
    "progressive_process M F 0 V" "adapted F V borel" "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> energy.ito_integral_at (case_prod (\<lambda>s w. ?C P s w - ?C Q s w)) t"
    by (rule energy.ito_integral_process_progressive_exists[OF cD(2)]) blast
  have diff_eq: "AE w in M. \<forall>t\<in>{0..T}. U t w - W' t w = V t w"
    by (rule energy.ito_integral_process_unique[OF cD(2) diff_class V(6)], assumption+)
      (use U(1) W'(1) V(5) in \<open>eventually_elim, auto intro!: continuous_on_diff intro: continuous_on_subset\<close>)+
  have equation: "AE w in M. \<forall>t\<in>{0..T}.
      y (ito_stop \<rho> t w) w - z (ito_stop \<rho> t w) w = (LINT s:{0<..t}|lborel. ?C B s w - ?C E s w) + V t w"
    using AE_space B(2) E(2) yint zint yeq zeq U(3) W(3) WW' diff_eq bB bE
  proof eventually_elim
    fix w assume w: "w \<in> space M"
      and b: "\<forall>s\<in>{0..T}. B s w = fy s w" and e: "\<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow> E s w = fz s w"
      and yi: "set_integrable lborel {0<..T} (\<lambda>s. fy s w)"
      and zi: "set_integrable lborel {0<..T} (\<lambda>s. fz s w)"
      and y: "\<forall>t\<in>{0..T}. y t w = x0 w + (LINT s:{0<..t}|lborel. fy s w) + J t w"
      and z: "\<forall>t\<in>{0..T}. z t w = x0 w + (LINT s:{0<..t}|lborel. fz s w) + I t w"
      and u: "\<forall>t\<in>{0..T}. J (ito_stop \<rho> t w) w = U t w"
      and v: "\<forall>t\<in>{0..T}. I (ito_stop \<rho> t w) w = W t w"
      and ww: "\<forall>t\<in>{0..T}. W t w = W' t w"
      and diff: "\<forall>t\<in>{0..T}. U t w - W' t w = V t w"
      and bb: "\<forall>s\<in>{0..T}. \<bar>?C B s w\<bar> \<le> d" and be: "\<forall>s\<in>{0..T}. \<bar>?C E s w\<bar> \<le> d"
    show "\<forall>t\<in>{0..T}. y (ito_stop \<rho> t w) w - z (ito_stop \<rho> t w) w =
      (LINT s:{0<..t}|lborel. ?C B s w - ?C E s w) + V t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      let ?r = "ito_stop \<rho> t w"
      have r: "?r \<in> {0..T}" using t by (auto intro: order_trans[OF ito_stop_le])
      have bd: "set_integrable lborel {0<..t} (\<lambda>s. ?C B s w)"
        "(LINT s:{0<..t}|lborel. ?C B s w) = (LINT s:{0<..?r}|lborel. fy s w)"
        by (rule lsde_drift_prefix[where \<tau>=\<tau> and w=w, OF \<rho> B(1) w t _ yi bb], use b in \<open>auto\<close>)+
      have agr: "\<forall>s\<in>{0<..T}. ennreal s \<le> \<rho> w \<longrightarrow> ennreal s \<noteq> \<tau> w \<longrightarrow> E s w = fz s w"
      proof (intro ballI impI)
        fix s assume s: "s \<in> {0<..T}" and "ennreal s \<le> \<rho> w" "ennreal s \<noteq> \<tau> w"
        then have "ennreal s < \<tau> w" using bspec[OF \<rho>\<tau> w] by (meson dual_order.trans le_less)
        then show "E s w = fz s w" using e s by auto
      qed
      have ed: "set_integrable lborel {0<..t} (\<lambda>s. ?C E s w)"
        "(LINT s:{0<..t}|lborel. ?C E s w) = (LINT s:{0<..?r}|lborel. fz s w)"
        by (rule lsde_drift_prefix[where \<tau>=\<tau> and w=w, OF \<rho> E(1) w t agr zi be])+
      show "y ?r w - z ?r w = (LINT s:{0<..t}|lborel. ?C B s w - ?C E s w) + V t w"
        unfolding bspec[OF y r] bspec[OF z r] bspec[OF u t] bspec[OF v t]
          set_integral_diff(2)[OF bd(1) ed(1)] bd(2) ed(2)
        using bspec[OF diff t] bspec[OF ww t] by linarith
    qed
  qed
  show thesis by (rule that[OF V(4,5,6) equation])
qed

end

subsection \<open>The scalar equation as a one-dimensional vector equation\<close>

lemma ito_strong_solution_md_on_real:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  shows "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_. A) T \<xi> b (\<lambda>_. \<sigma>) Y \<longleftrightarrow>
    ito_strong_solution_on M F X A T \<xi> b \<sigma> Y"
proof -
  have "(\<exists>P J. (\<forall>c\<in>(Basis::real set). ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c))) \<longleftrightarrow>
    (\<exists>P J. ito_sde_integral_witness M F X A T \<sigma> Y P J \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w))"
  proof
    assume "\<exists>P J. (\<forall>c\<in>(Basis::real set). ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c))"
    then obtain P J where "ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> 1) Y (P 1) (J 1)"
      "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
      by auto
    then show "\<exists>P J. ito_sde_integral_witness M F X A T \<sigma> Y P J \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w)"
      by (intro exI[of _ "P 1"] exI[of _ "J 1"]) simp
  next
    assume "\<exists>P J. ito_sde_integral_witness M F X A T \<sigma> Y P J \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w)"
    then obtain P J where "ito_sde_integral_witness M F X A T \<sigma> Y P J"
      "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
      by blast
    then show "\<exists>P J. (\<forall>c\<in>(Basis::real set). ito_sde_integral_witness M F X A T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c))"
      by (intro exI[of _ "\<lambda>_. P"] exI[of _ "\<lambda>_. J"]) simp
  qed
  then show ?thesis unfolding ito_strong_solution_md_on_single ito_strong_solution_on_def by simp
qed

lemma ito_strong_solution_md_real:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  shows "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_. A) \<xi> b (\<lambda>_. \<sigma>) Y \<longleftrightarrow>
    ito_strong_solution M F X A \<xi> b \<sigma> Y"
  unfolding ito_strong_solution_md_def ito_strong_solution_def ito_strong_solution_md_on_real ..

subsection \<open>Agreement of vector solutions while the coefficients agree\<close>

context brownian_picard_md
begin

text \<open>The stopped difference of a solution of the globally Lipschitz equation and a
  solution of an equation whose coefficients agree with it before @{term \<tau>} vanishes, as
  long as both stay bounded.  Each coordinate is handled by
  @{thm [source] lsde_stopped_coordinate_equation}; the Gronwall step is in the vector
  S2 space with @{thm [source] brownian_md_energy_estimate}.\<close>

lemma md_stopped_difference_zero:
  fixes \<rho> \<tau> :: "'a \<Rightarrow> ennreal" and a :: real and b' \<sigma>' :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes Y: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
    and Z: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b' (\<lambda>_. \<sigma>') Z"
    and \<rho>: "ito_stopping_time M F \<rho>" and \<rho>\<tau>: "\<forall>w\<in>space M. \<rho> w \<le> \<tau> w"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow>
      b' s (Z s w) = b s (Z s w) \<and> \<sigma>' s (Z s w) = \<sigma> s (Z s w)"
    and a: "0 \<le> a"
    and act: "AE w in M. \<forall>s\<in>{0<..T}. ennreal s \<le> \<rho> w \<longrightarrow> norm (Y s w) \<le> a \<and> norm (Z s w) \<le> a"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y (ito_stop \<rho> t w) w = Z (ito_stop \<rho> t w) w"
proof -
  let ?C = "lsde_cut \<rho>"
  let ?S = "\<lambda>t w. Y (ito_stop \<rho> t w) w - Z (ito_stop \<rho> t w) w"
  let ?k = "2 * (K * (1 + a))"
  note T0 = horizon_nonnegative
  obtain P J where adY: "adapted_on {0..T} F Y borel" and cY: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and Ydr: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and PJ: "\<forall>c\<in>Basis. ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
    using Y unfolding ito_strong_solution_md_on_single by blast
  obtain Q' I where adZ: "adapted_on {0..T} F Z borel" and cZ: "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
    and Zdr: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b' s (Z s w))"
    and QI: "\<forall>c\<in>Basis. ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma>' s x \<bullet> c) Z (Q' c) (I c)"
    and Zeq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' s (Z s w)) + (\<Sum>c\<in>Basis. I c t w *\<^sub>R c)"
    using Z unfolding ito_strong_solution_md_on_single by blast
  have actY: "AE w in M. \<forall>s\<in>{0<..T}. ennreal s \<le> \<rho> w \<longrightarrow> norm (Y s w) \<le> a"
    and actZ: "AE w in M. \<forall>s\<in>{0<..T}. ennreal s \<le> \<rho> w \<longrightarrow> norm (Z s w) \<le> a"
    using act by (eventually_elim, blast)+
  have diff_bound: "\<And>x y d :: real. \<bar>x\<bar> \<le> d \<Longrightarrow> \<bar>y\<bar> \<le> d \<Longrightarrow> \<bar>x - y\<bar> \<le> 2 * d"
    by (metis abs_triangle_ineq4 add_mono mult_2 order_trans)
  define Good where "Good c B E Q V \<longleftrightarrow> predictable_process M F 0 B \<and> (AE w in M. \<forall>s\<in>{0..T}. B s w = b s (Y s w) \<bullet> c) \<and>
      predictable_process M F 0 E \<and> (AE w in M. \<forall>s\<in>{0..T}. E s w = b s (Z s w) \<bullet> c) \<and>
      predictable_process M F 0 Q \<and> (AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Z s w) \<bullet> c) \<and>
      adapted F V borel \<and> (AE w in M. continuous_on {0..} (\<lambda>t. V t w)) \<and>
      (\<forall>t\<in>{0..T}. V t \<in> energy.ito_integral_at (case_prod (\<lambda>s w. ?C (P c) s w - ?C Q s w)) t) \<and>
      (AE w in M. \<forall>s\<in>{0..T}. \<bar>?C B s w - ?C E s w\<bar> \<le> ?k) \<and>
      (AE w in M. \<forall>s\<in>{0..T}. \<bar>?C (P c) s w - ?C Q s w\<bar> \<le> ?k) \<and>
      (AE w in M. \<forall>t\<in>{0..T}. ?S t w \<bullet> c = (LINT s:{0<..t}|lborel. ?C B s w - ?C E s w) + V t w)"
    for c B E Q V
  have coord: "\<exists>B E Q V. Good c B E Q V" if c: "c \<in> Basis" for c
  proof -
    have Pw: "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
      using PJ c by blast
    have Qw: "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma>' s x \<bullet> c) Z (Q' c) (I c)"
      using QI c by blast
    note Pc = energy.ito_sde_integral_witnessD[OF Pw] and Qc = energy.ito_sde_integral_witnessD[OF Qw]
    have Pp: "predictable_process M F 0 (P c)" and Q'p: "predictable_process M F 0 (Q' c)"
      using Pw Qw unfolding ito_sde_integral_witness_def by blast+
    obtain LJ where LJ: "local_ito_integral_rep M F X (\<lambda>t _. t) (ito_horizon_cut T (P c)) LJ"
      "AE w in M. \<forall>t\<in>{0..T}. LJ t w = J c t w"
      by (rule energy.ito_sde_integral_witness_local[OF Pw])
    obtain LI where LI: "local_ito_integral_rep M F X (\<lambda>t _. t) (ito_horizon_cut T (Q' c)) LI"
      "AE w in M. \<forall>t\<in>{0..T}. LI t w = I c t w"
      by (rule energy.ito_sde_integral_witness_local[OF Qw])
    obtain B where B: "predictable_process M F 0 B"
      "AE w in M. \<forall>t\<in>{0..T}. B t w = (if t \<in> {0..T} then b t (Y t w) \<bullet> c else 0)"
      by (rule ito_predictable_coefficient_on_vec[OF T0 adY cY coordinate_joint_borel(1)[OF c]]) auto
    obtain E where E: "predictable_process M F 0 E"
      "AE w in M. \<forall>t\<in>{0..T}. E t w = (if t \<in> {0..T} then b t (Z t w) \<bullet> c else 0)"
      by (rule ito_predictable_coefficient_on_vec[OF T0 adZ cZ coordinate_joint_borel(1)[OF c]]) auto
    obtain Q where Q: "predictable_process M F 0 Q"
      "AE w in M. \<forall>t\<in>{0..T}. Q t w = (if t \<in> {0..T} then \<sigma> t (Z t w) \<bullet> c else 0)"
      by (rule ito_predictable_coefficient_on_vec[OF T0 adZ cZ coordinate_joint_borel(2)[OF c]]) auto
    have B2: "AE w in M. \<forall>s\<in>{0..T}. B s w = b s (Y s w) \<bullet> c" using B(2) by eventually_elim auto
    have E2: "AE w in M. \<forall>s\<in>{0..T}. E s w = b s (Z s w) \<bullet> c" using E(2) by eventually_elim auto
    have Q2: "AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Z s w) \<bullet> c" using Q(2) by eventually_elim auto
    have yint: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w) \<bullet> c)"
      using Ydr by eventually_elim (rule set_integrable_inner_left_md)
    have zint: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b' s (Z s w) \<bullet> c)"
      using Zdr by eventually_elim (rule set_integrable_inner_left_md)
    have yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w \<bullet> c = \<xi> w \<bullet> c + (LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) + LJ t w"
      using Yeq Ydr LJ(2)
    proof eventually_elim
      fix w assume e: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + (\<Sum>c\<in>Basis. J c t w *\<^sub>R c)"
        and i: "set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))" and l: "\<forall>t\<in>{0..T}. LJ t w = J c t w"
      show "\<forall>t\<in>{0..T}. Y t w \<bullet> c = \<xi> w \<bullet> c + (LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) + LJ t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have it: "set_integrable lborel {0<..t} (\<lambda>s. b s (Y s w))"
          by (rule set_integrable_subset[OF i]) (use t in auto)
        show "Y t w \<bullet> c = \<xi> w \<bullet> c + (LINT s:{0<..t}|lborel. b s (Y s w) \<bullet> c) + LJ t w"
          using bspec[OF e t] bspec[OF l t]
          by (simp add: inner_add_left set_integral_inner_Basis[OF it] inner_sum_Basis_coordinate[OF c])
      qed
    qed
    have zeq: "AE w in M. \<forall>t\<in>{0..T}. Z t w \<bullet> c = \<xi> w \<bullet> c + (LINT s:{0<..t}|lborel. b' s (Z s w) \<bullet> c) + LI t w"
      using Zeq Zdr LI(2)
    proof eventually_elim
      fix w assume e: "\<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b' s (Z s w)) + (\<Sum>c\<in>Basis. I c t w *\<^sub>R c)"
        and i: "set_integrable lborel {0<..T} (\<lambda>s. b' s (Z s w))" and l: "\<forall>t\<in>{0..T}. LI t w = I c t w"
      show "\<forall>t\<in>{0..T}. Z t w \<bullet> c = \<xi> w \<bullet> c + (LINT s:{0<..t}|lborel. b' s (Z s w) \<bullet> c) + LI t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        have it: "set_integrable lborel {0<..t} (\<lambda>s. b' s (Z s w))"
          by (rule set_integrable_subset[OF i]) (use t in auto)
        show "Z t w \<bullet> c = \<xi> w \<bullet> c + (LINT s:{0<..t}|lborel. b' s (Z s w) \<bullet> c) + LI t w"
          using bspec[OF e t] bspec[OF l t]
          by (simp add: inner_add_left set_integral_inner_Basis[OF it] inner_sum_Basis_coordinate[OF c])
      qed
    qed
    have Eag: "AE w in M. \<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow> E s w = b' s (Z s w) \<bullet> c"
      using E2 agree by eventually_elim auto
    have Qag: "AE w in M. \<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow> Q' c s w = Q s w"
      using Qc(1) Q2 agree by eventually_elim auto
    have gb: "\<forall>s\<in>{0..T}. \<forall>x. \<bar>b s x \<bullet> c\<bar> \<le> K * (1 + norm x)" using coordinate_growth(1)[OF _ c] by blast
    have gs: "\<forall>s\<in>{0..T}. \<forall>x. \<bar>\<sigma> s x \<bullet> c\<bar> \<le> K * (1 + norm x)" using coordinate_growth(2)[OF _ c] by blast
    note K0 = constants_nonnegative(2)
    have bB: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C B s w\<bar> \<le> K * (1 + a)"
      by (rule lsde_cut_bound[where c="\<lambda>s x. b s x \<bullet> c", OF actY B2 gb a K0])
    have bE: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C E s w\<bar> \<le> K * (1 + a)"
      by (rule lsde_cut_bound[where c="\<lambda>s x. b s x \<bullet> c", OF actZ E2 gb a K0])
    have bP: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C (P c) s w\<bar> \<le> K * (1 + a)"
      by (rule lsde_cut_bound[where c="\<lambda>s x. \<sigma> s x \<bullet> c", OF actY Pc(1) gs a K0])
    have bQ: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C Q s w\<bar> \<le> K * (1 + a)"
      by (rule lsde_cut_bound[where c="\<lambda>s x. \<sigma> s x \<bullet> c", OF actZ Q2 gs a K0])
    obtain V where V: "adapted F V borel" "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> energy.ito_integral_at (case_prod (\<lambda>s w. ?C (P c) s w - ?C Q s w)) t"
      "AE w in M. \<forall>t\<in>{0..T}. Y (ito_stop \<rho> t w) w \<bullet> c - Z (ito_stop \<rho> t w) w \<bullet> c =
        (LINT s:{0<..t}|lborel. ?C B s w - ?C E s w) + V t w"
      by (rule lsde_stopped_coordinate_equation[where y="\<lambda>t w. Y t w \<bullet> c" and z="\<lambda>t w. Z t w \<bullet> c",
            OF \<rho> \<rho>\<tau> yint yeq Pp LJ(1) zint zeq Q'p LI(1) B(1) B2 E(1) Eag Q(1) Qag bB bE bP bQ]) blast
    have dB: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C B s w - ?C E s w\<bar> \<le> ?k"
      using bB bE by eventually_elim (use diff_bound in blast)
    have dP: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?C (P c) s w - ?C Q s w\<bar> \<le> ?k"
      using bP bQ by eventually_elim (use diff_bound in blast)
    have eq: "AE w in M. \<forall>t\<in>{0..T}. ?S t w \<bullet> c = (LINT s:{0<..t}|lborel. ?C B s w - ?C E s w) + V t w"
      using V(4) by eventually_elim (simp add: inner_diff_left)
    show ?thesis unfolding Good_def
      by (intro exI[of _ B] exI[of _ E] exI[of _ Q] exI[of _ V] conjI B(1) B2 E(1) E2 Q(1) Q2 V(1,2) dB dP eq ballI V(3))
  qed
  have "\<forall>c\<in>Basis. \<exists>p. Good c (fst p) (fst (snd p)) (fst (snd (snd p))) (snd (snd (snd p)))"
  proof
    fix c :: 'v assume c: "c \<in> Basis"
    from coord[OF c] obtain B E Q V where "Good c B E Q V" by blast
    then show "\<exists>p. Good c (fst p) (fst (snd p)) (fst (snd (snd p))) (snd (snd (snd p)))"
      by (intro exI[of _ "(B, E, Q, V)"]) simp
  qed
  then obtain f where f: "\<And>c. c \<in> Basis \<Longrightarrow>
      Good c (fst (f c)) (fst (snd (f c))) (fst (snd (snd (f c)))) (snd (snd (snd (f c))))"
    by (metis bchoice)
  define B where "B c = fst (f c)" for c
  define E where "E c = fst (snd (f c))" for c
  define Q where "Q c = fst (snd (snd (f c)))" for c
  define V where "V c = snd (snd (snd (f c)))" for c
  have G: "Good c (B c) (E c) (Q c) (V c)" if "c \<in> Basis" for c
    using f[OF that] by (simp add: B_def E_def Q_def V_def)
  have B: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (B c)" "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. B c s w = b s (Y s w) \<bullet> c"
    and E: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (E c)" "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. E c s w = b s (Z s w) \<bullet> c"
    and Q: "\<And>c. c \<in> Basis \<Longrightarrow> predictable_process M F 0 (Q c)" "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. Q c s w = \<sigma> s (Z s w) \<bullet> c"
    and V: "\<And>c. c \<in> Basis \<Longrightarrow> adapted F (V c) borel" "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. V c t w)"
      "\<And>c t. c \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> V c t \<in> energy.ito_integral_at (case_prod (\<lambda>s w. ?C (P c) s w - ?C (Q c) s w)) t"
    and dB: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. \<bar>?C (B c) s w - ?C (E c) s w\<bar> \<le> ?k"
    and dP: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. \<bar>?C (P c) s w - ?C (Q c) s w\<bar> \<le> ?k"
    and eq: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. ?S t w \<bullet> c =
      (LINT s:{0<..t}|lborel. ?C (B c) s w - ?C (E c) s w) + V c t w"
    using G unfolding Good_def by blast+
  have Pw: "ito_sde_integral_witness M F X (\<lambda>t _. t) T (\<lambda>s x. \<sigma> s x \<bullet> c) Y (P c) (J c)"
    if c: "c \<in> Basis" for c
    using PJ c by blast
  have Pp: "predictable_process M F 0 (P c)" if c: "c \<in> Basis" for c
    using Pw[OF c] unfolding ito_sde_integral_witness_def by blast
  have P2: "AE w in M. \<forall>s\<in>{0..T}. P c s w = \<sigma> s (Y s w) \<bullet> c" if c: "c \<in> Basis" for c
    by (rule energy.ito_sde_integral_witnessD(1)[OF Pw[OF c]])
  define H where "H c = (\<lambda>s w. ?C (B c) s w - ?C (E c) s w)" for c
  define N where "N c = (\<lambda>s w. ?C (P c) s w - ?C (Q c) s w)" for c
  define D where "D c = ito_drift_prefix T (H c)" for c
  define R where "R t w = (\<Sum>c\<in>Basis. (D c t w + V c t w) *\<^sub>R c)" for t w
  have Hp: "predictable_process M F 0 (H c)" if c: "c \<in> Basis" for c
    unfolding H_def by (rule predictable_process.diff_predictable[OF lsde_cut_predictable[OF \<rho> B(1)[OF c]]
      lsde_cut_predictable[OF \<rho> E(1)[OF c]]])
  have Np: "predictable_process M F 0 (N c)" if c: "c \<in> Basis" for c
    unfolding N_def by (rule predictable_process.diff_predictable[OF lsde_cut_predictable[OF \<rho> Pp[OF c]]
      lsde_cut_predictable[OF \<rho> Q(1)[OF c]]])
  have Hb: "AE w in M. \<forall>s\<in>{0..T}. \<bar>H c s w\<bar> \<le> ?k" if c: "c \<in> Basis" for c
    unfolding H_def by (rule dB[OF c])
  have Nb: "AE w in M. \<forall>s\<in>{0..T}. \<bar>N c s w\<bar> \<le> ?k" if c: "c \<in> Basis" for c
    unfolding N_def by (rule dP[OF c])
  have HL: "case_prod (H c) \<in> ito_L2_space energy.bracket_energy" if c: "c \<in> Basis" for c
    by (rule lsde_const_sq(2)[OF Hp[OF c] Hb[OF c]])
  have NL: "case_prod (N c) \<in> ito_L2_space energy.bracket_energy" if c: "c \<in> Basis" for c
    by (rule lsde_const_sq(2)[OF Np[OF c] Nb[OF c]])
  have Vi: "V c t \<in> energy.ito_integral_at (case_prod (N c)) t" if c: "c \<in> Basis" and t: "t \<in> {0..T}" for c t
    unfolding N_def by (rule V(3)[OF c t])
  have D2: "D c \<in> ito_S2_space T" if c: "c \<in> Basis" for c
    unfolding D_def by (rule brownian_predictable_drift_moment(1)[OF Hp[OF c] HL[OF c] Hb[OF c]])
  have v_S2: "V c \<in> ito_S2_space u"
    and v_moment: "ito_S2_moment M u (V c) \<le>
      4 * (\<integral>z. (case_prod (N c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    if c: "c \<in> Basis" and u: "u \<in> {0..T}" for c u
  proof -
    have vc: "AE w in M. continuous_on {0..T} (\<lambda>t. V c t w)"
      using V(2)[OF c] by eventually_elim (auto intro: continuous_on_subset)
    let ?O = "\<lambda>(_::real) (_::'a). 0::real"
    have oa: "adapted F ?O borel" by (simp add: adapted_def adapted_on_def)
    have oc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?O t w)" by simp
    have oz: "?O s \<in> energy.ito_integral_at 0 s" if "s \<in> {0..T}" for s
    proof -
      interpret s: ito_horizon M F X "\<lambda>t _. t" s by unfold_locales (use that in auto)
      show ?thesis unfolding s.ito_terminal_integral_zero by (simp add: zero_fun_def[symmetric] ito_L2_class_def)
    qed
    note bound = energy.ito_integral_process_S2_diff_prefix[OF NL[OF c] spaceN_contains_zero V(1)[OF c] oa vc oc
      Vi[OF c] oz u]
    show "V c \<in> ito_S2_space u" using bound(1) by simp
    show "ito_S2_moment M u (V c) \<le> 4 * (\<integral>z. (case_prod (N c) z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
      using bound(2) by (simp add: ito_S2_moment_def)
  qed
  have T: "T \<in> {0..T}" using T0 by simp
  have Rc: "R t w \<bullet> c = D c t w + V c t w" if c: "c \<in> Basis" for c t w
    unfolding R_def by (rule inner_sum_Basis_coordinate[OF c])
  have R2: "R \<in> picard_S2v_space"
  proof (rule ito_S2v_spaceI)
    fix c :: 'v assume c: "c \<in> Basis"
    have "(\<lambda>t w. D c t w + V c t w) \<in> ito_S2_space T" by (rule ito_S2_add[OF T0 D2[OF c] v_S2[OF c T]])
    then show "(\<lambda>t w. R t w \<bullet> c) \<in> ito_S2_space T" by (simp add: Rc[OF c])
  qed
  have agreeR: "AE w in M. \<forall>t\<in>{0..T}. R t w = ?S t w"
  proof -
    have "AE w in M. \<forall>c\<in>Basis. \<forall>t\<in>{0..T}. ?S t w \<bullet> c = (LINT s:{0<..t}|lborel. H c s w) + V c t w"
      by (rule AE_finite_allI[OF finite_Basis]) (unfold H_def, rule eq)
    then show ?thesis
    proof eventually_elim
      fix w assume e: "\<forall>c\<in>Basis. \<forall>t\<in>{0..T}. ?S t w \<bullet> c = (LINT s:{0<..t}|lborel. H c s w) + V c t w"
      show "\<forall>t\<in>{0..T}. R t w = ?S t w"
      proof
        fix t assume t: "t \<in> {0..T}"
        show "R t w = ?S t w"
        proof (rule euclidean_eqI)
          fix c :: 'v assume c: "c \<in> Basis"
          show "R t w \<bullet> c = ?S t w \<bullet> c"
            using bspec[OF bspec[OF e c] t] t unfolding Rc[OF c] D_def ito_drift_prefix_def
            by (simp add: min.absorb1)
        qed
      qed
    qed
  qed
  have lipbd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (?C (U c) t w - ?C (G c) t w)^2) \<le> (L * norm (R t w))^2"
    if U: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. U c s w = g s (Y s w) \<bullet> c"
      and G: "\<And>c. c \<in> Basis \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. G c s w = g s (Z s w) \<bullet> c"
      and lip: "\<And>s x y. s \<in> {0..T} \<Longrightarrow> norm (g s x - g s y) \<le> L * norm (x - y)"
    for U G :: "'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and g :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  proof -
    have ug: "AE w in M. \<forall>c\<in>Basis. \<forall>s\<in>{0..T}. U c s w = g s (Y s w) \<bullet> c \<and> G c s w = g s (Z s w) \<bullet> c"
    proof (rule AE_finite_allI[OF finite_Basis])
      fix c :: 'v assume c: "c \<in> Basis"
      show "AE w in M. \<forall>s\<in>{0..T}. U c s w = g s (Y s w) \<bullet> c \<and> G c s w = g s (Z s w) \<bullet> c"
        using U[OF c] G[OF c] by eventually_elim blast
    qed
    show ?thesis using AE_space ug agreeR
    proof eventually_elim
      fix w assume w: "w \<in> space M"
        and ug: "\<forall>c\<in>Basis. \<forall>s\<in>{0..T}. U c s w = g s (Y s w) \<bullet> c \<and> G c s w = g s (Z s w) \<bullet> c"
        and r: "\<forall>t\<in>{0..T}. R t w = ?S t w"
      show "\<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (?C (U c) t w - ?C (G c) t w)^2) \<le> (L * norm (R t w))^2"
      proof
        fix s assume s: "s \<in> {0..T}"
        show "(\<Sum>c\<in>Basis. (?C (U c) s w - ?C (G c) s w)^2) \<le> (L * norm (R s w))^2"
        proof (cases "s \<in> {0<..T} \<and> ennreal s \<le> \<rho> w")
          case True
          have stop: "ito_stop \<rho> s w = s" by (rule ito_stop_unreached) (use s True in auto)
          have yz: "R s w = Y s w - Z s w" using bspec[OF r s] stop by simp
          have "(\<Sum>c\<in>Basis. (?C (U c) s w - ?C (G c) s w)^2) = (norm (g s (Y s w) - g s (Z s w)))^2"
            unfolding norm_sq_Basis lsde_cut_apply[OF w] using True ug s
            by (intro sum.cong refl) (auto simp: inner_diff_left)
          also have "\<dots> \<le> (L * norm (R s w))^2"
            unfolding yz by (rule power_mono[OF lip[OF s] norm_ge_zero])
          finally show ?thesis .
        next
          case False
          show ?thesis unfolding lsde_cut_apply[OF w] if_not_P[OF False] by simp
        qed
      qed
    qed
  qed
  have Hbd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (H c t w)^2) \<le> (L * norm (R t w))^2"
    unfolding H_def by (rule lipbd[OF B(2) E(2) state_lipschitz(1)])
  have Nbd: "AE w in M. \<forall>t\<in>{0..T}. (\<Sum>c\<in>Basis. (N c t w)^2) \<le> (L * norm (R t w))^2"
    unfolding N_def by (rule lipbd[OF P2 Q(2) state_lipschitz(2)])
  let ?m = "\<lambda>u. ito_S2v_moment M u R"
  have step: "?m u \<le> 2 * L^2 * (T + 4) * (LINT s:{0..u}|lborel. ?m s)" if u: "u \<in> {0..T}" for u
  proof -
    have u0: "0 \<le> u" and uT: "u \<le> T" using u by auto
    interpret u: brownian_horizon W F u
      by (rule brownian_horizon.intro[OF brownian_horizon.axioms(1)[OF brownian_horizon_axioms]])
        (rule brownian_horizon_axioms.intro[OF u0])
    let ?BE = "ito_horizon.bracket_energy M F (\<lambda>t _. t) u"
    let ?I = "LINT s:{0..u}|lborel. ?m s"
    have he12: "case_prod (H c) \<in> ito_L2_space ?BE" "AE w in M. \<forall>t\<in>{0..u}. \<bar>H c t w\<bar> \<le> L * ito_S2v_sup u R w"
      if c: "c \<in> Basis" for c
      using brownian_md_energy_estimate(1,2)[where H=H, OF R2 u _ Hbd c] Hp by blast+
    have he3: "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>?BE) \<le> L^2 * ?I"
      using brownian_md_energy_estimate(3)[where H=H, OF R2 u _ Hbd] Hp by blast
    have ne3: "(\<Sum>c\<in>Basis. \<integral>z. (case_prod (N c) z)^2 \<partial>?BE) \<le> L^2 * ?I"
      using brownian_md_energy_estimate(3)[where H=N, OF R2 u _ Nbd] Np by blast
    have nn: "0 \<le> ?I"
      unfolding set_lebesgue_integral_def
      by (rule Bochner_Integration.integral_nonneg) (simp add: indicator_def)
    have each: "ito_S2_moment M u (\<lambda>t w. R t w \<bullet> c) \<le>
        2 * (u * (\<integral>z. (case_prod (H c) z)^2 \<partial>?BE) + 4 * (\<integral>z. (case_prod (N c) z)^2 \<partial>?BE))"
      if c: "c \<in> Basis" for c
    proof -
      let ?Du = "ito_drift_prefix u (H c)"
      note d = u.brownian_predictable_drift_moment[OF Hp[OF c] he12(1)[OF c] he12(2)[OF c]]
      have drift_agree: "D c t w = ?Du t w" if "t \<in> {0..u}" for t w
        using that uT unfolding D_def ito_drift_prefix_def by (simp add: min.absorb1)
      have sum_bound: "AE w in M. \<forall>t\<in>{0..u}. \<bar>R t w \<bullet> c\<bar> \<le> ito_S2_sup u ?Du w + ito_S2_sup u (V c) w"
        using ito_S2_spaceD(2)[OF d(1)] ito_S2_spaceD(2)[OF v_S2[OF c u]]
      proof eventually_elim
        fix w assume dc: "continuous_on {0..u} (\<lambda>t. ?Du t w)" and vc: "continuous_on {0..u} (\<lambda>t. V c t w)"
        show "\<forall>t\<in>{0..u}. \<bar>R t w \<bullet> c\<bar> \<le> ito_S2_sup u ?Du w + ito_S2_sup u (V c) w"
        proof
          fix t assume t: "t \<in> {0..u}"
          show "\<bar>R t w \<bullet> c\<bar> \<le> ito_S2_sup u ?Du w + ito_S2_sup u (V c) w"
            unfolding Rc[OF c] drift_agree[OF t]
            by (rule order_trans[OF abs_triangle_ineq add_mono[OF
              ito_S2_value_le[where Y="?Du" and w=w, OF u0 dc t] ito_S2_value_le[where Y="V c" and w=w, OF u0 vc t]]])
        qed
      qed
      have r2: "(\<lambda>t w. R t w \<bullet> c) \<in> ito_S2_space u"
        by (rule ito_S2v_spaceD[OF ito_S2v_space_prefix[OF u R2] c])
      have bd: "AE w in M. (ito_S2_sup u (\<lambda>t w. R t w \<bullet> c) w)^2 \<le>
          2 * ((ito_S2_sup u ?Du w)^2 + (ito_S2_sup u (V c) w)^2)"
        using sum_bound
      proof eventually_elim
        fix w assume le: "\<forall>t\<in>{0..u}. \<bar>R t w \<bullet> c\<bar> \<le> ito_S2_sup u ?Du w + ito_S2_sup u (V c) w"
        let ?d = "ito_S2_sup u ?Du w"
        let ?v = "ito_S2_sup u (V c) w"
        have "ito_S2_sup u (\<lambda>t w. R t w \<bullet> c) w \<le> ?d + ?v"
          by (intro ito_S2_sup_le[OF u0] add_nonneg_nonneg ito_S2_sup_nonneg bspec[OF le])
        then have "(ito_S2_sup u (\<lambda>t w. R t w \<bullet> c) w)^2 \<le> (?d + ?v)^2" by (rule power_mono[OF _ ito_S2_sup_nonneg])
        also have "\<dots> \<le> 2 * (?d^2 + ?v^2)"
          using zero_le_power2[of "?d - ?v"] by (simp add: power2_eq_square algebra_simps; linarith)
        finally show "(ito_S2_sup u (\<lambda>t w. R t w \<bullet> c) w)^2 \<le> 2 * (?d^2 + ?v^2)" .
      qed
      have iR: "integrable M (\<lambda>w. (ito_S2_sup u (\<lambda>t w. R t w \<bullet> c) w)^2)"
        and iD: "integrable M (\<lambda>w. (ito_S2_sup u ?Du w)^2)"
        and iV: "integrable M (\<lambda>w. (ito_S2_sup u (V c) w)^2)"
        using ito_S2_spaceD(3)[OF r2] ito_S2_spaceD(3)[OF d(1)] ito_S2_spaceD(3)[OF v_S2[OF c u]]
        by (simp_all add: ito_L2_space_iff)
      have "ito_S2_moment M u (\<lambda>t w. R t w \<bullet> c) \<le>
          (\<integral>w. 2 * ((ito_S2_sup u ?Du w)^2 + (ito_S2_sup u (V c) w)^2) \<partial>M)"
        unfolding ito_S2_moment_def by (rule integral_mono_AE[OF iR _ bd]) (use iD iV in simp)
      also have "\<dots> = 2 * (ito_S2_moment M u ?Du + ito_S2_moment M u (V c))"
        unfolding ito_S2_moment_def
        by (simp only: Bochner_Integration.integral_mult_right_zero Bochner_Integration.integral_add[OF iD iV])
      also have "\<dots> \<le> 2 * (u * (\<integral>z. (case_prod (H c) z)^2 \<partial>?BE) + 4 * (\<integral>z. (case_prod (N c) z)^2 \<partial>?BE))"
        by (intro mult_left_mono add_mono d(2) v_moment[OF c u]) simp
      finally show ?thesis .
    qed
    have "?m u \<le> (\<Sum>c\<in>Basis. 2 * (u * (\<integral>z. (case_prod (H c) z)^2 \<partial>?BE) + 4 * (\<integral>z. (case_prod (N c) z)^2 \<partial>?BE)))"
      unfolding ito_S2v_moment_def by (rule sum_mono[OF each])
    also have "\<dots> = (\<Sum>c\<in>Basis. 2 * u * (\<integral>z. (case_prod (H c) z)^2 \<partial>?BE)) +
        (\<Sum>c\<in>Basis. 8 * (\<integral>z. (case_prod (N c) z)^2 \<partial>?BE))"
      by (simp add: sum.distrib[symmetric] algebra_simps)
    also have "\<dots> = 2 * u * (\<Sum>c\<in>Basis. \<integral>z. (case_prod (H c) z)^2 \<partial>?BE) +
        8 * (\<Sum>c\<in>Basis. \<integral>z. (case_prod (N c) z)^2 \<partial>?BE)"
      by (simp only: sum_distrib_left)
    also have "\<dots> \<le> 2 * u * (L^2 * ?I) + 8 * (L^2 * ?I)"
      by (intro add_mono mult_left_mono he3 ne3) (use u0 in auto)
    also have "\<dots> = 2 * L^2 * (u + 4) * ?I" by (simp add: algebra_simps)
    also have "\<dots> \<le> 2 * L^2 * (T + 4) * ?I"
      by (intro mult_right_mono[OF _ nn] mult_left_mono) (use uT in auto)
    finally show ?thesis .
  qed
  have C0: "0 \<le> 2 * L^2 * (T + 4)" using T0 by (intro mult_nonneg_nonneg) auto
  have "?m T \<le> 0"
  proof (rule ito_volterra_zero[where f="?m", OF C0 _ _ step T])
    show "set_integrable lborel {0..u} ?m" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_integrable[OF R2 that])
    show "?m u \<le> ?m T" if "u \<in> {0..T}" for u
      by (rule ito_S2v_moment_mono[OF R2 that T]) (use that in simp)
  qed
  then have mz: "?m T = 0" using ito_S2v_moment_nonneg[of M T R] by linarith
  have Z2: "(\<lambda>_ _. 0::'v) \<in> picard_S2v_space"
    by (rule ito_S2v_spaceI) simp
  have "AE w in M. \<forall>t\<in>{0..T}. R t w = 0"
    by (rule ito_S2v_moment_zero_iff[OF T0 R2 Z2]) (use mz in simp)
  then show ?thesis using agreeR by eventually_elim auto
qed

lemma brownian_md_solution_agree_until:
  fixes \<tau> :: "'a \<Rightarrow> ennreal" and b' \<sigma>' :: "real \<Rightarrow> 'v \<Rightarrow> 'v"
  assumes Y: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b (\<lambda>_. \<sigma>) Y"
    and Z: "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) T \<xi> b' (\<lambda>_. \<sigma>') Z"
    and \<tau>: "ito_stopping_time M F \<tau>"
    and agree: "AE w in M. \<forall>s\<in>{0..T}. ennreal s < \<tau> w \<longrightarrow>
      b' s (Z s w) = b s (Z s w) \<and> \<sigma>' s (Z s w) = \<sigma> s (Z s w)"
  shows "AE w in M. \<forall>t\<in>{0..T}. ennreal t \<le> \<tau> w \<longrightarrow> Y t w = Z t w"
proof -
  let ?\<rho> = "\<lambda>n w. min (\<tau> w) (lsde_pair_stop Y Z n w)"
  have adY: "adapted_on {0..T} F Y borel" and cY: "AE w in M. continuous_on {0..T} (\<lambda>u. Y u w)"
    using Y unfolding ito_strong_solution_md_on_single by blast+
  have adZ: "adapted_on {0..T} F Z borel" and cZ: "AE w in M. continuous_on {0..T} (\<lambda>u. Z u w)"
    using Z unfolding ito_strong_solution_md_on_single by blast+
  have stopY: "\<And>n. ito_stopping_time M F (lsde_pair_stop Y Z n)"
    using lsde_pair_stop_stopping[OF adY adZ] by blast
  have \<rho>: "\<And>n. ito_stopping_time M F (?\<rho> n)"
    by (rule ito_stopping_time_min[OF \<tau> stopY])
  have active: "AE w in M. \<forall>n. \<forall>s\<in>{0<..T}. ennreal s \<le> ?\<rho> n w \<longrightarrow>
      norm (Y s w) \<le> real (Suc n) \<and> norm (Z s w) \<le> real (Suc n)"
    using lsde_pair_stop_active[OF cY cZ] by eventually_elim (auto simp: min_le_iff_disj)
  have stopped: "AE w in M. \<forall>t\<in>{0..T}. Y (ito_stop (?\<rho> n) t w) w = Z (ito_stop (?\<rho> n) t w) w"
    for n :: nat
  proof (rule md_stopped_difference_zero[OF Y Z \<rho>[of n] _ agree, where a="real (Suc n)"])
    show "AE w in M. \<forall>s\<in>{0<..T}. ennreal s \<le> ?\<rho> n w \<longrightarrow>
        norm (Y s w) \<le> real (Suc n) \<and> norm (Z s w) \<le> real (Suc n)"
      using active by eventually_elim blast
  qed simp_all
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..T}. Y (ito_stop (?\<rho> n) t w) w = Z (ito_stop (?\<rho> n) t w) w"
    unfolding AE_all_countable by (rule allI stopped)+
  with lsde_pair_stop_covers[OF cY cZ] show ?thesis
  proof eventually_elim
    fix w assume stopped: "\<forall>n::nat. \<forall>t\<in>{0..T}. Y (ito_stop (?\<rho> n) t w) w = Z (ito_stop (?\<rho> n) t w) w"
      and covers: "\<exists>N. \<forall>n\<ge>N. ennreal T < lsde_pair_stop Y Z n w"
    then obtain N where N: "ennreal T < lsde_pair_stop Y Z N w" by blast
    show "\<forall>t\<in>{0..T}. ennreal t \<le> \<tau> w \<longrightarrow> Y t w = Z t w"
    proof (intro ballI impI)
      fix t assume t: "t \<in> {0..T}" and le: "ennreal t \<le> \<tau> w"
      have "ennreal t \<le> lsde_pair_stop Y Z N w"
        using t N by (meson atLeastAtMost_iff dual_order.trans ennreal_leI less_imp_le)
      then have "ito_stop (?\<rho> N) t w = t"
        using t le by (intro ito_stop_unreached) auto
      then show "Y t w = Z t w" using stopped[rule_format, OF t] t by (metis atLeastAtMost_iff)
    qed
  qed
qed

end

context relative_brownian_motion
begin

lemma brownian_picard_md_lipschitz:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes \<xi>: "\<xi> \<in> borel_measurable (F 0)" "integrable M (\<lambda>w. (norm (\<xi> w))^2)" and T: "0 \<le> T"
    and b: "L-lipschitz_on UNIV b" and s: "L-lipschitz_on UNIV \<sigma>"
  shows "brownian_picard_md W F T \<xi> (\<lambda>_. b) (\<lambda>_. \<sigma>) L (max L (max (norm (b 0)) (norm (\<sigma> 0))))"
proof -
  let ?K = "max L (max (norm (b 0)) (norm (\<sigma> 0)))"
  have L: "0 \<le> L" using b by (rule lipschitz_on_nonneg)
  have lip: "norm (f x - f y) \<le> L * norm (x - y)" if "L-lipschitz_on UNIV f" for f :: "'v \<Rightarrow> 'v" and x y
    using lipschitz_onD[OF that, of x y] by (simp add: dist_norm)
  have growth: "norm (f x) \<le> ?K * (1 + norm x)" if f: "L-lipschitz_on UNIV f" "norm (f 0) \<le> ?K"
    for f :: "'v \<Rightarrow> 'v" and x
  proof -
    have "norm (f x) \<le> norm (f 0) + L * norm x"
      using lip[OF f(1), of x 0] norm_triangle_ineq2[of "f x" "f 0"] by simp
    also have "\<dots> \<le> ?K + ?K * norm x"
      by (intro add_mono f(2) mult_right_mono) simp_all
    finally show ?thesis by (simp add: algebra_simps)
  qed
  show ?thesis
    by (rule brownian_picard_md_on_nonnegative[OF T \<xi> L])
      (use L lip[OF b] lip[OF s] growth[OF b] growth[OF s] in auto)
qed

text \<open>A globally Lipschitz vector solution and a solution of an SDE whose coefficients agree
  with it on an open set @{term U} coincide up to the exit time of the second solution from
  @{term U}.  The second pair of coefficients needs no regularity at all.\<close>

lemma brownian_md_lipschitz_agree_until_exit:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> b' \<sigma>' :: "'v \<Rightarrow> 'v"
  assumes \<xi>: "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and b: "L-lipschitz_on UNIV b" and s: "L-lipschitz_on UNIV \<sigma>"
    and Y: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b) (\<lambda>_ _. \<sigma>) Y"
    and Z: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
    and Zc: "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. Z t w)"
    and U: "open U" "\<And>x. x \<in> U \<Longrightarrow> b' x = b x \<and> \<sigma>' x = \<sigma> x"
  shows "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Z U w \<longrightarrow> Y t w = Z t w"
proof -
  have \<xi>F: "\<xi> \<in> borel_measurable (F 0)"
    using ito_strong_solution_mdD[OF Y order_refl] unfolding ito_strong_solution_md_on_single by blast
  have \<tau>: "ito_stopping_time M F (ito_exit_time Z U)"
    by (rule ito_exit_time_stopping_time[OF ito_strong_solution_md_adapted[OF Z] Zc U(1)])
  have n: "AE w in M. \<forall>t\<in>{0..real n}. ennreal t \<le> ito_exit_time Z U w \<longrightarrow> Y t w = Z t w"
    for n :: nat
  proof -
    interpret P: brownian_picard_md W F "real n" \<xi> "\<lambda>_. b" "\<lambda>_. \<sigma>" L "max L (max (norm (b 0)) (norm (\<sigma> 0)))"
      by (rule brownian_picard_md_lipschitz[OF \<xi>F \<xi> _ b s]) simp
    show ?thesis
    proof (rule P.brownian_md_solution_agree_until[OF _ _ \<tau>])
      show "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> (\<lambda>_. b) (\<lambda>_ _. \<sigma>) Y"
        by (rule ito_strong_solution_mdD[OF Y]) simp
      show "ito_strong_solution_md_on M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) (real n) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
        by (rule ito_strong_solution_mdD[OF Z]) simp
      show "AE w in M. \<forall>s\<in>{0..real n}. ennreal s < ito_exit_time Z U w \<longrightarrow>
          b' (Z s w) = b (Z s w) \<and> \<sigma>' (Z s w) = \<sigma> (Z s w)"
        by (intro AE_I2 ballI impI U(2) ito_exit_time_before) auto
    qed
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. ennreal t \<le> ito_exit_time Z U w \<longrightarrow> Y t w = Z t w"
    unfolding AE_all_countable by (intro allI n)
  then show ?thesis
  proof eventually_elim
    case (elim w)
    show ?case
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t" "ennreal t \<le> ito_exit_time Z U w"
      obtain n :: nat where "t \<le> real n" using real_arch_simple by blast
      with elim t show "Y t w = Z t w" by auto
    qed
  qed
qed

end

text \<open>Square-integrable initial values for the vector equation, continuous versions on the
  augmented filtration, and their initial values.\<close>

lemma ito_strong_solution_md_on_initial:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes Y: "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Y"
  shows "AE w in M. Y 0 w = \<xi> w"
proof -
  obtain P J where h: "\<forall>i. ito_horizon M F (X i) (A i) T"
    and wit: "\<forall>i c. c \<in> Basis \<longrightarrow> ito_sde_integral_witness M F (X i) (A i) T (\<lambda>s x. \<sigma> i s x \<bullet> c) Y (P i c) (J i c)"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) +
      (\<Sum>c\<in>Basis. (\<Sum>i\<in>UNIV. J i c t w) *\<^sub>R c)"
    using Y unfolding ito_strong_solution_md_on_def by blast
  have T: "0 \<le> T" using h ito_horizon.horizon_nonnegative by blast
  have J0: "J i c 0 w = 0" if "c \<in> Basis" for i c w
    using wit that unfolding ito_sde_integral_witness_def by (simp add: zero_fun_def)
  show ?thesis using eq
    by eventually_elim (drule bspec[of _ _ 0], use T in simp, simp add: J0 set_lebesgue_integral_def)
qed

lemma ito_strong_solution_md_AE_cong:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and Y Z :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes Y: "ito_strong_solution_md M F X A \<xi> b \<sigma> Y" and Z: "adapted F Z borel"
    and eq: "AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
  shows "ito_strong_solution_md M F X A \<xi> b \<sigma> Z"
  unfolding ito_strong_solution_md_def
proof (intro allI impI)
  fix T :: real assume T: "0 \<le> T"
  show "ito_strong_solution_md_on M F X A T \<xi> b \<sigma> Z"
    by (rule ito_strong_solution_md_on_cong[OF ito_strong_solution_mdD[OF Y T]])
      (use Z eq in \<open>auto simp: adapted_def adapted_on_def elim: AE_mp\<close>)
qed

context relative_brownian_motion
begin

lemma brownian_md_lipschitz_solution_continuous:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and b: "L-lipschitz_on UNIV b" and s: "L-lipschitz_on UNIV \<sigma>"
  obtains Y where "ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b) (\<lambda>_ _. \<sigma>) Y"
    "adapted (ito_augment M F) Y borel" "\<And>w. continuous_on {0..} (\<lambda>t. Y t w)" "\<And>w. Y 0 w = \<xi> w"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F"
    by (rule relative_brownian_motion_ito_augment)
  have pic: "brownian_picard_md W (ito_augment M F) (real n) \<xi> (\<lambda>_. b) (\<lambda>_. \<sigma>) L
      (max L (max (norm (b 0)) (norm (\<sigma> 0))))" for n :: nat
    by (rule A.brownian_picard_md_lipschitz[OF \<xi> _ b s]) simp
  obtain Y0 where sol: "ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b) (\<lambda>_ _. \<sigma>) Y0"
    by (rule A.brownian_strong_solution_md_exists[OF pic]) blast
  have ad: "adapted (ito_augment M F) Y0 borel" by (rule ito_strong_solution_md_adapted[OF sol])
  have init: "AE w in M. Y0 0 w = \<xi> w"
    by (rule ito_strong_solution_md_on_initial[OF ito_strong_solution_mdD[OF sol order_refl]])
  have C: "adapted (ito_augment M F) (\<lambda>t w. \<xi> w) borel"
    unfolding adapted_def adapted_on_def
    by (auto intro: A.measurable_F_mono[OF _ \<xi>(1)])
  obtain Y where Y: "adapted (ito_augment M F) Y borel" "AE w in M. \<forall>t. Y t w = Y0 t w"
    "\<And>w. ((continuous_on {0..} (\<lambda>t. Y0 t w) \<and> Y0 0 w = \<xi> w) \<and> (\<forall>t. Y t w = Y0 t w)) \<or>
      (\<forall>t. Y t w = \<xi> w)"
    using ito_augment_modification[OF ad C,
        of "\<lambda>w. continuous_on {0..} (\<lambda>t. Y0 t w) \<and> Y0 0 w = \<xi> w"]
      AE_conjI[OF ito_strong_solution_md_continuous[OF sol] init] by blast
  show thesis
  proof (rule that[OF _ Y(1)])
    show "ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b) (\<lambda>_ _. \<sigma>) Y"
      by (rule ito_strong_solution_md_AE_cong[OF sol Y(1)]) (use Y(2) in \<open>auto elim: AE_mp\<close>)
    fix w
    from Y(3)[of w] show "continuous_on {0..} (\<lambda>t. Y t w)" by auto
    from Y(3)[of w] show "Y 0 w = \<xi> w" by auto
  qed
qed

end

subsection \<open>Coordinatewise cut-off of locally Lipschitz vector fields\<close>

lemma ito_lsde_extend_md:
  fixes f :: "'v::metric_space \<Rightarrow> 'w::euclidean_space"
  assumes f: "L-lipschitz_on C f"
  shows "(real DIM('w) * L)-lipschitz_on UNIV (\<lambda>x. \<Sum>c\<in>Basis. ito_lsde_extend C L (\<lambda>y. f y \<bullet> c) x *\<^sub>R c)"
    and "x \<in> C \<Longrightarrow> (\<Sum>c\<in>Basis. ito_lsde_extend C L (\<lambda>y. f y \<bullet> c) x *\<^sub>R c) = f x"
proof -
  have L: "0 \<le> L" using f by (rule lipschitz_on_nonneg)
  have fc: "L-lipschitz_on C (\<lambda>y. f y \<bullet> c)" if c: "c \<in> Basis" for c :: 'w
  proof (rule lipschitz_onI[OF _ L])
    fix x y assume "x \<in> C" "y \<in> C"
    have "dist (f x \<bullet> c) (f y \<bullet> c) = \<bar>(f x - f y) \<bullet> c\<bar>" by (simp add: dist_real_def inner_diff_left)
    also have "\<dots> \<le> norm (f x - f y)" by (rule Basis_le_norm[OF c])
    also have "\<dots> \<le> L * dist x y" using lipschitz_onD[OF f \<open>x \<in> C\<close> \<open>y \<in> C\<close>] by (simp add: dist_norm)
    finally show "dist (f x \<bullet> c) (f y \<bullet> c) \<le> L * dist x y" .
  qed
  let ?g = "\<lambda>c. ito_lsde_extend C L (\<lambda>y. f y \<bullet> c)"
  show "(real DIM('w) * L)-lipschitz_on UNIV (\<lambda>x. \<Sum>c\<in>Basis. ?g c x *\<^sub>R c)"
  proof (rule lipschitz_onI)
    show "0 \<le> real DIM('w) * L" using L by simp
    fix x y :: 'v
    have "dist (\<Sum>c\<in>Basis. ?g c x *\<^sub>R c) (\<Sum>c\<in>Basis. ?g c y *\<^sub>R c) = norm (\<Sum>c\<in>Basis. (?g c x - ?g c y) *\<^sub>R c)"
      by (simp add: dist_norm sum_subtractf scaleR_diff_left)
    also have "\<dots> \<le> (\<Sum>c\<in>Basis. norm ((?g c x - ?g c y) *\<^sub>R c))" by (rule norm_sum)
    also have "\<dots> \<le> (\<Sum>c\<in>(Basis::'w set). L * dist x y)"
    proof (rule sum_mono)
      fix c :: 'w assume c: "c \<in> Basis"
      have "norm ((?g c x - ?g c y) *\<^sub>R c) = dist (?g c x) (?g c y)" using c by (simp add: dist_real_def)
      also have "\<dots> \<le> L * dist x y" by (rule lipschitz_onD[OF ito_lsde_extend_lipschitz[OF fc[OF c]]]) simp_all
      finally show "norm ((?g c x - ?g c y) *\<^sub>R c) \<le> L * dist x y" .
    qed
    also have "\<dots> = real DIM('w) * L * dist x y" by simp
    finally show "dist (\<Sum>c\<in>Basis. ?g c x *\<^sub>R c) (\<Sum>c\<in>Basis. ?g c y *\<^sub>R c) \<le> real DIM('w) * L * dist x y" .
  qed
  assume x: "x \<in> C"
  have "(\<Sum>c\<in>Basis. ?g c x *\<^sub>R c) = (\<Sum>c\<in>Basis. (f x \<bullet> c) *\<^sub>R c)"
    by (intro sum.cong refl) (simp add: ito_lsde_extend_eq[OF fc x])
  then show "(\<Sum>c\<in>Basis. ?g c x *\<^sub>R c) = f x" by (simp add: euclidean_representation)
qed

definition ito_lsde_cutoff_md ::
  "'v::metric_space set \<Rightarrow> ('v \<Rightarrow> 'b::metric_space) \<Rightarrow> ('v \<Rightarrow> 'c::metric_space) \<Rightarrow>
    ('v \<Rightarrow> 'w::euclidean_space) \<Rightarrow> 'v \<Rightarrow> 'w" where
  "ito_lsde_cutoff_md C b \<sigma> f x = (\<Sum>c\<in>Basis. ito_lsde_cutoff C b \<sigma> (\<lambda>y. f y \<bullet> c) x *\<^sub>R c)"

lemma ito_lsde_cutoff_md:
  fixes b :: "'v::metric_space \<Rightarrow> 'w::euclidean_space" and \<sigma> :: "'v \<Rightarrow> 'u::euclidean_space"
  assumes c: "ito_lsde_coeffs G b \<sigma>" and C: "compact C" "C \<subseteq> G"
  defines "L \<equiv> ito_lsde_cutoff_const C b \<sigma>"
  shows "(real DIM('w) * L)-lipschitz_on UNIV (ito_lsde_cutoff_md C b \<sigma> b)"
    and "(real DIM('u) * L)-lipschitz_on UNIV (ito_lsde_cutoff_md C b \<sigma> \<sigma>)"
    and "\<And>x. x \<in> C \<Longrightarrow> ito_lsde_cutoff_md C b \<sigma> b x = b x"
    and "\<And>x. x \<in> C \<Longrightarrow> ito_lsde_cutoff_md C b \<sigma> \<sigma> x = \<sigma> x"
proof -
  have "\<exists>L. L-lipschitz_on C b \<and> L-lipschitz_on C \<sigma>"
    using c C unfolding ito_lsde_coeffs_def by blast
  then have L: "L-lipschitz_on C b" "L-lipschitz_on C \<sigma>"
    unfolding L_def ito_lsde_cutoff_const_def by (metis (mono_tags, lifting) someI_ex)+
  have e: "ito_lsde_cutoff_md C b \<sigma> f = (\<lambda>x. \<Sum>c\<in>Basis. ito_lsde_extend C L (\<lambda>y. f y \<bullet> c) x *\<^sub>R c)" for f :: "'v \<Rightarrow> 'z::euclidean_space"
    unfolding ito_lsde_cutoff_md_def ito_lsde_cutoff_def L_def by simp
  show "(real DIM('w) * L)-lipschitz_on UNIV (ito_lsde_cutoff_md C b \<sigma> b)"
    "(real DIM('u) * L)-lipschitz_on UNIV (ito_lsde_cutoff_md C b \<sigma> \<sigma>)"
    unfolding e by (intro ito_lsde_extend_md(1) L)+
  show "ito_lsde_cutoff_md C b \<sigma> b x = b x" "ito_lsde_cutoff_md C b \<sigma> \<sigma> x = \<sigma> x" if "x \<in> C" for x
    unfolding e by (intro ito_lsde_extend_md(2) L that)+
qed

definition ito_lsde_bn_md :: "'v::euclidean_space set \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> 'v" where
  "ito_lsde_bn_md G b \<sigma> n = ito_lsde_cutoff_md (closure (ito_lsde_exhaust G n)) b \<sigma> b"

definition ito_lsde_sn_md :: "'v::euclidean_space set \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> 'v" where
  "ito_lsde_sn_md G b \<sigma> n = ito_lsde_cutoff_md (closure (ito_lsde_exhaust G n)) b \<sigma> \<sigma>"

lemma ito_lsde_bn_md_lipschitz:
  assumes "open G" "ito_lsde_coeffs G b \<sigma>"
  obtains L where "L-lipschitz_on UNIV (ito_lsde_bn_md G b \<sigma> n)" "L-lipschitz_on UNIV (ito_lsde_sn_md G b \<sigma> n)"
proof -
  have "compact (closure (ito_lsde_exhaust G n))" "closure (ito_lsde_exhaust G n) \<subseteq> G"
    using ito_lsde_exhaust_closure_subset[OF assms(1)] by blast+
  note h = ito_lsde_cutoff_md(1,2)[OF assms(2) this]
  show thesis
    by (rule that[of "real DIM('a) * ito_lsde_cutoff_const (closure (ito_lsde_exhaust G n)) b \<sigma>"])
      (use h in \<open>simp_all add: ito_lsde_bn_md_def ito_lsde_sn_md_def\<close>)
qed

lemma ito_lsde_bn_md_eq:
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "x \<in> closure (ito_lsde_exhaust G n)"
  shows "ito_lsde_bn_md G b \<sigma> n x = b x" "ito_lsde_sn_md G b \<sigma> n x = \<sigma> x"
proof -
  have "compact (closure (ito_lsde_exhaust G n))" "closure (ito_lsde_exhaust G n) \<subseteq> G"
    using ito_lsde_exhaust_closure_subset[OF assms(1)] by blast+
  from ito_lsde_cutoff_md(3,4)[OF assms(2) this assms(3)]
  show "ito_lsde_bn_md G b \<sigma> n x = b x" "ito_lsde_sn_md G b \<sigma> n x = \<sigma> x"
    unfolding ito_lsde_bn_md_def ito_lsde_sn_md_def by simp_all
qed

subsection \<open>The local-Lipschitz vector solution\<close>

text \<open>The vector analogue of @{const ito_lsde_solution}, for a finite family of drivers
  @{term "X i"}: a solution up to its lifetime, characterised through the strong solutions
  of every globally Lipschitz equation whose coefficients agree with @{term b} and all
  @{term "\<sigma> i"} on a relatively compact open @{term U} with closure in @{term G}.\<close>

definition ito_lsde_solution_md ::
  "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'v::euclidean_space set \<Rightarrow>
    ('a \<Rightarrow> 'v) \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> ('i \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_solution_md M F X G \<xi> b \<sigma> Y \<zeta> \<longleftrightarrow>
    (\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> (\<forall>i. L-lipschitz_on UNIV (\<sigma>' i)) \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> i x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M F X (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))) \<and>
    (\<forall>w\<in>space M. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)) \<and>
    (AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)) \<and>
    (AE w in M. \<zeta> w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time Y U w < \<zeta> w))"

lemma unit_fun_eq_md: "(f :: unit \<Rightarrow> 'b) = (\<lambda>_. f ())"
  by (rule ext) (metis (full_types) old.unit.exhaust)

context relative_brownian_motion
begin

lemma ito_lsde_solution_md_agree:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> b' \<sigma>' :: "'v \<Rightarrow> 'v"
  assumes sol: "ito_lsde_solution_md M F (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    and \<xi>: "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and U: "U \<in> ito_lsde_inner G"
    and lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
    and agree: "\<And>x. x \<in> U \<Longrightarrow> b' x = b x \<and> \<sigma>' x = \<sigma> x"
    and Z: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
  shows "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w"
proof -
  have "\<exists>Z. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. (\<lambda>_::unit. \<sigma>') i) Z \<and>
      (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
  proof -
    have "\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> (\<forall>i::unit. L-lipschitz_on UNIV (\<sigma>' i)) \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
      using sol unfolding ito_lsde_solution_md_def by blast
    from this[rule_format, OF U lip(1), of "\<lambda>_. \<sigma>'"] show ?thesis using lip(2) agree by blast
  qed
  then obtain Z' where Z': "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z'"
    and eq: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z' t w"
    by blast
  have \<xi>F: "\<xi> \<in> borel_measurable (F 0)"
    using ito_strong_solution_mdD[OF Z order_refl] unfolding ito_strong_solution_md_on_single by blast
  have "AE w in M. \<forall>t\<ge>0. Z' t w = Z t w"
    by (rule brownian_strong_solution_md_unique[OF brownian_picard_md_lipschitz[OF \<xi>F \<xi> _ lip] Z' Z]) simp
  with eq show ?thesis by eventually_elim auto
qed

lemma ito_lsde_initial_L2_md:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space"
  assumes \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" and K: "compact K" "\<And>w. \<xi> w \<in> K"
  shows "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have \<xi>M: "\<xi> \<in> borel_measurable M" by (rule measurable_from_subalg[OF A.subalgebra_F \<xi>])
  obtain C where C: "\<And>x. x \<in> K \<Longrightarrow> norm x \<le> C" using compact_imp_bounded[OF K(1)] unfolding bounded_iff by blast
  show ?thesis
  proof (rule proc_source.integrable_const_bound[where X = W and B = "C\<^sup>2"])
    show "AE w in M. norm ((norm (\<xi> w))\<^sup>2) \<le> C\<^sup>2"
    proof (intro AE_I2)
      fix w assume "w \<in> space M"
      have "norm (\<xi> w) \<le> C" using C[OF K(2)] by simp
      then have "(norm (\<xi> w))\<^sup>2 \<le> C\<^sup>2" by (rule power_mono) simp
      then show "norm ((norm (\<xi> w))\<^sup>2) \<le> C\<^sup>2" by simp
    qed
    show "(\<lambda>w. (norm (\<xi> w))\<^sup>2) \<in> borel_measurable M" using \<xi>M by simp
  qed
qed

lemma ito_lsde_seq_md:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    and K: "compact K" "\<And>w. \<xi> w \<in> K"
  obtains Yn where
    "\<And>n. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. ito_lsde_bn_md G b \<sigma> n) (\<lambda>_ _. ito_lsde_sn_md G b \<sigma> n) (Yn n)"
    "\<And>n. adapted (ito_augment M F) (Yn n) borel"
    "\<And>n w. continuous_on {0..} (\<lambda>t. Yn n t w)" "\<And>n w. Yn n 0 w = \<xi> w"
proof -
  have L2: "integrable M (\<lambda>w. (norm (\<xi> w))^2)" by (rule ito_lsde_initial_L2_md[OF \<xi> K])
  have "\<exists>Y. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. ito_lsde_bn_md G b \<sigma> n) (\<lambda>_ _. ito_lsde_sn_md G b \<sigma> n) Y \<and>
      adapted (ito_augment M F) Y borel \<and> (\<forall>w. continuous_on {0..} (\<lambda>t. Y t w)) \<and> (\<forall>w. Y 0 w = \<xi> w)" for n
  proof -
    obtain L where L: "L-lipschitz_on UNIV (ito_lsde_bn_md G b \<sigma> n)" "L-lipschitz_on UNIV (ito_lsde_sn_md G b \<sigma> n)"
      by (rule ito_lsde_bn_md_lipschitz[OF G coeffs])
    show ?thesis
      by (rule brownian_md_lipschitz_solution_continuous[OF \<xi> L2 L]) blast
  qed
  then obtain Yn where "\<forall>n. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. ito_lsde_bn_md G b \<sigma> n) (\<lambda>_ _. ito_lsde_sn_md G b \<sigma> n) (Yn n) \<and>
      adapted (ito_augment M F) (Yn n) borel \<and> (\<forall>w. continuous_on {0..} (\<lambda>t. Yn n t w)) \<and> (\<forall>w. Yn n 0 w = \<xi> w)"
    by metis
  then show thesis by (intro that) blast+
qed

text \<open>The cut-off coefficients @{term "bh n"}, @{term "sh n"} are any globally Lipschitz
  coefficients that agree with @{term b}, @{term \<sigma>} on the @{term n}-th exhaustion set; the
  canonical choice is @{const ito_lsde_bn_md}, @{const ito_lsde_sn_md}.\<close>

lemma ito_lsde_seq_consistent_md:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes L2: "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and lip: "\<And>n. \<exists>L. L-lipschitz_on UNIV (bh n) \<and> L-lipschitz_on UNIV (sh n)"
    and agree: "\<And>n x. x \<in> ito_lsde_exhaust G n \<Longrightarrow> bh n x = b x \<and> sh n x = \<sigma> x"
    and sol: "\<And>n. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. bh n) (\<lambda>_ _. sh n) (Yn n)"
    and cont: "\<And>n w. continuous_on {0..} (\<lambda>t. Yn n t w)"
  shows "AE w in M. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow>
    Yn m t w = Yn n t w"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have nm: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow> Yn m t w = Yn n t w"
    if "n \<le> m" for n m
  proof -
    obtain L where L: "L-lipschitz_on UNIV (bh m)" "L-lipschitz_on UNIV (sh m)"
      using lip[of m] by blast
    have sub: "ito_lsde_exhaust G n \<subseteq> ito_lsde_exhaust G m"
      by (intro ito_lsde_exhaust_mono that)
    show ?thesis unfolding ito_lsde_tau_def
    proof (rule A.brownian_md_lipschitz_agree_until_exit[OF L2 L sol[of m] sol[of n]])
      show "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. Yn n t w)" by (simp add: cont)
      show "open (ito_lsde_exhaust G n)" by (rule open_ito_lsde_exhaust)
      fix x assume x: "x \<in> ito_lsde_exhaust G n"
      have x2: "x \<in> ito_lsde_exhaust G m" by (rule subsetD[OF sub x])
      show "bh n x = bh m x \<and> sh n x = sh m x"
        using agree[OF x] agree[OF x2] by simp
    qed
  qed
  have all: "\<forall>n. \<forall>m. AE w in M. n \<le> m \<longrightarrow> (\<forall>t\<ge>0. ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow> Yn m t w = Yn n t w)"
  proof (intro allI)
    fix n m :: nat
    show "AE w in M. n \<le> m \<longrightarrow> (\<forall>t\<ge>0. ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow> Yn m t w = Yn n t w)"
    proof (cases "n \<le> m")
      case True then show ?thesis using nm[OF True] by (auto elim: eventually_mono)
    next
      case False then show ?thesis by simp
    qed
  qed
  have "AE w in M. \<forall>n m. n \<le> m \<longrightarrow> (\<forall>t\<ge>0. ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow> Yn m t w = Yn n t w)"
    using all by (simp only: AE_all_countable[symmetric])
  then show ?thesis by eventually_elim blast
qed

lemma ito_lsde_local_agree_md:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> b' \<sigma>' :: "'v \<Rightarrow> 'v"
  assumes G: "open G"
    and agreeh: "\<And>n x. x \<in> ito_lsde_exhaust G n \<Longrightarrow> bh n x = b x \<and> sh n x = \<sigma> x"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" and K: "compact K" "\<And>w. \<xi> w \<in> K"
    and sol: "\<And>n. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. bh n) (\<lambda>_ _. sh n) (Yn n)"
    and cont: "\<And>n w. continuous_on {0..} (\<lambda>t. Yn n t w)"
    and null: "N \<in> null_sets M" and KG: "K \<subseteq> G"
    and path: "\<forall>w\<in>space M - N. ito_lsde_path G \<xi> K Yn w"
    and hY: "Y = (\<lambda>t w. if w \<in> space M - N then ito_lsde_glue Yn (ito_lsde_tau G Yn) \<xi> t w else \<xi> w)"
    and U: "U \<in> ito_lsde_inner G" and lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
    and agree: "\<And>x. x \<in> U \<Longrightarrow> b' x = b x \<and> \<sigma>' x = \<sigma> x"
  shows "\<exists>Z. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z \<and>
    (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have L2: "integrable M (\<lambda>w. (norm (\<xi> w))^2)" by (rule ito_lsde_initial_L2_md[OF \<xi> K])
  obtain Z where Z: "ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>') Z"
    "\<And>w. continuous_on {0..} (\<lambda>t. Z t w)"
    by (rule brownian_md_lipschitz_solution_continuous[OF \<xi> L2 lip]) blast
  from U have U1: "open U" "compact (closure U)" "closure U \<subseteq> G" unfolding ito_lsde_inner_def by auto
  obtain n where n: "closure U \<subseteq> ito_lsde_exhaust G n"
    by (rule ito_lsde_compact_subset_exhaust[OF G U1(2,3)])
  have ag: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (Yn n) U w \<longrightarrow> Z t w = Yn n t w"
  proof (rule A.brownian_md_lipschitz_agree_until_exit[OF L2 lip Z(1) sol[of n]])
    show "\<And>w. w \<in> space M \<Longrightarrow> continuous_on {0..} (\<lambda>t. Yn n t w)" by (simp add: cont)
    show "open U" by (rule U1(1))
    fix x assume x: "x \<in> U"
    have x1: "x \<in> ito_lsde_exhaust G n"
      using x n closure_subset[of U] by blast
    show "bh n x = b' x \<and> sh n x = \<sigma>' x"
      using agreeh[OF x1] agree[OF x] by simp
  qed
  have "AE w in M. w \<in> space M - N" using AE_not_in[OF null] AE_space by eventually_elim auto
  then have "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w"
    using ag
  proof eventually_elim
    case (elim w)
    interpret P: ito_lsde_path G \<xi> K Yn w by (rule bspec[OF path elim(1)])
    show ?case
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t" "ennreal t \<le> ito_exit_time Y U w"
      have Un: "U \<subseteq> ito_lsde_exhaust G n" using n closure_subset by blast
      have le: "ito_exit_time (Yn n) U w \<le> P.\<tau> n w"
        unfolding P.tau_def' by (rule ito_exit_time_mono[OF Un])
      have yg: "Y t' w = P.Yg t' w" for t' using elim(1) by (simp add: hY)
      have "ito_exit_time Y U w = ito_exit_time (Yn n) U w"
      proof -
        have "ito_exit_time Y U w = ito_exit_time P.Yg U w" by (rule ito_exit_time_cong) (simp add: yg)
        also have "\<dots> = ito_exit_time (Yn n) U w"
          by (rule ito_exit_time_agree[where R = "P.\<tau> n w"])
            (simp_all add: cont[of n] U1(1) le P.glue_eq)
        finally show ?thesis .
      qed
      then have tle: "ennreal t \<le> ito_exit_time (Yn n) U w" using t(2) by simp
      have "ennreal t \<le> P.\<tau> n w" using tle le by (rule order_trans)
      then have "Y t w = Yn n t w" using yg P.glue_eq[OF t(1)] by simp
      then show "Y t w = Z t w" using elim(2) t(1) tle by simp
    qed
  qed
  then show ?thesis using Z(1) by blast
qed

text \<open>Existence of the local-Lipschitz vector solution, glued from the solutions of the
  coordinatewise cut-off equations (@{const ito_lsde_bn_md}, @{const ito_lsde_sn_md}).  The
  pathwise gluing (@{thm [source] ito_lsde_glued_props}) and its measurability
  (@{thm [source] ito_lsde_glued_measurable}) are shared with the scalar case.\<close>

theorem ito_lsde_exists_md_of_seq:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes G: "open G"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    and K: "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
    and liph: "\<And>n. \<exists>L. L-lipschitz_on UNIV (bh n) \<and> L-lipschitz_on UNIV (sh n)"
    and agreeh: "\<And>n x. x \<in> ito_lsde_exhaust G n \<Longrightarrow> bh n x = b x \<and> sh n x = \<sigma> x"
    and sol: "\<And>n. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. bh n) (\<lambda>_ _. sh n) (Yn n)"
    and ad: "\<And>n. adapted (ito_augment M F) (Yn n) borel"
    and cont: "\<And>n w. continuous_on {0..} (\<lambda>t. Yn n t w)" and init: "\<And>n w. Yn n 0 w = \<xi> w"
  obtains N Y \<zeta> where "N \<in> null_sets M"
    "Y = (\<lambda>t w. if w \<in> space M - N then ito_lsde_glue Yn (ito_lsde_tau G Yn) \<xi> t w else \<xi> w)"
    "\<zeta> = (\<lambda>w. if w \<in> space M - N then (\<Squnion>n. ito_lsde_tau G Yn n w) else \<infinity>)"
    "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    "ito_stopping_time M (ito_augment M F) \<zeta>"
    "progressive_process M (ito_augment M F) 0 Y"
    "\<And>w. Y 0 w = \<xi> w"
    "\<And>w. 0 < \<zeta> w"
    "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    "\<And>w t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> w \<Longrightarrow> Y t w \<in> G"
    "\<And>w t. 0 \<le> t \<Longrightarrow> Y t w \<in> closure G"
    "\<And>w t. \<zeta> w \<le> ennreal t \<Longrightarrow> Y t w = Y (enn2real (\<zeta> w)) w"
    "\<And>w l. \<zeta> w < \<infinity> \<Longrightarrow> ((\<lambda>t. Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> w))) \<Longrightarrow>
      Y (enn2real (\<zeta> w)) w = l \<and> l \<in> frontier G"
    "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"
proof -
  have L2: "integrable M (\<lambda>w. (norm (\<xi> w))^2)" by (rule ito_lsde_initial_L2_md[OF \<xi> K(1) K(3)])
  have cons: "AE w in M. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow>
      Yn m t w = Yn n t w"
    by (rule ito_lsde_seq_consistent_md[OF L2 liph agreeh sol cont])
  obtain N where N: "N \<in> null_sets M"
    "{w \<in> space M. \<not> (\<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G Yn n w \<longrightarrow>
      Yn m t w = Yn n t w)} \<subseteq> N"
    by (rule AE_E[OF cons]) blast
  define Y where "Y = (\<lambda>t w. if w \<in> space M - N then ito_lsde_glue Yn (ito_lsde_tau G Yn) \<xi> t w else \<xi> w)"
  define \<zeta> where "\<zeta> = (\<lambda>w. if w \<in> space M - N then (\<Squnion>n. ito_lsde_tau G Yn n w) else \<infinity>)"
  have path: "\<forall>w\<in>space M - N. ito_lsde_path G \<xi> K Yn w"
  proof
    fix w assume w: "w \<in> space M - N"
    show "ito_lsde_path G \<xi> K Yn w"
    proof (unfold_locales)
    show "open G" by (rule G)
    show "compact K" "K \<subseteq> G" "\<xi> w \<in> K" using K by auto
    show "\<And>n. continuous_on {0..} (\<lambda>t. Yn n t w)" by (rule cont)
    show "\<And>n. Yn n 0 w = \<xi> w" by (rule init)
    show "\<And>n m t. n \<le> m \<Longrightarrow> 0 \<le> t \<Longrightarrow> ennreal t \<le> ito_lsde_tau G Yn n w \<Longrightarrow> Yn m t w = Yn n t w"
      using w N(2) by blast
    qed
  qed
  note props = ito_lsde_glued_props[where B = "space M - N", OF G K(1) K(2) K(3) path Y_def \<zeta>_def]
  note meas = ito_lsde_glued_measurable[OF G ad cont \<xi> N(1)]
  show thesis
  proof (rule that[of N Y \<zeta>])
    show "N \<in> null_sets M" by (rule N(1))
    show "Y = (\<lambda>t w. if w \<in> space M - N then ito_lsde_glue Yn (ito_lsde_tau G Yn) \<xi> t w else \<xi> w)" by (rule Y_def)
    show "\<zeta> = (\<lambda>w. if w \<in> space M - N then (\<Squnion>n. ito_lsde_tau G Yn n w) else \<infinity>)" by (rule \<zeta>_def)
    show "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
      unfolding ito_lsde_solution_md_def
    proof (intro conjI ballI allI impI)
      fix U b' L and \<sigma>' :: "unit \<Rightarrow> 'v \<Rightarrow> 'v"
      assume U: "U \<in> ito_lsde_inner G" and lip: "L-lipschitz_on UNIV b'" "\<forall>i. L-lipschitz_on UNIV (\<sigma>' i)"
        and agree: "\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> x)"
      have e: "(\<lambda>i (_::real). \<sigma>' i) = (\<lambda>_ _. \<sigma>' ())" by (subst unit_fun_eq_md[of \<sigma>']) simp
      have "\<exists>Z. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. \<sigma>' ()) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
        by (rule ito_lsde_local_agree_md[OF G agreeh \<xi> K(1,3) sol cont N(1) K(2) path Y_def U lip(1)])
          (use lip(2) agree in blast)+
      then show "\<exists>Z. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
        by (simp only: e)
    next
      fix w assume "w \<in> space M"
      show "\<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)" by (rule props(9))
    next
      show "AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
        by (rule AE_I2) (rule props(3))
    next
      show "AE w in M. \<zeta> w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time Y U w < \<zeta> w)"
        by (rule AE_I2) (use props(8) in blast)
    qed
    show "ito_stopping_time M (ito_augment M F) \<zeta>" unfolding \<zeta>_def by (rule meas(1))
    show "progressive_process M (ito_augment M F) 0 Y" unfolding Y_def by (rule meas(2))
    show "Y 0 w = \<xi> w" for w by (rule props(1))
    show "0 < \<zeta> w" for w by (rule props(2))
    show "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)" for w by (rule props(3))
    show "Y t w \<in> G" if "0 \<le> t" "ennreal t < \<zeta> w" for w t by (rule props(4)[OF that])
    show "Y t w \<in> closure G" if "0 \<le> t" for w t by (rule props(5)[OF that])
    show "Y t w = Y (enn2real (\<zeta> w)) w" if "\<zeta> w \<le> ennreal t" for w t by (rule props(6)[OF that])
    show "Y (enn2real (\<zeta> w)) w = l \<and> l \<in> frontier G"
      if "\<zeta> w < \<infinity>" "((\<lambda>t. Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> w)))" for w l
      by (rule props(7)[OF that])
    show "ito_exit_time Y U w < \<zeta> w" if "\<zeta> w < \<infinity>" "U \<in> ito_lsde_inner G" for w U
      by (rule props(8)[OF that])
    show "\<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)" for w by (rule props(9))
  qed
qed

text \<open>Existence for the canonical cut-offs @{const ito_lsde_bn_md}, @{const ito_lsde_sn_md}.\<close>

theorem ito_lsde_exists_md:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    and K: "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  obtains Y \<zeta> where
    "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    "ito_stopping_time M (ito_augment M F) \<zeta>"
    "progressive_process M (ito_augment M F) 0 Y"
    "\<And>w. Y 0 w = \<xi> w"
    "\<And>w. 0 < \<zeta> w"
    "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    "\<And>w t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> w \<Longrightarrow> Y t w \<in> G"
    "\<And>w t. 0 \<le> t \<Longrightarrow> Y t w \<in> closure G"
    "\<And>w t. \<zeta> w \<le> ennreal t \<Longrightarrow> Y t w = Y (enn2real (\<zeta> w)) w"
    "\<And>w l. \<zeta> w < \<infinity> \<Longrightarrow> ((\<lambda>t. Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> w))) \<Longrightarrow>
      Y (enn2real (\<zeta> w)) w = l \<and> l \<in> frontier G"
    "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"
proof -
  obtain Yn where sol: "\<And>n. ito_strong_solution_md M (ito_augment M F) (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi>
      (\<lambda>_. ito_lsde_bn_md G b \<sigma> n) (\<lambda>_ _. ito_lsde_sn_md G b \<sigma> n) (Yn n)"
    and ad: "\<And>n. adapted (ito_augment M F) (Yn n) borel"
    and cont: "\<And>n w. continuous_on {0..} (\<lambda>t. Yn n t w)" and init: "\<And>n w. Yn n 0 w = \<xi> w"
    by (rule ito_lsde_seq_md[OF G coeffs \<xi> K(1) K(3)]) blast
  have lip: "\<exists>L. L-lipschitz_on UNIV (ito_lsde_bn_md G b \<sigma> n) \<and> L-lipschitz_on UNIV (ito_lsde_sn_md G b \<sigma> n)" for n
    using ito_lsde_bn_md_lipschitz[OF G coeffs] by metis
  have agree: "ito_lsde_bn_md G b \<sigma> n x = b x \<and> ito_lsde_sn_md G b \<sigma> n x = \<sigma> x"
    if "x \<in> ito_lsde_exhaust G n" for n x
    using ito_lsde_bn_md_eq[OF G coeffs subsetD[OF closure_subset that]] by simp
  show thesis
    by (rule ito_lsde_exists_md_of_seq[where bh = "ito_lsde_bn_md G b \<sigma>" and sh = "ito_lsde_sn_md G b \<sigma>",
          OF G \<xi> K lip agree sol ad cont init]) (simp, rule that, assumption+)
qed

theorem ito_lsde_unique_md:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>" and \<xi>: "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and Y: "ito_lsde_solution_md M F (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    and Y': "ito_lsde_solution_md M F (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y' \<zeta>'"
  shows "AE w in M. \<zeta> w = \<zeta>' w \<and> (\<forall>t\<ge>0. ennreal t < \<zeta> w \<longrightarrow> Y t w = Y' t w)"
proof -
  let ?U = "ito_lsde_exhaust G"
  have cY: "AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    and sY: "AE w in M. \<zeta> w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time Y U w < \<zeta> w)"
    and zY: "\<forall>w\<in>space M. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"
    using Y unfolding ito_lsde_solution_md_def by blast+
  have cY': "AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta>' w} (\<lambda>t. Y' t w)"
    and sY': "AE w in M. \<zeta>' w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time Y' U w < \<zeta>' w)"
    and zY': "\<forall>w\<in>space M. \<zeta>' w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y' U w)"
    using Y' unfolding ito_lsde_solution_md_def by blast+
  have main: "AE w in M. ito_exit_time Y (?U n) w = ito_exit_time Y' (?U n) w \<and>
      (\<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y (?U n) w \<longrightarrow> Y t w = Y' t w)" for n
  proof -
    have Un: "?U n \<in> ito_lsde_inner G" by (rule ito_lsde_exhaust_inner[OF G])
    then have C: "compact (closure (?U n))" "closure (?U n) \<subseteq> G" "open (?U n)"
      unfolding ito_lsde_inner_def by blast+
    let ?L = "real DIM('v) * ito_lsde_cutoff_const (closure (?U n)) b \<sigma>"
    note lip = ito_lsde_cutoff_md[OF coeffs C(1,2)]
    let ?b = "ito_lsde_cutoff_md (closure (?U n)) b \<sigma> b"
    let ?s = "ito_lsde_cutoff_md (closure (?U n)) b \<sigma> \<sigma>"
    have agr: "\<And>x. x \<in> ?U n \<Longrightarrow> ?b x = b x \<and> ?s x = \<sigma> x"
      using lip(3,4) closure_subset by blast
    have "\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> (\<forall>i::unit. L-lipschitz_on UNIV (\<sigma>' i)) \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
      using Y unfolding ito_lsde_solution_md_def by blast
    from this[rule_format, OF Un lip(1), of "\<lambda>_. ?s"]
    obtain Z where Z: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. ?b) (\<lambda>_ _. ?s) Z"
      and e1: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y (?U n) w \<longrightarrow> Y t w = Z t w"
      using lip(2) agr by auto
    have e2: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y' (?U n) w \<longrightarrow> Y' t w = Z t w"
      by (rule ito_lsde_solution_md_agree[OF Y' \<xi> Un lip(1,2) agr Z])
    show ?thesis using e1 e2 cY cY' sY sY'
    proof eventually_elim
      fix w assume e1: "\<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y (?U n) w \<longrightarrow> Y t w = Z t w"
        and e2: "\<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y' (?U n) w \<longrightarrow> Y' t w = Z t w"
        and c: "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
        and c': "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta>' w} (\<lambda>t. Y' t w)"
        and s: "\<zeta> w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time Y U w < \<zeta> w)"
        and s': "\<zeta>' w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time Y' U w < \<zeta>' w)"
      have le1: "ito_exit_time Y' (?U n) w \<le> ito_exit_time Y (?U n) w"
        by (rule ito_lsde_exit_le_aux[where Y=Y and Y'=Y' and Z=Z and w=w and \<zeta>="\<zeta> w", OF C(3)])
          (use e1 e2 c s Un in auto)
      have le2: "ito_exit_time Y (?U n) w \<le> ito_exit_time Y' (?U n) w"
        by (rule ito_lsde_exit_le_aux[where Y=Y' and Y'=Y and Z=Z and w=w and \<zeta>="\<zeta>' w", OF C(3)])
          (use e1 e2 c' s' Un in auto)
      have eq: "ito_exit_time Y (?U n) w = ito_exit_time Y' (?U n) w" using le1 le2 by simp
      show "ito_exit_time Y (?U n) w = ito_exit_time Y' (?U n) w \<and>
        (\<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y (?U n) w \<longrightarrow> Y t w = Y' t w)"
        using eq e1 e2 by auto
    qed
  qed
  have "AE w in M. \<forall>n. ito_exit_time Y (?U n) w = ito_exit_time Y' (?U n) w \<and>
      (\<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y (?U n) w \<longrightarrow> Y t w = Y' t w)"
    unfolding AE_all_countable by (rule allI main)+
  then show ?thesis using AE_space
  proof eventually_elim
    fix w assume w: "w \<in> space M"
      and all: "\<forall>n. ito_exit_time Y (?U n) w = ito_exit_time Y' (?U n) w \<and>
        (\<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y (?U n) w \<longrightarrow> Y t w = Y' t w)"
    have zeq: "\<zeta> w = \<zeta>' w"
      using zY[rule_format, OF w] zY'[rule_format, OF w] all
      unfolding ito_lsde_SUP_exhaust[OF G] by simp
    have "\<forall>t\<ge>0. ennreal t < \<zeta> w \<longrightarrow> Y t w = Y' t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t" and lt: "ennreal t < \<zeta> w"
      have "ennreal t < (\<Squnion>n. ito_exit_time Y (?U n) w)"
        using lt zY[rule_format, OF w] unfolding ito_lsde_SUP_exhaust[OF G] by simp
      then obtain n where "ennreal t < ito_exit_time Y (?U n) w" by (auto simp: less_SUP_iff)
      then show "Y t w = Y' t w" using all[rule_format, of n] t by auto
    qed
    with zeq show "\<zeta> w = \<zeta>' w \<and> (\<forall>t\<ge>0. ennreal t < \<zeta> w \<longrightarrow> Y t w = Y' t w)" by blast
  qed
qed

text \<open>Deterministic start.\<close>

corollary ito_lsde_exists_deterministic_md:
  fixes x0 :: "'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>" and x0: "x0 \<in> G"
  obtains Y \<zeta> where
    "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G (\<lambda>_. x0) b (\<lambda>_. \<sigma>) Y \<zeta>"
    "ito_stopping_time M (ito_augment M F) \<zeta>"
    "progressive_process M (ito_augment M F) 0 Y"
    "\<And>w. Y 0 w = x0"
    "\<And>w. 0 < \<zeta> w"
    "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)"
    "\<And>w t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> w \<Longrightarrow> Y t w \<in> G"
    "\<And>w t. 0 \<le> t \<Longrightarrow> Y t w \<in> closure G"
    "\<And>w t. \<zeta> w \<le> ennreal t \<Longrightarrow> Y t w = Y (enn2real (\<zeta> w)) w"
    "\<And>w l. \<zeta> w < \<infinity> \<Longrightarrow> ((\<lambda>t. Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> w))) \<Longrightarrow>
      Y (enn2real (\<zeta> w)) w = l \<and> l \<in> frontier G"
    "\<And>w U. \<zeta> w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time Y U w < \<zeta> w"
    "\<And>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w)"
proof -
  have m: "(\<lambda>_. x0) \<in> borel_measurable (ito_augment M F 0)" by simp
  show thesis
    apply (rule ito_lsde_exists_md[OF G coeffs m compact_sing[of x0]])
    using x0 apply simp
     apply simp
    apply (rule that)
               apply assumption+
    done
qed

end

subsection \<open>The scalar equation as an instance\<close>

lemma ito_lsde_solution_md_real:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> real" and \<xi> :: "'a \<Rightarrow> real" and b \<sigma> :: "real \<Rightarrow> real"
  shows "ito_lsde_solution_md M F (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta> \<longleftrightarrow>
    ito_lsde_solution M F X G \<xi> b \<sigma> Y \<zeta>"
proof -
  have e: "(\<lambda>i (_::real). \<sigma>' i) = (\<lambda>_ _. \<sigma>' ())" for \<sigma>' :: "unit \<Rightarrow> real \<Rightarrow> real"
    by (subst unit_fun_eq_md[of \<sigma>']) simp
  have sol: "ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>_ _. s) Z \<longleftrightarrow>
      ito_strong_solution M F X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. s) Z" for b' s :: "real \<Rightarrow> real" and Z
    by (rule ito_strong_solution_md_real)
  have "(\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> (\<forall>i::unit. L-lipschitz_on UNIV (\<sigma>' i)) \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))) \<longleftrightarrow>
    (\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> L-lipschitz_on UNIV \<sigma>' \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x) \<longrightarrow>
      (\<exists>Z. ito_strong_solution M F X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)))"
  proof (intro iffI ballI allI impI)
    fix U b' L and \<sigma>' :: "real \<Rightarrow> real"
    assume h: "\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> (\<forall>i::unit. L-lipschitz_on UNIV (\<sigma>' i)) \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> x)) \<longrightarrow>
      (\<exists>Z. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
      and U: "U \<in> ito_lsde_inner G" and l: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
      and a: "\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x"
    from h[rule_format, OF U l(1), of "\<lambda>_. \<sigma>'"] l(2) a
    show "\<exists>Z. ito_strong_solution M F X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
      by (simp add: sol)
  next
    fix U b' L and \<sigma>' :: "unit \<Rightarrow> real \<Rightarrow> real"
    assume h: "\<forall>U\<in>ito_lsde_inner G. \<forall>b' \<sigma>' L. L-lipschitz_on UNIV b' \<longrightarrow> L-lipschitz_on UNIV \<sigma>' \<longrightarrow>
      (\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x) \<longrightarrow>
      (\<exists>Z. ito_strong_solution M F X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w))"
      and U: "U \<in> ito_lsde_inner G" and l: "L-lipschitz_on UNIV b'" "\<forall>i. L-lipschitz_on UNIV (\<sigma>' i)"
      and a: "\<forall>x\<in>U. b' x = b x \<and> (\<forall>i. \<sigma>' i x = \<sigma> x)"
    have l2: "L-lipschitz_on UNIV (\<sigma>' ())" using l(2) by blast
    have ag: "\<forall>x\<in>U. b' x = b x \<and> \<sigma>' () x = \<sigma> x" using a by blast
    have ex: "\<exists>Z. ito_strong_solution M F X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>' ()) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
      using h U l(1) l2 ag by blast
    have e1: "(\<lambda>i (_::real). \<sigma>' i) = (\<lambda>_ _. \<sigma>' ())" by (rule e)
    show "\<exists>Z. ito_strong_solution_md M F (\<lambda>_::unit. X) (\<lambda>_ t _. t) \<xi> (\<lambda>_. b') (\<lambda>i _. \<sigma>' i) Z \<and>
        (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time Y U w \<longrightarrow> Y t w = Z t w)"
      using ex by (simp only: e1 sol)
  qed
  then show ?thesis unfolding ito_lsde_solution_md_def ito_lsde_solution_def by simp
qed

subsection \<open>Solutions with all pathwise properties\<close>

context relative_brownian_motion
begin

text \<open>The conclusions of @{thm [source] ito_lsde_exists_md}, for an initial value @{term \<xi>}; the
  vector form of @{const ito_lsde_props}. All pathwise properties hold for every outcome.\<close>

definition ito_lsde_props_md ::
  "'v::euclidean_space set \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> ('v \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> 'v) \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta> \<longleftrightarrow>
    ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta> \<and>
    ito_stopping_time M (ito_augment M F) \<zeta> \<and>
    progressive_process M (ito_augment M F) 0 Y \<and>
    (\<forall>w. Y 0 w = \<xi> w) \<and>
    (\<forall>w. 0 < \<zeta> w) \<and>
    (\<forall>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)) \<and>
    (\<forall>w t. 0 \<le> t \<longrightarrow> ennreal t < \<zeta> w \<longrightarrow> Y t w \<in> G) \<and>
    (\<forall>w t. 0 \<le> t \<longrightarrow> Y t w \<in> closure G) \<and>
    (\<forall>w t. \<zeta> w \<le> ennreal t \<longrightarrow> Y t w = Y (enn2real (\<zeta> w)) w) \<and>
    (\<forall>w l. \<zeta> w < \<infinity> \<longrightarrow> ((\<lambda>t. Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> w))) \<longrightarrow>
      Y (enn2real (\<zeta> w)) w = l \<and> l \<in> frontier G) \<and>
    (\<forall>w U. \<zeta> w < \<infinity> \<longrightarrow> U \<in> ito_lsde_inner G \<longrightarrow> ito_exit_time Y U w < \<zeta> w) \<and>
    (\<forall>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w))"

lemma ito_lsde_props_md_real:
  fixes G :: "real set" and b \<sigma> :: "real \<Rightarrow> real"
  shows "ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta> \<longleftrightarrow> ito_lsde_props G b \<sigma> \<xi> Y \<zeta>"
  unfolding ito_lsde_props_md_def ito_lsde_props_def ito_lsde_solution_md_real ..

lemma ito_lsde_props_md_exist:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  shows "\<exists>Y \<zeta>. ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta>"
  by (rule ito_lsde_exists_md[OF assms]) (unfold ito_lsde_props_md_def, blast)

lemma ito_lsde_props_md_exist_deterministic:
  fixes x0 :: "'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "x0 \<in> G"
  shows "\<exists>Y \<zeta>. ito_lsde_props_md G b \<sigma> (\<lambda>_. x0) Y \<zeta>"
  by (rule ito_lsde_props_md_exist[OF assms(1,2) _ compact_sing[of x0]]) (use assms(3) in auto)

text \<open>Uniqueness: two solutions with all pathwise properties from the same square-integrable
  initial value have the same lifetime and agree before it, almost surely.\<close>

lemma ito_lsde_props_md_unique:
  fixes \<xi> :: "'a \<Rightarrow> 'v::euclidean_space" and b \<sigma> :: "'v \<Rightarrow> 'v"
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "integrable M (\<lambda>w. (norm (\<xi> w))^2)"
    and "ito_lsde_props_md G b \<sigma> \<xi> Y \<zeta>" "ito_lsde_props_md G b \<sigma> \<xi> Y' \<zeta>'"
  shows "AE w in M. \<zeta> w = \<zeta>' w \<and> (\<forall>t\<ge>0. ennreal t < \<zeta> w \<longrightarrow> Y t w = Y' t w)"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F" by (rule relative_brownian_motion_ito_augment)
  have "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y \<zeta>"
    "ito_lsde_solution_md M (ito_augment M F) (\<lambda>_::unit. X) G \<xi> b (\<lambda>_. \<sigma>) Y' \<zeta>'"
    using assms(4,5) unfolding ito_lsde_props_md_def by blast+
  then show ?thesis by (rule A.ito_lsde_unique_md[OF assms(1-3)])
qed

end

end
