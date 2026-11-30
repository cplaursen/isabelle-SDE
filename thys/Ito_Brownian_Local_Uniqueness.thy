theory Ito_Brownian_Local_Uniqueness
  imports Ito_Local_SDE_Comparison Ito_Brownian_Picard
begin

section \<open>Common raw stops for two local Brownian solutions\<close>

context brownian_picard
begin

context
begin

private abbreviation state_magnitude :: "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "state_magnitude Y Z t w \<equiv> max \<bar>Y (min t T) w\<bar> \<bar>Z (min t T) w\<bar>"

text \<open>Below the threshold, scale by the initial gap so the monitor starts
  at zero and reaches one exactly at the magnitude threshold. If the initial
  value is already at or above the threshold, stop at zero instead.\<close>

private abbreviation level_monitor where
  "level_monitor Y Z n t w \<equiv>
    max 0 ((state_magnitude Y Z t w - state_magnitude Y Z 0 w) / (real (Suc n) - state_magnitude Y Z 0 w))"

private definition level_alarm where
  "level_alarm Y Z n w =
    (if real (Suc n) \<le> state_magnitude Y Z 0 w then 0 else
      ito_announced_stop (\<lambda>q v. SUP r\<in>\<rat> \<inter> {0..q}. ennreal (level_monitor Y Z n r v)) (ito_level_ladder 1) w)"

text \<open>The prefix maximum makes the sequence monotone even on paths that
  are not continuous. The deterministic cap uses only values on the horizon.\<close>

definition brownian_common_state_stop where
  "brownian_common_state_stop Y Z n w = Max ((\<lambda>j. level_alarm Y Z j w) ` {..n})"

lemma brownian_common_state_stop_stopping:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "ito_stopping_time M F (brownian_common_state_stop Y Z n)"
proof -
  have ad: "adapted_on {0..T} F Y borel" "adapted_on {0..T} F Z borel"
    using Y Z by (blast elim: ito_local_strong_solution_onE)+
  have m: "state_magnitude Y Z r \<in> borel_measurable (F q)" if r: "0 \<le> r" "r \<le> q" for r q
  proof -
    have u: "min r T \<in> {0..T}" using r horizon_nonnegative by simp
    have uq: "min r T \<le> q" using r by simp
    show ?thesis
      using measurable_F_mono[OF uq adapted_onD[OF ad(1) u]]
        measurable_F_mono[OF uq adapted_onD[OF ad(2) u]] by measurable
  qed
  let ?d = "\<lambda>j q w. SUP r\<in>\<rat> \<inter> {0..q}. ennreal (level_monitor Y Z j r w)"
  have alarm: "ito_stopping_time M F (ito_announced_stop (?d j) (ito_level_ladder 1))" for j
  proof (rule raw_announced_level_stop, rule borel_measurable_SUP)
    fix q :: real assume "q \<in> \<rat>" and q: "0 \<le> q"
    show "countable (\<rat> \<inter> {0..q})" by (rule countable_subset[OF _ countable_rat]) auto
    fix r assume "r \<in> \<rat> \<inter> {0..q}"
    then have "state_magnitude Y Z r \<in> borel_measurable (F q)" by (intro m) auto
    with m[OF order_refl q] show "(\<lambda>w. ennreal (level_monitor Y Z j r w)) \<in> borel_measurable (F q)"
      by measurable
  qed
  show ?thesis
    unfolding brownian_common_state_stop_def
  proof (rule ito_stopping_time_prefix_max, unfold ito_stopping_time_def, intro allI impI)
    fix j :: nat and t :: real assume t: "0 \<le> t"
    let ?E = "{w \<in> space M. real (Suc j) \<le> state_magnitude Y Z 0 w}"
    let ?B = "{w \<in> space M. ito_announced_stop (?d j) (ito_level_ladder 1) w \<le> ennreal t}"
    have E: "?E \<in> sets (F t)"
      unfolding space_F[symmetric, of t]
      by (intro borel_measurable_le borel_measurable_const m[OF order_refl t])
    have alarm_cases: "level_alarm Y Z j w =
        (if w \<in> ?E then 0 else ito_announced_stop (?d j) (ito_level_ladder 1) w)" if "w \<in> space M" for w
      using that by (simp add: level_alarm_def)
    have "{w \<in> space M. level_alarm Y Z j w \<le> ennreal t} = ?E \<union> (?B - ?E)"
      by (auto simp only: alarm_cases mem_Collect_eq Un_iff Diff_iff zero_le split: if_splits)
    then show "{w \<in> space M. level_alarm Y Z j w \<le> ennreal t} \<in> sets (F t)"
      by (simp only: sets.Un[OF E sets.Diff[OF ito_stopping_timeD[OF alarm t] E]])
  qed
qed

lemma brownian_common_state_stop_mono:
  "mono (\<lambda>n. brownian_common_state_stop Y Z n w)"
  unfolding brownian_common_state_stop_def by (intro monoI Max_mono) auto

lemma brownian_common_state_stop_initial:
  assumes "real (Suc n) \<le> max \<bar>Y 0 w\<bar> \<bar>Z 0 w\<bar>"
  shows "brownian_common_state_stop Y Z n w = 0"
proof -
  have initial: "real (Suc n) \<le> state_magnitude Y Z 0 w"
    using assms by (simp add: horizon_nonnegative min.absorb1)
  have "level_alarm Y Z j w = 0" if "j \<in> {..n}" for j
  proof -
    have "real (Suc j) \<le> real (Suc n)" using that by simp
    from order_trans[OF this initial] show ?thesis by (simp only: level_alarm_def if_True)
  qed
  then have "(\<lambda>j. level_alarm Y Z j w) ` {..n} = {0}"
    by (auto intro!: image_eqI[of _ _ n])
  then show ?thesis unfolding brownian_common_state_stop_def by simp
qed

private lemma brownian_common_state_stop_hit_path:
  assumes Y: "continuous_on {0..T} (\<lambda>u. Y u w)" and Z: "continuous_on {0..T} (\<lambda>u. Z u w)"
    and t: "t \<in> {0..T}"
  shows "brownian_common_state_stop Y Z n w \<le> ennreal t \<longleftrightarrow>
    (\<exists>u\<in>{0..t}. real (Suc n) \<le> max \<bar>Y u w\<bar> \<bar>Z u w\<bar>)"
proof -
  have t0: "0 \<le> t" using t by simp
  have initial: "state_magnitude Y Z 0 w = max \<bar>Y 0 w\<bar> \<bar>Z 0 w\<bar>"
    by (simp add: horizon_nonnegative min.absorb1)
  have cap: "state_magnitude Y Z u w = max \<bar>Y u w\<bar> \<bar>Z u w\<bar>" if "u \<in> {0..t}" for u
    using that t by (auto simp: min.absorb1)
  have frozen: "continuous_on {0..} (\<lambda>u. S (min u T) w)"
    if "continuous_on {0..T} (\<lambda>u. S u w)" for S
    by (rule continuous_on_compose2[OF that]) (intro continuous_intros, auto simp: horizon_nonnegative)
  have hit: "level_alarm Y Z j w \<le> ennreal t \<longleftrightarrow>
      (\<exists>u\<in>{0..t}. real (Suc j) \<le> max \<bar>Y u w\<bar> \<bar>Z u w\<bar>)" for j
  proof (cases "real (Suc j) \<le> state_magnitude Y Z 0 w")
    case True
    then show ?thesis unfolding level_alarm_def using t0 initial by (auto intro!: bexI[of _ 0])
  next
    case False
    let ?f = "\<lambda>u. level_monitor Y Z j u w"
    let ?D = "\<lambda>v. SUP u\<in>{0..v}. ?f u"
    let ?d = "\<lambda>q v. SUP r\<in>\<rat> \<inter> {0..q}. ennreal (level_monitor Y Z j r v)"
    have gap: "0 < real (Suc j) - state_magnitude Y Z 0 w"
      by (rule diff_gt_0_iff_gt[THEN iffD2, OF not_le_imp_less[OF False]])
    have c: "continuous_on {0..} ?f"
      by (intro continuous_intros frozen[of Y, OF Y] frozen[of Z, OF Z] ballI less_imp_neq[OF gap, symmetric])
    have zero: "?D 0 = 0" by simp
    have mono: "?D a \<le> ?D v" if "0 \<le> a" "a \<le> v" for a v
      using that by (intro mono_onD[OF continuous_running_sup(2)[OF c]]) auto
    have obs: "?d q w = ennreal (?D q)" if "0 \<le> q" for q
      by (rule ennreal_running_sup_rational[OF c that])
    have "level_alarm Y Z j w \<le> ennreal t \<longleftrightarrow> 1 \<le> ?D t"
      unfolding level_alarm_def if_not_P[OF False]
      by (rule ito_level_stop_continuous_path[where d="?d" and w=w and D="?D",
            OF continuous_running_sup(1)[OF c] zero _ _ zero_less_one t0])
        (rule mono | rule obs | assumption)+
    also have "\<dots> \<longleftrightarrow> (\<exists>u\<in>{0..t}. real (Suc j) \<le> max \<bar>Y u w\<bar> \<bar>Z u w\<bar>)"
    proof -
      have ne: "{0..t} \<noteq> {}" using t0 by simp
      have ct: "continuous_on {0..t} ?f" by (rule continuous_on_subset[OF c]) auto
      obtain x where x: "x \<in> {0..t}" and max: "\<And>u. u \<in> {0..t} \<Longrightarrow> ?f u \<le> ?f x"
        using continuous_attains_sup[OF compact_Icc ne ct] by blast
      have D: "?D t = ?f x"
        by (rule cSup_eq_maximum[OF imageI[OF x]]) (auto simp only: image_iff intro: max)
      have threshold: "1 \<le> ?f u \<longleftrightarrow> real (Suc j) \<le> max \<bar>Y u w\<bar> \<bar>Z u w\<bar>" if "u \<in> {0..t}" for u
        by (simp only: le_max_iff_disj not_one_le_zero simp_thms pos_le_divide_eq[OF gap]
            mult_1 le_diff_eq diff_add_cancel cap[OF that])
      show ?thesis unfolding D using x max threshold by (meson order_trans)
    qed
    finally show ?thesis .
  qed
  have "brownian_common_state_stop Y Z n w \<le> ennreal t \<longleftrightarrow> (\<forall>j\<le>n. level_alarm Y Z j w \<le> ennreal t)"
    unfolding brownian_common_state_stop_def by auto
  also have "\<dots> \<longleftrightarrow> (\<exists>u\<in>{0..t}. real (Suc n) \<le> max \<bar>Y u w\<bar> \<bar>Z u w\<bar>)"
    unfolding hit by (meson Suc_le_mono le_refl of_nat_mono order_trans)
  finally show ?thesis .
qed

lemma brownian_common_state_stop_hit:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>n. \<forall>t\<in>{0..T}. brownian_common_state_stop Y Z n w \<le> ennreal t \<longleftrightarrow>
    (\<exists>u\<in>{0..t}. real (Suc n) \<le> max \<bar>Y u w\<bar> \<bar>Z u w\<bar>)"
proof -
  have c: "AE w in M. continuous_on {0..T} (\<lambda>u. Y u w)" "AE w in M. continuous_on {0..T} (\<lambda>u. Z u w)"
    using Y Z by (blast elim: ito_local_strong_solution_onE)+
  show ?thesis using c by eventually_elim (intro allI ballI brownian_common_state_stop_hit_path)
qed

lemma brownian_common_state_stop_active:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>n. \<forall>s\<in>{0<..T}. ennreal s \<le> brownian_common_state_stop Y Z n w \<longrightarrow>
    \<bar>Y s w\<bar> \<le> real (Suc n) \<and> \<bar>Z s w\<bar> \<le> real (Suc n)"
proof -
  have c: "AE w in M. continuous_on {0..T} (\<lambda>u. Y u w)" "AE w in M. continuous_on {0..T} (\<lambda>u. Z u w)"
    using Y Z by (blast elim: ito_local_strong_solution_onE)+
  show ?thesis using c
  proof eventually_elim
    fix w assume Yc: "continuous_on {0..T} (\<lambda>u. Y u w)" and Zc: "continuous_on {0..T} (\<lambda>u. Z u w)"
    let ?R = "\<lambda>u. max \<bar>Y u w\<bar> \<bar>Z u w\<bar>"
    have Rc: "continuous_on {0..T} ?R" by (intro continuous_intros Yc Zc)
    show "\<forall>n. \<forall>s\<in>{0<..T}. ennreal s \<le> brownian_common_state_stop Y Z n w \<longrightarrow>
      \<bar>Y s w\<bar> \<le> real (Suc n) \<and> \<bar>Z s w\<bar> \<le> real (Suc n)"
    proof (intro allI ballI impI)
      fix n s assume s: "s \<in> {0<..T}" and active: "ennreal s \<le> brownian_common_state_stop Y Z n w"
      have "?R s \<le> real (Suc n)"
      proof (rule ccontr)
        assume excess: "\<not> ?R s \<le> real (Suc n)"
        have e: "0 < ?R s - real (Suc n)"
          by (rule diff_gt_0_iff_gt[THEN iffD2, OF not_le_imp_less[OF excess]])
        have s': "s \<in> {0..T}" using s by simp
        obtain h where h: "0 < h" and near: "\<And>v. v \<in> {0..T} \<Longrightarrow> dist v s \<le> h \<Longrightarrow>
          dist (?R v) (?R s) < ?R s - real (Suc n)"
          by (rule continuous_onE[OF Rc s' e]) blast
        let ?v = "max 0 (s - h)"
        have v: "?v \<in> {0..T}" "?v < s" "dist ?v s \<le> h" using h s
          by (auto simp: dist_real_def abs_le_iff)
        have d: "?R s - ?R ?v \<le> dist (?R ?v) (?R s)"
          by (subst dist_commute) (simp only: dist_real_def abs_ge_self)
        from le_less_trans[OF d near[OF v(1,3)]] have "real (Suc n) < ?R ?v"
          by (simp only: diff_less_eq diff_add_eq add_less_cancel_left)
        moreover have v0: "0 \<le> ?v" using v(1) by simp
        ultimately have hit: "brownian_common_state_stop Y Z n w \<le> ennreal ?v"
          by (intro brownian_common_state_stop_hit_path[where Y=Y and Z=Z and w=w, OF Yc Zc v(1), THEN iffD2]
              bexI[of _ ?v]) (simp_all add: less_imp_le)
        from order_trans[OF active hit] have le: "s \<le> ?v" by (simp only: ennreal_le_iff[OF v0])
        show False by (rule notE[OF not_le[THEN iffD2, OF v(2)] le])
      qed
      then show "\<bar>Y s w\<bar> \<le> real (Suc n) \<and> \<bar>Z s w\<bar> \<le> real (Suc n)" by simp
    qed
  qed
qed

lemma brownian_common_state_stop_covers:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<exists>N. \<forall>n\<ge>N. ennreal T < brownian_common_state_stop Y Z n w"
proof -
  have c: "AE w in M. continuous_on {0..T} (\<lambda>u. Y u w)" "AE w in M. continuous_on {0..T} (\<lambda>u. Z u w)"
    using Y Z by (blast elim: ito_local_strong_solution_onE)+
  show ?thesis using c
  proof eventually_elim
    fix w assume Yc: "continuous_on {0..T} (\<lambda>u. Y u w)" and Zc: "continuous_on {0..T} (\<lambda>u. Z u w)"
    let ?R = "\<lambda>u. max \<bar>Y u w\<bar> \<bar>Z u w\<bar>"
    have Rc: "continuous_on {0..T} ?R" by (intro continuous_intros Yc Zc)
    have ne: "{0..T} \<noteq> {}" and T: "T \<in> {0..T}" using horizon_nonnegative by simp_all
    obtain x where max: "\<And>u. u \<in> {0..T} \<Longrightarrow> ?R u \<le> ?R x"
      using continuous_attains_sup[OF compact_Icc ne Rc] by blast
    obtain N :: nat where N: "?R x < real N" using reals_Archimedean2 by blast
    show "\<exists>N. \<forall>n\<ge>N. ennreal T < brownian_common_state_stop Y Z n w"
    proof (intro exI[of _ N] allI impI)
      fix n assume "N \<le> n"
      then have le: "real N \<le> real (Suc n)" by simp
      have b: "?R x < real (Suc n)" by (rule less_le_trans[OF N le])
      show "ennreal T < brownian_common_state_stop Y Z n w"
        using max b brownian_common_state_stop_hit_path[where Y=Y and Z=Z and w=w and n=n, OF Yc Zc T]
        by (meson not_le order_trans)
    qed
  qed
qed

lemma brownian_common_state_stop_covers_prefixes:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<exists>N. \<forall>n\<ge>N. \<forall>t\<in>{0..T}. ito_stop (brownian_common_state_stop Y Z n) t w = t"
  using brownian_common_state_stop_covers[OF Y Z]
  by eventually_elim (meson atLeastAtMost_iff ennreal_leI ito_stop_unreached less_imp_le order_trans)

lemma predictable_brownian_common_state_cutoff:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
    and P: "predictable_process M F 0 P"
  shows "predictable_process M F 0
    (\<lambda>s w. ito_cutoff M (brownian_common_state_stop Y Z n) (case_prod (ito_horizon_cut T P)) (s,w))"
  using predictable_ito_cutoff[OF brownian_common_state_stop_stopping[OF Y Z] predictable_ito_horizon_cut[OF P]]
  by (simp only: case_prod_unfold)

lemma brownian_common_state_cutoff_apply:
  assumes "w \<in> space M"
  shows "ito_cutoff M (brownian_common_state_stop Y Z n) (case_prod (ito_horizon_cut T P)) (s,w) =
    (if s \<in> {0<..T} \<and> ennreal s \<le> brownian_common_state_stop Y Z n w then P s w else 0)"
  using assms by (auto simp: ito_cutoff_def ito_stop_event_def ito_horizon_cut_def)

end

subsection \<open>Squared bounds for the active coefficients\<close>

context
begin

abbreviation brownian_common_state_cutoff where
  "brownian_common_state_cutoff Y Z n H s w \<equiv>
    ito_cutoff M (brownian_common_state_stop Y Z n) (case_prod (ito_horizon_cut T H)) (s,w)"

abbreviation brownian_stopped_growth_bound where
  "brownian_stopped_growth_bound n \<equiv> K * (1 + real (Suc n))"

lemma brownian_local_drift_version:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
  obtains B where "predictable_process M F 0 B"
    "AE w in M. \<forall>s\<in>{0..T}. B s w = b s (Y s w)"
proof -
  have ad: "adapted_on {0..T} F Y borel" and cont: "AE w in M. continuous_on {0..T} (\<lambda>s. Y s w)"
    using Y by (blast elim: ito_local_strong_solution_onE)+
  obtain V where V: "predictable_process M F 0 V" and eq: "AE w in M. \<forall>s\<in>{0..T}. V s w = Y s w"
    by (rule ito_predictable_state_on[OF horizon_nonnegative ad cont]) blast
  let ?c = "\<lambda>s x. if s \<in> {0..T} then b s x else 0"
  have joint: "case_prod ?c \<in> borel_measurable borel"
    by (rule ito_coefficient_joint_borel_on[OF time_borel(1) state_lipschitz(1) constants_nonnegative(1)])
  have B: "predictable_process M F 0 (\<lambda>s w. ?c s (V s w))"
    by (rule predictable_process.compose_predictable[OF V afp.measurable_predictable_sigma_fst' joint])
  show thesis by (rule that[OF B]) (use eq in \<open>eventually_elim, auto\<close>)
qed

private lemma brownian_predictable_constant_square_bound:
  assumes Q: "predictable_process M F 0 Q" and bd: "AE w in M. \<forall>s\<in>{0..T}. \<bar>Q s w\<bar> \<le> a"
  shows "predictable_process M F 0 Q"
    and "case_prod Q \<in> ito_L2_space energy.bracket_energy"
    and "(\<integral>z. (case_prod Q z)^2 \<partial>energy.bracket_energy) \<le> T * a^2"
    and "set_integrable lborel {0<..T} (\<lambda>s. \<integral>w. (Q s w)^2 \<partial>M)"
    and "integrable M (\<lambda>w. LINT s:{0<..T}|lborel. (Q s w)^2)"
    and "(\<integral>w. (LINT s:{0<..T}|lborel. (Q s w)^2) \<partial>M) =
      (\<integral>z. (case_prod Q z)^2 \<partial>energy.bracket_energy)"
    and "(\<integral>w. (LINT s:{0<..T}|lborel. (Q s w)^2) \<partial>M) \<le> T * a^2"
    and "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. (Q s w)^2)"
proof -
  show "predictable_process M F 0 Q" by (rule Q)
  have const: "integrable M (\<lambda>_. a^2)" by (rule natural.integrable_const)
  note en = brownian_predictable_L2_bound[OF Q const bd]
  show L2: "case_prod Q \<in> ito_L2_space energy.bracket_energy" by (rule en(1))
  show bound: "(\<integral>z. (case_prod Q z)^2 \<partial>energy.bracket_energy) \<le> T * a^2"
    using en(2) by (simp add: natural.prob_space)
  note sq = brownian_predictable_square_integrals[OF Q L2]
  show "set_integrable lborel {0<..T} (\<lambda>s. \<integral>w. (Q s w)^2 \<partial>M)" by (rule sq(1))
  show "integrable M (\<lambda>w. LINT s:{0<..T}|lborel. (Q s w)^2)" by (rule sq(2))
  show "(\<integral>w. (LINT s:{0<..T}|lborel. (Q s w)^2) \<partial>M) =
      (\<integral>z. (case_prod Q z)^2 \<partial>energy.bracket_energy)" by (rule sq(4))
  show "(\<integral>w. (LINT s:{0<..T}|lborel. (Q s w)^2) \<partial>M) \<le> T * a^2"
    unfolding sq(4) by (rule bound)
  show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. (Q s w)^2)" by (rule sq(5))
qed

context
  fixes Y Z H G c
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
    and growth: "\<forall>s\<in>{0..T}. \<forall>x. \<bar>c s x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
    and H: "predictable_process M F 0 H" "AE w in M. \<forall>s\<in>{0..T}. H s w = c s (Y s w)"
    and G: "predictable_process M F 0 G" "AE w in M. \<forall>s\<in>{0..T}. G s w = c s (Z s w)"
begin

private abbreviation (input) stopped_difference where
  "stopped_difference n s w \<equiv>
    brownian_common_state_cutoff Y Z n H s w - brownian_common_state_cutoff Y Z n G s w"

lemma brownian_stopped_coefficient_bound:
  "AE w in M. \<forall>s\<in>{0..T}.
    \<bar>brownian_common_state_cutoff Y Z n H s w\<bar> \<le> brownian_stopped_growth_bound n \<and>
    \<bar>brownian_common_state_cutoff Y Z n G s w\<bar> \<le> brownian_stopped_growth_bound n \<and>
    \<bar>stopped_difference n s w\<bar> \<le> 2 * brownian_stopped_growth_bound n"
proof -
  let ?U = "brownian_common_state_cutoff Y Z n H"
  let ?V = "brownian_common_state_cutoff Y Z n G"
  let ?d = "brownian_stopped_growth_bound n"
  have nonneg: "0 \<le> ?d" by (intro mult_nonneg_nonneg constants_nonnegative(2)) simp
  show ?thesis using AE_space H(2) G(2) brownian_common_state_stop_active[OF Y Z]
  proof eventually_elim
    fix w assume w: "w \<in> space M"
      and h: "\<forall>s\<in>{0..T}. H s w = c s (Y s w)" and g: "\<forall>s\<in>{0..T}. G s w = c s (Z s w)"
      and active: "\<forall>n. \<forall>s\<in>{0<..T}. ennreal s \<le> brownian_common_state_stop Y Z n w \<longrightarrow>
        \<bar>Y s w\<bar> \<le> real (Suc n) \<and> \<bar>Z s w\<bar> \<le> real (Suc n)"
    show "\<forall>s\<in>{0..T}. \<bar>?U s w\<bar> \<le> ?d \<and> \<bar>?V s w\<bar> \<le> ?d \<and> \<bar>stopped_difference n s w\<bar> \<le> 2 * ?d"
    proof
      fix s assume s: "s \<in> {0..T}"
      have uv: "\<bar>?U s w\<bar> \<le> ?d \<and> \<bar>?V s w\<bar> \<le> ?d"
      proof (cases "s \<in> {0<..T} \<and> ennreal s \<le> brownian_common_state_stop Y Z n w")
        case True
        then have "\<bar>Y s w\<bar> \<le> real (Suc n) \<and> \<bar>Z s w\<bar> \<le> real (Suc n)" using active by blast
        then show ?thesis
          unfolding brownian_common_state_cutoff_apply[OF w] if_P[OF True] bspec[OF h s] bspec[OF g s]
          by (intro conjI order_trans[OF growth[rule_format, OF s]] mult_left_mono add_left_mono constants_nonnegative(2)) auto
      next
        case False
        show ?thesis unfolding brownian_common_state_cutoff_apply[OF w] if_not_P[OF False]
          by (simp only: abs_zero nonneg simp_thms)
      qed
      have "\<bar>stopped_difference n s w\<bar> \<le> \<bar>?U s w\<bar> + \<bar>?V s w\<bar>" by (rule abs_triangle_ineq4)
      also have "\<dots> \<le> 2 * ?d"
        using add_mono[OF uv[THEN conjunct1] uv[THEN conjunct2]] by (simp only: mult_2)
      finally show "\<bar>?U s w\<bar> \<le> ?d \<and> \<bar>?V s w\<bar> \<le> ?d \<and> \<bar>stopped_difference n s w\<bar> \<le> 2 * ?d"
        using uv by blast
    qed
  qed
qed

private lemma brownian_stopped_coefficient_bound_components:
  "AE w in M. \<forall>s\<in>{0..T}. \<bar>brownian_common_state_cutoff Y Z n H s w\<bar> \<le> brownian_stopped_growth_bound n"
  "AE w in M. \<forall>s\<in>{0..T}. \<bar>brownian_common_state_cutoff Y Z n G s w\<bar> \<le> brownian_stopped_growth_bound n"
  "AE w in M. \<forall>s\<in>{0..T}. \<bar>stopped_difference n s w\<bar> \<le> 2 * brownian_stopped_growth_bound n"
proof -
  let ?U = "brownian_common_state_cutoff Y Z n H"
  let ?V = "brownian_common_state_cutoff Y Z n G"
  let ?d = "brownian_stopped_growth_bound n"
  note bd = brownian_stopped_coefficient_bound[of n]
  show "AE w in M. \<forall>s\<in>{0..T}. \<bar>?U s w\<bar> \<le> ?d" using bd by eventually_elim blast
  show "AE w in M. \<forall>s\<in>{0..T}. \<bar>?V s w\<bar> \<le> ?d" using bd by eventually_elim blast
  show "AE w in M. \<forall>s\<in>{0..T}. \<bar>stopped_difference n s w\<bar> \<le> 2 * ?d" using bd by eventually_elim blast
qed

text \<open>Each group of eight estimates concerns one input: the left cutoff,
  the right cutoff, then their difference. The cutoff is zero at time zero,
  and an immediate stop also excludes every positive time.\<close>

lemmas brownian_stopped_coefficient_estimates =
  brownian_predictable_constant_square_bound[OF predictable_brownian_common_state_cutoff[OF Y Z H(1)]
    brownian_stopped_coefficient_bound_components(1)]
  brownian_predictable_constant_square_bound[OF predictable_brownian_common_state_cutoff[OF Y Z G(1)]
    brownian_stopped_coefficient_bound_components(2)]
  brownian_predictable_constant_square_bound[OF predictable_process.diff_predictable[OF
    predictable_brownian_common_state_cutoff[OF Y Z H(1)] predictable_brownian_common_state_cutoff[OF Y Z G(1)]]
    brownian_stopped_coefficient_bound_components(3)]

end

private lemma brownian_state_growth_on:
  "\<forall>s\<in>{0..T}. \<forall>x. \<bar>b s x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
  "\<forall>s\<in>{0..T}. \<forall>x. \<bar>\<sigma> s x\<bar> \<le> K * (1 + \<bar>x\<bar>)"
  using state_growth by blast+

lemmas brownian_stopped_drift_estimates =
  brownian_stopped_coefficient_estimates[where c=b, OF _ _ brownian_state_growth_on(1)]

context
  fixes Y Z P Q J I
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
    and P: "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Q: "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
begin

lemmas brownian_stopped_diffusion_estimates =
  brownian_stopped_coefficient_estimates[where c=\<sigma>, OF Y Z brownian_state_growth_on(2)
    ito_local_sde_integral_witnessD(1,2)[OF P] ito_local_sde_integral_witnessD(1,2)[OF Q]]

end

subsection \<open>The stopped difference equation\<close>

private lemma brownian_stopped_drift_prefix:
  assumes w: "w \<in> space M" and t: "t \<in> {0..T}"
    and agree: "\<forall>s\<in>{0..T}. B s w = f s"
    and int: "set_integrable lborel {0<..T} f"
  shows "set_integrable lborel {0<..t} (\<lambda>s. brownian_common_state_cutoff Y Z n B s w)"
    and "(LINT s:{0<..t}|lborel. brownian_common_state_cutoff Y Z n B s w) =
      (LINT s:{0<..ito_stop (brownian_common_state_stop Y Z n) t w}|lborel. f s)"
proof -
  let ?\<tau> = "brownian_common_state_stop Y Z n"
  let ?r = "ito_stop ?\<tau> t w"
  let ?C = "brownian_common_state_cutoff Y Z n B"
  have rt: "?r \<le> t" using t by (intro ito_stop_le) simp
  have st: "s \<le> ?r \<longleftrightarrow> ennreal s \<le> ?\<tau> w" if "s \<in> {0<..t}" for s
  proof -
    have "ennreal s \<le> ennreal t" using that by (intro ennreal_leI) simp
    then show ?thesis
      using that by (simp add: ennreal_le_iff[OF ito_stop_nonneg, symmetric, of s] min.bounded_iff)
  qed
  have weighted: "(\<lambda>s. indicator {0<..t} s *\<^sub>R ?C s w) = (\<lambda>s. indicator {0<..?r} s *\<^sub>R f s)"
  proof (rule ext)
    fix s
    show "indicator {0<..t} s *\<^sub>R ?C s w = indicator {0<..?r} s *\<^sub>R f s"
    proof (cases "s \<in> {0<..t}")
      case True
      then have "s \<in> {0<..T}" "s \<in> {0..T}" using t by auto
      with True st[OF True] show ?thesis
        by (simp add: brownian_common_state_cutoff_apply[OF w] bspec[OF agree] greaterThanAtMost_iff indicator_def)
    next
      case False
      then have "s \<notin> {0<..?r}" using rt by auto
      with False show ?thesis by simp
    qed
  qed
  have "set_integrable lborel {0<..?r} f"
    by (rule set_integrable_subset[OF int]) (use rt t in auto)
  then show "set_integrable lborel {0<..t} (\<lambda>s. ?C s w)"
    unfolding set_integrable_def weighted .
  show "(LINT s:{0<..t}|lborel. ?C s w) = (LINT s:{0<..?r}|lborel. f s)"
    unfolding set_lebesgue_integral_def weighted ..
qed

lemma brownian_stopped_difference_equation:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  obtains B E P Q J I V where
    "predictable_process M F 0 B" "AE w in M. \<forall>s\<in>{0..T}. B s w = b s (Y s w)"
    "predictable_process M F 0 E" "AE w in M. \<forall>s\<in>{0..T}. E s w = b s (Z s w)"
    "predictable_process M F 0 P" "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Z s w)"
    "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
    "case_prod (\<lambda>s w. brownian_common_state_cutoff Y Z n P s w - brownian_common_state_cutoff Y Z n Q s w)
      \<in> ito_L2_space energy.bracket_energy"
    "V 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> V u = V T"
    "progressive_process M F 0 V" "adapted F V borel"
    "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> energy.ito_integral_at
      (case_prod (\<lambda>s w. brownian_common_state_cutoff Y Z n P s w - brownian_common_state_cutoff Y Z n Q s w)) t"
    "AE w in M. \<forall>t\<in>{0..T}.
      Y (ito_stop (brownian_common_state_stop Y Z n) t w) w -
        Z (ito_stop (brownian_common_state_stop Y Z n) t w) w =
      (LINT s:{0<..t}|lborel. brownian_common_state_cutoff Y Z n B s w -
        brownian_common_state_cutoff Y Z n E s w) + V t w"
proof -
  let ?\<tau> = "brownian_common_state_stop Y Z n"
  let ?C = "brownian_common_state_cutoff Y Z n"
  let ?\<Delta> = "\<lambda>H G s w. ?C H s w - ?C G s w"
  obtain P J where Yint: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and J: "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    by (rule ito_local_strong_solution_onE[OF Y]) blast
  obtain Q I where Zint: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))"
    and I: "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
    and Zeq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + I t w"
    by (rule ito_local_strong_solution_onE[OF Z]) blast
  obtain B where B: "predictable_process M F 0 B" "AE w in M. \<forall>s\<in>{0..T}. B s w = b s (Y s w)"
    by (rule brownian_local_drift_version[OF Y]) blast
  obtain E where E: "predictable_process M F 0 E" "AE w in M. \<forall>s\<in>{0..T}. E s w = b s (Z s w)"
    by (rule brownian_local_drift_version[OF Z]) blast
  note P = ito_local_sde_integral_witnessD[OF J] and Q = ito_local_sde_integral_witnessD[OF I]
  note L2 = brownian_stopped_diffusion_estimates(2,10,18)[OF Y Z J I, of n]
  note stopping = brownian_common_state_stop_stopping[OF Y Z, of n]
  obtain U where U: "AE w in M. continuous_on {0..} (\<lambda>t. U t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> U t \<in> energy.ito_integral_at (case_prod (?C P)) t"
    "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop ?\<tau> t w) w = U t w"
    by (rule energy.local_ito_integral_rep_cutoff_finite[OF predictable_ito_horizon_cut[OF P(1)] P(4) stopping L2(1)]) blast
  obtain W where W: "AE w in M. continuous_on {0..} (\<lambda>t. W t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> W t \<in> energy.ito_integral_at (case_prod (?C Q)) t"
    "AE w in M. \<forall>t\<in>{0..T}. I (ito_stop ?\<tau> t w) w = W t w"
    by (rule energy.local_ito_integral_rep_cutoff_finite[OF predictable_ito_horizon_cut[OF Q(1)] Q(4) stopping L2(2)]) blast
  have diff_class: "(\<lambda>w. U t w - W t w) \<in> energy.ito_integral_at (case_prod (?\<Delta> P Q)) t"
    if t: "t \<in> {0..T}" for t
  proof -
    have bounds: "0 \<le> t" "t \<le> T" using t by auto
    interpret prefix: ito_horizon M F X "\<lambda>s _. s" t by unfold_locales (rule bounds(1))
    note l2 = energy.horizon_input_L2[OF bounds L2(1)] energy.horizon_input_L2[OF bounds L2(2)]
    have uw: "U t \<in> ito_L2_space M" "W t \<in> ito_L2_space M"
      using U(2)[OF t] W(2)[OF t]
      unfolding prefix.ito_terminal_integral_rep[OF l2(1)] prefix.ito_terminal_integral_rep[OF l2(2)]
        prefix.ito_terminal_approx_def by blast+
    have "energy.ito_integral_at (case_prod (?C P) - case_prod (?C Q)) t = ito_L2_class M (U t - W t)"
      using prefix.ito_terminal_integral_linear[OF l2 U(2)[OF t] W(2)[OF t], of 1 "-1"] by simp
    then show ?thesis using spaceN_diff[OF uw] by (simp add: ito_L2_class_def case_prod_unfold minus_fun_def)
  qed
  obtain V where V: "V 0 = 0" "\<And>u. T \<le> u \<Longrightarrow> V u = V T"
    "progressive_process M F 0 V" "adapted F V borel" "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> energy.ito_integral_at (case_prod (?\<Delta> P Q)) t"
    by (rule energy.ito_integral_process_progressive_exists[OF L2(3)]) blast
  have diff_eq: "AE w in M. \<forall>t\<in>{0..T}. U t w - W t w = V t w"
    by (rule energy.ito_integral_process_unique[OF L2(3) diff_class V(6)], assumption+)
      (use U(1) W(1) V(5) in \<open>eventually_elim, auto intro!: continuous_on_diff intro: continuous_on_subset\<close>)+
  have equation: "AE w in M. \<forall>t\<in>{0..T}.
      Y (ito_stop ?\<tau> t w) w - Z (ito_stop ?\<tau> t w) w = (LINT s:{0<..t}|lborel. ?\<Delta> B E s w) + V t w"
    using AE_space B(2) E(2) Yint Zint Yeq Zeq U(3) W(3) diff_eq
  proof eventually_elim
    fix w assume w: "w \<in> space M"
      and b: "\<forall>s\<in>{0..T}. B s w = b s (Y s w)" and e: "\<forall>s\<in>{0..T}. E s w = b s (Z s w)"
      and yi: "set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
      and zi: "set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))"
      and y: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
      and z: "\<forall>t\<in>{0..T}. Z t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + I t w"
      and u: "\<forall>t\<in>{0..T}. J (ito_stop ?\<tau> t w) w = U t w"
      and v: "\<forall>t\<in>{0..T}. I (ito_stop ?\<tau> t w) w = W t w"
      and diff: "\<forall>t\<in>{0..T}. U t w - W t w = V t w"
    show "\<forall>t\<in>{0..T}. Y (ito_stop ?\<tau> t w) w - Z (ito_stop ?\<tau> t w) w =
      (LINT s:{0<..t}|lborel. ?\<Delta> B E s w) + V t w"
    proof
      fix t assume t: "t \<in> {0..T}"
      let ?r = "ito_stop ?\<tau> t w"
      have r: "?r \<in> {0..T}" using t by (auto intro: order_trans[OF ito_stop_le])
      note bd = brownian_stopped_drift_prefix[where B=B and f="\<lambda>s. b s (Y s w)" and Y=Y and Z=Z and n=n,
        OF w t b yi]
      note ed = brownian_stopped_drift_prefix[where B=E and f="\<lambda>s. b s (Z s w)" and Y=Y and Z=Z and n=n,
        OF w t e zi]
      show "Y ?r w - Z ?r w = (LINT s:{0<..t}|lborel. ?\<Delta> B E s w) + V t w"
        unfolding bspec[OF y r] bspec[OF z r] bspec[OF u t] bspec[OF v t]
          set_integral_diff(2)[OF bd(1) ed(1)] bd(2) ed(2)
        using bspec[OF diff t] by linarith
    qed
  qed
  show thesis by (rule that[OF B E P(1,2) Q(1,2) J I L2(3) V equation])
qed

subsection \<open>The stopped prefix moment estimate\<close>

text \<open>Use the drift plus stochastic integral as a raw-adapted representative.
  The comparison with the stopped states is simultaneous almost surely;
  it does not assert raw measurability of their random-time evaluations.\<close>

lemma brownian_stopped_difference_prefix_estimate:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  obtains R where
    "R \<in> picard_S2_space"
    "AE w in M. \<forall>t\<in>{0..T}. R t w =
      Y (ito_stop (brownian_common_state_stop Y Z n) t w) w -
      Z (ito_stop (brownian_common_state_stop Y Z n) t w) w"
    "(\<lambda>u. ito_S2_moment M u R) \<in> borel_measurable (restrict_space borel {0..T})"
    "\<And>u. u \<in> {0..T} \<Longrightarrow> ito_S2_sup u R \<in> borel_measurable (F u)"
    "AE w in M. \<forall>u\<in>{0..T}. ito_S2_sup u R w = (SUP t\<in>{0..u}.
      \<bar>Y (ito_stop (brownian_common_state_stop Y Z n) t w) w -
       Z (ito_stop (brownian_common_state_stop Y Z n) t w) w\<bar>)"
    "\<And>u. u \<in> {0..T} \<Longrightarrow> set_integrable lborel {0..u} (\<lambda>s. ito_S2_moment M s R)"
    "\<And>u. u \<in> {0..T} \<Longrightarrow> integrable M (\<lambda>w. (ito_S2_sup u R w)^2)"
    "\<And>u. u \<in> {0..T} \<Longrightarrow> ito_S2_moment M u R \<le>
      2 * L^2 * (T + 4) * (LINT s:{0..u}|lborel. ito_S2_moment M s R)"
proof -
  let ?\<tau> = "brownian_common_state_stop Y Z n"
  let ?C = "brownian_common_state_cutoff Y Z n"
  let ?\<Delta> = "\<lambda>B E s w. ?C B s w - ?C E s w"
  let ?S = "\<lambda>t w. Y (ito_stop ?\<tau> t w) w - Z (ito_stop ?\<tau> t w) w"
  obtain B E P Q J I V where B: "predictable_process M F 0 B" "AE w in M. \<forall>s\<in>{0..T}. B s w = b s (Y s w)"
    and E: "predictable_process M F 0 E" "AE w in M. \<forall>s\<in>{0..T}. E s w = b s (Z s w)"
    and P: "AE w in M. \<forall>s\<in>{0..T}. P s w = \<sigma> s (Y s w)"
    and Q: "AE w in M. \<forall>s\<in>{0..T}. Q s w = \<sigma> s (Z s w)"
    and J: "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
    and I: "ito_local_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
    and V: "adapted F V borel" "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> V t \<in> energy.ito_integral_at (case_prod (?\<Delta> P Q)) t"
    and eq: "AE w in M. \<forall>t\<in>{0..T}. ?S t w = (LINT s:{0<..t}|lborel. ?\<Delta> B E s w) + V t w"
    by (rule brownian_stopped_difference_equation[OF Y Z, of n]) blast
  let ?H = "?\<Delta> B E"
  let ?N = "?\<Delta> P Q"
  let ?D = "ito_drift_prefix T ?H"
  let ?R = "\<lambda>t w. ?D t w + V t w"
  let ?m = "\<lambda>u. ito_S2_moment M u ?R"
  have agree: "AE w in M. \<forall>t\<in>{0..T}. ?R t w = ?S t w"
    using eq by eventually_elim (auto simp: ito_drift_prefix_def min.absorb1)
  note H = brownian_stopped_drift_estimates(17,18)[OF Y Z B E, of n]
  note N = brownian_stopped_diffusion_estimates(17,18)[OF Y Z J I, of n]
  have Hb: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?H s w\<bar> \<le> 2 * brownian_stopped_growth_bound n"
    using brownian_stopped_coefficient_bound[OF Y Z brownian_state_growth_on(1) B E, of n]
    by eventually_elim blast
  have d2: "?D \<in> picard_S2_space" by (rule brownian_predictable_drift_moment(1)[OF H Hb])
  have v_S2: "V \<in> ito_S2_space u"
    and v_moment: "ito_S2_moment M u V \<le> 4 * (\<integral>z. (case_prod ?N z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    if u: "u \<in> {0..T}" for u
  proof -
    have vc: "AE w in M. continuous_on {0..T} (\<lambda>t. V t w)"
      using V(2) by eventually_elim (auto intro: continuous_on_subset)
    let ?O = "\<lambda>(_::real) (_::'a). 0::real"
    have oa: "adapted F ?O borel" by (simp add: adapted_def adapted_on_def)
    have oc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?O t w)" by simp
    have oz: "?O s \<in> energy.ito_integral_at 0 s" if "s \<in> {0..T}" for s
    proof -
      interpret s: ito_horizon M F X "\<lambda>t _. t" s by unfold_locales (use that in auto)
      show ?thesis unfolding s.ito_terminal_integral_zero by (simp add: zero_fun_def[symmetric] ito_L2_class_def)
    qed
    note bound = energy.ito_integral_process_S2_diff_prefix[OF N(2) spaceN_contains_zero V(1) oa vc oc V(3) oz u]
    show "V \<in> ito_S2_space u" using bound(1) by simp
    show "ito_S2_moment M u V \<le> 4 * (\<integral>z. (case_prod ?N z)^2 \<partial>ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
      using bound(2) by (simp add: ito_S2_moment_def)
  qed
  have drift_agree: "?D t w = ito_drift_prefix u ?H t w" if "t \<in> {0..u}" "u \<in> {0..T}" for t w u
    using that by (simp add: ito_drift_prefix_def min.absorb1)
  have sum_bound: "AE w in M. \<forall>t\<in>{0..u}.
      \<bar>?R t w\<bar> \<le> ito_S2_sup u (ito_drift_prefix u ?H) w + ito_S2_sup u V w"
    if u: "u \<in> {0..T}" for u
    using ito_S2_spaceD(2)[OF ito_S2_space_prefix[OF u d2]] ito_S2_spaceD(2)[OF v_S2[OF u]]
  proof eventually_elim
    fix w assume dc: "continuous_on {0..u} (\<lambda>t. ?D t w)" and vc: "continuous_on {0..u} (\<lambda>t. V t w)"
    have u0: "0 \<le> u" using u by simp
    have dcu: "continuous_on {0..u} (\<lambda>t. ito_drift_prefix u ?H t w)"
      by (subst continuous_on_cong[where g="\<lambda>t. ?D t w"]) (use dc drift_agree[OF _ u] in auto)
    show "\<forall>t\<in>{0..u}. \<bar>?R t w\<bar> \<le> ito_S2_sup u (ito_drift_prefix u ?H) w + ito_S2_sup u V w"
    proof
      fix t assume t: "t \<in> {0..u}"
      show "\<bar>?R t w\<bar> \<le> ito_S2_sup u (ito_drift_prefix u ?H) w + ito_S2_sup u V w"
        unfolding drift_agree[OF t u]
        by (rule order_trans[OF abs_triangle_ineq add_mono[OF
          ito_S2_value_le[where Y="ito_drift_prefix u ?H" and w=w, OF u0 dcu t] ito_S2_value_le[where Y=V and w=w, OF u0 vc t]]])
    qed
  qed
  have T: "T \<in> {0..T}" using horizon_nonnegative by simp
  have g: "(\<lambda>w. ito_S2_sup T ?D w + ito_S2_sup T V w) \<in> ito_L2_space M"
    using spaceN_add[OF ito_S2_spaceD(3)[OF d2] ito_S2_spaceD(3)[OF v_S2[OF T]]] by (simp add: plus_fun_def)
  have r2: "?R \<in> picard_S2_space"
  proof (rule ito_S2_spaceI_bound[OF horizon_nonnegative _ _ g sum_bound[OF T]])
    show "adapted_on {0..T} F ?R borel"
      unfolding adapted_on_def
      by (intro ballI borel_measurable_add adapted_onD[OF ito_S2_spaceD(1)[OF d2]] adaptedD[OF V(1)]) auto
    show "AE w in M. continuous_on {0..T} (\<lambda>t. ?R t w)"
      using ito_S2_spaceD(2)[OF d2] ito_S2_spaceD(2)[OF v_S2[OF T]]
      by eventually_elim (rule continuous_on_add)
  qed
  have lip: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?\<Delta> U G s w\<bar> \<le> L * \<bar>?R s w\<bar>"
    if U: "AE w in M. \<forall>s\<in>{0..T}. U s w = c s (Y s w)"
      and G: "AE w in M. \<forall>s\<in>{0..T}. G s w = c s (Z s w)"
      and c: "\<And>s x y. s \<in> {0..T} \<Longrightarrow> \<bar>c s x - c s y\<bar> \<le> L * \<bar>x - y\<bar>" for U G c
    using AE_space U G agree
  proof eventually_elim
    fix w assume w: "w \<in> space M" and U: "\<forall>s\<in>{0..T}. U s w = c s (Y s w)"
      and G: "\<forall>s\<in>{0..T}. G s w = c s (Z s w)" and r: "\<forall>s\<in>{0..T}. ?R s w = ?S s w"
    show "\<forall>s\<in>{0..T}. \<bar>?\<Delta> U G s w\<bar> \<le> L * \<bar>?R s w\<bar>"
    proof
      fix s assume s: "s \<in> {0..T}"
      show "\<bar>?\<Delta> U G s w\<bar> \<le> L * \<bar>?R s w\<bar>"
      proof (cases "s \<in> {0<..T} \<and> ennreal s \<le> ?\<tau> w")
        case True
        have stop: "ito_stop ?\<tau> s w = s" by (rule ito_stop_unreached) (use s True in auto)
        show ?thesis unfolding brownian_common_state_cutoff_apply[OF w] if_P[OF True]
          bspec[OF U s] bspec[OF G s] bspec[OF r s] stop by (rule c[OF s])
      next
        case False
        show ?thesis unfolding brownian_common_state_cutoff_apply[OF w] if_not_P[OF False]
          by (simp add: mult_nonneg_nonneg constants_nonnegative(1))
      qed
    qed
  qed
  have sup_int: "integrable M (\<lambda>w. (ito_S2_sup u ?R w)^2)" if u: "u \<in> {0..T}" for u
    using ito_S2_spaceD(3)[OF ito_S2_space_prefix[OF u r2]] by (simp add: ito_L2_space_iff)
  have sup_eq: "AE w in M. \<forall>u\<in>{0..T}. ito_S2_sup u ?R w = (SUP t\<in>{0..u}. \<bar>?S t w\<bar>)"
    using ito_S2_sup_eq_SUP_AE[OF ito_S2_spaceD(2)[OF r2]] agree
  proof eventually_elim
    fix w assume sup: "\<forall>u\<in>{0..T}. ito_S2_sup u ?R w = (SUP t\<in>{0..u}. \<bar>?R t w\<bar>)"
      and eq: "\<forall>t\<in>{0..T}. ?R t w = ?S t w"
    show "\<forall>u\<in>{0..T}. ito_S2_sup u ?R w = (SUP t\<in>{0..u}. \<bar>?S t w\<bar>)"
    proof
      fix u assume u: "u \<in> {0..T}"
      show "ito_S2_sup u ?R w = (SUP t\<in>{0..u}. \<bar>?S t w\<bar>)"
        unfolding bspec[OF sup u] by (rule SUP_cong) (use u eq in auto)
    qed
  qed
  show thesis
  proof (rule that[OF r2 agree ito_S2_moment_measurable[OF r2] _ sup_eq ito_S2_moment_integrable(1)[OF r2] sup_int])
    fix u assume u: "u \<in> {0..T}"
    show "ito_S2_sup u ?R \<in> borel_measurable (F u)"
      by (rule ito_S2_sup_measurable_F[OF u ito_S2_spaceD(1)[OF r2]])
    have u0: "0 \<le> u" and uT: "u \<le> T" using u by auto
    interpret u: brownian_horizon W F u
      by (rule brownian_horizon.intro[OF brownian_horizon.axioms(1)[OF brownian_horizon_axioms]])
        (rule brownian_horizon_axioms.intro[OF u0])
    let ?e = "L^2 * (LINT s:{0<..u}|lborel. ?m s)"
    have majorant: "AE w in M. \<forall>t\<in>{0..s}. \<bar>U t w\<bar> \<le> L * ito_S2_sup s ?R w"
      if s: "s \<in> {0..T}" and lip: "AE w in M. \<forall>t\<in>{0..T}. \<bar>U t w\<bar> \<le> L * \<bar>?R t w\<bar>" for U s
      using lip ito_S2_spaceD(2)[OF ito_S2_space_prefix[OF s r2]]
    proof eventually_elim
      fix w assume lip: "\<forall>t\<in>{0..T}. \<bar>U t w\<bar> \<le> L * \<bar>?R t w\<bar>"
        and c: "continuous_on {0..s} (\<lambda>t. ?R t w)"
      show "\<forall>t\<in>{0..s}. \<bar>U t w\<bar> \<le> L * ito_S2_sup s ?R w"
      proof
        fix t assume t: "t \<in> {0..s}"
        have tT: "t \<in> {0..T}" and s0: "0 \<le> s" using t s by auto
        show "\<bar>U t w\<bar> \<le> L * ito_S2_sup s ?R w"
          by (rule order_trans[OF bspec[OF lip tT] mult_left_mono[OF
            ito_S2_value_le[where Y="?R" and w=w, OF s0 c t] constants_nonnegative(1)]])
      qed
    qed
    have energy_bound: "(\<integral>z. (case_prod U z)^2 \<partial>u.energy.bracket_energy) \<le> ?e"
      if U: "predictable_process M F 0 U" "case_prod U \<in> ito_L2_space u.energy.bracket_energy"
      and lip: "AE w in M. \<forall>t\<in>{0..T}. \<bar>U t w\<bar> \<le> L * \<bar>?R t w\<bar>" for U
    proof -
      interpret U: predictable_process M F 0 U by (rule U(1))
      have ad: "adapted F U borel" using U.adapted_process_axioms by (simp add: adapted_iff_afp_adapted_process)
      note sq = u.brownian_predictable_square_integrals[OF U]
      have "(\<integral>z. (case_prod U z)^2 \<partial>u.energy.bracket_energy) \<le> (LINT s:{0<..u}|lborel. L^2 * ?m s)"
        unfolding sq(3)
      proof (rule set_integral_mono[OF sq(1)])
        show "set_integrable lborel {0<..u} (\<lambda>s. L^2 * ?m s)"
          using ito_S2_moment_integrable(2)[OF r2 u] by simp
        fix s assume s: "s \<in> {0<..u}"
        then have s0: "0 \<le> s" and sT: "s \<in> {0..T}" using uT by auto
        have um [measurable]: "U s \<in> borel_measurable M" by (rule measurable_F_imp_M[OF adaptedD[OF ad s0]])
        have si: "integrable M (\<lambda>w. L^2 * (ito_S2_sup s ?R w)^2)" using sup_int[OF sT] by simp
        have ae: "AE w in M. (U s w)^2 \<le> L^2 * (ito_S2_sup s ?R w)^2"
          using majorant[OF sT lip]
        proof eventually_elim
          fix w assume le: "\<forall>t\<in>{0..s}. \<bar>U t w\<bar> \<le> L * ito_S2_sup s ?R w"
          have "s \<in> {0..s}" using s0 by simp
          from bspec[OF le this] have "\<bar>U s w\<bar>^2 \<le> (L * ito_S2_sup s ?R w)^2"
            by (rule power_mono) simp
          then show "(U s w)^2 \<le> L^2 * (ito_S2_sup s ?R w)^2" by (simp add: power_mult_distrib)
        qed
        have ui: "integrable M (\<lambda>w. (U s w)^2)"
        proof (rule Bochner_Integration.integrable_bound[OF si])
          show "(\<lambda>w. (U s w)^2) \<in> borel_measurable M" by measurable
          show "AE w in M. norm ((U s w)^2) \<le> norm (L^2 * (ito_S2_sup s ?R w)^2)"
            using ae by eventually_elim (simp add: real_norm_def)
        qed
        show "(\<integral>w. (U s w)^2 \<partial>M) \<le> L^2 * ?m s"
          using integral_mono_AE[OF ui si ae] by (simp add: ito_S2_moment_def)
      qed
      then show ?thesis by (simp add: set_integral_mult_right)
    qed
    note Hu = energy.horizon_input_L2[OF u0 uT H(2)] and Nu = energy.horizon_input_L2[OF u0 uT N(2)]
    note hlip = lip[OF B(2) E(2) state_lipschitz(1)] and nlip = lip[OF P Q state_lipschitz(2)]
    note he = energy_bound[OF H(1) Hu hlip] and ne = energy_bound[OF N(1) Nu nlip]
    let ?Du = "ito_drift_prefix u ?H"
    note d = u.brownian_predictable_drift_moment[OF H(1) Hu majorant[OF u hlip]]
    have db: "ito_S2_moment M u ?Du \<le> u * ?e" by (rule order_trans[OF d(2) mult_left_mono[OF he u0]])
    have vb: "ito_S2_moment M u V \<le> 4 * ?e" using v_moment[OF u] ne by simp
    have bd: "AE w in M. (ito_S2_sup u ?R w)^2 \<le> 2 * ((ito_S2_sup u ?Du w)^2 + (ito_S2_sup u V w)^2)"
      using sum_bound[OF u]
    proof eventually_elim
      fix w assume le: "\<forall>t\<in>{0..u}. \<bar>?R t w\<bar> \<le> ito_S2_sup u ?Du w + ito_S2_sup u V w"
      let ?d = "ito_S2_sup u ?Du w"
      let ?v = "ito_S2_sup u V w"
      have "ito_S2_sup u ?R w \<le> ?d + ?v"
        by (intro ito_S2_sup_le[OF u0] add_nonneg_nonneg ito_S2_sup_nonneg bspec[OF le])
      then have "(ito_S2_sup u ?R w)^2 \<le> (?d + ?v)^2" by (rule power_mono[OF _ ito_S2_sup_nonneg])
      also have "\<dots> \<le> 2 * (?d^2 + ?v^2)"
        using zero_le_power2[of "?d - ?v"] by (simp add: power2_eq_square algebra_simps; linarith)
      finally show "(ito_S2_sup u ?R w)^2 \<le> 2 * (?d^2 + ?v^2)" .
    qed
    have iD: "integrable M (\<lambda>w. (ito_S2_sup u ?Du w)^2)" and iV: "integrable M (\<lambda>w. (ito_S2_sup u V w)^2)"
      using ito_S2_spaceD(3)[OF d(1)] ito_S2_spaceD(3)[OF v_S2[OF u]] by (simp_all add: ito_L2_space_iff)
    have "?m u \<le> (\<integral>w. 2 * ((ito_S2_sup u ?Du w)^2 + (ito_S2_sup u V w)^2) \<partial>M)"
      unfolding ito_S2_moment_def by (rule integral_mono_AE[OF sup_int[OF u] _ bd]) (use iD iV in simp)
    also have "\<dots> = 2 * (ito_S2_moment M u ?Du + ito_S2_moment M u V)"
      unfolding ito_S2_moment_def by (simp only: Bochner_Integration.integral_mult_right_zero Bochner_Integration.integral_add[OF iD iV])
    also have "\<dots> \<le> 2 * (u + 4) * ?e" using add_mono[OF db vb] by (simp add: algebra_simps)
    also have "\<dots> \<le> 2 * (T + 4) * ?e"
    proof (rule mult_right_mono)
      show "2 * (u + 4) \<le> 2 * (T + 4)" using uT by simp
      show "0 \<le> ?e"
        by (intro mult_nonneg_nonneg zero_le_power2) (auto simp: set_lebesgue_integral_def indicator_def intro!: integral_nonneg)
    qed
    also have "\<dots> = 2 * L^2 * (T + 4) * (LINT s:{0..u}|lborel. ?m s)"
      unfolding ito_S2_moment_closed_prefix[OF r2 u] by (simp add: algebra_simps)
    finally show "?m u \<le> 2 * L^2 * (T + 4) * (LINT s:{0..u}|lborel. ?m s)" .
  qed
qed

end

section \<open>Pathwise uniqueness in the local solution class\<close>

lemma brownian_local_strong_solution_on_unique:
  assumes Y: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  let ?stop = "\<lambda>n. ito_stop (brownian_common_state_stop Y Z n)"
  have stopped: "AE w in M. \<forall>t\<in>{0..T}. Y (?stop n t w) w = Z (?stop n t w) w" for n :: nat
  proof -
    obtain R where R_space: "R \<in> picard_S2_space"
      and agree: "AE w in M. \<forall>t\<in>{0..T}. R t w = Y (?stop n t w) w - Z (?stop n t w) w"
      and integrable: "\<And>u. u \<in> {0..T} \<Longrightarrow> set_integrable lborel {0..u} (\<lambda>s. ito_S2_moment M s R)"
      and estimate: "\<And>u. u \<in> {0..T} \<Longrightarrow> ito_S2_moment M u R \<le>
        2 * L^2 * (T + 4) * (LINT s:{0..u}|lborel. ito_S2_moment M s R)"
      by (rule brownian_stopped_difference_prefix_estimate[OF Y Z, of n]) blast
    let ?D = "\<lambda>u. ito_S2_moment M u R"
    let ?C = "2 * L^2 * (T + 4)"
    let ?G = "\<lambda>u. LINT s:{0..u}|lborel. ?D s"
    have T: "T \<in> {0..T}" using horizon_nonnegative by simp
    have C: "0 \<le> ?C" using horizon_nonnegative by (simp add: mult_nonneg_nonneg)
    have hk: "?D integrable_on {0..T}"
      by (rule set_borel_integral_eq_integral(1)[OF integrable[OF T]])
    have cont: "continuous_on {0..T} ?G"
    proof -
      have "continuous_on {0..T} (\<lambda>u. integral {0..u} ?D)"
        by (rule indefinite_integral_continuous_1[OF hk])
      then show ?thesis
      proof (rule continuous_on_cong[OF refl, THEN iffD1, rotated])
        show "integral {0..u} ?D = ?G u" if "u \<in> {0..T}" for u
          by (rule set_borel_integral_eq_integral(2)[OF integrable[OF that], symmetric])
      qed
    qed
    have "?G T \<le> 0 * exp (?C * T)"
    proof (rule ito_prefix_gronwall[OF horizon_nonnegative C cont _ _ _ T])
      fix s assume s: "s \<in> {0..T}"
      show "\<bar>?D s\<bar> \<le> ?C * ?G s"
        using estimate[OF s] by (simp add: abs_of_nonneg)
      show "set_integrable lborel {0<..s} ?D"
        by (rule set_integrable_subset[OF integrable[OF s]]) auto
      have s0: "0 \<le> s" using s by simp
      have "?G s = (LINT u:{0<..s}|lborel. ?D u)"
        using interval_integral_Icc[OF s0, of ?D] interval_integral_Ioc[OF s0, of ?D] by simp
      then show "?G s \<le> 0 + \<bar>LINT u:{0<..s}|lborel. ?D u\<bar>" by simp
    qed
    then have "?G T \<le> 0" by simp
    then have "?C * ?G T \<le> 0" using C by (simp add: mult_nonneg_nonpos)
    with estimate[OF T] have DT: "?D T = 0" using ito_S2_moment_nonneg[of T R] by linarith
    have "(ito_S2_norm T R)^2 = ?D T"
      unfolding ito_S2_moment_def by (rule ito_S2_norm_sq[OF horizon_nonnegative R_space])
    with DT have norm_zero: "ito_S2_norm T R = 0" by simp
    have zero: "AE w in M. \<forall>t\<in>{0..T}. R t w = 0"
      using ito_S2_dist_zero_iff[OF horizon_nonnegative R_space ito_S2_zero, THEN iffD1, OF norm_zero]
      unfolding ito_S2_indistinguishable_def .
    from agree zero show ?thesis by eventually_elim auto
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..T}. Y (?stop n t w) w = Z (?stop n t w) w"
    unfolding AE_all_countable by (rule allI stopped)+
  with brownian_common_state_stop_covers_prefixes[OF Y Z] show ?thesis
  proof eventually_elim
    fix w assume stopped: "\<forall>n::nat. \<forall>t\<in>{0..T}. Y (?stop n t w) w = Z (?stop n t w) w"
      and covers: "\<exists>N. \<forall>n\<ge>N. \<forall>t\<in>{0..T}. ?stop n t w = t"
    then obtain N where "\<forall>t\<in>{0..T}. ?stop N t w = t" by blast
    with stopped[THEN spec, of N] show "\<forall>t\<in>{0..T}. Y t w = Z t w" by simp
  qed
qed

lemma brownian_local_strong_solution_on_exists_unique:
  obtains Y where
    "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    "\<And>Z. ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Z \<Longrightarrow>
      AE w in M. \<forall>t\<in>{0..T}. Y t w = Z t w"
proof -
  obtain Y where finiteY: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    by (rule brownian_strong_solution_on_S2_exists) blast
  have localY: "ito_local_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    by (rule ito_strong_solution_on_imp_local[OF finiteY])
  show thesis by (rule that[OF finiteY localY brownian_local_strong_solution_on_unique[OF localY]])
qed

end

context relative_brownian_motion
begin

lemma brownian_local_strong_solution_unique:
  assumes pic: "\<And>n::nat. brownian_picard W F (real n) \<xi> b \<sigma> L K"
    and Y: "ito_local_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    and Z: "ito_local_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Z"
  shows "AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  note horizons = ito_local_strong_solution_iff_integer_horizons[THEN iffD1, THEN spec]
  have prefix: "AE w in M. \<forall>t\<in>{0..real n}. Y t w = Z t w" for n :: nat
  proof -
    interpret n: brownian_picard W F "real n" \<xi> b \<sigma> L K by (rule pic)
    show ?thesis by (rule n.brownian_local_strong_solution_on_unique[OF horizons[OF Y] horizons[OF Z]])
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

lemma brownian_local_strong_solution_exists_unique:
  assumes pic: "\<And>n::nat. brownian_picard W F (real n) \<xi> b \<sigma> L K"
  obtains Y where
    "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    "ito_local_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    "\<And>Z. ito_local_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Z \<Longrightarrow>
      AE w in M. \<forall>t\<ge>0. Y t w = Z t w"
proof -
  obtain Y where finiteY: "ito_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    by (rule brownian_strong_solution_exists[OF pic]) blast
  have localY: "ito_local_strong_solution M F X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    unfolding ito_local_strong_solution_iff_integer_horizons
  proof
    fix n :: nat
    show "ito_local_strong_solution_on M F X (\<lambda>t _. t) (real n) \<xi> b \<sigma> Y"
      by (rule ito_strong_solution_on_imp_local[OF ito_strong_solutionD[OF finiteY]]) simp
  qed
  show thesis by (rule that[OF finiteY localY brownian_local_strong_solution_unique[OF pic localY]])
qed

end

end
