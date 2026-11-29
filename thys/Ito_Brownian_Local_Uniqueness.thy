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

end

end
