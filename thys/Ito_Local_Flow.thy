theory Ito_Local_Flow
  imports
    Ito_Integral.Ito_Flow
    Ito_Integral.Ito_Dynkin
begin

section \<open>The flow of a locally Lipschitz SDE up to its lifetime\<close>

text \<open>For coefficients that are locally Lipschitz on an open set @{term G}, the solutions
  from every initial value in @{term G} fit together into a flow
  @{text "\<Phi> x t \<omega>"} with lifetime @{text "\<zeta> x \<omega>"}. The flow is jointly progressive in
  initial value, time and outcome. It is continuous in @{text "(x, t)"} on the open
  domain @{text "{(x, t). t < \<zeta> x \<omega>}"}, the lifetime is lower semicontinuous in
  @{term x}, and substituting a random initial value gives the solution from it. The
  construction glues the flows of the globally Lipschitz cut-offs
  (@{thm relative_brownian_motion.ito_flow_exists}) along the compact exhaustion of @{term G}.\<close>

subsection \<open>Auxiliary facts on parametrised paths\<close>

lemma ito_flow_tube:
  fixes f :: "real \<times> real \<Rightarrow> 'b::topological_space"
  assumes D: "openin (top_of_set (UNIV \<times> {0..})) D" and f: "continuous_on D f" and U: "open U"
    and sub: "{x0} \<times> {0..T} \<subseteq> D" and inU: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> T \<Longrightarrow> f (x0, s) \<in> U"
  obtains V where "open V" "x0 \<in> V" "V \<times> {0..T} \<subseteq> D"
    "\<And>x s. x \<in> V \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> T \<Longrightarrow> f (x, s) \<in> U"
proof -
  have o1: "openin (top_of_set D) (D \<inter> f -` U)" by (rule continuous_openin_preimage_gen[OF f U])
  have "openin (top_of_set (UNIV \<times> {0..})) (D \<inter> f -` U)" by (rule openin_trans[OF o1 D])
  then obtain W where W: "open W" "D \<inter> f -` U = (UNIV \<times> {0..}) \<inter> W" by (auto simp: openin_open)
  have "{x0} \<times> {0..T} \<subseteq> W"
  proof (clarsimp)
    fix s assume s: "0 \<le> s" "s \<le> T"
    then have "(x0, s) \<in> D \<inter> f -` U" using sub inU[OF s] by auto
    then show "(x0, s) \<in> W" unfolding W(2) by blast
  qed
  from Elementary_Topology.tube_lemma[OF compact_Icc W(1) this]
  obtain V where V: "x0 \<in> V" "open V" "V \<times> {0..T} \<subseteq> W" by blast
  have "V \<times> {0..T} \<subseteq> D \<inter> f -` U" unfolding W(2) using V(3) by auto
  then show thesis by (intro that[OF V(2,1)]) (auto simp: subset_iff)
qed

lemma ito_exit_time_ge:
  assumes "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> T \<Longrightarrow> Y s w \<in> U"
  shows "ennreal T \<le> ito_exit_time Y U w"
  unfolding ito_exit_time_INF
proof (rule INF_greatest)
  fix s assume "s \<in> {t. 0 \<le> t \<and> Y t w \<notin> U}"
  then have "0 \<le> s" "Y s w \<notin> U" by auto
  then have "T \<le> s" using assms by force
  then show "ennreal T \<le> ennreal s" by (rule ennreal_leI)
qed

lemma ennreal_less_between:
  assumes "ennreal t < e" "0 \<le> t"
  obtains t' where "t < t'" "ennreal t' < e"
proof -
  obtain z where z: "ennreal t < z" "z < e" using dense[OF assms(1)] by blast
  have "z < top" by (rule less_le_trans[OF z(2) top_greatest])
  then have zt: "z = ennreal (enn2real z)" by simp
  have "t < enn2real z" using z(1) assms(2) by (subst (asm) zt) (simp add: ennreal_less_iff)
  then show thesis using z(2) zt by (intro that[of "enn2real z"]) simp_all
qed


lemma Rats_tendsto_open:
  fixes x :: real
  assumes "open S" "x \<in> S"
  obtains q where "\<And>k. q k \<in> \<rat>" "\<And>k. q k \<in> S" "q \<longlonglongrightarrow> x"
proof -
  obtain e where e: "0 < e" "ball x e \<subseteq> S" using assms openE by blast
  have "\<forall>k::nat. \<exists>r. r \<in> \<rat> \<and> x < r \<and> r < x + e / Suc k"
    using Rats_dense_in_real e(1) by (metis add.right_neutral add_less_cancel_left divide_pos_pos of_nat_0_less_iff zero_less_Suc)
  then obtain q where q: "\<forall>k. q k \<in> \<rat> \<and> x < q k \<and> q k < x + e / Suc k"
    by (rule choice[THEN exE]) blast
  have qS: "q k \<in> S" for k
  proof -
    have "e / Suc k \<le> e" using e(1) by (simp add: divide_le_eq)
    then have "dist x (q k) < e" using q by (simp add: dist_real_def) (smt (verit))
    then show ?thesis using e(2) by auto
  qed
  have "(\<lambda>k. e / Suc k) \<longlonglongrightarrow> 0" by (rule LIMSEQ_Suc[OF lim_const_over_n])
  then have "(\<lambda>k. x + e / Suc k) \<longlonglongrightarrow> x + 0" by (intro tendsto_add tendsto_const)
  have "q \<longlonglongrightarrow> x"
  proof (rule tendsto_sandwich[where f = "\<lambda>_. x" and h = "\<lambda>k. x + e / Suc k"])
    show "\<forall>\<^sub>F n in sequentially. x \<le> q n" using q by (simp add: less_imp_le)
    show "\<forall>\<^sub>F n in sequentially. q n \<le> x + e / Suc n" using q by (simp add: less_imp_le)
  qed (use \<open>(\<lambda>k. x + e / Suc k) \<longlonglongrightarrow> x + 0\<close> in simp_all)
  then show thesis using q qS by (intro that) auto
qed

lemma ito_flow_agree_extend:
  fixes Y Z :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes D: "openin (top_of_set (UNIV \<times> {0..})) D"
    and cY: "continuous_on D (\<lambda>(x, t). Y x t w)"
    and cZ: "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Z x t w)"
    and U: "open U" and S: "open S" "x \<in> S"
    and dom: "\<And>s. 0 \<le> s \<Longrightarrow> ennreal s < ito_exit_time (Y x) U w \<Longrightarrow> (x, s) \<in> D"
    and dom_exit: "ito_exit_time (Y x) U w < \<infinity> \<Longrightarrow> (x, enn2real (ito_exit_time (Y x) U w)) \<in> D"
    and init: "Y x 0 w = Z x 0 w"
    and rat: "\<And>q t. q \<in> \<rat> \<Longrightarrow> q \<in> S \<Longrightarrow> 0 \<le> t \<Longrightarrow> ennreal t \<le> ito_exit_time (Y q) U w \<Longrightarrow>
      Y q t w = Z q t w"
    and t: "0 \<le> t" "ennreal t \<le> ito_exit_time (Y x) U w"
  shows "Y x t w = Z x t w"
proof -
  have before: "Y x t w = Z x t w" if t0: "0 \<le> t" and lt: "ennreal t < ito_exit_time (Y x) U w" for t
  proof -
    obtain t' where t': "t < t'" "ennreal t' < ito_exit_time (Y x) U w"
      by (rule ennreal_less_between[OF lt t0])
    have lt': "ennreal s < ito_exit_time (Y x) U w" if "s \<le> t'" for s
      using that t'(2) by (meson ennreal_leI le_less_trans)
    have sub: "{x} \<times> {0..t'} \<subseteq> D" using dom lt' by auto
    have inU: "(\<lambda>(x, t). Y x t w) (x, s) \<in> U" if "0 \<le> s" "s \<le> t'" for s
      using ito_exit_time_before[OF that(1) lt'[OF that(2)]] by simp
    obtain V where V: "open V" "x \<in> V" "V \<times> {0..t'} \<subseteq> D"
      "\<And>x' s. x' \<in> V \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> t' \<Longrightarrow> Y x' s w \<in> U"
      by (rule ito_flow_tube[OF D cY U sub inU]) auto
    obtain q where q: "\<And>k. q k \<in> \<rat>" "\<And>k. q k \<in> V \<inter> S" "q \<longlonglongrightarrow> x"
      by (rule Rats_tendsto_open[of "V \<inter> S" x]) (use V S in auto)
    have eq: "Y (q k) t w = Z (q k) t w" for k
    proof (rule rat[OF q(1)])
      show "q k \<in> S" using q(2) by blast
      show "0 \<le> t" by (rule t0)
      have "ennreal t' \<le> ito_exit_time (Y (q k)) U w"
        by (rule ito_exit_time_ge) (use V(4) q(2) in auto)
      then show "ennreal t \<le> ito_exit_time (Y (q k)) U w"
        using t'(1) by (meson ennreal_leI less_imp_le order_trans)
    qed
    have tx: "(x, t) \<in> D" using sub t0 t'(1) by auto
    have qD: "(q k, t) \<in> D" for k using V(3) q(2) t0 t'(1) by auto
    have l1: "(\<lambda>k. Y (q k) t w) \<longlonglongrightarrow> Y x t w"
      using continuous_on_tendsto_compose[OF cY tendsto_Pair[OF q(3) tendsto_const[of t]] tx] qD by simp
    have l2: "(\<lambda>k. Z (q k) t w) \<longlonglongrightarrow> Z x t w"
      using continuous_on_tendsto_compose[OF cZ tendsto_Pair[OF q(3) tendsto_const[of t]]] t0 by simp
    show ?thesis using LIMSEQ_unique[OF l1] l2 eq by simp
  qed
  show ?thesis
  proof (cases "ennreal t < ito_exit_time (Y x) U w")
    case True then show ?thesis by (rule before[OF t(1)])
  next
    case False
    then have e: "ito_exit_time (Y x) U w = ennreal t" using t(2) by simp
    show ?thesis
    proof (cases "t = 0")
      case True then show ?thesis using init by simp
    next
      case False
      then have tpos: "0 < t" using t(1) by simp
      have tD: "(x, t) \<in> D" using dom_exit e t(1) by simp
      have ev: "eventually (\<lambda>s. 0 \<le> s \<and> ennreal s < ito_exit_time (Y x) U w) (at_left t)"
        using eventually_at_left_real[OF tpos]
        by eventually_elim (use e in \<open>auto simp: ennreal_less_iff\<close>)
      have evD: "eventually (\<lambda>s. (x, s) \<in> D) (at_left t)"
        using ev by eventually_elim (use dom in blast)
      have evU: "eventually (\<lambda>s. (x, s) \<in> UNIV \<times> {0..}) (at_left t)"
        using ev by eventually_elim auto
      have l1: "((\<lambda>s. Y x s w) \<longlongrightarrow> Y x t w) (at_left t)"
        using continuous_on_tendsto_compose[OF cY tendsto_Pair[OF tendsto_const tendsto_ident_at] tD evD]
        by simp
      have l2: "((\<lambda>s. Z x s w) \<longlongrightarrow> Z x t w) (at_left t)"
        using continuous_on_tendsto_compose[OF cZ tendsto_Pair[OF tendsto_const tendsto_ident_at] _ evU] t(1)
        by simp
      have ev2: "eventually (\<lambda>s. Z x s w = Y x s w) (at_left t)"
        using ev by eventually_elim (use before in auto)
      have "((\<lambda>s. Y x s w) \<longlongrightarrow> Z x t w) (at_left t)" by (rule Lim_transform_eventually[OF l2 ev2])
      then show ?thesis using tendsto_unique[OF trivial_limit_at_left_real l1] by simp
    qed
  qed
qed

lemma ito_exit_time_lsc:
  fixes Y :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes cont: "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Y x t w)" and U: "open U"
    and lt: "ennreal t < ito_exit_time (Y x0) U w"
  obtains V where "open V" "x0 \<in> V" "\<And>x. x \<in> V \<Longrightarrow> ennreal t < ito_exit_time (Y x) U w"
proof -
  have e0: "ennreal (max 0 t) = ennreal t" by (simp add: ennreal_max_0)
  obtain t' where t': "max 0 t < t'" "ennreal t' < ito_exit_time (Y x0) U w"
    by (rule ennreal_less_between[of "max 0 t"]) (use lt e0 in simp_all)
  have lt': "ennreal s < ito_exit_time (Y x0) U w" if "s \<le> t'" for s
    using that t'(2) by (meson ennreal_leI le_less_trans)
  have D: "openin (top_of_set (UNIV \<times> {0::real..})) (UNIV \<times> {0..})" by simp
  have inU: "(\<lambda>(x, t). Y x t w) (x0, s) \<in> U" if "0 \<le> s" "s \<le> t'" for s
    using ito_exit_time_before[OF that(1) lt'[OF that(2)]] by simp
  obtain V where V: "open V" "x0 \<in> V" "\<And>x s. x \<in> V \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> t' \<Longrightarrow> Y x s w \<in> U"
    by (rule ito_flow_tube[OF D cont U _ inU]) auto
  show thesis
  proof (rule that[OF V(1,2)])
    fix x assume "x \<in> V"
    then have "ennreal t' \<le> ito_exit_time (Y x) U w" by (intro ito_exit_time_ge) (use V(3) in auto)
    moreover have "ennreal t < ennreal t'" using t' e0 by (metis ennreal_lessI max.strict_boundedE)
    ultimately show "ennreal t < ito_exit_time (Y x) U w" by simp
  qed
qed

lemma jointly_measurable_flow_trunc:
  fixes Y :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes cont: "\<And>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Y x t w)"
    and meas: "\<And>x s. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> Y x s \<in> borel_measurable N" and t: "0 \<le> t"
  shows "(\<lambda>(x, s, w). Y x (min t (max 0 s)) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M N)"
proof (rule jointly_measurable_continuous_xt[where f = "\<lambda>x s w. Y x (min t (max 0 s)) w"])
  show "(\<lambda>w. Y x (min t (max 0 s)) w) \<in> borel_measurable N" for x s
    using meas[of "min t (max 0 s)" x] t by simp
  fix w
  have c: "continuous_on UNIV (\<lambda>p::real \<times> real. (fst p, min t (max 0 (snd p))))" by (intro continuous_intros)
  have "continuous_on UNIV (\<lambda>p::real \<times> real. (\<lambda>(x, t). Y x t w) (fst p, min t (max 0 (snd p))))"
    by (rule continuous_on_compose2[OF cont[of w] c]) (use t in auto)
  then show "continuous_on UNIV (\<lambda>p. Y (fst p) (min t (max 0 (snd p))) w)" by simp
qed

lemma jointly_measurable_flow_at:
  fixes Y :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes cont: "\<And>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Y x t w)"
    and meas: "\<And>x s. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> Y x s \<in> borel_measurable N" and q: "0 \<le> q" "q \<le> t"
  shows "(\<lambda>p. Y (fst p) q (snd p)) \<in> borel_measurable (borel \<Otimes>\<^sub>M N)"
proof -
  have pm: "(\<lambda>p. (fst p, q, snd p)) \<in> borel \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M N" by measurable
  have t: "0 \<le> t" using q by linarith
  have jm: "(\<lambda>(x, s, w). Y x (min t (max 0 s)) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M N)"
    by (rule jointly_measurable_flow_trunc[OF cont]) (use meas t in auto)
  have "min t (max 0 q) = q" using q by simp
  with measurable_compose[OF pm jm] show ?thesis by (simp add: case_prod_unfold)
qed

lemma jointly_measurable_exit_le:
  fixes Y :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes cont: "\<And>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Y x t w)"
    and meas: "\<And>x s. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> Y x s \<in> borel_measurable N"
    and U: "open U" and r: "0 \<le> r" "r \<le> t"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M N) (\<lambda>p. ito_exit_time (Y (fst p)) U (snd p) \<le> ennreal r)"
proof (cases "U = UNIV")
  case True then show ?thesis by simp
next
  case False
  let ?Q = "insert r (\<rat> \<inter> {0..r})"
  have C: "closed (- U)" "- U \<noteq> {}" using U False by auto
  have cY: "continuous_on {0..} (\<lambda>s. Y x s w)" for x w
  proof -
    have "continuous_on {0..} (\<lambda>s. (\<lambda>(x, t). Y x t w) (x, s))"
      by (rule continuous_on_compose2[OF cont[of w]]) (auto intro!: continuous_intros)
    then show ?thesis by simp
  qed
  have eq: "(ito_exit_time (Y (fst p)) U (snd p) \<le> ennreal r) \<longleftrightarrow>
      (\<forall>n::nat. \<exists>q\<in>?Q. infdist (Y (fst p) q (snd p)) (- U) < inverse (real (Suc n)))" for p
    unfolding ito_exit_time_def by (rule ito_hitting_time_le_iff_rat[OF cY C r(1)])
  have m: "(\<lambda>p. infdist (Y (fst p) q (snd p)) (- U)) \<in> borel_measurable (borel \<Otimes>\<^sub>M N)" if "q \<in> ?Q" for q
  proof -
    have "(\<lambda>p. Y (fst p) q (snd p)) \<in> borel_measurable (borel \<Otimes>\<^sub>M N)"
      by (rule jointly_measurable_flow_at[OF cont meas]) (use that r in auto)
    then show ?thesis
      by (rule measurable_compose[OF _ borel_measurable_continuous_onI]) (intro continuous_on_infdist continuous_on_id)
  qed
  have cQ: "countable ?Q" by (simp add: countable_rat)
  show ?thesis unfolding eq
    by (intro pred_intros_countable measurable_pred_countable(2)[OF cQ]) (use m in measurable)
qed

lemma ito_lsde_glue_joint_measurable:
  fixes Yn :: "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes cont: "\<And>n w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Yn n x t w)"
    and meas: "\<And>n x s. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> Yn n x s \<in> borel_measurable N"
    and U: "\<And>n. open (Us n)" and t: "0 \<le> t" and B: "B \<in> sets N"
  shows "(\<lambda>(x, s, w). if w \<in> B then ito_lsde_glue (\<lambda>n. Yn n x) (\<lambda>n. ito_exit_time (Yn n x) (Us n)) (\<lambda>_. x) s w
      else x) \<in> borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N)"
proof -
  let ?P = "borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N"
  let ?e = "\<lambda>n x w. ito_exit_time (Yn n x) (Us n) w"
  have mt: "(\<lambda>p. min (ennreal t) (?e n (fst p) (snd p))) \<in> borel_measurable (borel \<Otimes>\<^sub>M N)" for n
  proof (rule borel_measurableI_le)
    fix y :: ennreal
    show "{p \<in> space (borel \<Otimes>\<^sub>M N). min (ennreal t) (?e n (fst p) (snd p)) \<le> y} \<in> sets (borel \<Otimes>\<^sub>M N)"
    proof (cases y rule: ennreal_cases)
      case (real r)
      show ?thesis
      proof (cases "t \<le> r")
        case True
        then have "{p \<in> space (borel \<Otimes>\<^sub>M N). min (ennreal t) (?e n (fst p) (snd p)) \<le> y} = space (borel \<Otimes>\<^sub>M N)"
          using real by (auto simp: min_le_iff_disj ennreal_leI)
        then show ?thesis by simp
      next
        case False
        then have "{p \<in> space (borel \<Otimes>\<^sub>M N). min (ennreal t) (?e n (fst p) (snd p)) \<le> y} =
            {p \<in> space (borel \<Otimes>\<^sub>M N). ?e n (fst p) (snd p) \<le> ennreal r}"
          using real by (auto simp: min_le_iff_disj ennreal_le_iff)
        moreover have "Measurable.pred (borel \<Otimes>\<^sub>M N) (\<lambda>p. ?e n (fst p) (snd p) \<le> ennreal r)"
          by (rule jointly_measurable_exit_le[OF cont meas U]) (use real False in auto)
        ultimately show ?thesis by (simp add: pred_def)
      qed
    next
      case top
      then show ?thesis by simp
    qed
  qed
  have g: "(\<lambda>(x, s, w). Yn n x (min t (max 0 s)) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M N)" for n
    by (rule jointly_measurable_flow_trunc[OF cont]) (use meas t in auto)
  have sm: "(\<lambda>p. fst (snd p)) \<in> ?P \<rightarrow>\<^sub>M (borel :: real measure)"
    by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
  have pm: "(\<lambda>p. (fst p, snd (snd p))) \<in> ?P \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M N" by measurable
  have em: "(\<lambda>p. min (ennreal t) (?e n (fst p) (snd (snd p)))) \<in> borel_measurable ?P" for n
    using measurable_compose[OF pm mt[of n]] by simp
  have hm: "(\<lambda>p. (fst p, enn2real (min (ennreal (fst (snd p))) (min (ennreal t) (?e n (fst p) (snd (snd p))))),
      snd (snd p))) \<in> ?P \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M N" for n
    using sm em[of n] by measurable
  have stp: "min t (enn2real (min (ennreal s) (min (ennreal t) c))) = enn2real (min (ennreal s) c)"
    if "0 \<le> s" "s \<le> t" for s and c :: ennreal
  proof -
    have st: "ennreal s \<le> ennreal t" using that by (simp add: ennreal_leI)
    have m: "min (ennreal s) (min (ennreal t) c) = min (ennreal s) c" using st by (auto simp: min_def)
    have "enn2real (min (ennreal s) c) \<le> s"
    proof (cases "ennreal s \<le> c")
      case True then show ?thesis using that by simp
    next
      case False
      then have "c \<le> ennreal s" by simp
      then have "enn2real c \<le> enn2real (ennreal s)" by (intro enn2real_mono) simp_all
      then show ?thesis using False that by (simp add: min_def)
    qed
    then show ?thesis unfolding m using that by simp
  qed
  have f: "(\<lambda>p. Yn n (fst p) (ito_stop (\<lambda>w. ?e n (fst p) w) (fst (snd p)) (snd (snd p))) (snd (snd p)))
      \<in> borel_measurable ?P" for n
  proof -
    have "(\<lambda>p. (\<lambda>(x, s, w). Yn n x (min t (max 0 s)) w)
        (fst p, enn2real (min (ennreal (fst (snd p))) (min (ennreal t) (?e n (fst p) (snd (snd p))))), snd (snd p)))
        \<in> borel_measurable ?P"
      by (rule measurable_compose[OF hm g])
    then show ?thesis
    proof (rule measurable_cong[THEN iffD1, rotated])
      fix p :: "real \<times> real \<times> 'a" assume "p \<in> space ?P"
      then have "0 \<le> fst (snd p)" "fst (snd p) \<le> t" by (auto simp: space_pair_measure)
      then show "(\<lambda>(x, s, w). Yn n x (min t (max 0 s)) w)
          (fst p, enn2real (min (ennreal (fst (snd p))) (min (ennreal t) (?e n (fst p) (snd (snd p))))), snd (snd p)) =
          Yn n (fst p) (ito_stop (\<lambda>w. ?e n (fst p) w) (fst (snd p)) (snd (snd p))) (snd (snd p))"
        by (simp add: stp ito_stop_def)
    qed
  qed
  have x': "(\<lambda>p. fst p) \<in> borel_measurable ?P" by measurable
  have pB: "Measurable.pred ?P (\<lambda>p. snd (snd p) \<in> B)" using B by measurable
  have pc: "Measurable.pred ?P (\<lambda>p. convergent (\<lambda>n. Yn n (fst p) (ito_stop (\<lambda>w. ?e n (fst p) w) (fst (snd p)) (snd (snd p))) (snd (snd p))))"
    unfolding pred_def
    apply (simp only: Cauchy_convergent_iff[symmetric])
    by (rule sets_Collect_Cauchy[OF f])
  have lm: "(\<lambda>p. Topological_Spaces.lim (\<lambda>n. Yn n (fst p) (ito_stop (\<lambda>w. ?e n (fst p) w) (fst (snd p)) (snd (snd p))) (snd (snd p))))
      \<in> borel_measurable ?P"
    by (rule borel_measurable_lim_metric[OF f])
  have "(\<lambda>p. if snd (snd p) \<in> B \<and> convergent (\<lambda>n. Yn n (fst p) (ito_stop (\<lambda>w. ?e n (fst p) w) (fst (snd p)) (snd (snd p))) (snd (snd p)))
      then Topological_Spaces.lim (\<lambda>n. Yn n (fst p) (ito_stop (\<lambda>w. ?e n (fst p) w) (fst (snd p)) (snd (snd p))) (snd (snd p))) else fst p)
      \<in> borel_measurable ?P"
    by (rule measurable_If[OF lm x']) (rule pred_intros_logic(3)[OF pB pc, unfolded pred_def])
  then show ?thesis
    by (rule iffD2[OF measurable_cong, rotated]) (auto simp: ito_lsde_glue_def case_prod_unfold)
qed

lemma ito_lipschitz_coeffs_of_lipschitz:
  assumes "L-lipschitz_on UNIV f" "L-lipschitz_on UNIV g"
  shows "\<exists>L K. ito_lipschitz_coeffs (\<lambda>_. f) (\<lambda>_. g) L K"
proof -
  have L0: "0 \<le> L" by (rule lipschitz_on_nonneg[OF assms(1)])
  let ?K = "L + \<bar>f 0\<bar> + \<bar>g 0\<bar>"
  have lf: "\<bar>f x - f y\<bar> \<le> L * \<bar>x - y\<bar>" "\<bar>g x - g y\<bar> \<le> L * \<bar>x - y\<bar>" for x y
    using lipschitz_onD[OF assms(1), of x y] lipschitz_onD[OF assms(2), of x y] by (simp_all add: dist_real_def)
  have gr: "\<bar>f x\<bar> \<le> ?K * (1 + \<bar>x\<bar>) \<and> \<bar>g x\<bar> \<le> ?K * (1 + \<bar>x\<bar>)" for x
  proof -
    have "\<bar>f x\<bar> \<le> \<bar>f 0\<bar> + L * \<bar>x\<bar>" "\<bar>g x\<bar> \<le> \<bar>g 0\<bar> + L * \<bar>x\<bar>" using lf[of x 0] by auto
    moreover have "\<bar>f 0\<bar> + L * \<bar>x\<bar> \<le> ?K * (1 + \<bar>x\<bar>)" "\<bar>g 0\<bar> + L * \<bar>x\<bar> \<le> ?K * (1 + \<bar>x\<bar>)"
      using L0 by (auto simp: algebra_simps intro!: add_mono mult_left_mono add_nonneg_nonneg mult_nonneg_nonneg)
    ultimately show ?thesis by linarith
  qed
  have "ito_lipschitz_coeffs (\<lambda>_. f) (\<lambda>_. g) L ?K"
    unfolding ito_lipschitz_coeffs_def using L0 lf gr by auto
  then show ?thesis by blast
qed

context relative_brownian_motion
begin

subsection \<open>Solutions with all pathwise properties\<close>

text \<open>The conclusions of @{thm relative_brownian_motion.ito_lsde_exists}, for an initial value @{term \<xi>}. All
  pathwise properties hold for every outcome.\<close>

definition ito_lsde_props ::
  "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_props G b \<sigma> \<xi> Y \<zeta> \<longleftrightarrow>
    ito_lsde_solution M (ito_augment M F) X G \<xi> b \<sigma> Y \<zeta> \<and>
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

lemma ito_lsde_props_exist:
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "\<xi> \<in> borel_measurable (ito_augment M F 0)"
    "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  shows "\<exists>Y \<zeta>. ito_lsde_props G b \<sigma> \<xi> Y \<zeta>"
  by (rule ito_lsde_exists[OF assms]) (unfold ito_lsde_props_def, blast)

lemma ito_lsde_props_process:
  assumes "ito_lsde_props G b \<sigma> \<xi> Y \<zeta>" "open G" "ito_lsde_coeffs G b \<sigma>" "\<And>w. \<xi> w \<in> G"
  shows "ito_lsde_process W F G b \<sigma> \<xi> Y \<zeta>"
  using assms unfolding ito_lsde_props_def
  by (intro ito_lsde_process.intro relative_brownian_motion_axioms ito_lsde_process_axioms.intro) blast+

subsection \<open>Flows\<close>

text \<open>A flow: a solution from every initial value in @{term G}, jointly progressive in
  the initial value (the lifetime is a jointly measurable stopping time), continuous on
  the domain of definition, with lower semicontinuous lifetime.\<close>

definition ito_lsde_flow ::
  "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow>
    (real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> ennreal) \<Rightarrow> bool" where
  "ito_lsde_flow G b \<sigma> \<Phi> \<zeta> \<longleftrightarrow>
    (\<forall>x\<in>G. ito_lsde_props G b \<sigma> (\<lambda>_. x) (\<Phi> x) (\<zeta> x)) \<and>
    (\<forall>t\<ge>0. (\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable
       (restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)) \<and>
    (\<forall>t\<ge>0. {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t} \<in>
       sets (restrict_space borel G \<Otimes>\<^sub>M ito_augment M F t)) \<and>
    (\<forall>w. continuous_on {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>(x, t). \<Phi> x t w)) \<and>
    (\<forall>w t. open {x \<in> G. ennreal t < \<zeta> x w})"

lemma ito_lsde_flow_measurable:
  assumes "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
  shows "(\<lambda>(x, t, w). \<Phi> x (max 0 t) w) \<in>
      borel_measurable (restrict_space borel G \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M)"
    and "(\<lambda>(x, w). \<zeta> x w) \<in> borel_measurable (restrict_space borel G \<Otimes>\<^sub>M M)"
  \<comment> \<open>Sketch. From the progressive conjuncts, as in sde_path_measurable of SdL
    (piecewise on {..n} \<times> \<dots>, ito_augment M F t is a subalgebra of M) and
    borel_measurableI_le for \<zeta> (sets of ito_augment M F t are sets of M).\<close>
proof -
  interpret A: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have id: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M ito_augment M F t" for t
    by (rule measurable_from_subalg[OF A.subalgebra_F measurable_ident_sets]) simp
  have \<Phi>m: "(\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable
      (restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M F t)" if "0 \<le> t" for t
    using assms that unfolding ito_lsde_flow_def by blast
  have mp: "(\<lambda>(x, t, w). (x, min (real n) (max 0 t), w)) \<in>
      restrict_space borel G \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M
      restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..real n} \<Otimes>\<^sub>M ito_augment M F (real n)" for n :: nat
    unfolding case_prod_unfold
    by (intro measurable_Pair measurable_restrict_space2 measurable_compose[OF measurable_snd measurable_snd]
        measurable_compose[OF _ id] measurable_fst)
      (auto intro!: measurable_compose[OF measurable_snd measurable_fst])
  have fn: "(\<lambda>(x, t, w). \<Phi> x (min (real n) (max 0 t)) w) \<in>
      borel_measurable (restrict_space borel G \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M)" for n :: nat
    using measurable_compose[OF mp \<Phi>m] by (simp add: case_prod_unfold)
  show "(\<lambda>(x, t, w). \<Phi> x (max 0 t) w) \<in>
      borel_measurable (restrict_space borel G \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M)"
  proof (rule borel_measurable_LIMSEQ_metric[OF fn])
    fix p :: "real \<times> real \<times> 'a"
    obtain n0 :: nat where "max 0 (fst (snd p)) \<le> real n0" using real_arch_simple by blast
    then have "\<forall>n\<ge>n0. min (real n) (max 0 (fst (snd p))) = max 0 (fst (snd p))"
      by (auto simp: min_def)
    then show "(\<lambda>n. (\<lambda>(x, t, w). \<Phi> x (min (real n) (max 0 t)) w) p) \<longlonglongrightarrow> (\<lambda>(x, t, w). \<Phi> x (max 0 t) w) p"
      by (intro tendsto_eventually) (auto simp: case_prod_unfold eventually_sequentially intro!: exI[of _ n0])
  qed
  show "(\<lambda>(x, w). \<zeta> x w) \<in> borel_measurable (restrict_space borel G \<Otimes>\<^sub>M M)"
  proof (rule borel_measurableI_le)
    fix y :: ennreal
    show "{p \<in> space (restrict_space borel G \<Otimes>\<^sub>M M). (\<lambda>(x, w). \<zeta> x w) p \<le> y} \<in>
        sets (restrict_space borel G \<Otimes>\<^sub>M M)"
    proof (cases y rule: ennreal_cases)
      case (real r)
      have S: "{(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal r} \<in>
          sets (restrict_space borel G \<Otimes>\<^sub>M ito_augment M F r)"
        using assms real(1) unfolding ito_lsde_flow_def by blast
      have idp: "(\<lambda>p. p) \<in> restrict_space borel G \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M restrict_space borel G \<Otimes>\<^sub>M ito_augment M F r"
        unfolding measurable_pair_iff by (simp add: comp_def measurable_compose[OF measurable_snd id])
      have "(\<lambda>p. p) -` {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal r} \<inter>
          space (restrict_space borel G \<Otimes>\<^sub>M M) \<in> sets (restrict_space borel G \<Otimes>\<^sub>M M)"
        by (rule measurable_sets[OF idp S])
      moreover have "{p \<in> space (restrict_space borel G \<Otimes>\<^sub>M M). (\<lambda>(x, w). \<zeta> x w) p \<le> y} =
          (\<lambda>p. p) -` {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal r} \<inter>
          space (restrict_space borel G \<Otimes>\<^sub>M M)"
        using real(2) by (auto simp: space_pair_measure space_restrict_space)
      ultimately show ?thesis by simp
    next
      case top
      then show ?thesis by simp
    qed
  qed
qed

theorem ito_lsde_flow_exists:
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>"
  obtains \<Phi> \<zeta> where "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
  \<comment> \<open>Sketch. U_n = ito_lsde_exhaust G n, K_n = closure U_n (compact, \<subseteq> G);
    b_n, \<sigma>_n = ito_lsde_cutoff K_n b \<sigma> (globally Lipschitz, bounded growth: ito_lipschitz_coeffs
    for \<lambda>_. b_n); flows \<Phi>_n from ito_flow_exists (A = ito_augment M F).
    (1) Consistency: for each rational x, \<Phi>_n x = \<Phi>_(n+1) x up to the exit time of \<Phi>_n x from U_n,
    almost surely (pathwise uniqueness for Lipschitz SDEs up to a stopping time, as used in
    ito_lsde_exists: brownian_common_state_stop / the agreement lemmas of
    Ito_Local_Lipschitz_SDE). Off one null set N, all rationals and all n at once.
    (2) Off N it holds for every x \<in> G: exit times from open sets are lower semicontinuous
    in x (paths depend continuously on x uniformly on compact time intervals), so for
    t < \<tau>_n(x) the agreement passes to the limit along rationals x_k \<rightarrow> x.
    (3) \<Phi> x t w = \<Phi>_n x t w for t < \<tau>_n x w (any n), \<zeta> x w = SUP n. \<tau>_n x w, frozen value
    after \<zeta> as in ito_lsde_exists (the left limit when it exists, else a fixed point of
    closure G, chosen measurably). On N: \<Phi> x t w = x, \<zeta> x w = \<infinity>.
    (4) Each \<Phi> x satisfies ito_lsde_props: compare with ito_lsde_exists from \<lambda>_. x
    (uniqueness up to every exit, ito_lsde_unique) or re-run its pathwise arguments.
    (5) Joint progressivity: \<tau>_n is a jointly measurable hitting time of a closed set by a
    process continuous in (x, t) (rational-time representation as in
    ito_hitting_time_le_iff_rat, now jointly in x); \<Phi>_n is jointly progressive by
    jointly_measurable_continuous_xt applied in ito_augment M F t.
    (6) Continuity on the domain and openness of {t < \<zeta>}: from (2), lower semicontinuity of
    each \<tau>_n and the continuity of \<Phi>_n.\<close>
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?U = "ito_lsde_exhaust G"
  let ?b = "ito_lsde_bn G b \<sigma>" and ?s = "ito_lsde_sn G b \<sigma>"
  have "\<exists>\<Psi>. ito_flow (\<lambda>_. ?b n) (\<lambda>_. ?s n) \<Psi>" for n
  proof -
    obtain L where L: "L-lipschitz_on UNIV (?b n)" "L-lipschitz_on UNIV (?s n)"
      by (rule ito_lsde_bn_lipschitz[OF G coeffs])
    obtain L' K' where "ito_lipschitz_coeffs (\<lambda>_. ?b n) (\<lambda>_. ?s n) L' K'"
      using ito_lipschitz_coeffs_of_lipschitz[OF L] by blast
    then show ?thesis using ito_flow_exists by metis
  qed
  then obtain \<Psi> where \<Psi>: "\<And>n. ito_flow (\<lambda>_. ?b n) (\<lambda>_. ?s n) (\<Psi> n)" by metis
  have sol: "\<And>n x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. ?b n) (\<lambda>_. ?s n) (\<Psi> n x)"
    and init: "\<And>n x w. \<Psi> n x 0 w = x"
    and cxt: "\<And>n w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Psi> n x t w)"
    using \<Psi> unfolding ito_flow_def by blast+
  have cpath: "continuous_on {0..} (\<lambda>t. \<Psi> n x t w)" for n x w
  proof -
    have "continuous_on {0..} (\<lambda>t. (\<lambda>(x, t). \<Psi> n x t w) (x, t))"
      by (rule continuous_on_compose2[OF cxt[of n w]]) (auto intro!: continuous_intros)
    then show ?thesis by simp
  qed
  have ad: "adapted ?A (\<Psi> n x) borel" for n x by (rule ito_strong_solution_adapted[OF sol])
  have meas: "\<Psi> n x s \<in> borel_measurable (?A t)" if "0 \<le> s" "s \<le> t" for n x s t
    by (rule A.measurable_F_mono[OF that(2) adaptedD[OF ad that(1)]])
  have L2: "(\<lambda>_::'a. x) \<in> ito_L2_space M" for x by (simp add: ito_L2_space_iff)
  have consx: "AE w in M. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w \<longrightarrow>
      \<Psi> m x t w = \<Psi> n x t w" for x
    by (rule ito_lsde_seq_consistent[where Yn = "\<lambda>n. \<Psi> n x", OF G coeffs L2 sol cpath])
  have "AE w in M. \<forall>x\<in>\<rat>. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w \<longrightarrow>
      \<Psi> m x t w = \<Psi> n x t w"
    unfolding AE_ball_countable[OF countable_rat] using consx by blast
  then obtain N where N: "N \<in> null_sets M"
    "{w \<in> space M. \<not> (\<forall>x\<in>\<rat>. \<forall>n m t. n \<le> m \<longrightarrow> 0 \<le> t \<longrightarrow> ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w \<longrightarrow>
      \<Psi> m x t w = \<Psi> n x t w)} \<subseteq> N"
    by (rule AE_E) blast
  let ?B = "space M - N"
  have D0: "openin (top_of_set (UNIV \<times> {0::real..})) (UNIV \<times> {0..})" by simp
  have cons: "\<Psi> m x t w = \<Psi> n x t w"
    if w: "w \<in> ?B" and nm: "n \<le> m" and t: "0 \<le> t" "ennreal t \<le> ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w" for x w n m t
  proof -
    have "\<Psi> n x t w = \<Psi> m x t w"
    proof (rule ito_flow_agree_extend[OF D0 cxt cxt open_ito_lsde_exhaust open_UNIV UNIV_I])
      show "ennreal t \<le> ito_exit_time (\<Psi> n x) (?U n) w" using t(2) by (simp add: ito_lsde_tau_def)
      fix q t' assume q: "q \<in> \<rat>" and t': "0 \<le> t'" "ennreal t' \<le> ito_exit_time (\<Psi> n q) (?U n) w"
      have "w \<in> space M" "w \<notin> N" using w by auto
      then show "\<Psi> n q t' w = \<Psi> m q t' w" using N(2) q t' nm by (fastforce simp: ito_lsde_tau_def)
    qed (simp_all add: init t(1))
    then show ?thesis by simp
  qed
  have path: "ito_lsde_path G (\<lambda>_. x) {x} (\<lambda>n. \<Psi> n x) w" if x: "x \<in> G" and w: "w \<in> ?B" for x w
    by (unfold_locales) (use G x cpath init cons[OF w] in auto)
  define \<Phi> where "\<Phi> x = (\<lambda>t w. if w \<in> ?B then ito_lsde_glue (\<lambda>n. \<Psi> n x) (ito_lsde_tau G (\<lambda>n. \<Psi> n x)) (\<lambda>_. x) t w
    else (\<lambda>_::'a. x) w)" for x
  define \<zeta> where "\<zeta> x = (\<lambda>w. if w \<in> ?B then (\<Squnion>n. ito_lsde_tau G (\<lambda>n. \<Psi> n x) n w) else \<infinity>)" for x
  have props: "ito_lsde_props G b \<sigma> (\<lambda>_. x) (\<Phi> x) (\<zeta> x)" if x: "x \<in> G" for x
  proof -
    have K: "compact {x}" "{x} \<subseteq> G" "\<And>w. (\<lambda>_::'a. x) w \<in> {x}" using x by auto
    have pathB: "\<forall>w\<in>?B. ito_lsde_path G (\<lambda>_. x) {x} (\<lambda>n. \<Psi> n x) w" using path[OF x] by blast
    have \<xi>: "(\<lambda>_::'a. x) \<in> borel_measurable (?A 0)" by simp
    note pr = ito_lsde_glued_props[where B = ?B, OF G K pathB \<Phi>_def \<zeta>_def]
    note ms = ito_lsde_glued_measurable[where Yn = "\<lambda>n. \<Psi> n x", OF G ad cpath \<xi> N(1)]
    show ?thesis unfolding ito_lsde_props_def
    proof (intro conjI)
      show "ito_lsde_solution M ?A X G (\<lambda>_. x) b \<sigma> (\<Phi> x) (\<zeta> x)"
        unfolding ito_lsde_solution_def
      proof (intro conjI ballI allI impI)
        fix U b' \<sigma>' L assume U: "U \<in> ito_lsde_inner G" and lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
          and agree: "\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x"
        show "\<exists>Z. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
          (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi> x) U w \<longrightarrow> \<Phi> x t w = Z t w)"
          by (rule ito_lsde_local_agree[OF G coeffs \<xi> K(1,3) sol cpath N(1) K(2) pathB \<Phi>_def U lip])
            (use agree in blast)+
      next
        fix w assume "w \<in> space M"
        show "\<zeta> x w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w)" by (rule pr(9))
      next
        show "AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>t. \<Phi> x t w)"
          by (rule AE_I2) (rule pr(3))
      next
        show "AE w in M. \<zeta> x w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w < \<zeta> x w)"
          by (rule AE_I2) (use pr(8) in blast)
      qed
      show "ito_stopping_time M ?A (\<zeta> x)" unfolding \<zeta>_def by (rule ms(1))
      show "progressive_process M ?A 0 (\<Phi> x)" unfolding \<Phi>_def by (rule ms(2))
      show "\<forall>w. \<Phi> x 0 w = x" using pr(1) by blast
      show "\<forall>w. 0 < \<zeta> x w" using pr(2) by blast
      show "\<forall>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>t. \<Phi> x t w)" using pr(3) by blast
      show "\<forall>w t. 0 \<le> t \<longrightarrow> ennreal t < \<zeta> x w \<longrightarrow> \<Phi> x t w \<in> G" using pr(4) by blast
      show "\<forall>w t. 0 \<le> t \<longrightarrow> \<Phi> x t w \<in> closure G" using pr(5) by blast
      show "\<forall>w t. \<zeta> x w \<le> ennreal t \<longrightarrow> \<Phi> x t w = \<Phi> x (enn2real (\<zeta> x w)) w" using pr(6) by blast
      show "\<forall>w l. \<zeta> x w < \<infinity> \<longrightarrow> ((\<lambda>t. \<Phi> x t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> x w))) \<longrightarrow>
        \<Phi> x (enn2real (\<zeta> x w)) w = l \<and> l \<in> frontier G" using pr(7) by blast
      show "\<forall>w U. \<zeta> x w < \<infinity> \<longrightarrow> U \<in> ito_lsde_inner G \<longrightarrow> ito_exit_time (\<Phi> x) U w < \<zeta> x w"
        using pr(8) by blast
      show "\<forall>w. \<zeta> x w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w)" using pr(9) by blast
    qed
  qed
  have geq: "\<Phi> x t w = \<Psi> n x t w"
    if "x \<in> G" "w \<in> ?B" "0 \<le> t" "ennreal t \<le> ito_exit_time (\<Psi> n x) (?U n) w" for x w t n
    using ito_lsde_path.glue_eq[OF path[OF that(1,2)] that(3), of n] that by (simp add: \<Phi>_def ito_lsde_tau_def)
  have zB: "\<zeta> x w = (\<Squnion>n. ito_exit_time (\<Psi> n x) (?U n) w)" if "w \<in> ?B" for x w
    using that by (simp add: \<zeta>_def ito_lsde_tau_def)
  have nB: "\<Phi> x t w = x" "\<zeta> x w = \<infinity>" if "w \<notin> ?B" for x t w
    using that unfolding \<Phi>_def \<zeta>_def by auto
  have Bs: "?B \<in> sets (?A t)" for t
  proof -
    have "N \<in> sets (?A t)" using N(1) null_sets_subset_ito_augment by blast
    then have "space (?A t) - N \<in> sets (?A t)" by (rule sets.compl_sets)
    then show ?thesis by simp
  qed
  have idG: "(\<lambda>p. p) \<in> restrict_space borel G \<Otimes>\<^sub>M Q \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M Q" for Q :: "'q measure"
  proof -
    have "(\<lambda>x. x) \<in> restrict_space borel G \<rightarrow>\<^sub>M (borel :: real measure)"
      by (rule measurable_restrict_space1[OF measurable_ident_sets[OF refl]])
    from measurable_compose[OF measurable_fst this, of Q] show ?thesis
      unfolding measurable_pair_iff by (simp add: comp_def)
  qed
  have tau_eq: "ito_lsde_tau G (\<lambda>n. \<Psi> n x) = (\<lambda>n. ito_exit_time (\<Psi> n x) (?U n))" for x
    by (simp add: fun_eq_iff ito_lsde_tau_def)
  have jm: "(\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable
      (restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)" if t: "0 \<le> t" for t
  proof -
    have "(\<lambda>(x, s, w). if w \<in> ?B then ito_lsde_glue (\<lambda>n. \<Psi> n x) (\<lambda>n. ito_exit_time (\<Psi> n x) (?U n)) (\<lambda>_. x) s w
        else x) \<in> borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      by (rule ito_lsde_glue_joint_measurable[OF cxt _ open_ito_lsde_exhaust t Bs]) (rule meas)
    then have "(\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
      unfolding \<Phi>_def tau_eq by simp
    from measurable_compose[OF idG this] show ?thesis by simp
  qed
  have js: "{(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t} \<in> sets (restrict_space borel G \<Otimes>\<^sub>M ?A t)"
    if t: "0 \<le> t" for t
  proof -
    have "Measurable.pred ((borel :: real measure) \<Otimes>\<^sub>M ?A t)
        (\<lambda>p. snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t))"
    proof (rule pred_intros_logic(3))
      show "Measurable.pred (borel \<Otimes>\<^sub>M ?A t) (\<lambda>p. snd p \<in> ?B)" using Bs[of t] by measurable
      show "Measurable.pred (borel \<Otimes>\<^sub>M ?A t) (\<lambda>p. \<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)"
      proof (rule pred_intros_countable(1))
        fix n
        show "Measurable.pred (borel \<Otimes>\<^sub>M ?A t) (\<lambda>p. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)"
          by (rule jointly_measurable_exit_le[OF cxt _ open_ito_lsde_exhaust t order_refl]) (rule meas)
      qed
    qed
    then have "Measurable.pred (restrict_space borel G \<Otimes>\<^sub>M ?A t)
        (\<lambda>p. snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t))"
      by (rule measurable_compose[OF idG])
    then have "{p \<in> space (restrict_space borel G \<Otimes>\<^sub>M ?A t).
        snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)} \<in> sets (restrict_space borel G \<Otimes>\<^sub>M ?A t)"
      by (simp add: pred_def)
    moreover have "{p \<in> space (restrict_space borel G \<Otimes>\<^sub>M ?A t).
        snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)} =
        {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t}"
    proof (intro set_eqI iffI)
      fix p assume "p \<in> {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t}"
      then show "p \<in> {p \<in> space (restrict_space borel G \<Otimes>\<^sub>M ?A t).
        snd p \<in> ?B \<and> (\<forall>n. ito_exit_time (\<Psi> n (fst p)) (?U n) (snd p) \<le> ennreal t)}"
        using nB(2)[of "snd p" "fst p"] zB[of "snd p" "fst p"]
        by (cases "snd p \<in> ?B") (auto simp: space_pair_measure space_restrict_space SUP_le_iff top_unique)
    qed (auto simp: space_pair_measure space_restrict_space zB SUP_le_iff)
    ultimately show ?thesis by simp
  qed
  have opn: "open {x \<in> G. ennreal t < \<zeta> x w}" for w t
  proof (cases "w \<in> ?B")
    case False
    then show ?thesis using G by (simp add: nB)
  next
    case True
    show ?thesis
    proof (rule open_subopen[THEN iffD2], intro ballI)
      fix x0 assume x0: "x0 \<in> {x \<in> G. ennreal t < \<zeta> x w}"
      then obtain n where n: "ennreal t < ito_exit_time (\<Psi> n x0) (?U n) w"
        using zB[OF True] by (auto simp: less_SUP_iff)
      obtain V where V: "open V" "x0 \<in> V" "\<And>x. x \<in> V \<Longrightarrow> ennreal t < ito_exit_time (\<Psi> n x) (?U n) w"
        by (rule ito_exit_time_lsc[OF cxt open_ito_lsde_exhaust n]) auto
      have "V \<inter> G \<subseteq> {x \<in> G. ennreal t < \<zeta> x w}"
      proof
        fix x assume x: "x \<in> V \<inter> G"
        have "ito_exit_time (\<Psi> n x) (?U n) w \<le> \<zeta> x w" unfolding zB[OF True] by (rule SUP_upper) simp
        then show "x \<in> {x \<in> G. ennreal t < \<zeta> x w}" using V(3)[of x] x by auto
      qed
      then show "\<exists>T. open T \<and> x0 \<in> T \<and> T \<subseteq> {x \<in> G. ennreal t < \<zeta> x w}"
        using V(1,2) x0 G by (intro exI[of _ "V \<inter> G"]) auto
    qed
  qed
  have cnt: "continuous_on {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>(x, t). \<Phi> x t w)" for w
  proof (cases "w \<in> ?B")
    case False
    have "continuous_on {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>p. fst p)"
      by (intro continuous_intros)
    then show ?thesis by (rule continuous_on_eq) (auto simp: nB[OF False])
  next
    case True
    let ?D = "{(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}"
    show ?thesis unfolding continuous_on_eq_continuous_within
    proof
      fix p assume p: "p \<in> ?D"
      obtain x0 t0 where p': "p = (x0, t0)" "x0 \<in> G" "0 \<le> t0" "ennreal t0 < \<zeta> x0 w" using p by auto
      then obtain n where n: "ennreal t0 < ito_exit_time (\<Psi> n x0) (?U n) w"
        using zB[OF True] by (auto simp: less_SUP_iff)
      obtain t' where t': "t0 < t'" "ennreal t' < ito_exit_time (\<Psi> n x0) (?U n) w"
        by (rule ennreal_less_between[OF n p'(3)])
      obtain V where V: "open V" "x0 \<in> V" "\<And>x. x \<in> V \<Longrightarrow> ennreal t' < ito_exit_time (\<Psi> n x) (?U n) w"
        by (rule ito_exit_time_lsc[OF cxt open_ito_lsde_exhaust t'(2)]) auto
      let ?O = "(V \<inter> G) \<times> {..<t'}"
      have O: "open ?O" using V(1) G by (intro open_Times open_Int) auto
      have pO: "p \<in> ?O" using p' V(2) t'(1) by auto
      have cP: "continuous (at p within ?D) (\<lambda>(x, t). \<Psi> n x t w)"
      proof -
        have "continuous_on ?D (\<lambda>(x, t). \<Psi> n x t w)" by (rule continuous_on_subset[OF cxt[of n w]]) auto
        then show ?thesis using p unfolding continuous_on_eq_continuous_within by blast
      qed
      show "continuous (at p within ?D) (\<lambda>(x, t). \<Phi> x t w)"
      proof (rule continuous_transform_within_openin[OF cP openin_open_Int[OF O]])
        show "p \<in> ?D \<inter> ?O" using p pO by blast
        fix q assume q: "q \<in> ?D \<inter> ?O"
        then obtain x s where q': "q = (x, s)" "x \<in> G" "x \<in> V" "0 \<le> s" "s < t'" by auto
        have "ennreal s \<le> ito_exit_time (\<Psi> n x) (?U n) w"
          using V(3)[OF q'(3)] q'(5) by (meson ennreal_leI less_imp_le order_trans)
        then show "(\<lambda>(x, t). \<Psi> n x t w) q = (\<lambda>(x, t). \<Phi> x t w) q"
          using geq[OF q'(2) True q'(4)] q'(1) by simp
      qed
    qed
  qed
  show thesis
  proof (rule that[of \<Phi> \<zeta>])
    show "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
      unfolding ito_lsde_flow_def using props jm js cnt opn by blast
  qed
qed

theorem ito_lsde_flow_substitution:
  assumes G: "open G" and coeffs: "ito_lsde_coeffs G b \<sigma>" and \<Phi>: "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" and K: "compact K" "K \<subseteq> G" "\<And>w. \<xi> w \<in> K"
  shows "ito_lsde_props G b \<sigma> \<xi> (\<lambda>t w. \<Phi> (\<xi> w) t w) (\<lambda>w. \<zeta> (\<xi> w) w)"
  \<comment> \<open>Sketch. Pathwise conjuncts: from those of each \<Phi> x at x = \<xi> w. Stopping time and
    progressivity: compose the jointly progressive flow / lifetime with (\<xi>, id), \<xi> being
    ito_augment M F t-measurable. ito_lsde_solution: for U \<in> inner G and Lipschitz b', \<sigma>'
    agreeing with b, \<sigma> on U, the strong solution Z from \<xi> (bounded, so L2) agrees with
    \<Phi> (\<xi> w) up to the exit from U: on the cut-off level use ito_flow_substitution for the
    flow of (b', \<sigma>') together with the uniqueness up to exit that relates \<Phi> x and that
    flow for each x (off one null set, by the continuity argument of ito_lsde_flow_exists).\<close>
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?Y = "\<lambda>t w. \<Phi> (\<xi> w) t w"
  have \<xi>G: "\<xi> w \<in> G" for w using K by blast
  have P: "\<And>x. x \<in> G \<Longrightarrow> ito_lsde_props G b \<sigma> (\<lambda>_. x) (\<Phi> x) (\<zeta> x)"
    and jm: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>(x, s, w). \<Phi> x s w) \<in> borel_measurable
       (restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
    and js: "\<And>t. 0 \<le> t \<Longrightarrow> {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t} \<in>
       sets (restrict_space borel G \<Otimes>\<^sub>M ?A t)"
    and cnt: "\<And>w. continuous_on {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>(x, t). \<Phi> x t w)"
    and opn: "\<And>w t. open {x \<in> G. ennreal t < \<zeta> x w}"
    using \<Phi> unfolding ito_lsde_flow_def by blast+
  have sol: "ito_lsde_solution M ?A X G (\<lambda>_. x) b \<sigma> (\<Phi> x) (\<zeta> x)"
    and i0: "\<Phi> x 0 w = x"
    and cp: "continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> x w} (\<lambda>t. \<Phi> x t w)"
    and inG: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> x w \<Longrightarrow> \<Phi> x t w \<in> G"
    and inC: "\<And>t. 0 \<le> t \<Longrightarrow> \<Phi> x t w \<in> closure G"
    and frz: "\<And>t. \<zeta> x w \<le> ennreal t \<Longrightarrow> \<Phi> x t w = \<Phi> x (enn2real (\<zeta> x w)) w"
    and lft: "\<And>l. \<zeta> x w < \<infinity> \<Longrightarrow> ((\<lambda>t. \<Phi> x t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> x w))) \<Longrightarrow>
      \<Phi> x (enn2real (\<zeta> x w)) w = l \<and> l \<in> frontier G"
    and exs: "\<And>U. \<zeta> x w < \<infinity> \<Longrightarrow> U \<in> ito_lsde_inner G \<Longrightarrow> ito_exit_time (\<Phi> x) U w < \<zeta> x w"
    and zf: "\<zeta> x w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time (\<Phi> x) U w)"
    if x: "x \<in> G" for x w
    using P[OF x] unfolding ito_lsde_props_def by blast+
  have exeq: "ito_exit_time ?Y U w = ito_exit_time (\<Phi> (\<xi> w)) U w" for U w
    by (simp add: ito_exit_time_INF)
  have Dopen: "openin (top_of_set (UNIV \<times> {0::real..})) {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}" for w
  proof (rule openin_subopen[THEN iffD2], intro ballI)
    fix p assume "p \<in> {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}"
    then obtain x0 t0 where p: "p = (x0, t0)" "x0 \<in> G" "0 \<le> t0" "ennreal t0 < \<zeta> x0 w" by auto
    obtain t1 where t1: "t0 < t1" "ennreal t1 < \<zeta> x0 w" by (rule ennreal_less_between[OF p(4) p(3)])
    let ?T = "(UNIV \<times> {0..}) \<inter> ({x \<in> G. ennreal t1 < \<zeta> x w} \<times> {..<t1})"
    have "openin (top_of_set (UNIV \<times> {0::real..})) ?T"
      by (intro openin_open_Int open_Times opn) simp
    moreover have "p \<in> ?T" using p t1 by auto
    moreover have "?T \<subseteq> {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}"
    proof clarify
      fix x s assume "x \<in> G" "ennreal t1 < \<zeta> x w" "s < t1" "0 \<le> s"
      then show "ennreal s < \<zeta> x w" by (meson ennreal_leI le_less_trans less_imp_le)
    qed
    ultimately show "\<exists>T. openin (top_of_set (UNIV \<times> {0..})) T \<and> p \<in> T \<and>
        T \<subseteq> {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}" by blast
  qed
  have L2: "\<xi> \<in> ito_L2_space M" by (rule ito_lsde_initial_L2[OF \<xi> K(1) K(3)])
  have L2c: "(\<lambda>_::'a. x) \<in> ito_L2_space M" for x by (simp add: ito_L2_space_iff)
  have agr: "\<exists>Z. ito_strong_solution M ?A X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
      (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time ?Y U w \<longrightarrow> ?Y t w = Z t w)"
    if U: "U \<in> ito_lsde_inner G" and lip: "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
      and agree: "\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x" for U b' \<sigma>' L
  proof -
    have oU: "open U" using U unfolding ito_lsde_inner_def by blast
    obtain L' K' where lc: "ito_lipschitz_coeffs (\<lambda>_. b') (\<lambda>_. \<sigma>') L' K'"
      using ito_lipschitz_coeffs_of_lipschitz[OF lip] by blast
    obtain \<Psi> where \<Psi>: "ito_flow (\<lambda>_. b') (\<lambda>_. \<sigma>') \<Psi>" by (rule ito_flow_exists[OF lc])
    have \<Psi>sol: "\<And>x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) (\<lambda>_. b') (\<lambda>_. \<sigma>') (\<Psi> x)"
      and \<Psi>0: "\<And>x w. \<Psi> x 0 w = x"
      and \<Psi>c: "\<And>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Psi> x t w)"
      using \<Psi> unfolding ito_flow_def by blast+
    have Zsol: "ito_strong_solution M ?A X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') (\<lambda>t w. \<Psi> (\<xi> w) t w)"
      by (rule ito_flow_substitution[OF lc \<Psi> \<xi> L2])
    have ax: "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi> x) U w \<longrightarrow> \<Phi> x t w = \<Psi> x t w"
      if "x \<in> G" for x
      by (rule A.ito_lsde_solution_agree[OF sol[OF that] L2c U lip _ \<Psi>sol]) (use agree in blast)
    have "AE w in M. \<forall>x\<in>\<rat> \<inter> G. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time (\<Phi> x) U w \<longrightarrow> \<Phi> x t w = \<Psi> x t w"
      unfolding AE_ball_countable[OF countable_Int1[OF countable_rat]] using ax by blast
    then have "AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time ?Y U w \<longrightarrow> ?Y t w = \<Psi> (\<xi> w) t w"
    proof eventually_elim
      case (elim w)
      show ?case
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t" "ennreal t \<le> ito_exit_time ?Y U w"
        let ?x = "\<xi> w"
        have exz: "ito_exit_time (\<Phi> ?x) U w \<le> \<zeta> ?x w" unfolding zf[OF \<xi>G] by (rule SUP_upper[OF U])
        show "?Y t w = \<Psi> (\<xi> w) t w"
        proof (rule ito_flow_agree_extend[where Y = \<Phi> and Z = \<Psi> and w = w, OF Dopen[of w] cnt[of w] \<Psi>c[of w] oU G \<xi>G[of w]])
          show "ennreal t \<le> ito_exit_time (\<Phi> ?x) U w" using t(2) by (simp add: exeq)
          show "0 \<le> t" by fact
          show "\<Phi> ?x 0 w = \<Psi> ?x 0 w" by (simp add: i0[OF \<xi>G] \<Psi>0)
          fix s assume "0 \<le> s" "ennreal s < ito_exit_time (\<Phi> ?x) U w"
          then show "(?x, s) \<in> {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}"
            using exz \<xi>G by (auto intro: less_le_trans)
        next
          assume fin: "ito_exit_time (\<Phi> ?x) U w < \<infinity>"
          have "ito_exit_time (\<Phi> ?x) U w < \<zeta> ?x w"
          proof (cases "\<zeta> ?x w < \<infinity>")
            case True then show ?thesis by (rule exs[OF \<xi>G _ U])
          next
            case False then show ?thesis using fin by (simp add: not_less top_unique)
          qed
          then show "(?x, enn2real (ito_exit_time (\<Phi> ?x) U w)) \<in> {(x, t). x \<in> G \<and> 0 \<le> t \<and> ennreal t < \<zeta> x w}"
            using fin \<xi>G by simp
        next
          fix q t' assume "q \<in> \<rat>" "q \<in> G" "0 \<le> t'" "ennreal t' \<le> ito_exit_time (\<Phi> q) U w"
          then show "\<Phi> q t' w = \<Psi> q t' w" using elim by blast
        qed
      qed
    qed
    then show ?thesis using Zsol by blast
  qed
  have \<xi>t: "\<xi> \<in> borel_measurable (?A t)" if "0 \<le> t" for t by (rule A.measurable_F_mono[OF that \<xi>])
  have \<xi>Gm: "\<xi> \<in> ?A t \<rightarrow>\<^sub>M restrict_space borel G" if "0 \<le> t" for t
    by (rule measurable_restrict_space2[OF _ \<xi>t[OF that]]) (use \<xi>G in auto)
  show ?thesis unfolding ito_lsde_props_def
  proof (intro conjI)
    show "ito_lsde_solution M ?A X G \<xi> b \<sigma> ?Y (\<lambda>w. \<zeta> (\<xi> w) w)"
      unfolding ito_lsde_solution_def
    proof (intro conjI ballI allI impI)
      fix U b' \<sigma>' L assume "U \<in> ito_lsde_inner G" "L-lipschitz_on UNIV b'" "L-lipschitz_on UNIV \<sigma>'"
        "\<forall>x\<in>U. b' x = b x \<and> \<sigma>' x = \<sigma> x"
      then show "\<exists>Z. ito_strong_solution M ?A X (\<lambda>t _. t) \<xi> (\<lambda>_. b') (\<lambda>_. \<sigma>') Z \<and>
          (AE w in M. \<forall>t\<ge>0. ennreal t \<le> ito_exit_time ?Y U w \<longrightarrow> ?Y t w = Z t w)"
        by (rule agr)
    next
      fix w
      show "\<zeta> (\<xi> w) w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time ?Y U w)"
        by (simp add: exeq zf[OF \<xi>G])
    next
      show "AE w in M. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> (\<xi> w) w} (\<lambda>t. ?Y t w)"
        by (rule AE_I2) (rule cp[OF \<xi>G])
    next
      show "AE w in M. \<zeta> (\<xi> w) w < \<infinity> \<longrightarrow> (\<forall>U\<in>ito_lsde_inner G. ito_exit_time ?Y U w < \<zeta> (\<xi> w) w)"
        by (rule AE_I2) (simp add: exeq exs[OF \<xi>G])
    qed
    show "ito_stopping_time M ?A (\<lambda>w. \<zeta> (\<xi> w) w)"
      unfolding ito_stopping_time_def
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have m: "(\<lambda>w. (\<xi> w, w)) \<in> ?A t \<rightarrow>\<^sub>M restrict_space borel G \<Otimes>\<^sub>M ?A t"
        using \<xi>Gm[OF t] by measurable
      have "(\<lambda>w. (\<xi> w, w)) -` {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t} \<inter> space (?A t) \<in> sets (?A t)"
        by (rule measurable_sets[OF m js[OF t]])
      moreover have "(\<lambda>w. (\<xi> w, w)) -` {(x, w). x \<in> G \<and> w \<in> space M \<and> \<zeta> x w \<le> ennreal t} \<inter> space (?A t) =
          {w \<in> space M. \<zeta> (\<xi> w) w \<le> ennreal t}" using \<xi>G by auto
      ultimately show "{w \<in> space M. \<zeta> (\<xi> w) w \<le> ennreal t} \<in> sets (?A t)" by simp
    qed
    show "progressive_process M ?A 0 ?Y"
    proof (intro progressive_process.intro progressive_process_axioms.intro allI impI)
      show "filtered_measure M ?A 0" by unfold_locales
      fix t :: real assume t: "0 \<le> t"
      have m: "(\<lambda>(s, w). (\<xi> w, s, w)) \<in> restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t \<rightarrow>\<^sub>M
          restrict_space borel G \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t"
        using \<xi>Gm[OF t] by measurable
      from measurable_compose[OF m jm[OF t]]
      show "(\<lambda>(s, w). ?Y s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M ?A t)"
        by (simp add: case_prod_unfold)
    qed
    show "\<forall>w. ?Y 0 w = \<xi> w" by (simp add: i0[OF \<xi>G])
    show "\<forall>w. 0 < \<zeta> (\<xi> w) w" using P[OF \<xi>G] unfolding ito_lsde_props_def by blast
    show "\<forall>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> (\<xi> w) w} (\<lambda>t. ?Y t w)" by (simp add: cp[OF \<xi>G])
    show "\<forall>w t. 0 \<le> t \<longrightarrow> ennreal t < \<zeta> (\<xi> w) w \<longrightarrow> ?Y t w \<in> G" by (simp add: inG[OF \<xi>G])
    show "\<forall>w t. 0 \<le> t \<longrightarrow> ?Y t w \<in> closure G" by (simp add: inC[OF \<xi>G])
    show "\<forall>w t. \<zeta> (\<xi> w) w \<le> ennreal t \<longrightarrow> ?Y t w = ?Y (enn2real (\<zeta> (\<xi> w) w)) w"
      by (simp add: frz[OF \<xi>G])
    show "\<forall>w l. \<zeta> (\<xi> w) w < \<infinity> \<longrightarrow> ((\<lambda>t. ?Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> (\<xi> w) w))) \<longrightarrow>
        ?Y (enn2real (\<zeta> (\<xi> w) w)) w = l \<and> l \<in> frontier G"
      using lft[OF \<xi>G] by blast
    show "\<forall>w U. \<zeta> (\<xi> w) w < \<infinity> \<longrightarrow> U \<in> ito_lsde_inner G \<longrightarrow> ito_exit_time ?Y U w < \<zeta> (\<xi> w) w"
      by (simp add: exeq exs[OF \<xi>G])
    show "\<forall>w. \<zeta> (\<xi> w) w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time ?Y U w)" by (simp add: exeq zf[OF \<xi>G])
  qed
qed

end

end
