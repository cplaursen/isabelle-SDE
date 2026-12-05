theory Wiener_Shift_Markov
  imports Ito_Strong_Markov "Brownian_Motion.Wiener_Shift"
begin

section \<open>The simple Markov property of the Wiener shift\<close>

subsection \<open>The future increments are independent of the past\<close>

context relative_brownian_motion
begin

text \<open>Cylinders of increments after time @{term s}. They form an intersection-stable
  generator of the sigma-algebra of the future increments.\<close>

definition future_cylinder :: "real \<Rightarrow> (real \<times> real set) set \<Rightarrow> 'a set" where
  "future_cylinder s D = {w \<in> space M. \<forall>p\<in>D. X (fst p) w - X s w \<in> snd p}"

definition future_cylinders :: "real \<Rightarrow> 'a set set" where
  "future_cylinders s = {future_cylinder s D |D. finite D \<and> D \<subseteq> {s..} \<times> sets borel}"

lemma Int_stable_future_cylinders: "Int_stable (future_cylinders s)"
proof (rule Int_stableI)
  fix a b assume "a \<in> future_cylinders s" "b \<in> future_cylinders s"
  then obtain A B where ab: "a = future_cylinder s A" "b = future_cylinder s B"
    "finite A" "finite B" "A \<subseteq> {s..} \<times> sets borel" "B \<subseteq> {s..} \<times> sets borel"
    by (auto simp: future_cylinders_def)
  show "a \<inter> b \<in> future_cylinders s"
    unfolding future_cylinders_def using ab
    by (intro CollectI exI[where x="A \<union> B"]) (auto simp: future_cylinder_def)
qed

lemma future_cylinder_indep_past:
  assumes s: "0 \<le> s" and a: "a \<in> sets (F s)" and D: "finite D" "D \<subseteq> {s..} \<times> sets borel"
  shows "natural.prob (a \<inter> future_cylinder s D) = natural.prob a * natural.prob (future_cylinder s D)"
proof -
  define ts where "ts = sorted_list_of_set (fst ` D)"
  have ts: "set ts = fst ` D" "sorted ts" "distinct ts" using D(1) by (simp_all add: ts_def)
  let ?l = "s # ts"
  have tss: "t \<in> set ts \<Longrightarrow> s \<le> t" for t using ts(1) D(2) by auto
  have l: "set ?l \<subseteq> {0..}" "sorted ?l" "?l \<noteq> []"
    using s tss ts(2) by (auto intro: order_trans)
  let ?E = "\<lambda>k. if k = 0 then sets (F (?l ! 0))
      else sets (vimage_algebra (space M) (\<lambda>w. X (?l ! k) w - X (?l ! (k - 1)) w) borel)"
  have ind: "natural.indep_sets ?E {0..<length ?l}"
    by (rule indep_sets_increments_filtration[OF adapted_W independent_future l])
  let ?I = "\<lambda>j::bool. if j then {0::nat} else {1..<length ?l}"
  have un: "\<Union> (?I ` UNIV) = {0..<length ?l}" by (auto simp: UNIV_bool)
  have st: "Int_stable (?E k)" for k
    by (cases "k = 0") (auto intro!: Int_stableI sets.Int)
  have col: "natural.indep_sets (\<lambda>j. sigma_sets (space M) (\<Union> (?E ` ?I j))) UNIV"
    by (rule natural.indep_sets_collect_sigma) (use ind un st in \<open>auto simp: disjoint_family_on_def\<close>)
  let ?Fut = "sigma_sets (space M) (\<Union> (?E ` {1..<length ?l}))"
  have ind2: "natural.indep_set (sigma_sets (space M) (sets (F s))) ?Fut"
    unfolding natural.indep_set_def
  proof (rule natural.indep_sets_cong[THEN iffD1, OF refl _ col])
    have e: "{Suc 0..<Suc (length ts)} \<inter> Collect ((<) 0) = {Suc 0..<Suc (length ts)}" by auto
    show "sigma_sets (space M) (\<Union> (?E ` ?I i)) = (case i of True \<Rightarrow> sigma_sets (space M) (sets (F s)) | False \<Rightarrow> ?Fut)"
      for i by (cases i) (simp_all add: e)
  qed
  let ?N = "sigma (space M) (\<Union> (?E ` {1..<length ?l}))"
  have gens: "\<Union> (?E ` {1..<length ?l}) \<subseteq> Pow (space M)"
    by (auto simp: sets_vimage_algebra dest: sigma_sets_into_sp[rotated])
  have spN: "space ?N = space M" using gens by (simp add: space_measure_of_conv)
  have setsN: "sets ?N = ?Fut" using gens by (simp add: sets_measure_of_conv)
  have incm: "(\<lambda>w. X (?l ! k) w - X (?l ! (k - 1)) w) \<in> borel_measurable ?N"
    if k: "k \<in> {1..<length ?l}" for k
  proof (rule measurableI)
    fix B :: "real set" assume B: "B \<in> sets borel"
    have "(\<lambda>w. X (?l ! k) w - X (?l ! (k - 1)) w) -` B \<inter> space M \<in> ?E k"
      using k B by (auto simp: sets_vimage_algebra2)
    then have "(\<lambda>w. X (?l ! k) w - X (?l ! (k - 1)) w) -` B \<inter> space M \<in> \<Union> (?E ` {1..<length ?l})"
      by (rule UN_I[OF k])
    then show "(\<lambda>w. X (?l ! k) w - X (?l ! (k - 1)) w) -` B \<inter> space ?N \<in> sets ?N"
      unfolding spN setsN by (rule sigma_sets.Basic)
  qed simp
  have recover: "(\<lambda>w. X t w - X s w) \<in> borel_measurable ?N" if t: "t \<in> fst ` D" for t
  proof -
    have "t \<in> set ts" using t ts(1) by simp
    then obtain j where j: "j < length ts" "ts ! j = t" by (auto simp: in_set_conv_nth)
    have tel: "(\<Sum>k\<in>{Suc 0..Suc j}. X (?l ! k) w - X (?l ! (k - 1)) w) = X t w - X s w" for w
      using sum_telescope''[of 0 "Suc j" "\<lambda>k. X (?l ! k) w"] by (simp add: j)
    show ?thesis unfolding tel[symmetric]
      by (intro borel_measurable_sum incm) (use j in auto)
  qed
  have "{w \<in> space ?N. \<forall>p\<in>D. X (fst p) w - X s w \<in> snd p} \<in> sets ?N"
    by (intro sets.sets_Collect_finite_All D(1) measurable_sets_Collect[OF recover]) (use D(2) in auto)
  then have c: "future_cylinder s D \<in> ?Fut" unfolding spN setsN by (simp add: future_cylinder_def)
  have "a \<in> sigma_sets (space M) (sets (F s))" using a by (rule sigma_sets.Basic)
  then show ?thesis by (rule natural.indep_setD[OF ind2 _ c])
qed

theorem future_indep_past:
  assumes s: "0 \<le> s"
  shows "natural.indep_set (sets (F s)) (sigma_sets (space M) (future_cylinders s))"
proof -
  have F: "sets (F s) \<subseteq> natural.events" using subalgebra_F[of s] by (auto simp: subalgebra_def)
  have C: "future_cylinders s \<subseteq> natural.events"
  proof
    fix c assume "c \<in> future_cylinders s"
    then obtain D where D: "c = future_cylinder s D" "finite D" "D \<subseteq> {s..} \<times> sets borel"
      by (auto simp: future_cylinders_def)
    show "c \<in> natural.events" unfolding D(1) future_cylinder_def
    proof (rule sets.sets_Collect_finite_All[OF _ D(2)])
      fix p assume "p \<in> D"
      then have B: "snd p \<in> sets borel" using D(3) by auto
      have m: "(\<lambda>w. X (fst p) w - X s w) \<in> borel_measurable M" by measurable
      show "{w \<in> space M. X (fst p) w - X s w \<in> snd p} \<in> sets M"
        using measurable_sets[OF m B] by (simp add: vimage_def Int_def conj_commute)
    qed
  qed
  have gen: "natural.indep_set (sets (F s)) (future_cylinders s)"
    unfolding natural.indep_sets2_eq using F C
    by (auto simp: future_cylinders_def intro: future_cylinder_indep_past[OF s])
  have stF: "Int_stable (sets (F s))" by (auto intro!: Int_stableI sets.Int)
  have "natural.indep_set (sigma_sets (space M) (sets (F s))) (sigma_sets (space M) (future_cylinders s))"
    by (rule natural.indep_set_sigma_sets[OF gen stF Int_stable_future_cylinders])
  then show ?thesis unfolding natural.indep_set_def
    by (rule natural.indep_sets_mono_sets) (auto split: bool.split intro: sigma_sets.Basic)
qed

end

subsection \<open>Independence of rectangles in a product\<close>

lemma indep_set_pair_rectangles:
  assumes P1: "prob_space M1" and P2: "prob_space M2"
    and ind: "prob_space.indep_set M1 A B" and stA: "Int_stable A" and stB: "Int_stable B"
  shows "prob_space.indep_set (M1 \<Otimes>\<^sub>M M2)
      (sigma_sets (space (M1 \<Otimes>\<^sub>M M2)) {a \<times> space M2 |a. a \<in> A})
      (sigma_sets (space (M1 \<Otimes>\<^sub>M M2)) {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2})"
proof -
  interpret P1: prob_space M1 by (rule P1)
  interpret P2: prob_space M2 by (rule P2)
  interpret P: pair_prob_space M1 M2 by unfold_locales
  have A: "A \<subseteq> sets M1" and B: "B \<subseteq> sets M1"
    and AB: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> B \<Longrightarrow> P1.prob (a \<inter> b) = P1.prob a * P1.prob b"
    using ind unfolding P1.indep_sets2_eq by auto
  have rect: "P.prob (a \<times> e) = P1.prob a * P2.prob e" if "a \<in> sets M1" "e \<in> sets M2" for a e
    using P2.emeasure_pair_measure_Times[OF that] by (simp add: measure_def enn2real_mult)
  have gen: "P.indep_set {a \<times> space M2 |a. a \<in> A} {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2}"
    unfolding P.indep_sets2_eq
  proof (intro conjI ballI)
    show "{a \<times> space M2 |a. a \<in> A} \<subseteq> P.events" using A by auto
    show "{b \<times> e |b e. b \<in> B \<and> e \<in> sets M2} \<subseteq> P.events" using B by auto
    fix x y assume x: "x \<in> {a \<times> space M2 |a. a \<in> A}" and y: "y \<in> {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2}"
    then obtain a b e where xy: "x = a \<times> space M2" "y = b \<times> e" "a \<in> A" "b \<in> B" "e \<in> sets M2" by auto
    have ab: "a \<in> sets M1" "b \<in> sets M1" "a \<inter> b \<in> sets M1" using xy A B by auto
    have "x \<inter> y = (a \<inter> b) \<times> e" using xy sets.sets_into_space[OF xy(5)] by auto
    then show "P.prob (x \<inter> y) = P.prob x * P.prob y"
      using xy ab by (simp add: rect AB P2.prob_space)
  qed
  have stG: "Int_stable {a \<times> space M2 |a. a \<in> A}"
  proof (rule Int_stableI)
    fix x y assume "x \<in> {a \<times> space M2 |a. a \<in> A}" "y \<in> {a \<times> space M2 |a. a \<in> A}"
    then obtain a a' where "x = a \<times> space M2" "y = a' \<times> space M2" "a \<in> A" "a' \<in> A" by auto
    then show "x \<inter> y \<in> {a \<times> space M2 |a. a \<in> A}"
      using Int_stableD[OF stA] by (intro CollectI exI[of _ "a \<inter> a'"]) auto
  qed
  have stH: "Int_stable {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2}"
  proof (rule Int_stableI)
    fix x y assume "x \<in> {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2}" "y \<in> {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2}"
    then obtain b e b' e' where "x = b \<times> e" "y = b' \<times> e'" "b \<in> B" "b' \<in> B" "e \<in> sets M2" "e' \<in> sets M2" by auto
    then show "x \<inter> y \<in> {b \<times> e |b e. b \<in> B \<and> e \<in> sets M2}"
      using Int_stableD[OF stB] by (intro CollectI exI[of _ "b \<inter> b'"] exI[of _ "e \<inter> e'"]) auto
  qed
  show ?thesis by (rule P.indep_set_sigma_sets[OF gen stG stH])
qed

subsection \<open>The simple Markov property on Wiener space\<close>

interpretation wiener_rbm: borel_brownian_motion wiener_process
  by (intro borel_brownian_motion.intro wiener_brownian_motion borel_brownian_motion_axioms.intro)
    (simp add: wiener_process_target)

abbreviation wiener_past :: "real \<Rightarrow> (real \<Rightarrow> real) measure" where
  "wiener_past \<equiv> real_natural_filtration (proc_source wiener_process) (process wiener_process)"

abbreviation wiener_future :: "real \<Rightarrow> (real \<Rightarrow> real) measure" where
  "wiener_future s \<equiv> sigma wiener_paths (wiener_rbm.natural_driver.future_cylinders s)"

lemma future_cylinders_paths: "wiener_rbm.natural_driver.future_cylinders s \<subseteq> Pow wiener_paths"
  by (auto simp: wiener_rbm.natural_driver.future_cylinders_def
      wiener_rbm.natural_driver.future_cylinder_def wiener_process_source space_wiener)

lemma space_wiener_future: "space (wiener_future s) = wiener_paths"
  using future_cylinders_paths by (simp add: space_measure_of_conv)

lemma sets_wiener_future: "sets (wiener_future s) = sigma_sets wiener_paths (wiener_rbm.natural_driver.future_cylinders s)"
  using future_cylinders_paths by (simp add: sets_measure_of_conv)

lemma wiener_shift_future_measurable:
  assumes s: "0 \<le> s"
  shows "wiener_shift s \<in> wiener_future s \<rightarrow>\<^sub>M wiener_space"
proof (rule measurable_wiener_spaceI)
  fix t :: real assume t: "0 \<le> t"
  show "(\<lambda>w. wiener_shift s w t) \<in> borel_measurable (wiener_future s)"
  proof (rule measurableI)
    fix B :: "real set" assume B: "B \<in> sets borel"
    have "(\<lambda>w. wiener_shift s w t) -` B \<inter> space (wiener_future s) =
        wiener_rbm.natural_driver.future_cylinder s {(s + t, B)}"
      using s t by (auto simp: space_wiener_future wiener_rbm.natural_driver.future_cylinder_def
          wiener_process_source space_wiener wiener_process_apply wiener_shift_apply)
    also have "\<dots> \<in> sets (wiener_future s)"
      unfolding sets_wiener_future
      by (rule sigma_sets.Basic) (use t B in \<open>auto simp: wiener_rbm.natural_driver.future_cylinders_def\<close>)
    finally show "(\<lambda>w. wiener_shift s w t) -` B \<inter> space (wiener_future s) \<in> sets (wiener_future s)" .
  qed simp
next
  fix w assume "w \<in> space (wiener_future s)"
  then show "wiener_shift s w \<in> wiener_paths" by (simp add: space_wiener_future wiener_shift_paths)
qed

theorem wiener_future_indep_past:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set wiener (sets (wiener_past s)) (sets (wiener_future s))"
  using wiener_rbm.natural_driver.future_indep_past[OF s]
  by (simp add: sets_wiener_future wiener_process_source space_wiener)

theorem wiener_shift_indep_past:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set wiener (sets (wiener_past s))
    (sets (vimage_algebra wiener_paths (wiener_shift s) wiener_space))"
proof -
  have sub: "sets (vimage_algebra wiener_paths (wiener_shift s) wiener_space) \<subseteq> sets (wiener_future s)"
  proof -
    have "{wiener_shift s -` A \<inter> wiener_paths |A. A \<in> sets wiener_space} \<subseteq> sets (wiener_future s)"
      using measurable_sets[OF wiener_shift_future_measurable[OF s]] by (auto simp: space_wiener_future)
    then show ?thesis unfolding sets_vimage_algebra
      using sigma_sets_le_sets_iff[of "wiener_future s"] by (simp add: space_wiener_future)
  qed
  show ?thesis unfolding prob_space.indep_set_def[OF prob_space_wiener]
    by (rule prob_space.indep_sets_mono_sets[OF prob_space_wiener
          wiener_future_indep_past[OF s, unfolded prob_space.indep_set_def[OF prob_space_wiener]]])
      (use sub in \<open>auto split: bool.split\<close>)
qed

subsection \<open>Wiener space times an i.i.d. uniform stream\<close>

text \<open>The canonical outcome space for fresh randomness: a Brownian path and a stream
  of independent uniform draws on @{text "[0, 1]"}. The time shift acts on the path
  and leaves the stream alone; the draw shift drops the first draw.\<close>

abbreviation unif01 :: "real measure" where
  "unif01 \<equiv> uniform_measure lborel {0..1}"

lemma prob_space_unif01: "prob_space unif01"
  by (rule prob_space_uniform_measure) simp_all

definition unif_stream :: "(nat \<Rightarrow> real) measure" where
  "unif_stream = PiM UNIV (\<lambda>_. unif01)"

lemma prob_space_unif_stream: "prob_space unif_stream"
  unfolding unif_stream_def by (rule prob_space_PiM) (rule prob_space_unif01)

lemma space_unif_stream [simp]: "space unif_stream = UNIV"
  by (auto simp: unif_stream_def space_PiM)

definition fresh_model :: "((real \<Rightarrow> real) \<times> (nat \<Rightarrow> real)) measure" where
  "fresh_model = wiener \<Otimes>\<^sub>M unif_stream"

lemma prob_space_fresh_model: "prob_space fresh_model"
proof -
  interpret P1: prob_space wiener by (rule prob_space_wiener)
  interpret P2: prob_space unif_stream by (rule prob_space_unif_stream)
  interpret P: pair_prob_space wiener unif_stream by unfold_locales
  show ?thesis unfolding fresh_model_def by (rule P.prob_space_axioms)
qed

lemma space_fresh_model: "space fresh_model = wiener_paths \<times> UNIV"
  by (simp add: fresh_model_def space_pair_measure space_wiener)

lemma sets_fresh_model [measurable_cong]: "sets fresh_model = sets (wiener_space \<Otimes>\<^sub>M unif_stream)"
  unfolding fresh_model_def by (rule sets_pair_measure_cong) simp_all

lemma fst_fresh_measurable [measurable]: "fst \<in> fresh_model \<rightarrow>\<^sub>M wiener_space"
  by (simp add: measurable_cong_sets[OF sets_fresh_model refl])

lemma snd_fresh_measurable [measurable]: "snd \<in> fresh_model \<rightarrow>\<^sub>M unif_stream"
  by (simp add: measurable_cong_sets[OF sets_fresh_model refl])

lemma distr_fresh_fst: "distr fresh_model wiener_space fst = wiener"
proof -
  have "distr fresh_model wiener_space fst = distr (wiener \<Otimes>\<^sub>M unif_stream) wiener fst"
    by (rule distr_cong) (simp_all add: fresh_model_def)
  also have "\<dots> = wiener" by (rule prob_space.distr_pair_fst[OF prob_space_unif_stream])
  finally show ?thesis .
qed

definition fresh_shift :: "real \<Rightarrow> (real \<Rightarrow> real) \<times> (nat \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<times> (nat \<Rightarrow> real)" where
  "fresh_shift s \<omega> = (wiener_shift s (fst \<omega>), snd \<omega>)"

definition fresh_drop :: "(real \<Rightarrow> real) \<times> (nat \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<times> (nat \<Rightarrow> real)" where
  "fresh_drop \<omega> = (fst \<omega>, \<lambda>n. snd \<omega> (Suc n))"

definition fresh_draw :: "(real \<Rightarrow> real) \<times> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "fresh_draw \<omega> = snd \<omega> 0"

definition fresh_W :: "(real, (real \<Rightarrow> real) \<times> (nat \<Rightarrow> real), real) stochastic_process" where
  "fresh_W = prob_space.process_of fresh_model borel {0..} (\<lambda>t \<omega>. fst \<omega> t) 0"

lemma
  shows fresh_W_source: "proc_source fresh_W = fresh_model"
    and fresh_W_target: "proc_target fresh_W = borel"
    and fresh_W_index: "proc_index fresh_W = {0..}"
    and fresh_W_process: "process fresh_W t = (if 0 \<le> t then (\<lambda>\<omega>. fst \<omega> t) else (\<lambda>_. 0))"
proof -
  have m: "\<forall>t\<in>{0..}. (\<lambda>\<omega>. fst \<omega> t) \<in> fresh_model \<rightarrow>\<^sub>M borel" by simp
  show "proc_source fresh_W = fresh_model" "proc_target fresh_W = borel"
    unfolding fresh_W_def
    by (simp_all add: prob_space.source_process_of[OF prob_space_fresh_model m]
        prob_space.target_process_of[OF prob_space_fresh_model m])
  show "proc_index fresh_W = {0..}"
    unfolding fresh_W_def by (simp add: prob_space.index_process_of[OF prob_space_fresh_model])
  show "process fresh_W t = (if 0 \<le> t then (\<lambda>\<omega>. fst \<omega> t) else (\<lambda>_. 0))"
    unfolding fresh_W_def by (simp add: prob_space.process_process_of[OF prob_space_fresh_model m])
qed

lemma fresh_W_apply: "0 \<le> t \<Longrightarrow> process fresh_W t \<omega> = fst \<omega> t"
  by (simp add: fresh_W_process)

theorem fresh_W_borel_brownian_motion: "borel_brownian_motion fresh_W"
proof (intro borel_brownian_motion.intro brownian_motion.intro borel_brownian_motion_axioms.intro)
  show "proc_index fresh_W = {0..}" by (rule fresh_W_index)
  show "sets (proc_target fresh_W) = sets borel" by (simp add: fresh_W_target)
  show "AE w in proc_source fresh_W. process fresh_W 0 w = 0"
    by (rule AE_I2) (auto simp: fresh_W_source fresh_W_apply space_fresh_model wiener_paths_def)
  show "indep_increments fresh_W"
  proof (rule indep_incrementsI)
    fix l :: "real list"
    assume l: "set l \<subseteq> proc_index fresh_W" "sorted l" "2 \<le> length l"
    have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by (auto simp: fresh_W_index)
    have ne: "{1..<length l} \<noteq> {}" using l(3) by auto
    have ind: "prob_space.indep_vars wiener (\<lambda>_. borel)
        (\<lambda>k v. v (l ! k) - v (l ! (k - 1))) {1..<length l}"
    proof -
      have "prob_space.indep_vars (proc_source wiener_process) (\<lambda>_. proc_target wiener_process)
          (\<lambda>k v. process wiener_process (l ! k) v - process wiener_process (l ! (k - 1)) v) {1..<length l}"
        by (rule indep_incrementsE[OF wiener_bm.indep_increments]) (use l in \<open>auto simp: fresh_W_index wiener_process_index\<close>)
      then show ?thesis unfolding wiener_process_source wiener_process_target
        by (rule prob_space.indep_vars_cong[OF prob_space_wiener, THEN iffD1, OF refl _ refl, rotated])
          (auto simp: wiener_process_apply l0)
    qed
    have "prob_space.indep_vars fresh_model (\<lambda>_. borel) (\<lambda>k x. fst x (l ! k) - fst x (l ! (k - 1))) {1..<length l}"
      using ind unfolding distr_fresh_fst[symmetric]
      by (subst (asm) indep_vars_distr_iff[OF prob_space_fresh_model fst_fresh_measurable _ ne]) simp_all
    then show "prob_space.indep_vars (proc_source fresh_W) (\<lambda>_. proc_target fresh_W)
        (\<lambda>k v. process fresh_W (l ! k) v - process fresh_W (l ! (k - 1)) v) {1..<length l}"
      unfolding fresh_W_source fresh_W_target
      by (rule prob_space.indep_vars_cong[OF prob_space_fresh_model, THEN iffD1, OF refl _ refl, rotated])
        (auto simp: fresh_W_apply l0)
  qed
  show "distr (proc_source fresh_W) borel (\<lambda>w. process fresh_W t w - process fresh_W s w) = centered_normal (t - s)"
    if "0 \<le> s" "s \<le> t" for s t
  proof -
    have d: "(\<lambda>w. w t - w s) \<in> wiener_space \<rightarrow>\<^sub>M borel" by measurable
    have "distr fresh_model borel (\<lambda>\<omega>. fst \<omega> t - fst \<omega> s) = distr wiener borel (\<lambda>w. w t - w s)"
      unfolding distr_fresh_fst[symmetric] using distr_distr[OF d fst_fresh_measurable] by (simp add: comp_def)
    also have "\<dots> = distr (proc_source wiener_process) borel
        (\<lambda>w. process wiener_process t w - process wiener_process s w)"
      using that by (simp add: wiener_process_source wiener_process_apply)
    also have "\<dots> = centered_normal (t - s)" by (rule wiener_bm.normal_increments[OF that])
    finally show ?thesis using that by (simp add: fresh_W_source fresh_W_apply)
  qed
  show "AE w in proc_source fresh_W. continuous_on {0..} (\<lambda>t. process fresh_W t w)"
  proof (rule AE_I2)
    fix w assume "w \<in> space (proc_source fresh_W)"
    then have "continuous_on {0..} (fst w)" by (auto simp: fresh_W_source space_fresh_model wiener_paths_def)
    then show "continuous_on {0..} (\<lambda>t. process fresh_W t w)"
      by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: fresh_W_apply)
  qed
qed

interpretation fresh_bbm: borel_brownian_motion fresh_W by (rule fresh_W_borel_brownian_motion)

text \<open>The filtration: the natural filtration of the path. It does not contain the
  draws, which keeps the shift independent of the past.\<close>

definition fresh_F :: "real \<Rightarrow> ((real \<Rightarrow> real) \<times> (nat \<Rightarrow> real)) measure" where
  "fresh_F = real_natural_filtration fresh_model (process fresh_W)"

theorem fresh_relative_brownian_motion: "relative_brownian_motion fresh_W fresh_F"
  using fresh_bbm.natural_driver.relative_brownian_motion_axioms by (simp add: fresh_F_def fresh_W_source)


subsection \<open>Properties of the shifts\<close>

lemma fresh_shift_0 [simp]: "fresh_shift 0 \<omega> = \<omega>"
  by (simp add: fresh_shift_def)

lemma fresh_shift_add: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> fresh_shift t (fresh_shift s \<omega>) = fresh_shift (s + t) \<omega>"
  by (simp add: fresh_shift_def wiener_shift_add)

lemma fresh_shift_drop: "fresh_shift t (fresh_drop \<omega>) = fresh_drop (fresh_shift t \<omega>)"
  by (simp add: fresh_shift_def fresh_drop_def)

lemma fresh_draw_shift: "fresh_draw (fresh_shift t \<omega>) = fresh_draw \<omega>"
  by (simp add: fresh_shift_def fresh_draw_def)

lemma fresh_W_drop: "process fresh_W t (fresh_drop \<omega>) = process fresh_W t \<omega>"
  by (simp add: fresh_W_process fresh_drop_def)

lemma fresh_W_shift:
  "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space fresh_model \<Longrightarrow>
    process fresh_W t (fresh_shift s \<omega>) = process fresh_W (s + t) \<omega> - process fresh_W s \<omega>"
  by (auto simp: fresh_W_apply fresh_shift_def space_fresh_model wiener_shift_apply)

lemma fresh_shift_joint_measurable:
  "(\<lambda>p. fresh_shift (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M fresh_model \<rightarrow>\<^sub>M fresh_model"
proof -
  have j: "(\<lambda>p. (fst p, fst (snd p))) \<in> (borel :: real measure) \<Otimes>\<^sub>M fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M wiener_space"
    by measurable
  have a: "(\<lambda>p. wiener_shift (fst p) (fst (snd p))) \<in> (borel :: real measure) \<Otimes>\<^sub>M fresh_model \<rightarrow>\<^sub>M wiener_space"
    using measurable_comp[OF j measurable_wiener_shift_joint] by (simp add: comp_def)
  have b: "(\<lambda>p. snd (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M fresh_model \<rightarrow>\<^sub>M unif_stream" by measurable
  show ?thesis unfolding fresh_shift_def
    using measurable_Pair[OF a b] by (simp add: measurable_cong_sets[OF refl sets_fresh_model])
qed

lemma fresh_shift_measurable [measurable]: "fresh_shift t \<in> fresh_model \<rightarrow>\<^sub>M fresh_model"
  using measurable_Pair_compose_split[OF fresh_shift_joint_measurable[unfolded split_beta'[symmetric]],
      of "\<lambda>_. t" fresh_model "\<lambda>w. w"]
  by simp

theorem fresh_shift_preserving:
  assumes t: "0 \<le> t"
  shows "distr fresh_model fresh_model (fresh_shift t) = fresh_model"
proof -
  have "wiener \<Otimes>\<^sub>M unif_stream = distr wiener wiener_space (wiener_shift t) \<Otimes>\<^sub>M distr unif_stream unif_stream (\<lambda>u. u)"
    by (simp add: wiener_shift_preserving[OF t])
  also have "\<dots> = distr (wiener \<Otimes>\<^sub>M unif_stream) (wiener_space \<Otimes>\<^sub>M unif_stream) (\<lambda>(x, y). (wiener_shift t x, y))"
    by (rule pair_measure_distr) (simp_all add: prob_space_imp_sigma_finite prob_space_unif_stream)
  also have "\<dots> = distr fresh_model fresh_model (fresh_shift t)"
    by (rule distr_cong) (auto simp: fresh_model_def fresh_shift_def)
  finally show ?thesis by (simp add: fresh_model_def)
qed

subsection \<open>The time shift is independent of the past\<close>

theorem fresh_shift_indep_past:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set fresh_model (sets (fresh_F s))
    (sets (vimage_algebra (space fresh_model) (fresh_shift s) fresh_model))"
proof -
  let ?\<Omega> = "space fresh_model"
  let ?A = "sets (wiener_past s)"
  let ?B = "sets (wiener_future s)"
  let ?GA = "{a \<times> space unif_stream |a. a \<in> ?A}"
  let ?GB = "{b \<times> e |b e. b \<in> ?B \<and> e \<in> sets unif_stream}"
  have sp: "space (wiener \<Otimes>\<^sub>M unif_stream) = ?\<Omega>" by (simp add: fresh_model_def)
  have stA: "Int_stable ?A" by (auto intro!: Int_stableI sets.Int)
  have stB: "Int_stable ?B" by (auto intro!: Int_stableI sets.Int)
  have ind: "prob_space.indep_set fresh_model (sigma_sets ?\<Omega> ?GA) (sigma_sets ?\<Omega> ?GB)"
    using indep_set_pair_rectangles[OF prob_space_wiener prob_space_unif_stream
        wiener_future_indep_past[OF s] stA stB]
    by (simp add: fresh_model_def)
  text \<open>The natural filtration of the path is generated by rectangles of the past.\<close>
  have past: "sets (fresh_F s) \<subseteq> sigma_sets ?\<Omega> ?GA"
  proof -
    have "sets (fresh_F s) = sigma_sets ?\<Omega> (\<Union>u\<in>{0..s}. {process fresh_W u -` B \<inter> ?\<Omega> |B. B \<in> sets borel})"
      by (simp add: fresh_F_def sets_natural_filtration)
    also have "\<dots> \<subseteq> sigma_sets ?\<Omega> ?GA"
    proof (rule sigma_sets_mono', intro subsetI, elim UN_E CollectE exE conjE)
      fix x u and B :: "real set" assume u: "u \<in> {0..s}" and x: "x = process fresh_W u -` B \<inter> ?\<Omega>"
        and B: "B \<in> sets borel"
      have "process wiener_process u -` B \<inter> space (proc_source wiener_process) \<in> ?A"
        using u B unfolding sets_natural_filtration by (intro sigma_sets.Basic) blast
      moreover have "process fresh_W u -` B \<inter> ?\<Omega> =
          (process wiener_process u -` B \<inter> space (proc_source wiener_process)) \<times> space unif_stream"
        using u by (auto simp: fresh_W_apply wiener_process_apply wiener_process_source space_wiener space_fresh_model)
      ultimately show "x \<in> ?GA" unfolding x by blast
    qed
    finally show ?thesis .
  qed
  text \<open>The shift is measurable with respect to the future of the path and the stream.\<close>
  have GB: "?GB \<subseteq> Pow ?\<Omega>"
    using sets.sets_into_space[of _ "wiener_future s"] by (auto simp: space_wiener_future space_fresh_model)
  let ?N = "sigma ?\<Omega> ?GB"
  have spN: "space ?N = ?\<Omega>" using GB by (simp add: space_measure_of_conv)
  have setsN: "sets ?N = sigma_sets ?\<Omega> ?GB" using GB by (simp add: sets_measure_of_conv)
  have fstN: "fst \<in> ?N \<rightarrow>\<^sub>M wiener_future s"
  proof (rule measurableI)
    show "x \<in> space ?N \<Longrightarrow> fst x \<in> space (wiener_future s)" for x
      unfolding spN by (auto simp: space_wiener_future space_fresh_model)
    fix b assume b: "b \<in> sets (wiener_future s)"
    have "fst -` b \<inter> space ?N = b \<times> space unif_stream"
      using sets.sets_into_space[OF b] unfolding spN by (auto simp: space_fresh_model space_wiener_future)
    also have "\<dots> \<in> sets ?N" unfolding setsN using b sets.top[of unif_stream] by (intro sigma_sets.Basic) auto
    finally show "fst -` b \<inter> space ?N \<in> sets ?N" .
  qed
  have sndN: "snd \<in> ?N \<rightarrow>\<^sub>M unif_stream"
  proof (rule measurableI)
    fix e assume e: "e \<in> sets unif_stream"
    have top: "wiener_paths \<in> ?B" using sets.top[of "wiener_future s"] by (simp add: space_wiener_future)
    have "snd -` e \<inter> space ?N = wiener_paths \<times> e" unfolding spN by (auto simp: space_fresh_model)
    also have "\<dots> \<in> sets ?N" unfolding setsN using e top by (intro sigma_sets.Basic) blast
    finally show "snd -` e \<inter> space ?N \<in> sets ?N" .
  qed simp
  have shN: "fresh_shift s \<in> ?N \<rightarrow>\<^sub>M fresh_model"
  proof -
    have a: "(\<lambda>\<omega>. wiener_shift s (fst \<omega>)) \<in> ?N \<rightarrow>\<^sub>M wiener_space"
      using measurable_comp[OF fstN wiener_shift_future_measurable[OF s]] by (simp add: comp_def)
    show ?thesis unfolding fresh_shift_def
      using measurable_Pair[OF a sndN] by (simp add: measurable_cong_sets[OF refl sets_fresh_model])
  qed
  have fut: "sets (vimage_algebra ?\<Omega> (fresh_shift s) fresh_model) \<subseteq> sigma_sets ?\<Omega> ?GB"
  proof -
    have "{fresh_shift s -` A \<inter> ?\<Omega> |A. A \<in> sets fresh_model} \<subseteq> sets ?N"
      using measurable_sets[OF shN] by (auto simp: spN)
    then show ?thesis unfolding sets_vimage_algebra
      using sigma_sets_le_sets_iff[of ?N] by (simp add: spN setsN)
  qed
  show ?thesis unfolding prob_space.indep_set_def[OF prob_space_fresh_model]
    by (rule prob_space.indep_sets_mono_sets[OF prob_space_fresh_model
          ind[unfolded prob_space.indep_set_def[OF prob_space_fresh_model]]])
      (use past fut in \<open>auto split: bool.split\<close>)
qed


subsection \<open>The draws\<close>

lemma distr_pair_snd_prob:
  assumes "prob_space M1" "sigma_finite_measure M2"
  shows "distr (M1 \<Otimes>\<^sub>M M2) M2 snd = M2"
proof -
  interpret M1: prob_space M1 by (rule assms(1))
  interpret M2: sigma_finite_measure M2 by (rule assms(2))
  interpret P: pair_sigma_finite M2 M1 by unfold_locales
  have "distr (M1 \<Otimes>\<^sub>M M2) M2 snd = distr (distr (M2 \<Otimes>\<^sub>M M1) (M1 \<Otimes>\<^sub>M M2) (\<lambda>(x, y). (y, x))) M2 snd"
    using P.pair_sigma_finite_axioms
    by (subst pair_sigma_finite.distr_pair_swap[of M1 M2]) (simp_all add: pair_sigma_finite_def M1.sigma_finite_measure_axioms M2.sigma_finite_measure_axioms)
  also have "\<dots> = distr (M2 \<Otimes>\<^sub>M M1) M2 fst"
    by (subst distr_distr) (auto simp: comp_def split_beta')
  also have "\<dots> = M2" by (rule M1.distr_pair_fst)
  finally show ?thesis .
qed

lemma unif_stream_iter:
  "distr (unif01 \<Otimes>\<^sub>M unif_stream) unif_stream (\<lambda>(x, v). case_nat x v) = unif_stream"
proof -
  have "sequence_space unif01"
    by (simp add: sequence_space_def product_prob_space_def product_prob_space_axioms_def
        product_sigma_finite_def prob_space_unif01 prob_space_imp_sigma_finite)
  then show ?thesis unfolding unif_stream_def by (rule sequence_space.PiM_iter)
qed

lemma fresh_draw_measurable [measurable]: "fresh_draw \<in> borel_measurable fresh_model"
proof -
  have c: "(\<lambda>u. u 0) \<in> unif_stream \<rightarrow>\<^sub>M borel"
    unfolding unif_stream_def
    using measurable_component_singleton[of 0 UNIV "\<lambda>_. unif01"]
    by (simp add: measurable_cong_sets[OF refl sets_uniform_measure])
  show ?thesis unfolding fresh_draw_def using measurable_comp[OF snd_fresh_measurable c] by (simp add: comp_def)
qed

lemma unif_stream_tl_measurable [measurable]: "(\<lambda>u n. u (Suc n)) \<in> unif_stream \<rightarrow>\<^sub>M unif_stream"
  unfolding unif_stream_def by (rule measurable_PiM_single') (auto simp: space_PiM)

lemma fresh_drop_measurable [measurable]: "fresh_drop \<in> fresh_model \<rightarrow>\<^sub>M fresh_model"
proof -
  have b: "(\<lambda>\<omega>. \<lambda>n. snd \<omega> (Suc n)) \<in> fresh_model \<rightarrow>\<^sub>M unif_stream"
    using measurable_comp[OF snd_fresh_measurable unif_stream_tl_measurable] by (simp add: comp_def)
  show ?thesis unfolding fresh_drop_def
    using measurable_Pair[OF fst_fresh_measurable b] by (simp add: measurable_cong_sets[OF refl sets_fresh_model])
qed

text \<open>The current draw and the remaining outcome are independent; the draw is
  uniform and the remaining outcome has the law of the whole.\<close>

theorem fresh_draw_drop_law:
  "distr fresh_model (borel \<Otimes>\<^sub>M fresh_model) (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) = unif01 \<Otimes>\<^sub>M fresh_model"
proof (rule pair_measure_eqI[symmetric])
  have sfU: "sigma_finite_measure unif_stream" by (rule prob_space_imp_sigma_finite[OF prob_space_unif_stream])
  show "sigma_finite_measure unif01" by (rule prob_space_imp_sigma_finite[OF prob_space_unif01])
  show "sigma_finite_measure fresh_model" by (rule prob_space_imp_sigma_finite[OF prob_space_fresh_model])
  show "sets (unif01 \<Otimes>\<^sub>M fresh_model) = sets (distr fresh_model (borel \<Otimes>\<^sub>M fresh_model) (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)))"
    by (simp add: sets_pair_measure_cong[OF sets_uniform_measure refl])
  fix A C assume A: "A \<in> sets unif01" and C: "C \<in> sets fresh_model"
  have Ab: "A \<in> sets borel" using A by simp
  have Cp: "C \<in> sets (wiener \<Otimes>\<^sub>M unif_stream)" using C by (simp only: fresh_model_def)
  have m: "(\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) \<in> fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M fresh_model" by measurable
  have AC: "A \<times> C \<in> sets (borel \<Otimes>\<^sub>M fresh_model)" using Ab C by (rule pair_measureI)
  let ?R = "(\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) -` (A \<times> C) \<inter> space fresh_model"
  have R: "?R \<in> sets (wiener \<Otimes>\<^sub>M unif_stream)"
    using measurable_sets[OF m AC] by (simp only: fresh_model_def)
  have it: "(\<lambda>(x, v). case_nat x v) \<in> unif01 \<Otimes>\<^sub>M unif_stream \<rightarrow>\<^sub>M unif_stream"
  proof -
    have "(\<lambda>p. case_nat (fst p) (snd p)) \<in> unif01 \<Otimes>\<^sub>M unif_stream \<rightarrow>\<^sub>M unif_stream"
      unfolding unif_stream_def by (rule measurable_case_nat') simp_all
    then show ?thesis unfolding split_beta' .
  qed
  have Cw: "Pair w -` C \<in> sets unif_stream" for w by (rule sets_Pair1[OF Cp])
  have sec: "emeasure unif_stream (Pair w -` ?R) = emeasure unif01 A * emeasure unif_stream (Pair w -` C)"
    if w: "w \<in> space wiener" for w
  proof -
    have Rw: "Pair w -` ?R \<in> sets unif_stream" by (rule sets_Pair1[OF R])
    have "emeasure unif_stream (Pair w -` ?R) =
        emeasure (distr (unif01 \<Otimes>\<^sub>M unif_stream) unif_stream (\<lambda>(x, v). case_nat x v)) (Pair w -` ?R)"
      by (simp add: unif_stream_iter)
    also have "\<dots> = emeasure (unif01 \<Otimes>\<^sub>M unif_stream) ((\<lambda>(x, v). case_nat x v) -` Pair w -` ?R \<inter> space (unif01 \<Otimes>\<^sub>M unif_stream))"
      by (rule emeasure_distr[OF it Rw])
    also have "(\<lambda>(x, v). case_nat x v) -` Pair w -` ?R \<inter> space (unif01 \<Otimes>\<^sub>M unif_stream) = A \<times> Pair w -` C"
      using w by (auto simp: space_pair_measure space_fresh_model space_wiener fresh_draw_def fresh_drop_def)
    also have "emeasure (unif01 \<Otimes>\<^sub>M unif_stream) (A \<times> Pair w -` C) = emeasure unif01 A * emeasure unif_stream (Pair w -` C)"
      by (rule sigma_finite_measure.emeasure_pair_measure_Times[OF sfU A Cw])
    finally show ?thesis .
  qed
  have "emeasure (distr fresh_model (borel \<Otimes>\<^sub>M fresh_model) (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>))) (A \<times> C) =
      emeasure (wiener \<Otimes>\<^sub>M unif_stream) ?R"
    using emeasure_distr[OF m AC] by (simp add: fresh_model_def)
  also have "\<dots> = (\<integral>\<^sup>+ w. emeasure unif_stream (Pair w -` ?R) \<partial>wiener)"
    by (rule sigma_finite_measure.emeasure_pair_measure_alt[OF sfU R])
  also have "\<dots> = (\<integral>\<^sup>+ w. emeasure unif01 A * emeasure unif_stream (Pair w -` C) \<partial>wiener)"
    by (rule nn_integral_cong, rule sec)
  also have "\<dots> = emeasure unif01 A * (\<integral>\<^sup>+ w. emeasure unif_stream (Pair w -` C) \<partial>wiener)"
    by (rule nn_integral_cmult[OF sigma_finite_measure.measurable_emeasure_Pair[OF sfU Cp]])
  also have "\<dots> = emeasure unif01 A * emeasure fresh_model C"
    by (simp add: sigma_finite_measure.emeasure_pair_measure_alt[OF sfU Cp] fresh_model_def)
  finally show "emeasure unif01 A * emeasure fresh_model C =
      emeasure (distr fresh_model (borel \<Otimes>\<^sub>M fresh_model) (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>))) (A \<times> C)" ..
qed

corollary fresh_draw_uniform: "distr fresh_model borel fresh_draw = unif01"
proof -
  have m: "(\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) \<in> fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M fresh_model" by measurable
  have "distr fresh_model borel fresh_draw =
      distr (distr fresh_model (borel \<Otimes>\<^sub>M fresh_model) (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>))) borel fst"
    by (subst distr_distr[OF _ m]) (simp_all add: comp_def)
  also have "\<dots> = distr (unif01 \<Otimes>\<^sub>M fresh_model) unif01 fst"
    unfolding fresh_draw_drop_law by (rule distr_cong) simp_all
  also have "\<dots> = unif01" by (rule prob_space.distr_pair_fst[OF prob_space_fresh_model])
  finally show ?thesis .
qed

corollary fresh_drop_preserving: "distr fresh_model fresh_model fresh_drop = fresh_model"
proof -
  have m: "(\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) \<in> fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M fresh_model" by measurable
  have "distr fresh_model fresh_model fresh_drop =
      distr (distr fresh_model (borel \<Otimes>\<^sub>M fresh_model) (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>))) fresh_model snd"
    by (subst distr_distr[OF _ m]) (simp_all add: comp_def)
  also have "\<dots> = distr (unif01 \<Otimes>\<^sub>M fresh_model) fresh_model snd"
    unfolding fresh_draw_drop_law ..
  also have "\<dots> = fresh_model"
    by (rule distr_pair_snd_prob[OF prob_space_unif01 prob_space_imp_sigma_finite[OF prob_space_fresh_model]])
  finally show ?thesis .
qed

corollary fresh_draw_indep_drop:
  "prob_space.indep_set fresh_model (sets (vimage_algebra (space fresh_model) fresh_draw borel))
     (sets (vimage_algebra (space fresh_model) fresh_drop fresh_model))"
proof -
  interpret P: prob_space fresh_model by (rule prob_space_fresh_model)
  have m: "(\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) \<in> fresh_model \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M fresh_model" by measurable
  have dm: "fresh_draw \<in> space fresh_model \<rightarrow> space borel" and pm: "fresh_drop \<in> space fresh_model \<rightarrow> space fresh_model"
    using measurable_space[OF fresh_drop_measurable] by auto
  have sfF: "sigma_finite_measure fresh_model" by (rule prob_space_imp_sigma_finite[OF prob_space_fresh_model])
  show ?thesis unfolding P.indep_sets2_eq sets_vimage_algebra2[OF dm] sets_vimage_algebra2[OF pm]
  proof (intro conjI ballI)
    show "{fresh_draw -` A \<inter> space fresh_model |A. A \<in> sets borel} \<subseteq> P.events"
      using measurable_sets[OF fresh_draw_measurable] by auto
    show "{fresh_drop -` A \<inter> space fresh_model |A. A \<in> sets fresh_model} \<subseteq> P.events"
      using measurable_sets[OF fresh_drop_measurable] by auto
    fix a b assume a: "a \<in> {fresh_draw -` A \<inter> space fresh_model |A. A \<in> sets borel}"
      and b: "b \<in> {fresh_drop -` A \<inter> space fresh_model |A. A \<in> sets fresh_model}"
    then obtain A C where ab: "a = fresh_draw -` A \<inter> space fresh_model" "b = fresh_drop -` C \<inter> space fresh_model"
      and A: "A \<in> sets borel" and C: "C \<in> sets fresh_model" by auto
    have AC: "A \<times> C \<in> sets (borel \<Otimes>\<^sub>M fresh_model)" using A C by (rule pair_measureI)
    have "a \<inter> b = (\<lambda>\<omega>. (fresh_draw \<omega>, fresh_drop \<omega>)) -` (A \<times> C) \<inter> space fresh_model" using ab by auto
    then have "P.prob (a \<inter> b) = measure (unif01 \<Otimes>\<^sub>M fresh_model) (A \<times> C)"
      using measure_distr[OF m AC] by (simp add: fresh_draw_drop_law)
    also have "\<dots> = measure unif01 A * measure fresh_model C"
      using sigma_finite_measure.emeasure_pair_measure_Times[OF sfF, of A unif01 C] A C
      by (simp add: measure_def enn2real_mult)
    also have "measure unif01 A = P.prob a"
      using measure_distr[OF fresh_draw_measurable A] ab by (simp add: fresh_draw_uniform)
    also have "measure fresh_model C = P.prob b"
      using measure_distr[OF fresh_drop_measurable C] ab by (simp add: fresh_drop_preserving)
    finally show "P.prob (a \<inter> b) = P.prob a * P.prob b" .
  qed
qed

end
