theory Multi_Brownian_Euclidean
  imports Multi_Wiener_Shift_Markov
begin

section \<open>Euclidean Brownian motion and its coordinates\<close>

subsection \<open>Process constructors\<close>

definition euclidean_component ::
  "(real, 'a, real^'d::finite) stochastic_process \<Rightarrow> 'd \<Rightarrow> (real, 'a, real) stochastic_process" where
  "euclidean_component V i =
    prob_space.process_of (proc_source V) borel {0..} (\<lambda>t w. process V t w $ i) 0"

definition multi_vec_process ::
  "'a measure \<Rightarrow> ('d::finite \<Rightarrow> (real, 'a, real) stochastic_process) \<Rightarrow> (real, 'a, real^'d) stochastic_process" where
  "multi_vec_process M W = prob_space.process_of M borel {0..} (\<lambda>t w. \<chi> i. process (W i) t w) 0"

lemma euclidean_component_measurable:
  fixes V :: "(real, 'a, real^'d::finite) stochastic_process"
  assumes target: "sets (proc_target V) = sets borel" and t: "0 \<le> t"
  shows "(\<lambda>w. process V t w $ i) \<in> borel_measurable (proc_source V)"
proof -
  have "process V t \<in> borel_measurable (proc_source V)"
    using stochastic_process_measurable[of V t] by (simp only: measurable_cong_sets[OF refl target])
  then show ?thesis
    by (rule measurable_compose[OF _ borel_measurable_continuous_onI[OF continuous_on_component[OF continuous_on_id]]])
qed

lemma
  fixes V :: "(real, 'a, real^'d::finite) stochastic_process"
  assumes target: "sets (proc_target V) = sets borel"
  shows euclidean_component_source: "proc_source (euclidean_component V i) = proc_source V"
    and euclidean_component_target: "proc_target (euclidean_component V i) = borel"
    and euclidean_component_index: "proc_index (euclidean_component V i) = {0..}"
    and euclidean_component_apply: "0 \<le> t \<Longrightarrow> process (euclidean_component V i) t w = process V t w $ i"
proof -
  have P: "prob_space (proc_source V)" by (rule proc_source.prob_space_axioms)
  have m: "\<forall>t\<in>{0..}. (\<lambda>w. process V t w $ i) \<in> proc_source V \<rightarrow>\<^sub>M borel"
    using euclidean_component_measurable[OF target] by simp
  show "proc_source (euclidean_component V i) = proc_source V"
    "proc_target (euclidean_component V i) = borel"
    unfolding euclidean_component_def
    by (simp_all add: prob_space.source_process_of[OF P m] prob_space.target_process_of[OF P m])
  show "proc_index (euclidean_component V i) = {0..}"
    unfolding euclidean_component_def by (simp add: prob_space.index_process_of[OF P])
  show "process (euclidean_component V i) t w = process V t w $ i" if "0 \<le> t"
    unfolding euclidean_component_def using that
    by (simp add: prob_space.process_process_of[OF P m])
qed

lemma
  fixes W :: "'d::finite \<Rightarrow> (real, 'a, real) stochastic_process"
  assumes ps: "prob_space M" and meas: "\<And>i t. 0 \<le> t \<Longrightarrow> process (W i) t \<in> borel_measurable M"
  shows multi_vec_process_source: "proc_source (multi_vec_process M W) = M"
    and multi_vec_process_target: "proc_target (multi_vec_process M W) = borel"
    and multi_vec_process_index: "proc_index (multi_vec_process M W) = {0..}"
    and multi_vec_process_apply: "0 \<le> t \<Longrightarrow> process (multi_vec_process M W) t w = (\<chi> i. process (W i) t w)"
proof -
  note P = ps
  have m: "\<forall>t\<in>{0..}. (\<lambda>w. \<chi> i. process (W i) t w) \<in> M \<rightarrow>\<^sub>M borel"
    using meas by (auto intro!: borel_measurable_vec_lambda)
  show "proc_source (multi_vec_process M W) = M" "proc_target (multi_vec_process M W) = borel"
    unfolding multi_vec_process_def
    by (simp_all add: prob_space.source_process_of[OF P m] prob_space.target_process_of[OF P m])
  show "proc_index (multi_vec_process M W) = {0..}"
    unfolding multi_vec_process_def by (simp add: prob_space.index_process_of[OF P])
  show "process (multi_vec_process M W) t w = (\<chi> i. process (W i) t w)" if "0 \<le> t"
    unfolding multi_vec_process_def using that
    by (simp add: prob_space.process_process_of[OF P m])
qed

subsection \<open>The coordinates of a Euclidean Brownian motion\<close>

context euclidean_brownian_motion
begin

lemma increment_measurable:
  assumes target: "sets (proc_target W) = sets borel" and s: "0 \<le> s" and t: "0 \<le> t"
  shows "(\<lambda>w. process W t w - process W s w) \<in> borel_measurable (proc_source W)"
proof -
  have "process W t \<in> borel_measurable (proc_source W)" "process W s \<in> borel_measurable (proc_source W)"
    using stochastic_process_measurable[of W t] stochastic_process_measurable[of W s] s t index
    by (simp_all only: measurable_cong_sets[OF refl target])
  then show ?thesis by measurable
qed

lemma increment_indep_coordinates:
  assumes target: "sets (proc_target W) = sets borel" and st: "0 \<le> s" "s \<le> t"
  shows "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
    (\<lambda>i w. (process W t w - process W s w) $ i) UNIV"
proof -
  have ps: "prob_space (proc_source W)" by (rule proc_source.prob_space_axioms)
  have f: "(\<lambda>w. process W t w - process W s w) \<in> proc_source W \<rightarrow>\<^sub>M borel"
    by (rule increment_measurable[OF target]) (use st in auto)
  have "prob_space.indep_vars (euclidean_centered_normal (t - s) :: (real^'d) measure)
      (\<lambda>_. borel) (\<lambda>i x. x $ i) UNIV"
    by (rule euclidean_centered_normal_independent_coordinates) (use st in simp)
  then have "prob_space.indep_vars (distr (proc_source W) borel (\<lambda>w. process W t w - process W s w))
      (\<lambda>_. borel) (\<lambda>i x. x $ i) UNIV"
    using normal_increments[OF st] by simp
  then show ?thesis
    by (subst (asm) indep_vars_distr_iff[OF ps f _ UNIV_not_empty]) (rule borel_measurable_continuous_onI[OF continuous_on_component[OF continuous_on_id]])
qed

lemma euclidean_component_borel_brownian_motion:
  assumes target: "sets (proc_target W) = sets borel"
  shows "borel_brownian_motion (euclidean_component W i)"
proof -
  have ps: "prob_space (proc_source W)" by (rule proc_source.prob_space_axioms)
  have src: "proc_source (euclidean_component W i) = proc_source W"
    by (rule euclidean_component_source[OF target])
  have tgt: "proc_target (euclidean_component W i) = borel"
    by (rule euclidean_component_target[OF target])
  have app: "process (euclidean_component W i) t w = process W t w $ i" if "0 \<le> t" for t w
    by (rule euclidean_component_apply[OF target that])
  show ?thesis
  proof (intro borel_brownian_motion.intro brownian_motion.intro)
    show "proc_index (euclidean_component W i) = {0..}"
      by (rule euclidean_component_index[OF target])
    show "AE w in proc_source (euclidean_component W i). process (euclidean_component W i) 0 w = 0"
      unfolding src using init_0 by (rule eventually_mono) (simp add: app)
    show "indep_increments (euclidean_component W i)"
    proof (rule indep_incrementsI)
      fix l :: "real list"
      assume l: "set l \<subseteq> proc_index (euclidean_component W i)" "sorted l" "2 \<le> length l"
      have l0: "0 \<le> l ! k" if "k < length l" for k
        using l(1) nth_mem[OF that] by (auto simp: euclidean_component_index[OF target])
      have lW: "set l \<subseteq> proc_index W" using l(1) by (simp add: euclidean_component_index[OF target] index)
      have iv: "prob_space.indep_vars (proc_source W) (\<lambda>_. proc_target W)
          (\<lambda>k v. process W (l ! k) v - process W (l ! (k - 1)) v) {1..<length l}"
        by (rule indep_incrementsE[OF indep_increments conjI[OF lW conjI[OF l(2,3)]]])
      have "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
          (\<lambda>k v. (process W (l ! k) v - process W (l ! (k - 1)) v) $ i) {1..<length l}"
        by (rule prob_space.indep_vars_compose2[OF ps iv, where Y="\<lambda>_ x. x $ i"])
           (simp only: measurable_cong_sets[OF target refl]; measurable)
      then show "prob_space.indep_vars (proc_source (euclidean_component W i))
          (\<lambda>_. proc_target (euclidean_component W i))
          (\<lambda>k v. process (euclidean_component W i) (l ! k) v -
            process (euclidean_component W i) (l ! (k - 1)) v) {1..<length l}"
        unfolding src tgt
        by (rule prob_space.indep_vars_cong[OF ps, THEN iffD1, OF refl _ refl, rotated])
          (auto simp: app l0)
    qed
    show "distr (proc_source (euclidean_component W i)) borel
        (\<lambda>w. process (euclidean_component W i) t w - process (euclidean_component W i) s w) =
        centered_normal (t - s)" if st: "0 \<le> s" "s \<le> t" for s t
    proof -
      have f: "(\<lambda>w. process W t w - process W s w) \<in> proc_source W \<rightarrow>\<^sub>M borel"
        by (rule increment_measurable[OF target]) (use st in auto)
      have "distr (proc_source W) borel (\<lambda>w. process (euclidean_component W i) t w -
          process (euclidean_component W i) s w) =
        distr (proc_source W) borel ((\<lambda>x::real^'d. x $ i) \<circ> (\<lambda>w. process W t w - process W s w))"
        by (rule distr_cong) (use st in \<open>auto simp: app comp_def\<close>)
      also have "\<dots> = distr (distr (proc_source W) borel (\<lambda>w. process W t w - process W s w)) borel (\<lambda>x::real^'d. x $ i)"
        by (rule distr_distr[symmetric]) (use f in \<open>measurable\<close>)
      also have "\<dots> = centered_normal (t - s)"
        using normal_increments[OF st] euclidean_centered_normal_coordinate[of "t - s" i] st by simp
      finally show ?thesis by (simp add: src)
    qed
    show "AE w in proc_source (euclidean_component W i).
        continuous_on {0..} (\<lambda>t. process (euclidean_component W i) t w)"
      unfolding src using AE_continuous
    proof (rule eventually_mono)
      fix w assume c: "continuous_on {0..} (\<lambda>t. process W t w)"
      have "continuous_on {0..} (\<lambda>t. process W t w $ i)" by (rule continuous_on_component[OF c])
      then show "continuous_on {0..} (\<lambda>t. process (euclidean_component W i) t w)"
        by (rule continuous_on_cong[THEN iffD2, OF refl, rotated]) (simp add: app)
    qed
    show "borel_brownian_motion_axioms (euclidean_component W i)"
      by (rule borel_brownian_motion_axioms.intro) (simp add: tgt)
  qed
qed

end

subsection \<open>Independence of coordinates across independent blocks\<close>

lemma (in prob_space) indep_vars_vec_blocks:
  fixes Y :: "'k \<Rightarrow> 'a \<Rightarrow> real^'d::finite" and K :: "'k set"
  assumes Y: "indep_vars (\<lambda>_. borel) Y K"
    and coords: "\<And>k. k \<in> K \<Longrightarrow> indep_vars (\<lambda>_. borel) (\<lambda>i w. Y k w $ i) UNIV"
  shows "indep_vars (\<lambda>_. borel) (\<lambda>(i, k) w. Y k w $ i) (UNIV \<times> K)"
proof -
  have Ym: "Y k \<in> borel_measurable M" if "k \<in> K" for k
    using Y that unfolding indep_vars_def2 by auto
  have Yc: "(\<lambda>w. Y k w $ i) \<in> borel_measurable M" if "k \<in> K" for k i
    by (rule measurable_compose[OF Ym[OF that] borel_measurable_continuous_onI[OF continuous_on_component[OF continuous_on_id]]])
  have Yi: "indep_sets (\<lambda>k. {Y k -` A \<inter> space M |A. A \<in> sets borel}) K"
    using Y unfolding indep_vars_def2 by auto
  have Ci: "indep_sets (\<lambda>i. {(\<lambda>w. Y k w $ i) -` A \<inter> space M |A. A \<in> sets borel}) UNIV" if "k \<in> K" for k
    using coords[OF that] unfolding indep_vars_def2 by auto
  show ?thesis
    unfolding indep_vars_def2
  proof (intro conjI ballI indep_setsI)
    show "(case x of (i, k) \<Rightarrow> \<lambda>w. Y k w $ i) \<in> borel_measurable M" if "x \<in> UNIV \<times> K" for x
      using that Yc by auto
    show "{(case x of (i, k) \<Rightarrow> \<lambda>w. Y k w $ i) -` A \<inter> space M |A. A \<in> sets borel} \<subseteq> events"
      if "x \<in> UNIV \<times> K" for x
      using that Yc by (auto simp: measurable_sets)
  next
    fix A J
    assume J: "J \<noteq> {}" "J \<subseteq> UNIV \<times> K" "finite J"
      and AJ: "\<forall>j\<in>J. A j \<in> {(case j of (i, k) \<Rightarrow> \<lambda>w. Y k w $ i) -` B \<inter> space M |B. B \<in> sets borel}"
    obtain B where B: "\<And>j. j \<in> J \<Longrightarrow> B j \<in> sets borel"
      and AB: "\<And>j. j \<in> J \<Longrightarrow> A j = (case j of (i, k) \<Rightarrow> \<lambda>w. Y k w $ i) -` B j \<inter> space M"
      using bchoice[OF AJ[unfolded mem_Collect_eq]] by metis
    define Kj where "Kj = snd ` J"
    define I where "I k = {i. (i, k) \<in> J}" for k
    define box where "box k = {x::real^'d. \<forall>i\<in>I k. x $ i \<in> B (i, k)}" for k
    have Kj: "finite Kj" "Kj \<noteq> {}" "Kj \<subseteq> K"
      using J by (auto simp: Kj_def)
    have I: "finite (I k)" for k by simp
    have Ine: "I k \<noteq> {}" if "k \<in> Kj" for k
      using that by (force simp: Kj_def I_def)
    have box: "box k \<in> sets borel" if "k \<in> Kj" for k
    proof -
      have "Measurable.pred borel (\<lambda>x::real^'d. \<forall>i\<in>I k. x $ i \<in> B (i, k))"
        using B by (intro pred_intros_finite[OF I]) (auto simp: I_def)
      then show ?thesis by (simp add: box_def pred_def)
    qed
    have block: "Y k -` box k \<inter> space M = (\<Inter>i\<in>I k. A (i, k))" if "k \<in> Kj" for k
      using Ine[OF that] by (auto simp: box_def AB I_def)
    have "(\<Inter>k\<in>Kj. Y k -` box k \<inter> space M) = (\<Inter>k\<in>Kj. \<Inter>i\<in>I k. A (i, k))"
      using block by simp
    also have "\<dots> = \<Inter> (A ` J)"
      by (auto simp: Kj_def I_def) (metis snd_conv)
    finally have "prob (\<Inter> (A ` J)) = prob (\<Inter>k\<in>Kj. Y k -` box k \<inter> space M)"
      by simp
    also have "\<dots> = (\<Prod>k\<in>Kj. prob (Y k -` box k \<inter> space M))"
      by (rule indep_setsD[OF Yi Kj(3,2,1)]) (use box in auto)
    also have "\<dots> = (\<Prod>k\<in>Kj. \<Prod>i\<in>I k. prob (A (i, k)))"
    proof (rule prod.cong[OF refl])
      fix k assume k: "k \<in> Kj"
      have "prob (\<Inter>i\<in>I k. A (i, k)) = (\<Prod>i\<in>I k. prob (A (i, k)))"
        by (rule indep_setsD[OF Ci[of k] _ Ine[OF k] I]) (use k Kj B in \<open>auto simp: AB I_def\<close>)
      then show "prob (Y k -` box k \<inter> space M) = (\<Prod>i\<in>I k. prob (A (i, k)))"
        by (simp add: block[OF k])
    qed
    also have "\<dots> = (\<Prod>(k, i)\<in>Sigma Kj I. prob (A (i, k)))"
      by (rule prod.Sigma) (use Kj in auto)
    also have "\<dots> = (\<Prod>j\<in>J. prob (A j))"
      by (rule prod.reindex_bij_witness[where i=prod.swap and j=prod.swap]) (force simp: Kj_def I_def)+
    finally show "prob (\<Inter> (A ` J)) = (\<Prod>j\<in>J. prob (A j))" .
  qed
qed

subsection \<open>Euclidean Brownian motion gives a multidimensional Brownian motion\<close>

theorem (in euclidean_brownian_motion) euclidean_multi_borel_brownian_motion:
  assumes target: "sets (proc_target W) = sets borel"
  shows "multi_borel_brownian_motion (proc_source W) (euclidean_component W)"
proof -
  have ps: "prob_space (proc_source W)" by (rule proc_source.prob_space_axioms)
  show ?thesis
  proof (intro multi_borel_brownian_motion.intro multi_borel_brownian_motion_axioms.intro ps)
    show "proc_source (euclidean_component W i) = proc_source W" for i
      by (rule euclidean_component_source[OF target])
    show "borel_brownian_motion (euclidean_component W i)" for i
      by (rule euclidean_component_borel_brownian_motion[OF target])
    fix l :: "real list"
    assume l: "set l \<subseteq> {0..}" "sorted l" "2 \<le> length l"
    have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by auto
    have lW: "set l \<subseteq> proc_index W" using l(1) by (simp add: index)
    have iv: "prob_space.indep_vars (proc_source W) (\<lambda>_. proc_target W)
        (\<lambda>k v. process W (l ! k) v - process W (l ! (k - 1)) v) {1..<length l}"
      by (rule indep_incrementsE[OF indep_increments conjI[OF lW conjI[OF l(2,3)]]])
    have Y: "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
        (\<lambda>k v. process W (l ! k) v - process W (l ! (k - 1)) v) {1..<length l}"
      using iv unfolding prob_space.indep_vars_def2[OF ps]
      by (simp add: measurable_cong_sets[OF refl target] target)
    have coords: "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
        (\<lambda>i w. (process W (l ! k) w - process W (l ! (k - 1)) w) $ i) UNIV" if k: "k \<in> {1..<length l}" for k
    proof (rule increment_indep_coordinates[OF target])
      show "0 \<le> l ! (k - 1)" using k by (intro l0) auto
      show "l ! (k - 1) \<le> l ! k" using k l(2) by (intro sorted_nth_mono) auto
    qed
    have "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
        (\<lambda>(i, k) w. (process W (l ! k) w - process W (l ! (k - 1)) w) $ i) (UNIV \<times> {1..<length l})"
      by (rule prob_space.indep_vars_vec_blocks[OF ps Y coords])
    then show "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
        (\<lambda>(i, k) w. process (euclidean_component W i) (l ! k) w -
          process (euclidean_component W i) (l ! (k - 1)) w) (UNIV \<times> {1..<length l})"
      by (rule prob_space.indep_vars_cong[OF ps, THEN iffD1, OF refl _ refl, rotated])
        (auto simp: euclidean_component_apply[OF target] l0)
  qed
qed

corollary (in euclidean_brownian_motion) euclidean_natural_relative_multi_brownian:
  assumes target: "sets (proc_target W) = sets borel"
  shows "relative_multi_brownian (proc_source W)
    (multi_natural_filtration (proc_source W) (euclidean_component W)) (euclidean_component W)"
proof -
  interpret E: multi_borel_brownian_motion "proc_source W" "euclidean_component W"
    by (rule euclidean_multi_borel_brownian_motion[OF target])
  show ?thesis by (rule E.multi_natural.relative_multi_brownian_axioms)
qed

corollary constructed_euclidean_relative_multi_brownian:
  "relative_multi_brownian euclidean_brownian_source
    (multi_natural_filtration euclidean_brownian_source (euclidean_component euclidean_brownian_process))
    (euclidean_component (euclidean_brownian_process :: (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process))"
  using constructed_euclidean_brownian_motion.euclidean_natural_relative_multi_brownian
  by simp

lemma euclidean_component_brownian_process_apply:
  "0 \<le> t \<Longrightarrow> process (euclidean_component (euclidean_brownian_process :: (real, 'd::finite \<Rightarrow> real \<Rightarrow> real, real^'d) stochastic_process) i) t w
    = process brownian_process t (w i)"
  by (simp add: euclidean_component_apply)

subsection \<open>Euclidean Brownian motion relative to a filtration\<close>

lemma sets_vimage_algebra_subset_measurable:
  assumes g: "g \<in> measurable (vimage_algebra X D N') N" "g \<in> X \<rightarrow> space N"
  shows "sets (vimage_algebra X g N) \<subseteq> sets (vimage_algebra X D N')"
proof -
  have "space (vimage_algebra X D N') = X" by simp
  then show ?thesis using measurable_sets[OF g(1)] g(2)
    by (subst sets_vimage_algebra2) (auto simp: space_vimage_algebra)
qed

lemma (in prob_space) indep_set_mono_right:
  assumes "indep_set A B" "B' \<subseteq> B"
  shows "indep_set A B'"
  using assms(1) unfolding indep_set_def
  by (rule indep_sets_mono_sets) (use assms(2) in \<open>auto split: bool.split\<close>)

theorem (in euclidean_brownian_motion) euclidean_relative_multi_brownianI:
  assumes target: "sets (proc_target W) = sets borel"
    and filt: "filtered_probability_space (proc_source W) F"
    and adapted: "adapted F (process W) borel"
    and future: "\<And>s t. 0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow>
      prob_space.indep_set (proc_source W) (sets (F s))
        (sets (vimage_algebra (space (proc_source W)) (\<lambda>w. process W t w - process W s w) borel))"
  shows "relative_multi_brownian (proc_source W) F (euclidean_component W)"
proof -
  interpret E: multi_borel_brownian_motion "proc_source W" "euclidean_component W"
    by (rule euclidean_multi_borel_brownian_motion[OF target])
  interpret FP: filtered_probability_space "proc_source W" F by (rule filt)
  have src: "proc_source (euclidean_component W i) = proc_source W" for i
    by (rule euclidean_component_source[OF target])
  have app: "process (euclidean_component W i) t w = process W t w $ i" if "0 \<le> t" for i t w
    by (rule euclidean_component_apply[OF target that])
  note sub = sets_vimage_algebra_subset_measurable
  note mono = prob_space.indep_set_mono_right[OF proc_source.prob_space_axioms]
  have incr: "(\<lambda>w. process (euclidean_component W i) t w - process (euclidean_component W i) s w)
      = (\<lambda>w. (process W t w - process W s w) $ i)" if st: "0 \<le> s" "0 \<le> t" for i s t
    using st by (simp add: app)
  have coord_meas: "(\<lambda>w. (process W t w - process W s w) $ i) \<in> measurable
      (vimage_algebra (space (proc_source W)) (\<lambda>w. process W t w - process W s w) borel) borel" for s t i
  proof -
    have [measurable]: "(\<lambda>w. process W t w - process W s w) \<in> measurable
        (vimage_algebra (space (proc_source W)) (\<lambda>w. process W t w - process W s w) borel) borel"
      by (rule measurable_vimage_algebra1) simp
    show ?thesis
      by (rule measurable_compose[OF _ borel_measurable_continuous_onI[OF continuous_on_component[OF continuous_on_id]]])
         measurable
  qed
  show ?thesis
  proof (intro relative_multi_brownian.intro filt relative_multi_brownian_axioms.intro)
    show "proc_source (euclidean_component W i) = proc_source W" for i by (rule src)
    show "relative_brownian_motion (euclidean_component W i) F" for i
    proof (intro relative_brownian_motion.intro E.component relative_brownian_motion_axioms.intro)
      show "filtered_probability_space (proc_source (euclidean_component W i)) F"
        unfolding src by (rule filt)
      show "adapted F (process (euclidean_component W i)) borel"
        unfolding adapted_def adapted_on_def
      proof (intro ballI)
        fix t :: real assume t: "t \<in> {0..}"
        have "process W t \<in> measurable (F t) borel" using adaptedD[OF adapted] t by simp
        then have "(\<lambda>w. process W t w $ i) \<in> borel_measurable (F t)"
          by (rule measurable_compose[OF _ borel_measurable_continuous_onI[OF continuous_on_component[OF continuous_on_id]]])
        then show "process (euclidean_component W i) t \<in> measurable (F t) borel"
          using t by (simp add: app cong: measurable_cong)
      qed
      fix s t :: real assume st: "0 \<le> s" "s \<le> t"
      have "prob_space.indep_set (proc_source W) (sets (F s))
          (sets (vimage_algebra (space (proc_source W))
            (\<lambda>w. process (euclidean_component W i) t w - process (euclidean_component W i) s w) borel))"
        unfolding incr[OF st(1) order_trans[OF st(1) st(2)]]
        by (intro mono[OF future[OF st]] sub[OF coord_meas]) simp_all
      then show "prob_space.indep_set (proc_source (euclidean_component W i)) (sets (F s))
          (sets (vimage_algebra (space (proc_source (euclidean_component W i)))
            (\<lambda>w. process (euclidean_component W i) t w - process (euclidean_component W i) s w) borel))"
        by (simp only: src)
    qed
    fix s t :: real assume st: "0 \<le> s" "s \<le> t"
    let ?V = "vimage_algebra (space (proc_source W)) (\<lambda>w. process W t w - process W s w) borel"
    have t0: "0 \<le> t" using st by simp
    have "(\<lambda>w i. (process W t w - process W s w) $ i) \<in> measurable ?V (PiM UNIV (\<lambda>_. borel))"
    proof (rule measurable_PiM_single')
      show "(\<lambda>w. (process W t w - process W s w) $ i) \<in> measurable ?V borel" for i by (rule coord_meas)
      show "(\<lambda>w i. (process W t w - process W s w) $ i) \<in> space ?V \<rightarrow> (\<Pi>\<^sub>E i\<in>UNIV. space borel)"
        by (simp add: space_PiM)
    qed
    then have "(\<lambda>w i. process (euclidean_component W i) t w - process (euclidean_component W i) s w)
        \<in> measurable ?V (PiM UNIV (\<lambda>_. borel))"
    proof -
      have eq: "(\<lambda>w i. process (euclidean_component W i) t w - process (euclidean_component W i) s w) =
          (\<lambda>w i. (process W t w - process W s w) $ i)"
        by (intro ext) (simp add: app st(1) t0)
      show ?thesis using \<open>(\<lambda>w i. (process W t w - process W s w) $ i) \<in> _\<close> by (simp only: eq)
    qed
    then show "prob_space.indep_set (proc_source W) (sets (F s)) (sets (vimage_algebra (space (proc_source W))
        (\<lambda>w i. process (euclidean_component W i) t w - process (euclidean_component W i) s w)
        (PiM UNIV (\<lambda>_. borel))))"
      using st
      by (intro mono[OF future[OF st]] sub) (auto simp: space_PiM)
    show "prob_space.indep_vars (proc_source W) (\<lambda>_. borel)
        (\<lambda>i w. process (euclidean_component W i) t w - process (euclidean_component W i) s w) UNIV"
      by (rule E.multi_natural_indep_components[OF st])
  qed
qed

subsection \<open>A multidimensional Brownian motion gives a Euclidean Brownian motion\<close>

context relative_multi_brownian
begin

lemma
  shows multi_vec_source: "proc_source (multi_vec_process M W) = M"
    and multi_vec_target: "proc_target (multi_vec_process M W) = borel"
    and multi_vec_index: "proc_index (multi_vec_process M W) = {0..}"
    and multi_vec_apply: "0 \<le> t \<Longrightarrow> process (multi_vec_process M W) t w = (\<chi> i. X i t w)"
proof -
  have meas: "\<And>i t. 0 \<le> t \<Longrightarrow> X i t \<in> borel_measurable M" by simp
  show "proc_source (multi_vec_process M W) = M"
    by (rule multi_vec_process_source[OF prob_space_axioms meas])
  show "proc_target (multi_vec_process M W) = borel"
    by (rule multi_vec_process_target[OF prob_space_axioms meas])
  show "proc_index (multi_vec_process M W) = {0..}"
    by (rule multi_vec_process_index[OF prob_space_axioms meas])
  show "0 \<le> t \<Longrightarrow> process (multi_vec_process M W) t w = (\<chi> i. X i t w)"
    by (rule multi_vec_process_apply[OF prob_space_axioms meas])
qed

lemma euclidean_component_multi_vec:
  "0 \<le> t \<Longrightarrow> process (euclidean_component (multi_vec_process M W) i) t w = X i t w"
  by (simp add: euclidean_component_apply multi_vec_target multi_vec_apply)

lemma multi_vec_adapted: "adapted F (process (multi_vec_process M W)) borel"
  unfolding adapted_def adapted_on_def
proof (intro ballI)
  fix t :: real assume t: "t \<in> {0..}"
  have "(\<lambda>w. \<chi> i. X i t w) \<in> borel_measurable (F t)"
    using X_adapted_at t by (intro borel_measurable_vec_lambda) auto
  then show "process (multi_vec_process M W) t \<in> measurable (F t) borel"
    using t by (simp add: multi_vec_apply cong: measurable_cong)
qed

lemma vec_lambda_PiM_measurable:
  "(\<lambda>x::'i \<Rightarrow> real. \<chi> i. x i) \<in> PiM UNIV (\<lambda>_. borel) \<rightarrow>\<^sub>M borel"
  by (intro borel_measurable_vec_lambda measurable_component_singleton) simp

lemma multi_vec_independent_future:
  "0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> indep_set (sets (F s)) (sets (vimage_algebra (space M)
    (\<lambda>w. process (multi_vec_process M W) t w - process (multi_vec_process M W) s w) borel))"
proof -
  assume st: "0 \<le> s" "s \<le> t"
  define D where "D = (\<lambda>w i. X i t w - X i s w)"
  have g: "(\<lambda>w. process (multi_vec_process M W) t w - process (multi_vec_process M W) s w) =
      (\<lambda>x. \<chi> i. x i) \<circ> D"
    using st by (auto simp: multi_vec_apply D_def vec_eq_iff)
  have "(\<lambda>x. \<chi> i. x i) \<circ> D \<in> vimage_algebra (space M) D (PiM UNIV (\<lambda>_. borel)) \<rightarrow>\<^sub>M borel"
    by (rule measurable_comp[OF measurable_vimage_algebra1 vec_lambda_PiM_measurable])
      (simp add: space_PiM)
  then show ?thesis
    unfolding g
    by (intro indep_set_mono_right[OF joint_future[OF st, folded D_def]]
        sets_vimage_algebra_subset_measurable) simp_all
qed

theorem multi_vec_euclidean_brownian_motion: "euclidean_brownian_motion (multi_vec_process M W)"
proof (intro euclidean_brownian_motion.intro)
  let ?V = "multi_vec_process M W"
  show "proc_index ?V = {0..}" by (rule multi_vec_index)
  show "AE w in proc_source ?V. process ?V 0 w = 0"
  proof -
    have "AE w in M. X i 0 w = 0" for i
      using brownian_motion.init_0[OF borel_brownian_motion.axioms(1)[OF relative_brownian_motion.axioms(1)[OF component[of i]]]]
      unfolding source .
    then have "AE w in M. \<forall>i. X i 0 w = 0"
      unfolding AE_all_countable by blast
    then show ?thesis
      unfolding multi_vec_source by (rule eventually_mono) (simp add: multi_vec_apply vec_eq_iff)
  qed
  show "AE w in proc_source ?V. continuous_on {0..} (\<lambda>t. process ?V t w)"
  proof -
    have "AE w in M. \<forall>i. continuous_on {0..} (\<lambda>t. X i t w)"
      unfolding AE_all_countable using X_continuous by blast
    then show ?thesis
      unfolding multi_vec_source
    proof (rule eventually_mono)
      fix w assume c: "\<forall>i. continuous_on {0..} (\<lambda>t. X i t w)"
      have "continuous_on {0..} (\<lambda>t. \<chi> i. X i t w)"
        using c by (intro continuous_on_vec_lambda) auto
      then show "continuous_on {0..} (\<lambda>t. process ?V t w)"
        by (rule continuous_on_cong[THEN iffD2, OF refl, rotated]) (simp add: multi_vec_apply)
    qed
  qed
  show "distr (proc_source ?V) borel (\<lambda>w. process ?V t w - process ?V s w) = euclidean_centered_normal (t - s)"
    if st: "0 \<le> s" "s \<le> t" for s t
  proof -
    let ?N = "PiM UNIV (\<lambda>_::'i. borel)"
    define D where "D = (\<lambda>w i. X i t w - X i s w)"
    have Dm: "D \<in> M \<rightarrow>\<^sub>M ?N"
      unfolding D_def by (rule measurable_PiM_single') (auto simp: space_PiM)
    have DP: "distr M ?N D = PiM UNIV (\<lambda>i. distr M borel (\<lambda>w. X i t w - X i s w))"
      using indep_vars_iff_distr_eq_PiM[OF UNIV_not_empty, where M'="\<lambda>_. borel" and X="\<lambda>i w. X i t w - X i s w"]
        indep_components[OF st]
      by (simp add: D_def restrict_UNIV)
    have NP: "(\<lambda>i. distr M borel (\<lambda>w. X i t w - X i s w)) = (\<lambda>_. centered_normal (t - s))"
      using brownian_motion.normal_increments[OF borel_brownian_motion.axioms(1)[OF relative_brownian_motion.axioms(1)[OF component]] st]
      by (simp add: source)
    have "distr M borel (\<lambda>w. process ?V t w - process ?V s w) = distr M borel ((\<lambda>x. \<chi> i. x i) \<circ> D)"
      by (rule distr_cong) (use st in \<open>auto simp: multi_vec_apply D_def vec_eq_iff\<close>)
    also have "\<dots> = distr (distr M ?N D) borel (\<lambda>x. \<chi> i. x i)"
      by (rule distr_distr[OF vec_lambda_PiM_measurable Dm, symmetric])
    finally show ?thesis by (simp add: DP NP multi_vec_source euclidean_centered_normal_def)
  qed
  show "indep_increments ?V"
  proof (rule indep_incrementsI)
    fix l :: "real list"
    assume l: "set l \<subseteq> proc_index ?V" "sorted l" "2 \<le> length l"
    have l': "set l \<subseteq> {0..}" using l(1) by (simp add: multi_vec_index)
    have l0: "0 \<le> l ! k" if "k < length l" for k using l' nth_mem[OF that] by auto
    have lmono: "l ! i \<le> l ! j" if "i \<le> j" "j < length l" for i j
      using l(2) that by (simp add: sorted_nth_mono)
    define D where "D k = (\<lambda>w. process ?V (l ! k) w - process ?V (l ! (k - 1)) w)" for k
    have VF: "process ?V u \<in> borel_measurable (F v)" if "0 \<le> u" "u \<le> v" for u v
    proof -
      have "subalgebra (F v) (F u)" using sets_F_mono[OF that(2)] by (simp add: subalgebra_def space_F)
      then show ?thesis by (rule measurable_from_subalg[OF _ adaptedD[OF multi_vec_adapted that(1)]])
    qed
    have Vm: "process ?V u \<in> borel_measurable M" if "0 \<le> u" for u
      by (rule measurable_from_subalg[OF subalgebra_F adaptedD[OF multi_vec_adapted that]])
    have ind: "indep_sets (\<lambda>k. if k = 0 then sets (F (l ! 0))
        else sets (vimage_algebra (space M) (D k) borel)) {1..<length l}"
    proof (rule indep_sets_mono_index[OF _ indep_sets_increments_filtration_gen[OF l' l(2)]])
      show "D k \<in> F (l ! j) \<rightarrow>\<^sub>M borel" if "1 \<le> k" "k \<le> j" "j < length l" for k j
        unfolding D_def using that
        by (intro borel_measurable_diff VF l0 lmono) auto
      show "indep_set (sets (F (l ! (k - 1)))) (sets (vimage_algebra (space M) (D k) borel))"
        if "1 \<le> k" "k < length l" for k
        unfolding D_def using that
        by (intro multi_vec_independent_future l0 lmono) auto
    qed auto
    have "indep_vars (\<lambda>_. borel) D {1..<length l}"
      unfolding indep_vars_def2
    proof (intro conjI ballI)
      fix k assume k: "k \<in> {1..<length l}"
      then show "random_variable borel (D k)"
        unfolding D_def using Vm[OF l0, of k] Vm[OF l0, of "k - 1"] by (intro borel_measurable_diff) auto
    next
      show "indep_sets (\<lambda>k. {D k -` A \<inter> space M | A. A \<in> sets borel}) {1..<length l}"
        by (rule indep_sets_cong[THEN iffD1, OF refl _ ind]) (auto simp: sets_vimage_algebra2)
    qed
    then show "prob_space.indep_vars (proc_source ?V) (\<lambda>_. proc_target ?V)
        (\<lambda>k v. process ?V (l ! k) v - process ?V (l ! (k - 1)) v) {1..<length l}"
      by (simp add: multi_vec_source multi_vec_target D_def[abs_def])
  qed
qed

end

subsection \<open>Corollaries\<close>

corollary (in multi_borel_brownian_motion) multi_vec_euclidean_brownian_motion':
  "euclidean_brownian_motion (multi_vec_process M W)"
  by (rule multi_natural.multi_vec_euclidean_brownian_motion)

corollary (in relative_multi_brownian) relative_multi_brownian_multi_borel:
  "multi_borel_brownian_motion M W"
proof -
  interpret E: euclidean_brownian_motion "multi_vec_process M W"
    by (rule multi_vec_euclidean_brownian_motion)
  have MB: "multi_borel_brownian_motion M (euclidean_component (multi_vec_process M W))"
    using E.euclidean_multi_borel_brownian_motion by (simp add: multi_vec_target multi_vec_source)
  show ?thesis
  proof (intro multi_borel_brownian_motion.intro multi_borel_brownian_motion_axioms.intro prob_space_axioms source)
    show "borel_brownian_motion (W i)" for i
      by (rule relative_brownian_motion.axioms(1)[OF component])
    fix l :: "real list"
    assume l: "set l \<subseteq> {0..}" "sorted l" "2 \<le> length l"
    have l0: "0 \<le> l ! k" if "k < length l" for k using l(1) nth_mem[OF that] by auto
    show "indep_vars (\<lambda>_. borel) (\<lambda>(i, k) w. X i (l ! k) w - X i (l ! (k - 1)) w) (UNIV \<times> {1..<length l})"
      using multi_borel_brownian_motion.joint_indep_increments[OF MB l]
      by (rule indep_vars_cong[THEN iffD1, OF refl _ refl, rotated])
        (auto simp: euclidean_component_multi_vec l0)
  qed
qed

corollary multi_wiener_euclidean_brownian_motion:
  "euclidean_brownian_motion (multi_vec_process multi_wiener
     (multi_wiener_process :: 'd::finite \<Rightarrow> _))"
  by (rule multi_wiener_mbm.multi_vec_euclidean_brownian_motion')

end
