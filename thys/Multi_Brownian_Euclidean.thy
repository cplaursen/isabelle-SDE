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

end
