theory Ito_Regular_Hitting
  imports Ito_Integral.Ito_Flow Ito_Integral.Param_Limit
begin

section \<open>Hitting times along certified continuous prefixes\<close>

text \<open>A process that is continuous only almost surely for each value of a parameter has no
  version that is continuous for every outcome and still jointly progressive: the failure
  set has null sections but need not lie in the product of the parameter algebra with an
  augmented algebra. Its hitting times, computed from rational times, are therefore not
  jointly stopping times. The remedy here: a predicate @{term N} certifies, from the past
  only, that the path is continuous up to a time. The certified times form an initial
  segment, and the regular hitting time counts only certified times. It is a stopping time
  jointly in the parameter, with no right-continuity of the filtration, and it agrees with
  the ordinary hitting time whenever every time is certified.\<close>

definition regular_hitting_time :: "(real \<Rightarrow> bool) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> ennreal" where
  "regular_hitting_time N f = (INF s\<in>{s. 0 \<le> s \<and> N s \<and> f s \<le> 0}. ennreal s)"

lemma regular_hitting_time_all:
  assumes "\<And>s. 0 \<le> s \<Longrightarrow> N s"
  shows "regular_hitting_time N f = (INF s\<in>{s. 0 \<le> s \<and> f s \<le> 0}. ennreal s)"
  unfolding regular_hitting_time_def using assms by (intro INF_cong) auto

subsection \<open>Pathwise facts\<close>

locale regular_prefix =
  fixes N :: "real \<Rightarrow> bool" and f :: "real \<Rightarrow> real"
  assumes down: "\<And>u s. N u \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> u \<Longrightarrow> N s"
    and cont: "\<And>u. N u \<Longrightarrow> continuous_on {0..u} f"
begin

lemma hitting_attained:
  assumes z: "0 \<le> z" "N z" "f z \<le> 0"
  obtains s0 where "0 \<le> s0" "N s0" "f s0 \<le> 0" "\<And>s. 0 \<le> s \<Longrightarrow> N s \<Longrightarrow> f s \<le> 0 \<Longrightarrow> s0 \<le> s"
proof -
  let ?K = "{s \<in> {0..z}. f s \<le> 0}"
  have "closed ?K"
    using continuous_closed_preimage[OF cont[OF z(2)] closed_atLeastAtMost closed_atMost[of 0]]
    by (simp add: vimage_def Int_def conj_commute)
  moreover have "bounded ?K" by (rule bounded_subset[OF bounded_closed_interval[of 0 z]]) auto
  ultimately have "compact ?K" by (simp add: compact_eq_bounded_closed)
  moreover have "?K \<noteq> {}" using z by auto
  ultimately have "\<exists>s0\<in>?K. \<forall>s\<in>?K. s0 \<le> s" by (rule compact_attains_inf)
  then obtain s0 where s0: "s0 \<in> ?K" "\<And>s. s \<in> ?K \<Longrightarrow> s0 \<le> s" by blast
  show thesis
  proof (rule that)
    show "0 \<le> s0" "f s0 \<le> 0" using s0(1) by auto
    show "N s0" using down[OF z(2)] s0(1) by auto
    fix s assume s: "0 \<le> s" "N s" "f s \<le> 0"
    show "s0 \<le> s"
    proof (cases "s \<le> z")
      case True then show ?thesis using s s0(2) by auto
    next
      case False then show ?thesis using s0(1) by auto
    qed
  qed
qed

lemma hitting_le_iff:
  assumes t: "0 \<le> t"
  shows "regular_hitting_time N f \<le> ennreal t \<longleftrightarrow> (\<exists>s\<in>{0..t}. N s \<and> f s \<le> 0)"
proof
  assume "\<exists>s\<in>{0..t}. N s \<and> f s \<le> 0"
  then obtain s where "s \<in> {0..t}" "N s" "f s \<le> 0" by blast
  then have "regular_hitting_time N f \<le> ennreal s" unfolding regular_hitting_time_def by (intro INF_lower) auto
  also have "\<dots> \<le> ennreal t" using \<open>s \<in> {0..t}\<close> by (simp add: ennreal_leI)
  finally show "regular_hitting_time N f \<le> ennreal t" .
next
  assume le: "regular_hitting_time N f \<le> ennreal t"
  show "\<exists>s\<in>{0..t}. N s \<and> f s \<le> 0"
  proof (cases "\<exists>z. 0 \<le> z \<and> N z \<and> f z \<le> 0")
    case False
    then have "regular_hitting_time N f = \<infinity>" unfolding regular_hitting_time_def by auto
    then show ?thesis using le by (simp add: top_unique)
  next
    case True
    then obtain z where z: "0 \<le> z" "N z" "f z \<le> 0" by blast
    obtain s0 where s0: "0 \<le> s0" "N s0" "f s0 \<le> 0" "\<And>s. 0 \<le> s \<Longrightarrow> N s \<Longrightarrow> f s \<le> 0 \<Longrightarrow> s0 \<le> s"
      using hitting_attained[OF z] by blast
    have "ennreal s0 \<le> regular_hitting_time N f"
      unfolding regular_hitting_time_def by (rule INF_greatest) (use s0(4) in \<open>auto simp: ennreal_leI\<close>)
    then have "s0 \<le> t" using le t by (metis ennreal_le_iff order_trans)
    then show ?thesis using s0 by auto
  qed
qed

text \<open>The supremum of the certified times up to @{term t}, computed from rational times.\<close>

definition sup_certified :: "real \<Rightarrow> real" where
  "sup_certified t = Sup (insert 0 {r \<in> insert t (\<rat> \<inter> {0..t}). N r})"

lemma sup_certified_bounds:
  assumes t: "0 \<le> t"
  shows "0 \<le> sup_certified t" "sup_certified t \<le> t"
    "\<And>r. r \<in> insert t (\<rat> \<inter> {0..t}) \<Longrightarrow> N r \<Longrightarrow> r \<le> sup_certified t"
proof -
  let ?A = "insert 0 {r \<in> insert t (\<rat> \<inter> {0..t}). N r}"
  have bdd: "bdd_above ?A" by (rule bdd_aboveI[of _ t]) (use t in auto)
  show "0 \<le> sup_certified t" unfolding sup_certified_def by (rule cSup_upper[OF _ bdd]) simp
  show "sup_certified t \<le> t" unfolding sup_certified_def by (rule cSup_least) (use t in auto)
  fix r assume "r \<in> insert t (\<rat> \<inter> {0..t})" "N r"
  then show "r \<le> sup_certified t" unfolding sup_certified_def by (intro cSup_upper[OF _ bdd]) auto
qed

lemma exists_hit_iff_certified:
  assumes t: "0 \<le> t"
  shows "(\<exists>s\<in>{0..t}. N s \<and> f s \<le> 0) \<longleftrightarrow>
    (N (sup_certified t) \<and> (\<exists>s\<in>{0..sup_certified t}. f s \<le> 0)) \<or>
    (\<exists>r\<in>\<rat> \<inter> {0..t}. N r \<and> (\<exists>s\<in>{0..r}. f s \<le> 0))"
proof
  assume "(N (sup_certified t) \<and> (\<exists>s\<in>{0..sup_certified t}. f s \<le> 0)) \<or>
    (\<exists>r\<in>\<rat> \<inter> {0..t}. N r \<and> (\<exists>s\<in>{0..r}. f s \<le> 0))"
  then show "\<exists>s\<in>{0..t}. N s \<and> f s \<le> 0"
  proof
    assume a: "N (sup_certified t) \<and> (\<exists>s\<in>{0..sup_certified t}. f s \<le> 0)"
    then obtain s where s: "s \<in> {0..sup_certified t}" "f s \<le> 0" by blast
    then show ?thesis using a down[of "sup_certified t" s] sup_certified_bounds[OF t] by auto
  next
    assume "\<exists>r\<in>\<rat> \<inter> {0..t}. N r \<and> (\<exists>s\<in>{0..r}. f s \<le> 0)"
    then obtain r s where "r \<in> \<rat> \<inter> {0..t}" "N r" "s \<in> {0..r}" "f s \<le> 0" by blast
    then show ?thesis using down[of r s] by auto
  qed
next
  assume "\<exists>s\<in>{0..t}. N s \<and> f s \<le> 0"
  then obtain s where s: "0 \<le> s" "s \<le> t" "N s" "f s \<le> 0" by auto
  let ?S = "sup_certified t"
  show "(N ?S \<and> (\<exists>s\<in>{0..?S}. f s \<le> 0)) \<or> (\<exists>r\<in>\<rat> \<inter> {0..t}. N r \<and> (\<exists>s\<in>{0..r}. f s \<le> 0))"
  proof (cases "\<exists>r\<in>\<rat> \<inter> {s..t}. N r")
    case True
    then obtain r where "r \<in> \<rat> \<inter> {s..t}" "N r" by blast
    then show ?thesis using s by (intro disjI2 bexI[of _ r]) auto
  next
    case nr: False
    show ?thesis
    proof (cases "N t")
      case True
      have "t \<le> ?S" by (rule sup_certified_bounds(3)[OF t]) (use True in auto)
      then have "?S = t" using sup_certified_bounds(2)[OF t] by simp
      then show ?thesis using True s by auto
    next
      case nt: False
      have le: "?S \<le> s"
        unfolding sup_certified_def
      proof (rule cSup_least)
        fix r assume "r \<in> insert 0 {r \<in> insert t (\<rat> \<inter> {0..t}). N r}"
        then show "r \<le> s" using nr nt s(1) by (cases "r = 0") (auto simp: not_le intro: less_imp_le)
      qed simp
      have ge: "s \<le> ?S"
      proof (rule ccontr)
        assume "\<not> s \<le> ?S"
        then have "?S < s" by simp
        then obtain r where r: "r \<in> \<rat>" "?S < r" "r < s" using Rats_dense_in_real by blast
        have r0: "0 \<le> r" using r(2) sup_certified_bounds(1)[OF t] by simp
        have "N r" using down[OF s(3) r0] r(3) by simp
        then have "r \<le> ?S" by (rule sup_certified_bounds(3)[OF t, rotated]) (use r r0 s in auto)
        then show False using r(2) by simp
      qed
      have "?S = s" using le ge by simp
      then show ?thesis using s by auto
    qed
  qed
qed

lemma exists_le_zero_iff_rat:
  assumes u: "0 \<le> u" "N u"
  shows "(\<exists>s\<in>{0..u}. f s \<le> 0) \<longleftrightarrow>
    (\<forall>k::nat. f u < inverse (real (Suc k)) \<or> (\<exists>r\<in>\<rat>. 0 \<le> r \<and> r \<le> u \<and> f r < inverse (real (Suc k))))"
proof
  assume "\<exists>s\<in>{0..u}. f s \<le> 0"
  then obtain s where s: "s \<in> {0..u}" "f s \<le> 0" by blast
  show "\<forall>k::nat. f u < inverse (real (Suc k)) \<or> (\<exists>r\<in>\<rat>. 0 \<le> r \<and> r \<le> u \<and> f r < inverse (real (Suc k)))"
  proof
    fix k :: nat
    let ?e = "inverse (real (Suc k))"
    have e: "0 < ?e" by simp
    show "f u < ?e \<or> (\<exists>r\<in>\<rat>. 0 \<le> r \<and> r \<le> u \<and> f r < ?e)"
    proof (cases "s = u")
      case True
      then have "f u \<le> 0" using s by simp
      then show ?thesis using e by linarith
    next
      case False
      then have su: "s < u" using s by auto
      have "continuous (at s within {0..u}) f" using cont[OF u(2)] s(1) by (simp add: continuous_on_eq_continuous_within)
      then obtain d where d: "0 < d" "\<And>r. r \<in> {0..u} \<Longrightarrow> dist r s < d \<Longrightarrow> dist (f r) (f s) < ?e"
        using e unfolding continuous_within_eps_delta by metis
      obtain r where r: "r \<in> \<rat>" "s < r" "r < min u (s + d)"
        using Rats_dense_in_real[of s "min u (s + d)"] su d(1) by auto
      have "dist (f r) (f s) < ?e" by (rule d(2)) (use r s in \<open>auto simp: dist_real_def\<close>)
      then have "f r < ?e" using s(2) by (simp add: dist_real_def)
      then show ?thesis using r s by (intro disjI2 bexI[of _ r]) auto
    qed
  qed
next
  assume h: "\<forall>k::nat. f u < inverse (real (Suc k)) \<or> (\<exists>r\<in>\<rat>. 0 \<le> r \<and> r \<le> u \<and> f r < inverse (real (Suc k)))"
  obtain m where m: "m \<in> {0..u}" "\<And>s. s \<in> {0..u} \<Longrightarrow> f m \<le> f s"
    using continuous_attains_inf[OF compact_Icc _ cont[OF u(2)]] u(1) by auto
  have "f m < inverse (real (Suc k))" for k :: nat
    using h m u(1) by (meson atLeastAtMost_iff le_less_trans order_refl)
  then have "f m \<le> 0"
    by (metis inverse_positive_iff_positive less_le_not_le linorder_not_le of_nat_0_less_iff
        real_arch_inverse zero_less_Suc gr0_conv_Suc nat_less_real_le)
  then show "\<exists>s\<in>{0..u}. f s \<le> 0" using m(1) by blast
qed

end

subsection \<open>Joint stopping time property\<close>

context filtered_probability_space
begin

theorem regular_hitting_time_stopping:
  fixes V :: "'q \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and g :: "'q \<Rightarrow> real \<Rightarrow> real"
    and N :: "'q \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" and Q :: "'q measure"
  assumes Vm: "(\<lambda>(q, s, w). V q s w) \<in> borel_measurable (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
    and Nm: "Measurable.pred (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M F t) (\<lambda>(q, s, w). N q s w)"
    and gm: "(\<lambda>(q, y). g q y) \<in> borel_measurable (Q \<Otimes>\<^sub>M borel)"
    and down: "\<And>q w u s. N q u w \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> u \<Longrightarrow> N q s w"
    and cont: "\<And>q w u. N q u w \<Longrightarrow> continuous_on {0..u} (\<lambda>s. g q (V q s w))"
    and t: "0 \<le> t"
  shows "Measurable.pred (Q \<Otimes>\<^sub>M F t)
    (\<lambda>(q, w). regular_hitting_time (\<lambda>s. N q s w) (\<lambda>s. g q (V q s w)) \<le> ennreal t)"
proof -
  let ?R = "Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M F t"
  let ?Q = "Q \<Otimes>\<^sub>M F t"
  let ?f = "\<lambda>q w s. g q (V q s w)"
  interpret R: regular_prefix "\<lambda>s. N q s w" "\<lambda>s. ?f q w s" for q w
    by unfold_locales (use down cont in blast)+
  let ?S = "\<lambda>q w. R.sup_certified q w t"
  \<comment> \<open>Evaluation at a random time in @{term "{0..t}"}.\<close>
  have fm: "(\<lambda>(q, s, w). ?f q w s) \<in> borel_measurable ?R"
  proof -
    have "(\<lambda>z. (fst z, (\<lambda>(q, s, w). V q s w) z)) \<in> ?R \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M borel"
      by (intro measurable_Pair measurable_fst Vm)
    from measurable_compose[OF this gm] show ?thesis by (simp add: case_prod_unfold)
  qed
  have at: "(\<lambda>z. (fst z, h z, snd z)) \<in> ?Q \<rightarrow>\<^sub>M ?R"
    if h: "h \<in> borel_measurable ?Q" "\<And>z. 0 \<le> h z" "\<And>z. h z \<le> t" for h
  proof -
    have "h \<in> ?Q \<rightarrow>\<^sub>M restrict_space borel {0..t}"
      by (rule measurable_restrict_space2) (use h in auto)
    then show ?thesis by (intro measurable_Pair measurable_fst measurable_snd)
  qed
  have const: "(\<lambda>z::'q \<times> 'a. r) \<in> borel_measurable ?Q" for r :: real by simp
  have fat: "(\<lambda>z. ?f (fst z) (snd z) (h z)) \<in> borel_measurable ?Q"
    if "h \<in> borel_measurable ?Q" "\<And>z. 0 \<le> h z" "\<And>z. h z \<le> t" for h
    using measurable_compose[OF at[OF that] fm] by (simp add: case_prod_unfold)
  have Nat: "Measurable.pred ?Q (\<lambda>z. N (fst z) (h z) (snd z))"
    if "h \<in> borel_measurable ?Q" "\<And>z. 0 \<le> h z" "\<And>z. h z \<le> t" for h
    using measurable_compose[OF at[OF that] Nm] by (simp add: case_prod_unfold)
  \<comment> \<open>The supremum of certified times is measurable.\<close>
  let ?C = "insert t (\<rat> \<inter> {0..t})"
  have cC: "countable ?C" by (simp add: countable_rat)
  have Sm: "(\<lambda>z. ?S (fst z) (snd z)) \<in> borel_measurable ?Q"
  proof (rule borel_measurableI_le)
    fix c :: real
    have eq: "{z \<in> space ?Q. ?S (fst z) (snd z) \<le> c} =
        {z \<in> space ?Q. 0 \<le> c \<and> (\<forall>r\<in>?C. N (fst z) r (snd z) \<longrightarrow> r \<le> c)}"
    proof -
      have "?S q w \<le> c \<longleftrightarrow> 0 \<le> c \<and> (\<forall>r\<in>?C. N q r w \<longrightarrow> r \<le> c)" for q w
        unfolding R.sup_certified_def by (subst cSup_le_iff) (auto intro: bdd_aboveI[of _ t])
      then show ?thesis by auto
    qed
    have "Measurable.pred ?Q (\<lambda>z. N (fst z) r (snd z))" if "r \<in> ?C" for r
      using Nat[of "\<lambda>_. r"] that t by auto
    then have "Measurable.pred ?Q (\<lambda>z. 0 \<le> c \<and> (\<forall>r\<in>?C. N (fst z) r (snd z) \<longrightarrow> r \<le> c))"
      by (intro pred_intros_logic measurable_pred_countable(1)[OF cC]) auto
    then show "{z \<in> space ?Q. ?S (fst z) (snd z) \<le> c} \<in> sets ?Q" unfolding eq pred_def .
  qed
  have S0: "0 \<le> ?S q w" and St: "?S q w \<le> t" for q w using R.sup_certified_bounds[OF t] by auto
  \<comment> \<open>The rational form of the hitting condition at a certified time.\<close>
  let ?H = "\<lambda>q w u. \<forall>k::nat. ?f q w u < inverse (real (Suc k)) \<or>
    (\<exists>r\<in>\<rat>. 0 \<le> r \<and> r \<le> u \<and> ?f q w r < inverse (real (Suc k)))"
  have Hm: "Measurable.pred ?Q (\<lambda>z. ?H (fst z) (snd z) (h z))"
    if h: "h \<in> borel_measurable ?Q" "\<And>z. 0 \<le> h z" "\<And>z. h z \<le> t" for h
  proof -
    have r: "Measurable.pred ?Q (\<lambda>z. 0 \<le> r \<and> r \<le> h z \<and> ?f (fst z) (snd z) r < inverse (real (Suc k)))"
      if "r \<in> \<rat>" for r k
    proof (cases "0 \<le> r \<and> r \<le> t")
      case True
      have "(\<lambda>z. ?f (fst z) (snd z) r) \<in> borel_measurable ?Q" by (rule fat[of "\<lambda>_. r"]) (use True in auto)
      then show ?thesis using h(1) by measurable
    next
      case False
      have "(\<lambda>z. 0 \<le> r \<and> r \<le> h z \<and> ?f (fst z) (snd z) r < inverse (real (Suc k))) = (\<lambda>z. False)"
      proof -
        have "\<not> (0 \<le> r \<and> r \<le> h z)" for z using False h(3)[of z] by linarith
        then show ?thesis by blast
      qed
      then show ?thesis by (simp only:) (rule measurable_const, simp)
    qed
    have "Measurable.pred ?Q (\<lambda>z. ?f (fst z) (snd z) (h z) < inverse (real (Suc k)))" for k
      using fat[OF h] by measurable
    then show ?thesis using r
      by - (rule pred_intros_countable(1), rule pred_intros_logic(5), blast,
          rule measurable_pred_countable(2)[OF countable_rat], blast)
  qed
  have eq: "regular_hitting_time (\<lambda>s. N q s w) (?f q w) \<le> ennreal t \<longleftrightarrow>
      (N q (?S q w) w \<and> ?H q w (?S q w)) \<or> (\<exists>r\<in>\<rat> \<inter> {0..t}. N q r w \<and> ?H q w r)" for q w
  proof -
    have "regular_hitting_time (\<lambda>s. N q s w) (?f q w) \<le> ennreal t \<longleftrightarrow>
        (N q (?S q w) w \<and> (\<exists>s\<in>{0..?S q w}. ?f q w s \<le> 0)) \<or> (\<exists>r\<in>\<rat> \<inter> {0..t}. N q r w \<and> (\<exists>s\<in>{0..r}. ?f q w s \<le> 0))"
      unfolding R.hitting_le_iff[OF t] by (rule R.exists_hit_iff_certified[OF t])
    also have "\<dots> \<longleftrightarrow> (N q (?S q w) w \<and> ?H q w (?S q w)) \<or> (\<exists>r\<in>\<rat> \<inter> {0..t}. N q r w \<and> ?H q w r)"
    proof -
      have key: "(\<exists>s\<in>{0..u}. ?f q w s \<le> 0) \<longleftrightarrow> ?H q w u" if "0 \<le> u" "N q u w" for u
        by (rule R.exists_le_zero_iff_rat[where q=q and w=w, OF that])
      have a: "(N q (?S q w) w \<and> (\<exists>s\<in>{0..?S q w}. ?f q w s \<le> 0)) \<longleftrightarrow> (N q (?S q w) w \<and> ?H q w (?S q w))"
        using key[OF S0[of q w]] by blast
      have b: "(N q r w \<and> (\<exists>s\<in>{0..r}. ?f q w s \<le> 0)) \<longleftrightarrow> (N q r w \<and> ?H q w r)" if "r \<in> \<rat> \<inter> {0..t}" for r
        using key[of r] that by auto
      have "(\<exists>r\<in>\<rat> \<inter> {0..t}. N q r w \<and> (\<exists>s\<in>{0..r}. ?f q w s \<le> 0)) \<longleftrightarrow>
          (\<exists>r\<in>\<rat> \<inter> {0..t}. N q r w \<and> ?H q w r)"
        by (rule bex_cong[OF refl b])
      then show ?thesis using a by (rule disj_cong[rotated])
    qed
    finally show ?thesis .
  qed
  have rN: "Measurable.pred ?Q (\<lambda>z. N (fst z) r (snd z) \<and> ?H (fst z) (snd z) r)" if "r \<in> \<rat> \<inter> {0..t}" for r
    using Nat[of "\<lambda>_. r"] Hm[of "\<lambda>_. r"] that by auto
  have "Measurable.pred ?Q (\<lambda>z. (N (fst z) (?S (fst z) (snd z)) (snd z) \<and> ?H (fst z) (snd z) (?S (fst z) (snd z))) \<or>
      (\<exists>r\<in>\<rat> \<inter> {0..t}. N (fst z) r (snd z) \<and> ?H (fst z) (snd z) r))"
    by (intro pred_intros_logic Nat[OF Sm S0 St] Hm[OF Sm S0 St]
        measurable_pred_countable(2)[OF countable_Int1[OF countable_rat]] rN)
  then show ?thesis by (simp add: eq case_prod_unfold)
qed

end

subsection \<open>Gluing jointly progressive pieces at joint stopping times\<close>

text \<open>The glued process of @{theory Ito_Integral.Ito_Local_Lipschitz_SDE} is jointly progressive when
  the pieces are jointly progressive and the stopping times are joint stopping times; no
  continuity of the pieces is needed.\<close>

lemma ito_lsde_glue_param_measurable:
  fixes Yn :: "nat \<Rightarrow> 'q \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::{banach,second_countable_topology}"
    and \<tau> :: "nat \<Rightarrow> 'q \<Rightarrow> 'a \<Rightarrow> ennreal" and \<xi> :: "'q \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes Ym: "\<And>n. (\<lambda>(q, s, w). Yn n q s w) \<in> borel_measurable (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N)"
    and \<tau>m: "\<And>n r. 0 \<le> r \<Longrightarrow> r \<le> t \<Longrightarrow> Measurable.pred (Q \<Otimes>\<^sub>M N) (\<lambda>(q, w). \<tau> n q w \<le> ennreal r)"
    and \<xi>m: "(\<lambda>(q, w). \<xi> q w) \<in> borel_measurable (Q \<Otimes>\<^sub>M N)"
    and t: "0 \<le> t"
  shows "(\<lambda>(q, s, w). ito_lsde_glue (\<lambda>n. Yn n q) (\<lambda>n. \<tau> n q) (\<xi> q) s w) \<in>
    borel_measurable (Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N)"
proof -
  let ?P = "Q \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M N"
  have mt: "(\<lambda>z. min (ennreal t) (\<tau> n (fst z) (snd z))) \<in> borel_measurable (Q \<Otimes>\<^sub>M N)" for n
  proof (rule borel_measurableI_le)
    fix y :: ennreal
    show "{z \<in> space (Q \<Otimes>\<^sub>M N). min (ennreal t) (\<tau> n (fst z) (snd z)) \<le> y} \<in> sets (Q \<Otimes>\<^sub>M N)"
    proof (cases y rule: ennreal_cases)
      case (real r)
      show ?thesis
      proof (cases "t \<le> r")
        case True
        then have "{z \<in> space (Q \<Otimes>\<^sub>M N). min (ennreal t) (\<tau> n (fst z) (snd z)) \<le> y} = space (Q \<Otimes>\<^sub>M N)"
          using real by (auto simp: min_le_iff_disj ennreal_leI)
        then show ?thesis by simp
      next
        case False
        then have "{z \<in> space (Q \<Otimes>\<^sub>M N). min (ennreal t) (\<tau> n (fst z) (snd z)) \<le> y} =
            {z \<in> space (Q \<Otimes>\<^sub>M N). \<tau> n (fst z) (snd z) \<le> ennreal r}"
          using real by (auto simp: min_le_iff_disj ennreal_le_iff)
        moreover have "Measurable.pred (Q \<Otimes>\<^sub>M N) (\<lambda>z. \<tau> n (fst z) (snd z) \<le> ennreal r)"
          using \<tau>m[of r n] real False by (simp add: case_prod_unfold)
        ultimately show ?thesis by (simp add: pred_def)
      qed
    next
      case top
      then show ?thesis by simp
    qed
  qed
  have sm: "(\<lambda>z. fst (snd z)) \<in> ?P \<rightarrow>\<^sub>M (borel :: real measure)"
    by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
  have pm: "(\<lambda>z. (fst z, snd (snd z))) \<in> ?P \<rightarrow>\<^sub>M Q \<Otimes>\<^sub>M N" by measurable
  have em: "(\<lambda>z. min (ennreal t) (\<tau> n (fst z) (snd (snd z)))) \<in> borel_measurable ?P" for n
    using measurable_compose[OF pm mt[of n]] by simp
  let ?st = "\<lambda>n z. enn2real (min (ennreal (fst (snd z))) (min (ennreal t) (\<tau> n (fst z) (snd (snd z)))))"
  have stm: "?st n \<in> ?P \<rightarrow>\<^sub>M restrict_space borel {0..t}" for n
  proof (rule measurable_restrict_space2)
    show "?st n \<in> space ?P \<rightarrow> {0..t}"
    proof
      fix z assume "z \<in> space ?P"
      then have s: "0 \<le> fst (snd z)" "fst (snd z) \<le> t" by (auto simp: space_pair_measure space_restrict_space)
      have "?st n z \<le> fst (snd z)"
        using s by (cases "ennreal (fst (snd z)) \<le> min (ennreal t) (\<tau> n (fst z) (snd (snd z)))")
          (auto simp: min_def enn2real_leI)
      then show "?st n z \<in> {0..t}" using s by simp
    qed
    show "?st n \<in> borel_measurable ?P" using sm em[of n] by measurable
  qed
  have hm: "(\<lambda>z. (fst z, ?st n z, snd (snd z))) \<in> ?P \<rightarrow>\<^sub>M ?P" for n
    by (intro measurable_Pair measurable_fst stm measurable_compose[OF measurable_snd measurable_snd])
  have stp: "ito_stop (\<tau> n (fst z)) (fst (snd z)) (snd (snd z)) = ?st n z" if "z \<in> space ?P" for n z
  proof -
    from that have s: "0 \<le> fst (snd z)" "fst (snd z) \<le> t" by (auto simp: space_pair_measure space_restrict_space)
    then have "ennreal (fst (snd z)) \<le> ennreal t" by (simp add: ennreal_leI)
    then show ?thesis by (auto simp: ito_stop_def min_def)
  qed
  have f: "(\<lambda>z. Yn n (fst z) (ito_stop (\<tau> n (fst z)) (fst (snd z)) (snd (snd z))) (snd (snd z))) \<in> borel_measurable ?P" for n
  proof -
    have "(\<lambda>z. (\<lambda>(q, s, w). Yn n q s w) (fst z, ?st n z, snd (snd z))) \<in> borel_measurable ?P"
      by (rule measurable_compose[OF hm Ym])
    then show ?thesis by (rule measurable_cong[THEN iffD1, rotated]) (simp add: stp)
  qed
  have x': "(\<lambda>z. \<xi> (fst z) (snd (snd z))) \<in> borel_measurable ?P"
    using measurable_compose[OF pm \<xi>m] by simp
  have pc: "Measurable.pred ?P (\<lambda>z. convergent (\<lambda>n. Yn n (fst z) (ito_stop (\<tau> n (fst z)) (fst (snd z)) (snd (snd z))) (snd (snd z))))"
    unfolding pred_def
    apply (simp only: Cauchy_convergent_iff[symmetric])
    by (rule sets_Collect_Cauchy[OF f])
  have lm: "(\<lambda>z. Topological_Spaces.lim (\<lambda>n. Yn n (fst z) (ito_stop (\<tau> n (fst z)) (fst (snd z)) (snd (snd z))) (snd (snd z))))
      \<in> borel_measurable ?P"
    by (rule borel_measurable_lim_metric[OF f])
  have "(\<lambda>z. if convergent (\<lambda>n. Yn n (fst z) (ito_stop (\<tau> n (fst z)) (fst (snd z)) (snd (snd z))) (snd (snd z)))
      then Topological_Spaces.lim (\<lambda>n. Yn n (fst z) (ito_stop (\<tau> n (fst z)) (fst (snd z)) (snd (snd z))) (snd (snd z)))
      else \<xi> (fst z) (snd (snd z))) \<in> borel_measurable ?P"
    by (rule measurable_If[OF lm x' pc[unfolded pred_def]])
  then show ?thesis
    by (rule iffD2[OF measurable_cong, rotated]) (auto simp: ito_lsde_glue_def case_prod_unfold)
qed

subsection \<open>Certified dyadic extensions\<close>

text \<open>A function @{term Z} of a dyadic initial value and a rational time is certified up to
  @{term u} if it starts at the initial value and is uniformly continuous on every box of
  dyadic initial values in @{term "{-N..N}"} and rational times in @{term "{0..min u N}"}.
  Its extension along dyadic floors is then continuous up to @{term u}.\<close>

definition dyadic_certified :: "(real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> bool" where
  "dyadic_certified Z u \<longleftrightarrow> 0 \<le> u \<and>
    (\<forall>N::nat. \<forall>q\<in>dyadic_interval (- real N) (real N). Z q 0 = q) \<and>
    (\<forall>N::nat. \<forall>k::nat. \<exists>j::nat. \<forall>q\<in>dyadic_interval (- real N) (real N). \<forall>q'\<in>dyadic_interval (- real N) (real N).
       \<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> min u (real N) \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> min u (real N) \<longrightarrow>
       \<bar>q - q'\<bar> < inverse (real (Suc j)) \<longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       \<bar>Z q r - Z q' r'\<bar> \<le> inverse (real (Suc k)))"

definition dyadic_ext :: "(real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "dyadic_ext Z x s = Topological_Spaces.lim (\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s))"

lemma dyadic_certified_down:
  assumes "dyadic_certified Z u" "0 \<le> s" "s \<le> u"
  shows "dyadic_certified Z s"
proof -
  have "min s (real N) \<le> min u (real N)" for N :: nat using assms(3) by simp
  then show ?thesis using assms unfolding dyadic_certified_def by (meson order_trans)
qed

lemma dyadic_floor_rat: "dyadic_floor k x \<in> \<rat>"
  unfolding dyadic_floor_def by simp

lemma dyadic_floor_nonneg: "0 \<le> x \<Longrightarrow> 0 \<le> dyadic_floor k x"
  unfolding dyadic_floor_def by simp

lemma dyadic_ext_box:
  assumes c: "dyadic_certified Z u"
  obtains g where "continuous_on {(x, s). - real N + 1 \<le> x \<and> x \<le> real N \<and> 0 \<le> s \<and> s \<le> min u (real N)} g"
    "\<And>x s. - real N + 1 \<le> x \<Longrightarrow> x \<le> real N \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> min u (real N) \<Longrightarrow>
      (\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s) \<and> dyadic_ext Z x s = g (x, s)"
proof -
  let ?D = "dyadic_interval (- real N) (real N)"
  let ?X = "{(q, r). q \<in> ?D \<and> r \<in> \<rat> \<and> 0 \<le> r \<and> r \<le> min u (real N)}"
  let ?B = "{(x, s). - real N + 1 \<le> x \<and> x \<le> real N \<and> 0 \<le> s \<and> s \<le> min u (real N)}"
  let ?f = "\<lambda>z. Z (fst z) (snd z)"
  have uc: "uniformly_continuous_on ?X ?f"
    unfolding uniformly_continuous_on_def
  proof (intro allI impI)
    fix e :: real assume e: "0 < e"
    obtain k :: nat where k: "inverse (real (Suc k)) < e" using reals_Archimedean e by blast
    obtain j :: nat where j: "\<And>q q' r r'. q \<in> ?D \<Longrightarrow> q' \<in> ?D \<Longrightarrow> r \<in> \<rat> \<Longrightarrow> r' \<in> \<rat> \<Longrightarrow>
        0 \<le> r \<Longrightarrow> r \<le> min u (real N) \<Longrightarrow> 0 \<le> r' \<Longrightarrow> r' \<le> min u (real N) \<Longrightarrow>
        \<bar>q - q'\<bar> < inverse (real (Suc j)) \<Longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<Longrightarrow>
        \<bar>Z q r - Z q' r'\<bar> \<le> inverse (real (Suc k))"
      using c unfolding dyadic_certified_def by meson
    show "\<exists>d>0. \<forall>x\<in>?X. \<forall>x'\<in>?X. dist x' x < d \<longrightarrow> dist (?f x') (?f x) < e"
    proof (intro exI[of _ "inverse (real (Suc j))"] conjI ballI impI)
      fix z z' assume z: "z \<in> ?X" and z': "z' \<in> ?X" and d: "dist z' z < inverse (real (Suc j))"
      have "\<bar>fst z' - fst z\<bar> < inverse (real (Suc j))" "\<bar>snd z' - snd z\<bar> < inverse (real (Suc j))"
        using dist_fst_le[of z' z] dist_snd_le[of z' z] d by (simp_all add: dist_real_def)
      then have "\<bar>?f z' - ?f z\<bar> \<le> inverse (real (Suc k))"
        using z z' by (intro j) (auto simp: case_prod_unfold)
      then show "dist (?f z') (?f z) < e" using k by (simp add: dist_real_def)
    qed simp
  qed
  obtain g where gc: "uniformly_continuous_on (closure ?X) g" and gf: "\<And>z. z \<in> ?X \<Longrightarrow> ?f z = g z"
    by (rule uniformly_continuous_on_extension_on_closure[OF uc]) blast
  have seqX: "(dyadic_floor k x, dyadic_floor k s) \<in> ?X"
    if "- real N + 1 \<le> x" "x \<le> real N" "0 \<le> s" "s \<le> min u (real N)" for x s k
    using that dyadic_floor_mem[of "- real N" x "real N" k] dyadic_floor_le[of k s]
    by (auto simp: dyadic_floor_rat dyadic_floor_nonneg)
  have conv: "(\<lambda>k. (dyadic_floor k x, dyadic_floor k s)) \<longlonglongrightarrow> (x, s)" for x s
    by (intro tendsto_Pair dyadic_floor_lim)
  have Bcl: "?B \<subseteq> closure ?X"
  proof
    fix z assume "z \<in> ?B"
    then obtain x s where z: "z = (x, s)" "- real N + 1 \<le> x" "x \<le> real N" "0 \<le> s" "s \<le> min u (real N)" by auto
    show "z \<in> closure ?X" unfolding z(1)
      by (rule closure_sequential[THEN iffD2], rule exI[of _ "\<lambda>k. (dyadic_floor k x, dyadic_floor k s)"])
        (use seqX[OF z(2-5)] conv in auto)
  qed
  have lim: "(\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s)"
    if B: "(x, s) \<in> ?B" for x s
  proof -
    have "continuous (at (x, s) within closure ?X) g"
      using uniformly_continuous_imp_continuous[OF gc] Bcl B by (auto simp: continuous_on_eq_continuous_within)
    moreover have "\<forall>k. (dyadic_floor k x, dyadic_floor k s) \<in> closure ?X"
      using seqX B closure_subset by fastforce
    ultimately have "(\<lambda>k. g (dyadic_floor k x, dyadic_floor k s)) \<longlonglongrightarrow> g (x, s)"
      using conv by (auto simp: continuous_within_sequentially comp_def)
    moreover have "g (dyadic_floor k x, dyadic_floor k s) = Z (dyadic_floor k x) (dyadic_floor k s)" for k
      using gf[OF seqX] B by auto
    ultimately show ?thesis by simp
  qed
  show thesis
  proof (rule that[of g])
    show "continuous_on ?B g"
      by (rule continuous_on_subset[OF uniformly_continuous_imp_continuous[OF gc] Bcl])
    fix x s assume "- real N + 1 \<le> x" "x \<le> real N" "0 \<le> s" "s \<le> min u (real N)"
    then have "(x, s) \<in> ?B" by simp
    from lim[OF this] show "(\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s) \<and> dyadic_ext Z x s = g (x, s)"
      unfolding dyadic_ext_def by (simp add: limI)
  qed
qed

lemma dyadic_ext_tendsto:
  assumes "dyadic_certified Z u" "0 \<le> s" "s \<le> u"
  shows "(\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> dyadic_ext Z x s"
proof -
  obtain N :: nat where N: "\<bar>x\<bar> + u + 1 \<le> real N" using real_arch_simple by blast
  have "u \<le> real N" using N by simp
  obtain g where "\<And>x s. - real N + 1 \<le> x \<Longrightarrow> x \<le> real N \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> min u (real N) \<Longrightarrow>
      (\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s) \<and> dyadic_ext Z x s = g (x, s)"
    by (rule dyadic_ext_box[OF assms(1), of N]) blast
  then have e: "(\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s) \<and> dyadic_ext Z x s = g (x, s)"
    using N assms(2,3) \<open>u \<le> real N\<close> by simp
  then show ?thesis by simp
qed

lemma dyadic_ext_zero:
  assumes "dyadic_certified Z u"
  shows "dyadic_ext Z x 0 = x"
proof -
  have u: "0 \<le> u" using assms unfolding dyadic_certified_def by blast
  obtain N :: nat where N: "\<bar>x\<bar> + 1 \<le> real N" using real_arch_simple by blast
  have "Z (dyadic_floor k x) (dyadic_floor k 0) = dyadic_floor k x" for k
  proof -
    have "dyadic_floor k x \<in> dyadic_interval (- real N) (real N)" by (rule dyadic_floor_mem) (use N in auto)
    then show ?thesis using assms unfolding dyadic_certified_def by (simp add: dyadic_floor_def)
  qed
  then have "(\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k 0)) \<longlonglongrightarrow> x" by (simp add: dyadic_floor_lim)
  then show ?thesis using LIMSEQ_unique[OF dyadic_ext_tendsto[OF assms order_refl u]] by simp
qed

lemma dyadic_ext_continuous_time:
  assumes "dyadic_certified Z u"
  shows "continuous_on {0..u} (\<lambda>s. dyadic_ext Z x s)"
proof -
  obtain N :: nat where N: "\<bar>x\<bar> + u + 1 \<le> real N" using real_arch_simple by blast
  have u: "0 \<le> u" using assms unfolding dyadic_certified_def by blast
  obtain g where g: "continuous_on {(x, s). - real N + 1 \<le> x \<and> x \<le> real N \<and> 0 \<le> s \<and> s \<le> min u (real N)} g"
    and e: "\<And>x s. - real N + 1 \<le> x \<Longrightarrow> x \<le> real N \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> min u (real N) \<Longrightarrow>
      (\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s) \<and> dyadic_ext Z x s = g (x, s)"
    by (rule dyadic_ext_box[OF assms, of N]) blast
  have x: "- real N + 1 \<le> x" "x \<le> real N" and uN: "min u (real N) = u" using N u by auto
  have "continuous_on {0..u} (\<lambda>s. g (x, s))"
    by (rule continuous_on_compose2[OF g]) (use x uN in \<open>auto intro!: continuous_intros\<close>)
  then show ?thesis by (rule continuous_on_cong[THEN iffD1, rotated 2]) (use e x uN in auto)
qed

lemma dyadic_ext_continuous:
  assumes "\<And>u. 0 \<le> u \<Longrightarrow> dyadic_certified Z u"
  shows "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, s). dyadic_ext Z x s)"
  unfolding continuous_on_eq_continuous_within
proof
  fix z :: "real \<times> real" assume z: "z \<in> UNIV \<times> {0..}"
  obtain x0 s0 where z0: "z = (x0, s0)" "0 \<le> s0" using z by auto
  obtain N :: nat where N: "\<bar>x0\<bar> + s0 + 2 \<le> real N" using real_arch_simple by blast
  let ?u = "real N"
  have c: "dyadic_certified Z ?u" by (rule assms) simp
  obtain g where g: "continuous_on {(x, s). - real N + 1 \<le> x \<and> x \<le> real N \<and> 0 \<le> s \<and> s \<le> min ?u (real N)} g"
    and e: "\<And>x s. - real N + 1 \<le> x \<Longrightarrow> x \<le> real N \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> min ?u (real N) \<Longrightarrow>
      (\<lambda>k. Z (dyadic_floor k x) (dyadic_floor k s)) \<longlonglongrightarrow> g (x, s) \<and> dyadic_ext Z x s = g (x, s)"
    by (rule dyadic_ext_box[OF c, of N]) blast
  let ?S = "UNIV \<times> {0..} :: (real \<times> real) set"
  let ?O = "{- real N + 1 <..< real N} \<times> {..< real N}"
  have O: "open ?O" by (intro open_Times) auto
  have zO: "z \<in> ?O" using z0 N by auto
  have cg: "continuous (at z within ?S) g"
  proof -
    have "continuous (at z within {(x, s). - real N + 1 \<le> x \<and> x \<le> real N \<and> 0 \<le> s \<and> s \<le> min ?u (real N)}) g"
      using g zO z0 by (auto simp: continuous_on_eq_continuous_within)
    then have "continuous (at z within ?S \<inter> ?O) g"
      by (rule continuous_within_subset) auto
    moreover have "at z within ?S = at z within ?S \<inter> ?O"
      by (rule at_within_nhd[OF zO O]) auto
    ultimately show ?thesis unfolding continuous_within by simp
  qed
  show "continuous (at z within ?S) (\<lambda>(x, s). dyadic_ext Z x s)"
  proof (rule continuous_transform_within_openin[OF cg openin_open_Int[OF O]])
    show "z \<in> ?S \<inter> ?O" using z zO by blast
    fix y assume "y \<in> ?S \<inter> ?O"
    then show "g y = (\<lambda>(x, s). dyadic_ext Z x s) y" using e by (auto simp: case_prod_unfold less_imp_le)
  qed
qed

lemma dyadic_floor_measurable [measurable]: "dyadic_floor k \<in> borel_measurable borel"
  unfolding dyadic_floor_def by measurable

text \<open>For a family of processes jointly progressive in the parameter and the initial
  value, the extension is jointly progressive and certification is a jointly progressive
  predicate.\<close>

lemma dyadic_ext_param_measurable:
  fixes Y :: "'p \<times> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Ym: "(\<lambda>(z, s, w). Y z s w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
  shows "(\<lambda>(z, s, w). dyadic_ext (\<lambda>q r. Y (fst z, q) r w) (snd z) s) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
proof -
  let ?R = "(P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
  have sm: "(\<lambda>v. fst (snd v)) \<in> ?R \<rightarrow>\<^sub>M (borel :: real measure)"
    by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
  have hm: "(\<lambda>v. ((fst (fst v), dyadic_floor k (snd (fst v))), dyadic_floor k (fst (snd v)), snd (snd v))) \<in> ?R \<rightarrow>\<^sub>M ?R" for k
  proof (intro measurable_Pair measurable_restrict_space2)
    show "(\<lambda>v. dyadic_floor k (fst (snd v))) \<in> space ?R \<rightarrow> {0..t}"
      using dyadic_floor_le dyadic_floor_nonneg by (fastforce simp: space_pair_measure space_restrict_space intro: order_trans)
    show "(\<lambda>v. dyadic_floor k (fst (snd v))) \<in> borel_measurable ?R" using sm by measurable
  qed measurable
  have f: "(\<lambda>v. Y (fst (fst v), dyadic_floor k (snd (fst v))) (dyadic_floor k (fst (snd v))) (snd (snd v))) \<in> borel_measurable ?R" for k
    using measurable_compose[OF hm Ym] by (simp add: case_prod_unfold)
  show ?thesis
    unfolding dyadic_ext_def case_prod_unfold by (rule borel_measurable_lim_metric[OF f])
qed

lemma dyadic_certified_param_measurable:
  fixes Y :: "'p \<times> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes Ym: "(\<lambda>(z, s, w). Y z s w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)"
    and t: "0 \<le> t"
  shows "Measurable.pred (P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A)
    (\<lambda>(p, s, w). dyadic_certified (\<lambda>q r. Y (p, q) r w) s)"
proof -
  let ?R = "P \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
  let ?D = "\<lambda>N::nat. dyadic_interval (- real N) (real N)"
  let ?T = "\<rat> \<inter> {0..t}"
  have cT: "countable ?T" by (simp add: countable_rat)
  have sm: "(\<lambda>v. fst (snd v)) \<in> ?R \<rightarrow>\<^sub>M (borel :: real measure)"
    by (rule measurable_compose[OF measurable_compose[OF measurable_snd measurable_fst]
          measurable_restrict_space1[OF measurable_ident_sets[OF refl]]])
  have Yat: "(\<lambda>v. Y (fst v, q) r (snd (snd v))) \<in> borel_measurable ?R" if r: "r \<in> {0..t}" for q r
  proof -
    have "(\<lambda>v. ((fst v, q), r, snd (snd v))) \<in> ?R \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M A"
      by (intro measurable_Pair measurable_restrict_space2) (use r in auto)
    from measurable_compose[OF this Ym] show ?thesis by simp
  qed
  let ?C = "\<lambda>v. 0 \<le> fst (snd v) \<and> (\<forall>N::nat. \<forall>q\<in>?D N. Y (fst v, q) 0 (snd (snd v)) = q) \<and>
    (\<forall>N::nat. \<forall>k::nat. \<exists>j::nat. \<forall>q\<in>?D N. \<forall>q'\<in>?D N. \<forall>r\<in>?T. \<forall>r'\<in>?T.
       r \<le> min (fst (snd v)) (real N) \<longrightarrow> r' \<le> min (fst (snd v)) (real N) \<longrightarrow>
       \<bar>q - q'\<bar> < inverse (real (Suc j)) \<longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       \<bar>Y (fst v, q) r (snd (snd v)) - Y (fst v, q') r' (snd (snd v))\<bar> \<le> inverse (real (Suc k)))"
  have eq: "(\<lambda>(p, s, w). dyadic_certified (\<lambda>q r. Y (p, q) r w) s) v = ?C v" if "v \<in> space ?R" for v
  proof -
    have st: "fst (snd v) \<le> t" using that by (auto simp: space_pair_measure space_restrict_space)
    have key: "(\<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> m \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> m \<longrightarrow> Pr r r') \<longleftrightarrow>
        (\<forall>r\<in>?T. \<forall>r'\<in>?T. r \<le> m \<longrightarrow> r' \<le> m \<longrightarrow> Pr r r')" if "m \<le> t" for m and Pr :: "real \<Rightarrow> real \<Rightarrow> bool"
      using that by auto
    have mt: "min (fst (snd v)) (real N) \<le> t" for N :: nat using st by simp
    show ?thesis unfolding dyadic_certified_def case_prod_unfold by (simp only: key[OF mt])
  qed
  have atom: "Measurable.pred ?R (\<lambda>v. r \<le> min (fst (snd v)) (real N) \<longrightarrow> r' \<le> min (fst (snd v)) (real N) \<longrightarrow>
       \<bar>q - q'\<bar> < inverse (real (Suc j)) \<longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       \<bar>Y (fst v, q) r (snd (snd v)) - Y (fst v, q') r' (snd (snd v))\<bar> \<le> inverse (real (Suc k)))"
    if "r \<in> ?T" "r' \<in> ?T" for r r' q q' :: real and N j k :: nat
  proof -
    have [measurable]: "(\<lambda>v. Y (fst v, q) r (snd (snd v))) \<in> borel_measurable ?R"
      "(\<lambda>v. Y (fst v, q') r' (snd (snd v))) \<in> borel_measurable ?R"
      using that by (auto intro: Yat)
    show ?thesis using sm by measurable
  qed
  have "Measurable.pred ?R ?C"
  proof (intro pred_intros_logic(3))
    show "Measurable.pred ?R (\<lambda>v. 0 \<le> fst (snd v))" using sm by measurable
    show "Measurable.pred ?R (\<lambda>v. \<forall>N::nat. \<forall>q\<in>?D N. Y (fst v, q) 0 (snd (snd v)) = q)"
      by (intro pred_intros_countable(1) measurable_pred_countable(1)) (use Yat[of 0] in \<open>auto simp: t\<close>)
    show "Measurable.pred ?R (\<lambda>v. \<forall>N::nat. \<forall>k::nat. \<exists>j::nat. \<forall>q\<in>?D N. \<forall>q'\<in>?D N. \<forall>r\<in>?T. \<forall>r'\<in>?T.
       r \<le> min (fst (snd v)) (real N) \<longrightarrow> r' \<le> min (fst (snd v)) (real N) \<longrightarrow>
       \<bar>q - q'\<bar> < inverse (real (Suc j)) \<longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
       \<bar>Y (fst v, q) r (snd (snd v)) - Y (fst v, q') r' (snd (snd v))\<bar> \<le> inverse (real (Suc k)))"
      by (intro pred_intros_countable measurable_pred_countable(1) dyadic_interval_countable cT atom) auto
  qed
  then show ?thesis by (rule measurable_cong[THEN iffD1, rotated]) (use eq in auto)
qed

context relative_brownian_motion
begin

text \<open>The construction of @{thm [source] ito_flow_exists} from given continuous solutions: the
  flow is the dyadic extension off one null set.\<close>

lemma ito_flow_of_solutions:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K"
    and Ysol: "\<And>x. ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (Y x)"
    and Yad: "\<And>x. adapted (ito_augment M F) (Y x) borel"
    and Yc: "\<And>x w. continuous_on {0..} (\<lambda>t. Y x t w)"
    and Y0: "\<And>x w. Y x 0 w = x"
  obtains N where "N \<in> null_sets M"
    "ito_flow b \<sigma> (\<lambda>x t w. if w \<in> space M - N then Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t w) else x)"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?D = "\<lambda>n::nat. dyadic_interval (- real n) (real n)"
  have c0: "(\<lambda>_. x) \<in> borel_measurable (?A 0)" "(\<lambda>_::'a. x) \<in> ito_L2_space M" for x :: real
    by (simp_all add: ito_L2_space_iff)
  have S2: "Y x \<in> A.ito_S2_space T" if "0 \<le> T" for x T
    by (rule ito_flow_solution_S2[OF coeffs that c0 Ysol])
  have cdiff: "continuous_on {0..T} (\<lambda>t. Y x t w - Y y t w)" for x y T w
    using continuous_on_subset[OF Yc[of x w]] continuous_on_subset[OF Yc[of y w]]
    by (intro continuous_intros) auto
  have holS: "AE w in M. \<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n.
      ito_S2_sup (real n) (\<lambda>t w. Y x t w - Y y t w) w \<le> B * \<bar>x - y\<bar> powr (1/4)" for n :: nat
  proof -
    have n0: "(0::real) \<le> real n" by simp
    obtain C where C: "0 \<le> C"
      and stab: "\<And>\<xi> \<eta> Y Z. \<xi> \<in> borel_measurable (?A 0) \<Longrightarrow> \<xi> \<in> ito_L2_space M \<Longrightarrow>
        \<eta> \<in> borel_measurable (?A 0) \<Longrightarrow> \<eta> \<in> ito_L2_space M \<Longrightarrow>
        ito_strong_solution_on M ?A X (\<lambda>t _. t) (real n) \<xi> b \<sigma> Y \<Longrightarrow>
        ito_strong_solution_on M ?A X (\<lambda>t _. t) (real n) \<eta> b \<sigma> Z \<Longrightarrow>
        ito_S2_moment M (real n) (\<lambda>t w. Y t w - Z t w) \<le> C * (\<integral>w. (\<xi> w - \<eta> w)\<^sup>2 \<partial>M)"
      by (rule A.ito_flow_L2_stability[OF coeffs n0]) blast
    let ?d = "\<lambda>x y. ito_S2_sup (real n) (\<lambda>t w. Y x t w - Y y t w)"
    show ?thesis
    proof (rule natural.kolmogorov_dyadic_holder[where d="?d" and a=2 and \<beta>=1 and C=C])
      show "?d x y \<in> borel_measurable M" for x y
      proof (rule A.ito_S2_sup_measurable[of "real n" "real n"])
        show "real n \<in> {0..real n}" by simp
        show "adapted_on {0..real n} ?A (\<lambda>t w. Y x t w - Y y t w) borel"
          unfolding adapted_on_def
        proof
          fix t assume "t \<in> {0..real n}"
          then have "Y x t \<in> borel_measurable (?A t)" "Y y t \<in> borel_measurable (?A t)"
            using Yad[of x] Yad[of y] unfolding adapted_def adapted_on_def by auto
          then show "(\<lambda>w. Y x t w - Y y t w) \<in> borel_measurable (?A t)" by measurable
        qed
      qed
      show "0 \<le> ?d x y w" for x y w by simp
      show "?d x y w = ?d y x w" for x y w by (simp add: ito_S2_sup_diff_commute[of _ "Y x" "Y y"])
      show "?d x z w \<le> ?d x y w + ?d y z w" for x y z w
      proof (rule ito_S2_sup_le[OF n0 add_nonneg_nonneg[OF ito_S2_sup_nonneg ito_S2_sup_nonneg]])
        fix t assume t: "t \<in> {0..real n}"
        have "\<bar>Y x t w - Y z t w\<bar> \<le> \<bar>Y x t w - Y y t w\<bar> + \<bar>Y y t w - Y z t w\<bar>" by simp
        also have "\<dots> \<le> ?d x y w + ?d y z w"
          using ito_S2_value_le[where Y="\<lambda>t w. Y x t w - Y y t w" and w=w, OF n0 cdiff t]
            ito_S2_value_le[where Y="\<lambda>t w. Y y t w - Y z t w" and w=w, OF n0 cdiff t] by (intro add_mono) simp_all
        finally show "\<bar>Y x t w - Y z t w\<bar> \<le> ?d x y w + ?d y z w" .
      qed
      show "0 < (2::real)" "0 < (1::real)" "0 \<le> C" using C by simp_all
      show "0 < (1/4::real)" "1/4 < (1::real) / 2" by simp_all
      fix x y :: real
      have i: "integrable M (\<lambda>w. (?d x y w)\<^sup>2)"
        using A.ito_S2_spaceD(3)[OF A.ito_S2_diff[OF n0 S2[OF n0] S2[OF n0]]] by (simp add: ito_L2_space_iff)
      have "(\<integral>\<^sup>+w. ennreal (?d x y w powr 2) \<partial>M) = (\<integral>\<^sup>+w. ennreal ((?d x y w)\<^sup>2) \<partial>M)"
        by (simp add: powr_numeral)
      also have "\<dots> = ennreal (ito_S2_moment M (real n) (\<lambda>t w. Y x t w - Y y t w))"
        unfolding ito_S2_moment_def by (rule nn_integral_eq_integral[OF i]) simp
      also have "\<dots> \<le> ennreal (C * (\<integral>w. ((\<lambda>_. x) w - (\<lambda>_. y) w)\<^sup>2 \<partial>M))"
        by (intro ennreal_leI stab c0 ito_strong_solutionD[OF Ysol n0])
      also have "\<dots> = ennreal (C * \<bar>x - y\<bar> powr (1 + 1))"
        by (simp add: natural.prob_space powr_numeral)
      finally show "(\<integral>\<^sup>+w. ennreal (?d x y w powr 2) \<partial>M) \<le> ennreal (C * \<bar>x - y\<bar> powr (1 + 1))" .
    qed
  qed
  have hol: "AE w in M. \<forall>n::nat. \<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n. \<forall>t\<in>{0..real n}.
      \<bar>Y x t w - Y y t w\<bar> \<le> B * \<bar>x - y\<bar> powr (1/4)"
    unfolding AE_all_countable
  proof
    fix n :: nat
    show "AE w in M. \<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n. \<forall>t\<in>{0..real n}. \<bar>Y x t w - Y y t w\<bar> \<le> B * \<bar>x - y\<bar> powr (1/4)"
      using holS[of n]
    proof eventually_elim
      fix w assume "\<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n. ito_S2_sup (real n) (\<lambda>t w. Y x t w - Y y t w) w \<le> B * \<bar>x - y\<bar> powr (1/4)"
      then obtain B where B: "\<And>x y. x \<in> ?D n \<Longrightarrow> y \<in> ?D n \<Longrightarrow> ito_S2_sup (real n) (\<lambda>t w. Y x t w - Y y t w) w \<le> B * \<bar>x - y\<bar> powr (1/4)"
        by blast
      show "\<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n. \<forall>t\<in>{0..real n}. \<bar>Y x t w - Y y t w\<bar> \<le> B * \<bar>x - y\<bar> powr (1/4)"
      proof (intro exI[of _ B] ballI)
        fix x y t assume x: "x \<in> ?D n" and y: "y \<in> ?D n" and t: "t \<in> {0..real n}"
        have "\<bar>Y x t w - Y y t w\<bar> \<le> ito_S2_sup (real n) (\<lambda>t w. Y x t w - Y y t w) w"
          using ito_S2_value_le[where Y="\<lambda>t w. Y x t w - Y y t w" and w=w, OF _ cdiff t] by simp
        then show "\<bar>Y x t w - Y y t w\<bar> \<le> B * \<bar>x - y\<bar> powr (1/4)" using B[OF x y] by linarith
      qed
    qed
  qed
  obtain N where N: "N \<in> null_sets M"
    and good: "\<And>w. w \<in> space M - N \<Longrightarrow> \<forall>n::nat. \<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n. \<forall>t\<in>{0..real n}.
      \<bar>Y x t w - Y y t w\<bar> \<le> B * \<bar>x - y\<bar> powr (1/4)"
    using hol by (auto elim!: AE_E)
  define \<Phi> where "\<Phi> x t w = (if w \<in> space M - N then Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t w) else x)"
    for x t w
  have ext: "(\<forall>x t. 0 \<le> t \<longrightarrow> (\<lambda>k. Y (dyadic_floor k x) t w) \<longlonglongrightarrow> Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t w)) \<and>
      continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t w))"
    if w: "w \<in> space M - N" for w
  proof -
    have h: "\<And>n::nat. \<exists>B. \<forall>x\<in>?D n. \<forall>y\<in>?D n. \<forall>t\<in>{0..real n}. \<bar>Y x t w - Y y t w\<bar> \<le> B * \<bar>x - y\<bar> powr (1/4)"
      using good[OF w] by blast
    have c: "\<And>q. continuous_on {0..} (\<lambda>t. Y q t w)" by (rule Yc)
    show ?thesis
      using dyadic_path_extension(1)[where Y="\<lambda>q t. Y q t w", OF c h]
        dyadic_path_extension(2)[where Y="\<lambda>q t. Y q t w", OF c h] by simp
  qed
  have conv: "(\<lambda>k. Y (dyadic_floor k x) t w) \<longlonglongrightarrow> \<Phi> x t w" if "w \<in> space M - N" "0 \<le> t" for x t w
    using ext[OF that(1)] that unfolding \<Phi>_def by simp
  have \<Phi>0: "\<Phi> x 0 w = x" for x w
  proof (cases "w \<in> space M - N")
    case True
    have "(\<lambda>k. Y (dyadic_floor k x) 0 w) \<longlonglongrightarrow> x" unfolding Y0 by (rule dyadic_floor_lim)
    then show ?thesis using LIMSEQ_unique[OF conv[OF True order_refl]] by simp
  qed (auto simp: \<Phi>_def)
  have \<Phi>c: "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi> x t w)" for w
  proof (cases "w \<in> space M - N")
    case True
    then show ?thesis using ext[OF True] unfolding \<Phi>_def by simp
  next
    case False
    then have "(\<lambda>(x, t). \<Phi> x t w) = (\<lambda>p. fst p)" by (auto simp: \<Phi>_def fun_eq_iff)
    then show ?thesis by (simp add: continuous_on_fst continuous_on_id)
  qed
  have \<Phi>ad: "adapted ?A (\<Phi> x) borel" for x
    unfolding adapted_def adapted_on_def
  proof
    fix t :: real assume t: "t \<in> {0..}"
    have "N \<in> sets (?A t)" using null_sets_subset_ito_augment N by blast
    then have Ns: "(space M - N) \<inter> space (?A t) \<in> sets (?A t)"
    proof -
      have "space (?A t) - N \<in> sets (?A t)" using \<open>N \<in> sets (?A t)\<close> by blast
      moreover have "(space M - N) \<inter> space (?A t) = space (?A t) - N" by auto
      ultimately show ?thesis by simp
    qed
    have "(\<lambda>w. t2_space_class.lim (\<lambda>k. Y (dyadic_floor k x) t w)) \<in> borel_measurable (?A t)"
      by (rule borel_measurable_lim_metric) (use Yad t in \<open>auto simp: adapted_def adapted_on_def\<close>)
    then have "(\<lambda>w. Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t w)) \<in> borel_measurable (?A t)"
      by (simp add: lim_def Lim_def)
    then show "\<Phi> x t \<in> borel_measurable (?A t)"
      unfolding \<Phi>_def by (intro measurable_If_set Ns) simp_all
  qed
  have \<Phi>sol: "ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (\<Phi> x)" for x
  proof (rule ito_strong_solution_AE_cong[OF Ysol \<Phi>ad])
    have lim: "AE w in M. \<forall>t\<ge>0. (\<lambda>k. Y (dyadic_floor k x) t w) \<longlonglongrightarrow> Y x t w"
      by (rule ito_flow_AE_limit[OF coeffs c0 c0 _ Ysol Ysol]) (simp add: dyadic_floor_abs_err)
    show "AE w in M. \<forall>t\<ge>0. Y x t w = \<Phi> x t w"
      using lim AE_not_in[OF N] AE_space
    proof eventually_elim
      fix w assume l: "\<forall>t\<ge>0. (\<lambda>k. Y (dyadic_floor k x) t w) \<longlonglongrightarrow> Y x t w" and w: "w \<notin> N" "w \<in> space M"
      show "\<forall>t\<ge>0. Y x t w = \<Phi> x t w"
        using l conv w by (blast intro: LIMSEQ_unique)
    qed
  qed
  show thesis
    by (rule that[OF N]) (use \<Phi>sol \<Phi>0 \<Phi>c in \<open>simp add: ito_flow_def \<Phi>_def[abs_def]\<close>)
qed

end

lemma dyadic_interval_bounds:
  assumes "q \<in> dyadic_interval S T"
  shows "S \<le> q" "q \<le> T"
proof -
  obtain m and j :: int where q: "q = j / 2 ^ m" and j: "\<lceil>2 ^ m * S\<rceil> \<le> j" "j \<le> \<lfloor>2 ^ m * T\<rfloor>"
    using assms unfolding dyadic_interval_def dyadic_interval_step_def by (auto simp: image_iff)
  have "2 ^ m * S \<le> j" "j \<le> 2 ^ m * T" using j by linarith+
  then show "S \<le> q" "q \<le> T" unfolding q by (simp_all add: field_simps)
qed

lemma dyadic_floor_dyadic:
  assumes "q \<in> dyadic_interval S T"
  obtains m where "\<And>k. m \<le> k \<Longrightarrow> dyadic_floor k q = q"
proof -
  obtain n and j :: int where q: "q = j / 2 ^ n"
    using assms unfolding dyadic_interval_def dyadic_interval_step_def by blast
  have "dyadic_floor k q = q" if "n \<le> k" for k
  proof -
    have k: "(2::real) ^ k = 2 ^ (k - n) * 2 ^ n" using that by (simp add: power_add[symmetric])
    have "2 ^ k * q = real_of_int (j * 2 ^ (k - n))" unfolding q k by simp
    then show ?thesis unfolding dyadic_floor_def by (simp only: floor_of_int) (simp add: q k)
  qed
  then show thesis by (rule that)
qed

lemma dyadic_in_some_interval:
  obtains n :: nat where "dyadic_floor k x \<in> dyadic_interval (- real n) (real n)"
proof -
  obtain n :: nat where "\<bar>x\<bar> + 1 \<le> real n" using real_arch_simple by blast
  then have "dyadic_floor k x \<in> dyadic_interval (- real n) (real n)" by (intro dyadic_floor_mem) auto
  then show thesis by (rule that)
qed

context relative_brownian_motion
begin

lemma ito_strong_solution_AE_start_cont:
  assumes sol: "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
  shows "AE w in M. Y 0 w = \<xi> w \<and> continuous_on {0..} (\<lambda>t. Y t w)"
proof -
  obtain P J where w: "ito_sde_integral_witness M (ito_augment M F) X (\<lambda>t _. t) 0 \<sigma> Y P J"
    and eq: "AE w in M. \<forall>t\<in>{0..0}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    using sol unfolding ito_strong_solution_def ito_strong_solution_on_def by force
  have J0: "J 0 = 0" using w unfolding ito_sde_integral_witness_def by blast
  have "AE w in M. \<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
    unfolding AE_all_countable using sol unfolding ito_strong_solution_def ito_strong_solution_on_def by simp
  then show ?thesis using eq
  proof (eventually_elim, intro conjI)
    fix w assume c: "\<forall>n::nat. continuous_on {0..real n} (\<lambda>t. Y t w)"
      and e: "\<forall>t\<in>{0..0}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
    show "Y 0 w = \<xi> w" using e J0 by (simp add: set_lebesgue_integral_def)
    show "continuous_on {0..} (\<lambda>t. Y t w)"
    proof (rule continuous_on_halfline_from_bounded)
      fix T :: real assume "0 \<le> T"
      obtain n :: nat where "T \<le> real n" using real_arch_simple by blast
      then show "continuous_on {0..T} (\<lambda>t. Y t w)"
        using c by (meson atLeastAtMost_iff continuous_on_subset order_trans subsetI)
    qed
  qed
qed

text \<open>For given solutions from every initial value, almost every outcome certifies the
  solutions at dyadic initial values and rational times for all times, and their
  certified extension is a flow.\<close>

lemma ito_flow_certified:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K"
    and Ysol: "\<And>x. ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (Y x)"
  obtains \<Phi> N where "ito_flow b \<sigma> \<Phi>" "N \<in> null_sets M"
    "\<And>w u. w \<in> space M - N \<Longrightarrow> 0 \<le> u \<Longrightarrow> dyadic_certified (\<lambda>q r. Y q r w) u"
    "\<And>w x s. w \<in> space M - N \<Longrightarrow> 0 \<le> s \<Longrightarrow> dyadic_ext (\<lambda>q r. Y q r w) x s = \<Phi> x s w"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  have "\<exists>Nx. Nx \<in> null_sets M \<and> (\<forall>w\<in>space M - Nx. Y x 0 w = x \<and> continuous_on {0..} (\<lambda>t. Y x t w))" for x
  proof -
    from ito_strong_solution_AE_start_cont[OF Ysol[of x]]
    obtain Nx where "Nx \<in> null_sets M" "{w \<in> space M. \<not> (Y x 0 w = x \<and> continuous_on {0..} (\<lambda>t. Y x t w))} \<subseteq> Nx"
      by (rule AE_E) (auto simp del: de_Morgan_conj)
    then show ?thesis by blast
  qed
  then obtain Nx where Nx: "\<And>x. Nx x \<in> null_sets M"
    and good: "\<And>x w. w \<in> space M - Nx x \<Longrightarrow> Y x 0 w = x \<and> continuous_on {0..} (\<lambda>t. Y x t w)"
    by metis
  define Y' where "Y' x t w = (if w \<in> space M - Nx x then Y x t w else x)" for x t w
  have Y'ad: "adapted ?A (Y' x) borel" for x
    unfolding adapted_def adapted_on_def
  proof
    fix t :: real assume t: "t \<in> {0..}"
    have "Nx x \<in> sets (?A t)" using Nx[of x] null_sets_subset_ito_augment by blast
    then have Ns: "(space M - Nx x) \<inter> space (?A t) \<in> sets (?A t)"
    proof -
      have "space (?A t) - Nx x \<in> sets (?A t)" using \<open>Nx x \<in> sets (?A t)\<close> by blast
      moreover have "(space M - Nx x) \<inter> space (?A t) = space (?A t) - Nx x" by auto
      ultimately show ?thesis by simp
    qed
    have "Y x t \<in> borel_measurable (?A t)"
      using ito_strong_solution_adapted[OF Ysol[of x]] t unfolding adapted_def adapted_on_def by blast
    then show "Y' x t \<in> borel_measurable (?A t)"
      unfolding Y'_def by (intro measurable_If_set Ns) simp_all
  qed
  have Y'sol: "ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (Y' x)" for x
  proof (rule ito_strong_solution_AE_cong[OF Ysol Y'ad])
    show "AE w in M. \<forall>t\<ge>0. Y x t w = Y' x t w"
      using AE_not_in[OF Nx[of x]] AE_space by eventually_elim (simp add: Y'_def)
  qed
  have Y'c: "continuous_on {0..} (\<lambda>t. Y' x t w)" for x w
  proof (cases "w \<in> space M - Nx x")
    case True then show ?thesis using good[of w x] by (simp add: Y'_def)
  next
    case False then have e: "(\<lambda>t. Y' x t w) = (\<lambda>t. x)" using False by (auto simp: Y'_def)
    show ?thesis unfolding e by (rule continuous_on_const)
  qed
  have Y'0: "Y' x 0 w = x" for x w using good[of w x] by (simp add: Y'_def)
  obtain N where N: "N \<in> null_sets M"
    and fl: "ito_flow b \<sigma> (\<lambda>x t w. if w \<in> space M - N then Lim sequentially (\<lambda>k. Y' (dyadic_floor k x) t w) else x)"
    by (rule ito_flow_of_solutions[OF coeffs Y'sol Y'ad Y'c Y'0])
  define \<Phi> where "\<Phi> = (\<lambda>x t w. if w \<in> space M - N then Lim sequentially (\<lambda>k. Y' (dyadic_floor k x) t w) else x)"
  have \<Phi>c: "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi> x t w)" and \<Phi>0: "\<Phi> x 0 w = x" for x w
    using fl unfolding ito_flow_def \<Phi>_def by blast+
  let ?Dy = "\<Union>n::nat. dyadic_interval (- real n) (real n)"
  define N' where "N' = N \<union> (\<Union>q\<in>?Dy. Nx q)"
  have N': "N' \<in> null_sets M" unfolding N'_def
    by (intro null_sets.Un N null_sets_UN') (auto simp: Nx intro: countable_UN)
  have YY: "Y' q t w = Y q t w" if "w \<in> space M - N'" "q \<in> ?Dy" for q t w
    using that by (auto simp: Y'_def N'_def)
  have \<Phi>Y: "\<Phi> q t w = Y q t w" if w: "w \<in> space M - N'" and q: "q \<in> ?Dy" for q t w
  proof -
    obtain n where "q \<in> dyadic_interval (- real n) (real n)" using q by blast
    then obtain m where m: "\<And>k. m \<le> k \<Longrightarrow> dyadic_floor k q = q" using dyadic_floor_dyadic by metis
    have "(\<lambda>k. Y' (dyadic_floor k q) t w) \<longlonglongrightarrow> Y' q t w"
      by (rule tendsto_eventually) (use m in \<open>auto simp: eventually_sequentially intro!: exI[of _ m]\<close>)
    then have "Lim sequentially (\<lambda>k. Y' (dyadic_floor k q) t w) = Y' q t w" by (rule tendsto_Lim[rotated]) simp
    then show ?thesis using w YY[OF w q] by (simp add: \<Phi>_def N'_def)
  qed
  have \<Phi>cxt: "continuous (at (x, s) within UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi> x t w)" if "0 \<le> s" for x s w
    using \<Phi>c[of w] that by (simp add: continuous_on_eq_continuous_within)
  show thesis
  proof (rule that[OF _ N'])
    show "ito_flow b \<sigma> \<Phi>" using fl unfolding \<Phi>_def .
  next
    fix w and u :: real assume w: "w \<in> space M - N'" and u: "0 \<le> u"
    show "dyadic_certified (\<lambda>q r. Y q r w) u"
      unfolding dyadic_certified_def
    proof (intro conjI u allI ballI)
      fix n :: nat and q assume q: "q \<in> dyadic_interval (- real n) (real n)"
      then have "q \<in> ?Dy" by blast
      then show "Y q 0 w = q" using \<Phi>Y[OF w, of q 0] \<Phi>0[of q w] by simp
    next
      fix n k :: nat
      let ?K = "{- real n..real n} \<times> {0..min u (real n)}"
      have "uniformly_continuous_on ?K (\<lambda>(x, t). \<Phi> x t w)"
        by (rule compact_uniformly_continuous[OF continuous_on_subset[OF \<Phi>c]]) (auto intro: compact_Times)
      then obtain d where d: "0 < d" "\<And>z z'. z \<in> ?K \<Longrightarrow> z' \<in> ?K \<Longrightarrow> dist z' z < d \<Longrightarrow>
          dist ((\<lambda>(x, t). \<Phi> x t w) z') ((\<lambda>(x, t). \<Phi> x t w) z) < inverse (real (Suc k))"
        unfolding uniformly_continuous_on_def by (metis inverse_positive_iff_positive of_nat_0_less_iff zero_less_Suc)
      obtain j :: nat where j: "inverse (real (Suc j)) < d / 2" using reals_Archimedean d(1) by (metis half_gt_zero)
      show "\<exists>j::nat. \<forall>q\<in>dyadic_interval (- real n) (real n). \<forall>q'\<in>dyadic_interval (- real n) (real n).
         \<forall>r\<in>\<rat>. \<forall>r'\<in>\<rat>. 0 \<le> r \<longrightarrow> r \<le> min u (real n) \<longrightarrow> 0 \<le> r' \<longrightarrow> r' \<le> min u (real n) \<longrightarrow>
         \<bar>q - q'\<bar> < inverse (real (Suc j)) \<longrightarrow> \<bar>r - r'\<bar> < inverse (real (Suc j)) \<longrightarrow>
         \<bar>Y q r w - Y q' r' w\<bar> \<le> inverse (real (Suc k))"
      proof (intro exI[of _ j] ballI impI)
        fix q q' r r' assume q: "q \<in> dyadic_interval (- real n) (real n)" and q': "q' \<in> dyadic_interval (- real n) (real n)"
          and r: "0 \<le> r" "r \<le> min u (real n)" and r': "0 \<le> r'" "r' \<le> min u (real n)"
          and dq: "\<bar>q - q'\<bar> < inverse (real (Suc j))" and dr: "\<bar>r - r'\<bar> < inverse (real (Suc j))"
        have qK: "q \<in> {- real n..real n}" "q' \<in> {- real n..real n}"
          using dyadic_interval_bounds[OF q] dyadic_interval_bounds[OF q'] by auto
        have "dist (q, r) (q', r') \<le> \<bar>q - q'\<bar> + \<bar>r - r'\<bar>"
          by (simp add: dist_Pair_Pair dist_real_def sqrt_sum_squares_le_sum_abs)
        then have "dist (q, r) (q', r') < d" using dq dr j by linarith
        then have "dist (\<Phi> q r w) (\<Phi> q' r' w) < inverse (real (Suc k))"
          using d(2)[of "(q', r')" "(q, r)"] qK r r' by auto
        moreover have "q \<in> ?Dy" "q' \<in> ?Dy" using q q' by blast+
        ultimately show "\<bar>Y q r w - Y q' r' w\<bar> \<le> inverse (real (Suc k))"
          using \<Phi>Y[OF w] by (simp add: dist_real_def)
      qed
    qed
  next
    fix w and x s :: real assume w: "w \<in> space M - N'" and s: "0 \<le> s"
    have eq: "Y (dyadic_floor k x) (dyadic_floor k s) w = \<Phi> (dyadic_floor k x) (dyadic_floor k s) w" for k
    proof -
      obtain n where "dyadic_floor k x \<in> dyadic_interval (- real n) (real n)" by (rule dyadic_in_some_interval)
      then have "dyadic_floor k x \<in> ?Dy" by blast
      then show ?thesis using \<Phi>Y[OF w] by simp
    qed
    have "(\<lambda>k. (\<lambda>(x, t). \<Phi> x t w) (dyadic_floor k x, dyadic_floor k s)) \<longlonglongrightarrow> (\<lambda>(x, t). \<Phi> x t w) (x, s)"
    proof (rule continuous_within_tendsto_compose[OF \<Phi>cxt[OF s]])
      show "\<forall>\<^sub>F k in sequentially. (dyadic_floor k x, dyadic_floor k s) \<in> UNIV \<times> {0..}"
        using s by (simp add: dyadic_floor_nonneg)
      show "(\<lambda>k. (dyadic_floor k x, dyadic_floor k s)) \<longlonglongrightarrow> (x, s)" by (intro tendsto_Pair dyadic_floor_lim)
    qed
    then have "(\<lambda>k. Y (dyadic_floor k x) (dyadic_floor k s) w) \<longlonglongrightarrow> \<Phi> x s w" by (simp add: eq)
    then show "dyadic_ext (\<lambda>q r. Y q r w) x s = \<Phi> x s w" unfolding dyadic_ext_def by (rule limI)
  qed
qed

end

end
