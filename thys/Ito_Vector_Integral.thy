theory Ito_Vector_Integral
  imports Ito_Multi_Brownian Ito_Covariation
begin

section \<open>Vector stochastic integrals as finite sums of scalar integrals\<close>

text \<open>The drivers are a finite family @{term "X i"} of scalar local drivers
  with brackets @{term "A i"} on one filtration; no independence is needed to
  define the integral.  The integrand @{term "H i"} against the @{term i}-th
  driver takes values in a Euclidean space, so @{term H} is a matrix
  (a column for each driver).  The integral is the sum over the drivers and
  the basis of the scalar local integrals of the coordinates.\<close>

subsection \<open>Scalar existence from a local driver\<close>

lemma local_ito_integral_rep_exists_local_driver:
  assumes driver: "ito_local_driver M F X A"
    and H: "predictable_process M F 0 H"
    and fin: "\<And>n::nat. AE w in M. ito_bracket.ito_path_energy M A H (real (Suc n)) w < top"
  obtains J where "local_ito_integral_rep M F X A H J"
proof -
  let ?D = "\<lambda>t w. X t w - X 0 w"
  let ?C = "\<lambda>t w. (?D t w)^2 - A t w"
  from driver have bracket: "ito_bracket M F A"
    and Xc: "AE w in M. continuous_on {0..} (\<lambda>t. X t w)"
    and centered: "ito_raw_local_martingale_witness M F ?D"
    and compensated: "ito_raw_local_martingale_witness M F ?C"
    unfolding ito_local_driver_def by blast+
  interpret B: ito_bracket M F A by (rule bracket)
  obtain \<rho> U where D: "\<And>n::nat. ito_stopping_time M F (\<rho> n)" "\<And>w. mono (\<lambda>n. \<rho> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "\<And>n. martingale M F 0 (U n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U n t w = ?D (ito_stop (\<rho> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF centered]) blast
  obtain \<tau> V where C: "\<And>n::nat. ito_stopping_time M F (\<tau> n)" "\<And>w. mono (\<lambda>n. \<tau> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<tau> n w" "\<And>n. martingale M F 0 (V n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. V n t w = ?C (ito_stop (\<tau> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF compensated]) blast
  show thesis
    using B.local_ito_integral_rep_exists[OF Xc D(1) C(1) D(2) C(2) D(3) C(3)
        D(4) C(4) D(5) C(5) H fin] that by blast
qed

subsection \<open>Definition\<close>

definition ito_vec_integral_rep ::
  "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> bool" where
  "ito_vec_integral_rep M F X A H J \<longleftrightarrow>
    (\<exists>I. (\<forall>i. \<forall>b\<in>Basis. local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)) \<and>
      (\<forall>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)))"

text \<open>Admissible integrands: each coordinate of each column is predictable
  with finite path energy on bounded horizons against its driver.\<close>

definition ito_vec_integrable ::
  "'a measure \<Rightarrow> (real \<Rightarrow> 'a measure) \<Rightarrow> ('i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> bool" where
  "ito_vec_integrable M F A H \<longleftrightarrow>
    (\<forall>i. \<forall>b\<in>Basis. predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b) \<and>
      (\<forall>n::nat. AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) (real (Suc n)) w < top))"

lemma inner_Basis_sum_scaleR:
  fixes f :: "'v::euclidean_space \<Rightarrow> real"
  assumes "b \<in> Basis"
  shows "(\<Sum>c\<in>Basis. f c *\<^sub>R c) \<bullet> b = f b"
  using assms by (simp add: inner_sum_left inner_Basis if_distrib[of "\<lambda>x. f _ * x"] cong: if_cong)

lemma ito_vec_integral_repE:
  assumes "ito_vec_integral_rep M F X A H J"
  obtains I where "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
proof -
  obtain I where I: "\<forall>i. \<forall>b\<in>Basis. local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and J: "\<forall>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    using assms unfolding ito_vec_integral_rep_def by blast
  show thesis
  proof (rule that[of I])
    show "J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)" if "b \<in> Basis" for t w b
      using J inner_Basis_sum_scaleR[OF that, of "\<lambda>b. \<Sum>i\<in>UNIV. I i b t w"] by simp
  qed (use I J in blast)+
qed

subsection \<open>Existence and uniqueness\<close>

theorem ito_vec_integral_rep_exists:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and H: "ito_vec_integrable M F A H"
  obtains J where "ito_vec_integral_rep M F X A H J"
proof -
  have "\<forall>p. \<exists>K. snd p \<in> Basis \<longrightarrow>
      local_ito_integral_rep M F (X (fst p)) (A (fst p)) (\<lambda>s w. H (fst p) s w \<bullet> snd p) K"
  proof
    fix p :: "'i \<times> 'v::euclidean_space"
    show "\<exists>K. snd p \<in> Basis \<longrightarrow>
      local_ito_integral_rep M F (X (fst p)) (A (fst p)) (\<lambda>s w. H (fst p) s w \<bullet> snd p) K"
    proof (cases "snd p \<in> Basis")
      case True
      then show ?thesis
        using H unfolding ito_vec_integrable_def
        by (metis local_ito_integral_rep_exists_local_driver[OF drivers])
    qed simp
  qed
  then obtain K where K: "\<And>p. snd p \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X (fst p)) (A (fst p)) (\<lambda>s w. H (fst p) s w \<bullet> snd p) (K p)"
    by metis
  show thesis
    by (rule that[of "\<lambda>t w. \<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. K (i, b) t w) *\<^sub>R b"],
        unfold ito_vec_integral_rep_def, rule exI[of _ "\<lambda>i b. K (i, b)"]) (use K in force)
qed

theorem ito_vec_integral_rep_unique:
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and K: "ito_vec_integral_rep M F X A H K"
  shows "AE w in M. \<forall>t\<ge>0. J t w = K t w"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  obtain L where L: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (L i b)"
    and Keq: "\<And>t w. K t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. L i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF K]) blast
  have each: "AE w in M. \<forall>t\<ge>0. I i b t w = L i b t w" if "b \<in> Basis" for i b
    using ito_bracket.local_ito_integral_rep_unique[OF _ I[OF that] L[OF that]] drivers[of i]
    unfolding ito_local_driver_def by blast
  have "AE w in M. \<forall>i\<in>UNIV. \<forall>b\<in>Basis. \<forall>t\<ge>0. I i b t w = L i b t w"
    by (rule AE_finite_allI, simp, rule AE_finite_allI, simp, rule each)
  then show ?thesis
    by eventually_elim (simp add: Jeq Keq)
qed

subsection \<open>Path properties\<close>

lemma ito_vec_integral_rep_zero:
  assumes "ito_vec_integral_rep M F X A H J"
  shows "J 0 = (\<lambda>_. 0)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF assms]) blast
  have "I i b 0 = (\<lambda>_. 0)" if "b \<in> Basis" for i b
    using I[OF that] unfolding local_ito_integral_rep_def by (simp add: zero_fun_def)
  then show ?thesis by (simp add: Jeq fun_eq_iff)
qed

lemma ito_vec_integral_rep_continuous:
  assumes "ito_vec_integral_rep M F X A H J"
  shows "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF assms]) blast
  have "AE w in M. \<forall>i\<in>UNIV. \<forall>b\<in>Basis. continuous_on {0..} (\<lambda>t. I i b t w)"
    by (rule AE_finite_allI, simp, rule AE_finite_allI, simp)
      (use I in \<open>auto simp: local_ito_integral_rep_def\<close>)
  then show ?thesis
    by eventually_elim (simp add: Jeq, intro continuous_intros, auto)
qed

lemma ito_vec_integral_rep_progressive:
  assumes "ito_vec_integral_rep M F X A H J" and "filtered_measure M F 0"
  shows "progressive_process M F 0 J"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF assms(1)]) blast
  have P: "(\<lambda>(s, w). I i b s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
    if "b \<in> Basis" "0 \<le> t" for i b t
    using I[OF that(1)] that(2) unfolding local_ito_integral_rep_def
    by (auto dest: progressive_process.progressive)
  show ?thesis
  proof (intro progressive_process.intro assms(2) progressive_process_axioms.intro)
    fix t :: real assume t: "0 \<le> t"
    have "(\<lambda>p. \<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. (\<lambda>(s, w). I i b s w) p) *\<^sub>R b) \<in>
        borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
      by (intro borel_measurable_sum borel_measurable_scaleR borel_measurable_const P t)
    then show "(\<lambda>(s, w). J s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
      by (simp add: Jeq case_prod_beta)
  qed
qed

subsection \<open>Linearity\<close>

theorem ito_vec_integral_rep_linear:
  fixes c d :: real
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and K: "ito_vec_integral_rep M F X A G K"
  shows "ito_vec_integral_rep M F X A (\<lambda>i s w. c *\<^sub>R H i s w + d *\<^sub>R G i s w)
    (\<lambda>t w. c *\<^sub>R J t w + d *\<^sub>R K t w)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  obtain L where L: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. G i s w \<bullet> b) (L i b)"
    and Keq: "\<And>t w. K t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. L i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF K]) blast
  have lin: "local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. (c *\<^sub>R H i s w + d *\<^sub>R G i s w) \<bullet> b)
      (\<lambda>t w. c * I i b t w + d * L i b t w)" if "b \<in> Basis" for i b
    using ito_bracket.local_ito_integral_rep_linear[OF _ I[OF that] L[OF that], where c=c and d=d] drivers[of i]
    unfolding ito_local_driver_def by (simp add: inner_add_left)
  show ?thesis
    unfolding ito_vec_integral_rep_def
    by (rule exI[of _ "\<lambda>i b t w. c * I i b t w + d * L i b t w"])
      (simp add: lin Jeq Keq scaleR_sum_right sum.distrib scaleR_add_left flip: sum_distrib_left)
qed

subsection \<open>Brownian drivers\<close>

context relative_multi_brownian
begin

lemma component_local_driver: "ito_local_driver M F (X i) (\<lambda>t _. t)"
  by (rule ito_driver.ito_driver_imp_ito_local_driver[OF component_driver])

text \<open>The integral of a matrix integrand against the Brownian components.\<close>

abbreviation brownian_vec_integral_rep where
  "brownian_vec_integral_rep H J \<equiv> ito_vec_integral_rep M F X (\<lambda>_ t _. t) H J"

theorem brownian_vec_integral_exists:
  assumes "ito_vec_integrable M F (\<lambda>_ t _. t) H"
  obtains J where "brownian_vec_integral_rep H J"
  by (rule ito_vec_integral_rep_exists[OF component_local_driver assms]) (rule that)

theorem brownian_vec_integral_unique:
  assumes "brownian_vec_integral_rep H J" "brownian_vec_integral_rep H K"
  shows "AE w in M. \<forall>t\<ge>0. J t w = K t w"
  by (rule ito_vec_integral_rep_unique[OF component_local_driver assms])

end

end
