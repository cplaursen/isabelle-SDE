theory Ito_Flow
  imports
    Ito_Integral.Ito_Brownian_Local_Uniqueness
    Ito_Integral.Ito_Local_Lipschitz_SDE
    Dyadic_Extras
begin

section \<open>The stochastic flow of a Lipschitz SDE\<close>

text \<open>For globally Lipschitz coefficients with linear growth, the solutions started
  from every deterministic initial value fit together into one flow
  @{text "\<Phi> x t \<omega>"}. The flow is continuous in @{text "(x, t)"} for every outcome and
  jointly measurable, and substituting an @{text "F\<^sub>0"}-measurable initial value
  @{term \<xi>} gives the solution started from @{term \<xi>}. The proof combines an
  @{text "L\<^sup>2"} stability estimate in the initial value with Kolmogorov's chaining
  argument along the dyadic initial values.\<close>

subsection \<open>Global Lipschitz coefficients\<close>

definition ito_lipschitz_coeffs ::
  "(real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "ito_lipschitz_coeffs b \<sigma> L K \<longleftrightarrow> 0 \<le> L \<and> 0 \<le> K \<and>
    (\<forall>x. (\<lambda>t. b t x) \<in> borel_measurable borel) \<and> (\<forall>x. (\<lambda>t. \<sigma> t x) \<in> borel_measurable borel) \<and>
    (\<forall>t\<ge>0. \<forall>x y. \<bar>b t x - b t y\<bar> \<le> L * \<bar>x - y\<bar> \<and> \<bar>\<sigma> t x - \<sigma> t y\<bar> \<le> L * \<bar>x - y\<bar>) \<and>
    (\<forall>t\<ge>0. \<forall>x. \<bar>b t x\<bar> \<le> K * (1 + \<bar>x\<bar>) \<and> \<bar>\<sigma> t x\<bar> \<le> K * (1 + \<bar>x\<bar>))"

subsection \<open>Joint measurability of families continuous in the parameters\<close>

lemma jointly_measurable_continuous_xt:
  fixes f :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes meas: "\<And>x t. f x t \<in> borel_measurable M"
    and cont: "\<And>w. continuous_on UNIV (\<lambda>p. f (fst p) (snd p) w)"
  shows "(\<lambda>(x, t, w). f x t w) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M)"
proof -
  let ?r = "\<lambda>(n::nat) (x::real). real_of_int \<lfloor>2 ^ n * x\<rfloor> / 2 ^ n"
  let ?g = "\<lambda>n::nat. \<lambda>(x,t,w). f (?r n x) (?r n t) w"
  have fl: "(\<lambda>x::real. \<lfloor>2 ^ n * x\<rfloor>) \<in> borel \<rightarrow>\<^sub>M count_space UNIV" for n
    by (rule measurable_compose[OF _ measurable_real_floor, of "\<lambda>x. 2 ^ n * x"]) simp
  have gm: "?g n \<in> borel_measurable (borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M M)" for n
  proof -
    let ?h = "\<lambda>(x::real,t::real,w::'a). (\<lfloor>2 ^ n * x\<rfloor>, (\<lfloor>2 ^ n * t\<rfloor>, w))"
    let ?k = "\<lambda>(a::int,(b::int,w::'a)). f (real_of_int a / 2 ^ n) (real_of_int b / 2 ^ n) w"
    have h: "?h \<in> borel \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV \<Otimes>\<^sub>M (count_space UNIV \<Otimes>\<^sub>M M)"
      by (intro measurable_pair_iff[THEN iffD2] conjI measurable_fst measurable_snd measurable_compose[OF _ fl] measurable_compose[OF measurable_snd fl] measurable_compose[OF measurable_snd measurable_snd]) simp_all
    have k: "?k \<in> count_space UNIV \<Otimes>\<^sub>M (count_space UNIV \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M borel"
      by (intro measurable_pair_measure_countable1 countableI_type measurable_pair_measure_countable1) (simp_all add: meas)
    have "?g n = ?k \<circ> ?h" by (auto simp: fun_eq_iff)
    then show ?thesis using measurable_compose[OF h k] by (simp add: comp_def)
  qed
  have lim: "(\<lambda>n. ?g n (x,t,w)) \<longlonglongrightarrow> f x t w" for x t w
  proof -
    have "(\<lambda>n. ?r n x) \<longlonglongrightarrow> x" for x :: real
    proof (rule LIMSEQ_I)
      fix e :: real assume e: "0 < e"
      have mesh: "(\<lambda>n. 1 / (2::real) ^ n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
      from order_tendstoD(2)[OF mesh e] obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> 1 / (2::real) ^ n < e"
        unfolding eventually_sequentially by blast
      show "\<exists>N. \<forall>n\<ge>N. norm (?r n x - x) < e"
      proof (intro exI[of _ N] allI impI)
        fix n assume n: "N \<le> n"
        have p0: "0 < (2::real) ^ n" by simp
        have f1: "real_of_int \<lfloor>2 ^ n * x\<rfloor> \<le> 2 ^ n * x" "2 ^ n * x < real_of_int \<lfloor>2 ^ n * x\<rfloor> + 1"
          using floor_correct[of "2 ^ n * x"] by auto
        have eq: "x - ?r n x = (2 ^ n * x - real_of_int \<lfloor>2 ^ n * x\<rfloor>) / 2 ^ n" by (simp add: field_simps)
        have "0 \<le> x - ?r n x" unfolding eq by (intro divide_nonneg_pos) (use f1(1) p0 in auto)
        moreover have "x - ?r n x < e"
        proof -
          have "x - ?r n x < 1 / 2 ^ n" unfolding eq
            by (rule divide_strict_right_mono[OF _ p0]) (use f1(2) in linarith)
          also have "\<dots> < e" by (rule N[OF n])
          finally show ?thesis .
        qed
        ultimately show "norm (?r n x - x) < e" by simp
      qed
    qed
    note rl = this
    have tp: "(\<lambda>n. (?r n x, ?r n t)) \<longlonglongrightarrow> (x, t)" by (intro tendsto_Pair rl)
    have iC: "isCont (\<lambda>p. f (fst p) (snd p) w) (x, t)"
      using cont[of w] by (simp add: continuous_on_eq_continuous_at)
    show ?thesis using isCont_tendsto_compose[OF iC tp] by simp
  qed
  show ?thesis
    by (rule borel_measurable_LIMSEQ_metric[of ?g]) (use gm lim in \<open>auto simp: case_prod_unfold\<close>)
qed

subsection \<open>A Gronwall inequality for monotone moments\<close>

lemma gronwall_monotone_set:
  fixes m :: "real \<Rightarrow> real"
  assumes T: "0 \<le> T" and a: "0 \<le> a" and c: "0 \<le> c"
    and int: "set_integrable lborel {0..T} m"
    and nn: "\<And>s. 0 \<le> m s"
    and bound: "\<And>u. u \<in> {0..T} \<Longrightarrow> m u \<le> c + a * (LINT s:{0<..u}|lborel. m s)"
    and t: "t \<in> {0..T}"
  shows "m t \<le> c * exp (a * t)"
proof -
  let ?G = "\<lambda>u. LINT s:{0<..u}|lborel. m s"
  let ?g = "\<lambda>u. c + a * ?G u"
  have mi: "set_integrable lborel {0..u} m" if "u \<in> {0..T}" for u
    by (rule set_integrable_subset[OF int]) (use that in auto)
  have mi': "set_integrable lborel {0<..u} m" if "u \<in> {0..T}" for u
    by (rule set_integrable_subset[OF int]) (use that in auto)
  have Geq: "?G u = integral {0..u} m" if "u \<in> {0..T}" for u
  proof -
    have mm: "set_borel_measurable lborel {0..u} m" "set_borel_measurable lborel {0<..u} m"
      using mi[OF that] mi'[OF that] by (simp_all add: set_integrable_def integrable_iff_bounded set_borel_measurable_def)
    have "AE x in lborel. (x \<in> {0..u}) = (x \<in> {0<..u})" by (rule AE_I[of _ _ "{0}"]) auto
    then have "?G u = (LINT s:{0..u}|lborel. m s)" by (rule set_integral_cong_set[OF mm(1) mm(2)])
    also have "\<dots> = integral {0..u} m" by (rule set_borel_integral_eq_integral(2)[OF mi[OF that]])
    finally show ?thesis .
  qed
  have hk: "m integrable_on {0..T}" by (rule set_borel_integral_eq_integral(1)[OF int])
  have Gc: "continuous_on {0..T} ?G"
    by (subst continuous_on_cong[OF refl, of _ _ "\<lambda>u. integral {0..u} m"]) (use Geq indefinite_integral_continuous_1[OF hk] in auto)
  have gc: "continuous_on {0..T} ?g" by (intro continuous_intros Gc)
  have G0: "0 \<le> ?G u" for u unfolding set_lebesgue_integral_def by (rule Bochner_Integration.integral_nonneg) (simp add: nn indicator_def)
  have g0: "0 \<le> ?g u" for u using G0 a c by simp
  have mg: "m s \<le> ?g s" if "s \<in> {0..T}" for s using bound[OF that] .
  have gi: "set_integrable lborel {0<..s} ?g" if s: "s \<in> {0..T}" for s
  proof -
    have f: "continuous_on {0..s} ?g" by (rule continuous_on_subset[OF gc]) (use s in auto)
    show ?thesis by (rule set_integrable_subset[OF borel_integrable_atLeastAtMost'[OF f]]) auto
  qed
  have gt: "?g t \<le> c * exp (a * t)"
  proof (rule ito_prefix_gronwall[where h="\<lambda>s. a * ?g s", OF T a gc _ _ _ t])
    show "\<And>s. s \<in> {0..T} \<Longrightarrow> \<bar>a * ?g s\<bar> \<le> a * ?g s" using a g0 by simp
    show "\<And>s. s \<in> {0..T} \<Longrightarrow> set_integrable lborel {0<..s} (\<lambda>s. a * ?g s)" using gi by simp
    fix s assume s: "s \<in> {0..T}"
    have "?G s \<le> (LINT u:{0<..s}|lborel. ?g u)"
      by (rule set_integral_mono[OF mi'[OF s] gi[OF s]]) (use mg s in auto)
    then have "?g s \<le> c + a * (LINT u:{0<..s}|lborel. ?g u)" using a by (simp add: mult_left_mono)
    also have "\<dots> \<le> c + \<bar>LINT u:{0<..s}|lborel. a * ?g u\<bar>" by (simp add: set_integral_mult_right)
    finally show "?g s \<le> c + \<bar>LINT u:{0<..s}|lborel. a * ?g u\<bar>" .
  qed
  show ?thesis using mg[OF t] gt by linarith
qed

subsection \<open>Extending a dyadic family of paths\<close>

definition dyadic_floor :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "dyadic_floor k x = real_of_int \<lfloor>2 ^ k * x\<rfloor> / 2 ^ k"

lemma dyadic_floor_le: "dyadic_floor k x \<le> x"
  unfolding dyadic_floor_def by (rule floor_pow2_leq)

lemma dyadic_floor_err: "x - dyadic_floor k x \<le> (1/2) ^ k"
proof -
  have "2 ^ k * x < real_of_int \<lfloor>2 ^ k * x\<rfloor> + 1" by linarith
  then have "x < (real_of_int \<lfloor>2 ^ k * x\<rfloor> + 1) / 2 ^ k" by (simp add: field_simps)
  then show ?thesis unfolding dyadic_floor_def by (simp add: add_divide_distrib power_one_over)
qed

lemma dyadic_floor_abs_err: "\<bar>dyadic_floor k x - x\<bar> \<le> (1/2) ^ k"
  using dyadic_floor_le[of k x] dyadic_floor_err[of x k] by simp

lemma dyadic_floor_lim: "(\<lambda>k. dyadic_floor k x) \<longlonglongrightarrow> x"
  unfolding dyadic_floor_def by (rule floor_pow2_lim)

lemma dyadic_floor_mem:
  assumes "lo \<le> x - 1" "x \<le> hi"
  shows "dyadic_floor k x \<in> dyadic_interval lo hi"
proof -
  have "(1/2::real) ^ k \<le> 1" by (simp add: power_le_one)
  then have "lo \<le> dyadic_floor k x" using assms dyadic_floor_err[of x k] by linarith
  then show ?thesis using dyadic_floor_le[of k x] assms unfolding dyadic_floor_def
    by (intro dyadic_intervalI) simp_all
qed

lemma tendsto_abs_powr:
  fixes f :: "'b \<Rightarrow> real"
  assumes "(f \<longlongrightarrow> l) G" "0 < \<gamma>"
  shows "((\<lambda>x. \<bar>f x\<bar> powr \<gamma>) \<longlongrightarrow> \<bar>l\<bar> powr \<gamma>) G"
proof (cases "l = 0")
  case True
  have "((\<lambda>x. \<bar>f x\<bar>) \<longlongrightarrow> 0) G" using tendsto_rabs[OF assms(1)] True by simp
  then have "((\<lambda>x. \<bar>f x\<bar> powr \<gamma>) \<longlongrightarrow> 0) G"
    by (rule tendsto_zero_powrI[OF _ tendsto_const _ assms(2)]) simp
  then show ?thesis using True by simp
next
  case False
  then show ?thesis by (intro tendsto_powr tendsto_rabs assms tendsto_const) simp
qed

lemma dyadic_path_extension:
  fixes Y :: "real \<Rightarrow> real \<Rightarrow> real" and \<gamma> :: real
  assumes cont: "\<And>q. continuous_on {0..} (Y q)"
    and hol: "\<And>n::nat. \<exists>B. \<forall>x\<in>dyadic_interval (- real n) (real n). \<forall>y\<in>dyadic_interval (- real n) (real n).
       \<forall>t\<in>{0..real n}. \<bar>Y x t - Y y t\<bar> \<le> B * \<bar>x - y\<bar> powr \<gamma>"
    and \<gamma>: "0 < \<gamma>" "\<gamma> \<le> 1"
  shows "\<And>x t. 0 \<le> t \<Longrightarrow> (\<lambda>k. Y (dyadic_floor k x) t) \<longlonglongrightarrow> Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t)"
    and "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t))"
proof -
  define \<Phi> where "\<Phi> x t = Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t)" for x t
  let ?D = "\<lambda>n::nat. dyadic_interval (- real n) (real n)"
  obtain B where B: "\<And>n x y t. x \<in> ?D n \<Longrightarrow> y \<in> ?D n \<Longrightarrow> t \<in> {0..real n} \<Longrightarrow>
      \<bar>Y x t - Y y t\<bar> \<le> B n * \<bar>x - y\<bar> powr \<gamma>"
    and B0: "\<And>n. 0 \<le> B n"
  proof -
    from hol obtain B where B: "\<And>n. \<forall>x\<in>?D n. \<forall>y\<in>?D n. \<forall>t\<in>{0..real n}. \<bar>Y x t - Y y t\<bar> \<le> B n * \<bar>x - y\<bar> powr \<gamma>"
      by metis
    show thesis
    proof (rule that[of "\<lambda>n. max (B n) 0"])
      fix n x y t assume "x \<in> ?D n" "y \<in> ?D n" "t \<in> {0..real n}"
      then have "\<bar>Y x t - Y y t\<bar> \<le> B n * \<bar>x - y\<bar> powr \<gamma>" using B by blast
      also have "\<dots> \<le> max (B n) 0 * \<bar>x - y\<bar> powr \<gamma>" by (intro mult_right_mono) auto
      finally show "\<bar>Y x t - Y y t\<bar> \<le> max (B n) 0 * \<bar>x - y\<bar> powr \<gamma>" .
    qed simp
  qed
  have mem: "dyadic_floor k x \<in> ?D n" if "\<bar>x\<bar> + 1 \<le> real n" for k x n
    by (rule dyadic_floor_mem) (use that in auto)
  have conv: "(\<lambda>k. Y (dyadic_floor k x) t) \<longlonglongrightarrow> \<Phi> x t" if t: "0 \<le> t" for x t
  proof -
    obtain n :: nat where n: "max (\<bar>x\<bar> + 1) t \<le> real n" using real_arch_simple by blast
    have "\<gamma>-holder_on (?D n) (\<lambda>q. Y q t)"
    proof (rule holder_onI)
      show "\<gamma> \<in> {0<..1}" using \<gamma> by simp
      show "\<exists>C\<ge>0. \<forall>r\<in>?D n. \<forall>s\<in>?D n. dist (Y r t) (Y s t) \<le> C * dist r s powr \<gamma>"
        using B[of _ n _ t] B0[of n] t n by (intro exI[of _ "B n"]) (auto simp: dist_real_def)
    qed
    then have cc: "Cauchy_continuous_on (?D n) (\<lambda>q. Y q t)"
      by (intro uniformly_continuous_imp_Cauchy_continuous holder_uniform_continuous)
    have "Cauchy (\<lambda>k. dyadic_floor k x)" by (rule LIMSEQ_imp_Cauchy[OF dyadic_floor_lim])
    moreover have "range (\<lambda>k. dyadic_floor k x) \<subseteq> ?D n" using mem n by auto
    ultimately have "Cauchy ((\<lambda>q. Y q t) \<circ> (\<lambda>k. dyadic_floor k x))"
      using cc unfolding Cauchy_continuous_on_def by blast
    then have "convergent (\<lambda>k. Y (dyadic_floor k x) t)" by (simp add: o_def Cauchy_convergent_iff)
    then obtain l where l: "(\<lambda>k. Y (dyadic_floor k x) t) \<longlonglongrightarrow> l" unfolding convergent_def by blast
    then show ?thesis unfolding \<Phi>_def using tendsto_Lim[OF sequentially_bot l] by simp
  qed
  then show "\<And>x t. 0 \<le> t \<Longrightarrow> (\<lambda>k. Y (dyadic_floor k x) t) \<longlonglongrightarrow> Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t)"
    unfolding \<Phi>_def .
  have H2: "\<bar>Y q t - \<Phi> x t\<bar> \<le> B n * \<bar>q - x\<bar> powr \<gamma>"
    if q: "q \<in> ?D n" and x: "\<bar>x\<bar> + 1 \<le> real n" and t: "t \<in> {0..real n}" for q x t n
  proof (rule tendsto_le[OF sequentially_bot])
    show "(\<lambda>k. \<bar>Y q t - Y (dyadic_floor k x) t\<bar>) \<longlonglongrightarrow> \<bar>Y q t - \<Phi> x t\<bar>"
      using t by (intro tendsto_rabs tendsto_diff tendsto_const conv) simp
    show "(\<lambda>k. B n * \<bar>q - dyadic_floor k x\<bar> powr \<gamma>) \<longlonglongrightarrow> B n * \<bar>q - x\<bar> powr \<gamma>"
      by (intro tendsto_mult tendsto_const tendsto_abs_powr tendsto_diff dyadic_floor_lim \<gamma>(1))
    show "\<forall>\<^sub>F k in sequentially. \<bar>Y q t - Y (dyadic_floor k x) t\<bar> \<le> B n * \<bar>q - dyadic_floor k x\<bar> powr \<gamma>"
      using B[OF q mem[OF x] t] by simp
  qed
  have H1: "\<bar>\<Phi> y t - \<Phi> x t\<bar> \<le> B n * \<bar>y - x\<bar> powr \<gamma>"
    if y: "\<bar>y\<bar> + 1 \<le> real n" and x: "\<bar>x\<bar> + 1 \<le> real n" and t: "t \<in> {0..real n}" for x y t n
  proof (rule tendsto_le[OF sequentially_bot])
    show "(\<lambda>k. \<bar>Y (dyadic_floor k y) t - \<Phi> x t\<bar>) \<longlonglongrightarrow> \<bar>\<Phi> y t - \<Phi> x t\<bar>"
      using t by (intro tendsto_rabs tendsto_diff tendsto_const conv) simp
    show "(\<lambda>k. B n * \<bar>dyadic_floor k y - x\<bar> powr \<gamma>) \<longlonglongrightarrow> B n * \<bar>y - x\<bar> powr \<gamma>"
      by (intro tendsto_mult tendsto_const tendsto_abs_powr tendsto_diff dyadic_floor_lim \<gamma>(1))
    show "\<forall>\<^sub>F k in sequentially. \<bar>Y (dyadic_floor k y) t - \<Phi> x t\<bar> \<le> B n * \<bar>dyadic_floor k y - x\<bar> powr \<gamma>"
      using H2[OF mem[OF y] x t] by simp
  qed
  show "continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). Lim sequentially (\<lambda>k. Y (dyadic_floor k x) t))"
    unfolding \<Phi>_def[symmetric] continuous_on_iff
  proof (intro ballI allI impI)
    fix p :: "real \<times> real" and e assume p: "p \<in> UNIV \<times> {0::real..}" and e: "0 < (e::real)"
    obtain x0 t0 where p0: "p = (x0, t0)" and t0: "0 \<le> t0" using p by auto
    obtain n :: nat where n: "max (\<bar>x0\<bar> + 2) (t0 + 1) \<le> real n" using real_arch_simple by blast
    have lim0: "(\<lambda>k. B n * \<bar>dyadic_floor k x0 - x0\<bar> powr \<gamma>) \<longlonglongrightarrow> B n * \<bar>x0 - x0\<bar> powr \<gamma>"
      by (intro tendsto_mult tendsto_const tendsto_abs_powr tendsto_diff dyadic_floor_lim \<gamma>(1))
    then have "\<forall>\<^sub>F k in sequentially. B n * \<bar>dyadic_floor k x0 - x0\<bar> powr \<gamma> < e / 4"
      using e by (intro order_tendstoD(2)) auto
    then obtain k where k: "B n * \<bar>dyadic_floor k x0 - x0\<bar> powr \<gamma> < e / 4"
      using eventually_sequentially by auto
    define q where "q = dyadic_floor k x0"
    have x0n: "\<bar>x0\<bar> + 1 \<le> real n" using n by simp
    have qD: "q \<in> ?D n" unfolding q_def by (rule mem[OF x0n])
    obtain d1 where d1: "0 < d1" "\<And>t. t \<in> {0..} \<Longrightarrow> dist t t0 < d1 \<Longrightarrow> dist (Y q t) (Y q t0) < e / 4"
      using cont[of q] t0 e unfolding continuous_on_iff by (metis atLeast_iff divide_pos_pos zero_less_numeral)
    have "((\<lambda>x. B n * \<bar>x - x0\<bar> powr \<gamma>) \<longlongrightarrow> B n * \<bar>x0 - x0\<bar> powr \<gamma>) (at x0)"
      by (intro tendsto_mult tendsto_const tendsto_abs_powr tendsto_diff tendsto_ident_at \<gamma>(1))
    then have "\<forall>\<^sub>F x in at x0. B n * \<bar>x - x0\<bar> powr \<gamma> < e / 4"
      using e by (intro order_tendstoD(2)) auto
    then obtain d2 where d2: "0 < d2" "\<And>x. x \<noteq> x0 \<Longrightarrow> dist x x0 < d2 \<Longrightarrow> B n * \<bar>x - x0\<bar> powr \<gamma> < e / 4"
      unfolding eventually_at by blast
    show "\<exists>d>0. \<forall>p'\<in>UNIV \<times> {0..}. dist p' p < d \<longrightarrow> dist ((\<lambda>(x, t). \<Phi> x t) p') ((\<lambda>(x, t). \<Phi> x t) p) < e"
    proof (intro exI[of _ "min 1 (min d1 d2)"] conjI ballI impI)
      show "0 < min 1 (min d1 d2)" using d1 d2 by simp
      fix p' :: "real \<times> real" assume p': "p' \<in> UNIV \<times> {0::real..}" and dp: "dist p' p < min 1 (min d1 d2)"
      obtain x t where p1: "p' = (x, t)" and t: "0 \<le> t" using p' by auto
      have dx: "dist x x0 < min 1 (min d1 d2)" and dt: "dist t t0 < min 1 (min d1 d2)"
        using dp dist_fst_le[of p' p] dist_snd_le[of p' p] unfolding p0 p1 by auto
      have xn: "\<bar>x\<bar> + 1 \<le> real n" using dx n by (auto simp: dist_real_def)
      have tn: "t \<in> {0..real n}" "t0 \<in> {0..real n}" using dt n t t0 by (auto simp: dist_real_def)
      have a: "B n * \<bar>x - x0\<bar> powr \<gamma> < e / 4"
        using d2(2)[of x] dx e by (cases "x = x0") auto
      have b: "\<bar>\<Phi> x t - \<Phi> x0 t\<bar> \<le> B n * \<bar>x - x0\<bar> powr \<gamma>" by (rule H1[OF xn x0n tn(1)])
      have c: "\<bar>Y q t - \<Phi> x0 t\<bar> \<le> B n * \<bar>q - x0\<bar> powr \<gamma>" by (rule H2[OF qD x0n tn(1)])
      have c': "\<bar>Y q t0 - \<Phi> x0 t0\<bar> \<le> B n * \<bar>q - x0\<bar> powr \<gamma>" by (rule H2[OF qD x0n tn(2)])
      have dq: "\<bar>Y q t - Y q t0\<bar> < e / 4" using d1(2)[of t] dt t by (simp add: dist_real_def)
      have kq: "B n * \<bar>q - x0\<bar> powr \<gamma> < e / 4" using k unfolding q_def .
      have "\<bar>\<Phi> x t - \<Phi> x0 t0\<bar> < e" using a b c c' dq kq by linarith
      then show "dist ((\<lambda>(x, t). \<Phi> x t) p') ((\<lambda>(x, t). \<Phi> x t) p) < e"
        unfolding p0 p1 by (simp add: dist_real_def)
    qed
  qed
qed

subsection \<open>Pasting on an F 0 event\<close>

text \<open>Multiplying an integrand by the indicator of an event of F 0 multiplies its
  stochastic integral by the same indicator; proved on elementary integrands and passed
  to the limit.\<close>

lemma (in ito_horizon) ito_grid_F0_mult_aux:
  assumes E: "E \<in> sets (F 0)" and a: "0 \<le> a" and part: "ito_partition a U bs"
  shows "ito_past_measurable F a bs C \<Longrightarrow> ito_past_measurable F a bs (\<lambda>b w. indicator E w * C b w)"
    "ito_finite_energy M A a bs C \<Longrightarrow> ito_finite_energy M A a bs (\<lambda>b w. indicator E w * C b w)"
    "ito_step a bs (\<lambda>b w. indicator E w * C b w) t w = indicator E w * ito_step a bs C t w"
    "ito_grid_sum X a bs (\<lambda>b w. indicator E w * C b w) t w = indicator E w * ito_grid_sum X a bs C t w"
proof -
  have EM: "E \<in> sets M" using E subalgebra_F[of 0] unfolding subalgebra_def by blast
  show "ito_past_measurable F a bs C \<Longrightarrow> ito_past_measurable F a bs (\<lambda>b w. indicator E w * C b w)"
    using a part
  proof (induction bs arbitrary: a)
    case (Cons b bs)
    have "indicator E \<in> borel_measurable (F a)"
      by (rule measurable_F_mono[OF Cons.prems(2) borel_measurable_indicator[OF E]])
    moreover have "C b \<in> borel_measurable (F a)" using Cons.prems(1) by simp
    ultimately have "(\<lambda>w. indicator E w * C b w) \<in> borel_measurable (F a)" by measurable
    moreover have "ito_past_measurable F b bs (\<lambda>b w. indicator E w * C b w)"
      by (rule Cons.IH) (use Cons.prems in \<open>auto intro: less_imp_le order_trans\<close>)
    ultimately show ?case by simp
  qed simp
  show "ito_finite_energy M A a bs C \<Longrightarrow> ito_finite_energy M A a bs (\<lambda>b w. indicator E w * C b w)"
  proof (induction bs arbitrary: a)
    case (Cons b bs)
    have "(\<lambda>w. (indicator E w * C b w)^2 * (A b w - A a w)) = (\<lambda>w. indicator E w * ((C b w)^2 * (A b w - A a w)))"
      by (auto simp: indicator_def)
    moreover have "integrable M (\<lambda>w. indicator E w * ((C b w)^2 * (A b w - A a w)))"
    proof -
      have i: "integrable M (\<lambda>w. (C b w)^2 * (A b w - A a w))" using Cons.prems by simp
      show ?thesis using integrable_mult_indicator[OF EM i] by simp
    qed
    ultimately show ?case using Cons.IH[of b] Cons.prems by simp
  qed simp
  show "ito_step a bs (\<lambda>b w. indicator E w * C b w) t w = indicator E w * ito_step a bs C t w"
    by (induction bs arbitrary: a) (simp_all add: algebra_simps)
  show "ito_grid_sum X a bs (\<lambda>b w. indicator E w * C b w) t w = indicator E w * ito_grid_sum X a bs C t w"
    by (induction bs arbitrary: a) (simp_all add: algebra_simps)
qed

lemma (in ito_horizon) ito_energy_grid_F0_mult:
  assumes "ito_energy_grid bs C" and "E \<in> sets (F 0)"
  shows "ito_energy_grid bs (\<lambda>b w. indicator E w * C b w)"
proof -
  from assms(1) have p: "ito_partition 0 T bs" unfolding ito_energy_grid_def by blast
  show ?thesis
    using assms ito_grid_F0_mult_aux(1,2)[OF assms(2) order_refl p] unfolding ito_energy_grid_def by blast
qed

lemma (in ito_horizon) F0_indicator_energy_measurable:
  assumes E: "E \<in> sets (F 0)"
  shows "(\<lambda>z. indicator E (snd z) :: real) \<in> borel_measurable bracket_energy"
proof -
  let ?bs = "if T = 0 then [] else [T]"
  let ?C = "\<lambda>(_::real) w. indicator E w :: real"
  have part: "ito_partition 0 T ?bs" using horizon_nonnegative by auto
  have past: "ito_past_measurable F 0 ?bs ?C" using E by auto
  have "(\<lambda>(t,w). ito_step 0 ?bs ?C t w) \<in> borel_measurable bracket_energy"
    by (rule measurable_ito_step_bracket_energy[OF order_refl part past])
  moreover have "ito_step 0 ?bs ?C t w = indicator E w" if "(t, w) \<in> energy_carrier" for t w
    using that by (auto split: if_splits)
  ultimately show ?thesis
    by (subst measurable_cong[where g="\<lambda>(t,w). ito_step 0 ?bs ?C t w"]) (auto simp: space_bracket_energy)
qed

lemma (in ito_horizon) ito_terminal_integral_F0_mult:
  assumes H: "H \<in> ito_L2_space bracket_energy" and E: "E \<in> sets (F 0)"
    and Y: "Y \<in> ito_terminal_integral (ito_L2_class bracket_energy H)"
  shows "(\<lambda>w. indicator E w * Y w) \<in>
    ito_terminal_integral (ito_L2_class bracket_energy (\<lambda>z. indicator E (snd z) * H z))"
proof -
  have EM: "E \<in> sets M" using E subalgebra_F[of 0] unfolding subalgebra_def by blast
  obtain bs C where Y2: "Y \<in> ito_L2_space M" and g: "\<And>n. ito_energy_grid (bs n) (C n)"
    and h: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H) \<longlonglongrightarrow> 0"
    and y: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y) \<longlonglongrightarrow> 0"
    using Y unfolding ito_terminal_integral_rep[OF H] ito_terminal_approx_def by blast
  let ?e = "indicator E :: 'a \<Rightarrow> real"
  let ?C = "\<lambda>n b w. ?e w * C n b w"
  have cE: "(\<lambda>z. indicator E (snd z) :: real) \<in> borel_measurable bracket_energy"
    by (rule F0_indicator_energy_measurable[OF E])
  have cM: "?e \<in> borel_measurable M" using EM by measurable
  have H': "(\<lambda>z. indicator E (snd z) * H z) \<in> ito_L2_space bracket_energy"
    by (rule ito_L2_bounded_mult[OF cE zero_le_one _ H]) (auto simp: indicator_def)
  have Y': "(\<lambda>w. ?e w * Y w) \<in> ito_L2_space M"
    by (rule ito_L2_bounded_mult[OF cM zero_le_one _ Y2]) (auto simp: indicator_def)
  have g': "\<And>n. ito_energy_grid (bs n) (?C n)" by (rule ito_energy_grid_F0_mult[OF g E])
  have ptn: "\<And>n. ito_partition 0 T (bs n)" using g unfolding ito_energy_grid_def by blast
  have inp: "ito_grid_input (bs n) (?C n) = (\<lambda>z. indicator E (snd z) * ito_grid_input (bs n) (C n) z)" for n
    using ito_grid_F0_mult_aux(3)[OF E order_refl ptn[of n]] by (auto simp: fun_eq_iff case_prod_unfold)
  have sm: "ito_grid_sum X 0 (bs n) (?C n) T = (\<lambda>w. ?e w * ito_grid_sum X 0 (bs n) (C n) T w)" for n
    using ito_grid_F0_mult_aux(4)[OF E order_refl ptn[of n]] by (auto simp: fun_eq_iff)
  have u: "ito_grid_input (bs n) (C n) \<in> ito_L2_space bracket_energy" for n
    by (rule ito_energy_grid_L2(1)[OF g])
  have v: "ito_grid_sum X 0 (bs n) (C n) T \<in> ito_L2_space M" for n
    by (rule ito_energy_grid_L2(2)[OF g])
  have i: "(\<lambda>n. ito_L2_dist bracket_energy (ito_grid_input (bs n) (?C n)) (\<lambda>z. indicator E (snd z) * H z)) \<longlonglongrightarrow> 0"
    unfolding inp
  proof (rule tendsto_sandwich[OF _ _ tendsto_const h])
    show "\<forall>\<^sub>F n in sequentially. (0::real) \<le> ito_L2_dist bracket_energy (\<lambda>z. indicator E (snd z) * ito_grid_input (bs n) (C n) z) (\<lambda>z. indicator E (snd z) * H z)"
      by simp
    show "\<forall>\<^sub>F n in sequentially. ito_L2_dist bracket_energy (\<lambda>z. indicator E (snd z) * ito_grid_input (bs n) (C n) z) (\<lambda>z. indicator E (snd z) * H z)
        \<le> ito_L2_dist bracket_energy (ito_grid_input (bs n) (C n)) H"
      by (rule eventuallyI, rule order_trans[OF ito_L2_dist_bounded_mult_le[OF cE zero_le_one _ u H]])
        (auto simp: indicator_def)
  qed
  have o: "(\<lambda>n. ito_L2_dist M (ito_grid_sum X 0 (bs n) (?C n) T) (\<lambda>w. ?e w * Y w)) \<longlonglongrightarrow> 0"
    unfolding sm
  proof (rule tendsto_sandwich[OF _ _ tendsto_const y])
    show "\<forall>\<^sub>F n in sequentially. (0::real) \<le> ito_L2_dist M (\<lambda>w. ?e w * ito_grid_sum X 0 (bs n) (C n) T w) (\<lambda>w. ?e w * Y w)"
      by simp
    show "\<forall>\<^sub>F n in sequentially. ito_L2_dist M (\<lambda>w. ?e w * ito_grid_sum X 0 (bs n) (C n) T w) (\<lambda>w. ?e w * Y w)
        \<le> ito_L2_dist M (ito_grid_sum X 0 (bs n) (C n) T) Y"
      by (rule eventuallyI, rule order_trans[OF ito_L2_dist_bounded_mult_le[OF cM zero_le_one _ v Y2]])
        (auto simp: indicator_def)
  qed
  have "ito_terminal_approx (\<lambda>z. indicator E (snd z) * H z) (\<lambda>w. ?e w * Y w)"
    unfolding ito_terminal_approx_def
    by (intro conjI exI[of _ bs] exI[of _ ?C] allI g' i o Y')
  then show ?thesis by (simp add: ito_terminal_integral_rep[OF H'])
qed

context relative_brownian_motion
begin

lemma ito_lipschitz_coeffs_picard:
  assumes "ito_lipschitz_coeffs b \<sigma> L K" "0 \<le> T"
    and "\<xi> \<in> borel_measurable (F 0)" "\<xi> \<in> ito_L2_space M"
  shows "brownian_picard W F T \<xi> b \<sigma> L K"
  using assms(1,3,4) unfolding ito_lipschitz_coeffs_def
  by (intro brownian_picard_on_nonnegative[OF assms(2)]) auto

subsection \<open>Stability in the initial value\<close>

text \<open>The squared sup-distance of two solutions on @{text "[0, T]"} is bounded by a
  constant, depending only on the coefficients and @{term T}, times the mean squared
  distance of the initial values.\<close>

lemma ito_flow_L2_stability:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K" and T: "0 \<le> T"
  obtains C where "0 \<le> C"
    "\<And>\<xi> \<eta> Y Z. \<xi> \<in> borel_measurable (F 0) \<Longrightarrow> \<xi> \<in> ito_L2_space M \<Longrightarrow>
      \<eta> \<in> borel_measurable (F 0) \<Longrightarrow> \<eta> \<in> ito_L2_space M \<Longrightarrow>
      ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y \<Longrightarrow>
      ito_strong_solution_on M F X (\<lambda>t _. t) T \<eta> b \<sigma> Z \<Longrightarrow>
      ito_S2_moment M T (\<lambda>t w. Y t w - Z t w) \<le> C * (\<integral>w. (\<xi> w - \<eta> w)\<^sup>2 \<partial>M)"
proof -
  let ?a = "4 * L^2 * (T + 4)"
  have a0: "0 \<le> ?a" using T by simp
  show thesis
  proof (rule that[of "2 * exp (?a * T)"])
    show "0 \<le> 2 * exp (?a * T)" by simp
  next
    fix \<xi> \<eta> Y Z
    assume \<xi>m: "\<xi> \<in> borel_measurable (F 0)" and \<xi>L: "\<xi> \<in> ito_L2_space M"
      and \<eta>m: "\<eta> \<in> borel_measurable (F 0)" and \<eta>L: "\<eta> \<in> ito_L2_space M"
      and Y: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
      and Z: "ito_strong_solution_on M F X (\<lambda>t _. t) T \<eta> b \<sigma> Z"
    interpret p1: brownian_picard W F T \<xi> b \<sigma> L K by (rule ito_lipschitz_coeffs_picard[OF coeffs T \<xi>m \<xi>L])
    interpret p2: brownian_picard W F T \<eta> b \<sigma> L K by (rule ito_lipschitz_coeffs_picard[OF coeffs T \<eta>m \<eta>L])
    have Y2: "Y \<in> filtered_probability_space.ito_S2_space M F T" by (rule p1.brownian_strong_solution_on_imp_S2[OF Y])
    have Z2: "Z \<in> filtered_probability_space.ito_S2_space M F T" by (rule p2.brownian_strong_solution_on_imp_S2[OF Z])
    obtain U where U: "p1.brownian_picard_rep Y U" by (rule p1.brownian_picard_rep_exists[OF Y2]) blast
    obtain V where V: "p2.brownian_picard_rep Z V" by (rule p2.brownian_picard_rep_exists[OF Z2]) blast
    have UY: "AE w in M. \<forall>t\<in>{0..T}. U t w = Y t w"
    proof -
      obtain P J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P J"
        and Ueq: "AE w in M. \<forall>t\<in>{0..T}. U t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J t w"
        by (rule p1.brownian_picard_rep_equation[OF Y2 U]) blast
      obtain Q I where I: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y Q I"
        and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + I t w"
        using Y unfolding ito_strong_solution_on_def by blast
      show ?thesis by (rule p1.brownian_picard_rep_compare[OF J I _ Ueq Yeq]) simp
    qed
    have VZ: "AE w in M. \<forall>t\<in>{0..T}. V t w = Z t w"
    proof -
      obtain P J where J: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z P J"
        and Veq: "AE w in M. \<forall>t\<in>{0..T}. V t w = \<eta> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + J t w"
        by (rule p2.brownian_picard_rep_equation[OF Z2 V]) blast
      obtain Q I where I: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z Q I"
        and Zeq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<eta> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + I t w"
        using Z unfolding ito_strong_solution_on_def by blast
      show ?thesis by (rule p2.brownian_picard_rep_compare[OF J I _ Veq Zeq]) simp
    qed
    let ?V = "\<lambda>t w. \<xi> w + (V t w - \<eta> w)"
    have V': "p1.brownian_picard_rep Z ?V"
    proof -
      obtain B P J where "predictable_process M F 0 B" "AE w in M. \<forall>t\<in>{0..T}. B t w = b t (Z t w)"
        "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z P J"
        and Veq: "V = (\<lambda>t w. \<eta> w + ito_drift_prefix T B t w + J t w)"
        using V unfolding p2.brownian_picard_rep_def by blast
      then show ?thesis unfolding p1.brownian_picard_rep_def Veq by (intro exI[of _ B] exI[of _ P] exI[of _ J]) (auto simp: fun_eq_iff)
    qed
    let ?G = "\<lambda>t w. Y t w - Z t w"
    let ?R = "\<lambda>t w. U t w - ?V t w"
    let ?m = "\<lambda>s. ito_S2_moment M s ?G"
    let ?E = "\<integral>w. (\<xi> w - \<eta> w)\<^sup>2 \<partial>M"
    have g2: "?G \<in> filtered_probability_space.ito_S2_space M F T" by (rule ito_S2_diff[OF T Y2 Z2])
    have U2: "U \<in> filtered_probability_space.ito_S2_space M F T" by (rule p1.brownian_picard_rep_S2[OF Y2 U])
    have V2: "?V \<in> filtered_probability_space.ito_S2_space M F T" by (rule p1.brownian_picard_rep_S2[OF Z2 V'])
    have R2: "?R \<in> filtered_probability_space.ito_S2_space M F T" by (rule ito_S2_diff[OF T U2 V2])
    have Ei: "integrable M (\<lambda>w. (\<xi> w - \<eta> w)\<^sup>2)"
      using spaceN_diff[OF \<xi>L \<eta>L] by (simp add: ito_L2_space_iff minus_fun_def)
    have E0: "0 \<le> ?E" by simp
    have bound: "?m u \<le> 2 * ?E + ?a * (LINT s:{0<..u}|lborel. ?m s)" if u: "u \<in> {0..T}" for u
    proof -
      have u0: "0 \<le> u" using u by simp
      have Gu: "?G \<in> filtered_probability_space.ito_S2_space M F u" by (rule ito_S2_space_prefix[OF u g2])
      have Ru: "?R \<in> filtered_probability_space.ito_S2_space M F u" by (rule ito_S2_space_prefix[OF u R2])
      have pw: "AE w in M. (ito_S2_sup u ?G w)^2 \<le> 2 * (ito_S2_sup u ?R w)^2 + 2 * (\<xi> w - \<eta> w)^2"
        using UY VZ ito_S2_spaceD(2)[OF Ru]
      proof eventually_elim
        fix w assume uy: "\<forall>t\<in>{0..T}. U t w = Y t w" and vz: "\<forall>t\<in>{0..T}. V t w = Z t w"
          and c: "continuous_on {0..u} (\<lambda>t. ?R t w)"
        have "ito_S2_sup u ?G w \<le> ito_S2_sup u ?R w + \<bar>\<xi> w - \<eta> w\<bar>"
        proof (rule ito_S2_sup_le[OF u0 add_nonneg_nonneg[OF ito_S2_sup_nonneg abs_ge_zero]])
          fix t assume t: "t \<in> {0..u}"
          then have tT: "t \<in> {0..T}" using u by auto
          have "?G t w = ?R t w + (\<xi> w - \<eta> w)" using uy vz tT by simp
          then have "\<bar>?G t w\<bar> \<le> \<bar>?R t w\<bar> + \<bar>\<xi> w - \<eta> w\<bar>" by simp
          also have "\<dots> \<le> ito_S2_sup u ?R w + \<bar>\<xi> w - \<eta> w\<bar>"
            using ito_S2_value_le[where Y="?R" and w=w, OF u0 c t] by simp
          finally show "\<bar>?G t w\<bar> \<le> ito_S2_sup u ?R w + \<bar>\<xi> w - \<eta> w\<bar>" .
        qed
        then have "(ito_S2_sup u ?G w)^2 \<le> (ito_S2_sup u ?R w + \<bar>\<xi> w - \<eta> w\<bar>)^2" by (rule power_mono[OF _ ito_S2_sup_nonneg])
        also have "\<dots> \<le> 2 * (ito_S2_sup u ?R w)^2 + 2 * (\<xi> w - \<eta> w)^2"
          using zero_le_power2[of "ito_S2_sup u ?R w - \<bar>\<xi> w - \<eta> w\<bar>"] by (simp add: power2_eq_square algebra_simps; linarith)
        finally show "(ito_S2_sup u ?G w)^2 \<le> 2 * (ito_S2_sup u ?R w)^2 + 2 * (\<xi> w - \<eta> w)^2" .
      qed
      have iG: "integrable M (\<lambda>w. (ito_S2_sup u ?G w)^2)" and iR: "integrable M (\<lambda>w. (ito_S2_sup u ?R w)^2)"
        using ito_S2_spaceD(3)[OF Gu] ito_S2_spaceD(3)[OF Ru] by (simp_all add: ito_L2_space_iff)
      have "?m u \<le> (\<integral>w. 2 * (ito_S2_sup u ?R w)^2 + 2 * (\<xi> w - \<eta> w)^2 \<partial>M)"
        unfolding ito_S2_moment_def by (rule integral_mono_AE[OF iG _ pw]) (use iR Ei in simp)
      also have "\<dots> = 2 * ito_S2_moment M u ?R + 2 * ?E"
        unfolding ito_S2_moment_def using iR Ei by simp
      also have "\<dots> \<le> 2 * (2 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ?m s)) + 2 * ?E"
        using p1.brownian_picard_diff_prefix_volterra[OF Y2 Z2 U V' u] by simp
      also have "\<dots> \<le> ?a * (LINT s:{0..u}|lborel. ?m s) + 2 * ?E"
      proof -
        have "0 \<le> (LINT s:{0..u}|lborel. ?m s)"
          unfolding set_lebesgue_integral_def by (rule Bochner_Integration.integral_nonneg) (simp add: ito_S2_moment_nonneg indicator_def)
        then have "4 * L^2 * (u + 4) * (LINT s:{0..u}|lborel. ?m s) \<le> ?a * (LINT s:{0..u}|lborel. ?m s)"
          using u by (intro mult_right_mono mult_left_mono) auto
        then show ?thesis by (simp add: algebra_simps)
      qed
      finally show ?thesis using ito_S2_moment_closed_prefix[OF g2 u] by simp
    qed
    have "?m T \<le> 2 * ?E * exp (?a * T)"
      by (rule gronwall_monotone_set[OF T a0 _ ito_S2_moment_integrable(1)[OF g2, of T] ito_S2_moment_nonneg bound])
        (use T in auto)
    then show "ito_S2_moment M T (\<lambda>t w. Y t w - Z t w) \<le> 2 * exp (?a * T) * ?E" by (simp add: mult.commute)
  qed
qed

subsection \<open>Solutions with continuous paths and their limits\<close>

lemma ito_lipschitz_solution_continuous:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" "\<xi> \<in> ito_L2_space M"
  obtains Y where "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    "adapted (ito_augment M F) Y borel" "\<And>w. continuous_on {0..} (\<lambda>t. Y t w)" "\<And>w. Y 0 w = \<xi> w"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F"
    by (rule relative_brownian_motion_ito_augment)
  have pic: "brownian_picard W (ito_augment M F) (real n) \<xi> b \<sigma> L K" for n :: nat
    by (rule A.ito_lipschitz_coeffs_picard[OF coeffs _ \<xi>]) simp
  obtain Y0 where sol: "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y0"
    by (rule A.brownian_strong_solution_exists[OF pic]) blast
  have ad: "adapted (ito_augment M F) Y0 borel" by (rule ito_strong_solution_adapted[OF sol])
  have init: "AE w in M. Y0 0 w = \<xi> w"
  proof -
    have sol0: "ito_strong_solution_on M (ito_augment M F) X (\<lambda>t _. t) 0 \<xi> b \<sigma> Y0"
      by (rule ito_strong_solutionD[OF sol]) simp
    then have "ito_horizon M (ito_augment M F) X (\<lambda>t _. t) 0"
      unfolding ito_strong_solution_on_def by blast
    from ito_horizon.ito_strong_solution_on_initial[OF this sol0] show ?thesis .
  qed
  have C: "adapted (ito_augment M F) (\<lambda>t w. \<xi> w) borel"
    unfolding adapted_def adapted_on_def
    by (auto intro: A.measurable_F_mono[OF _ \<xi>(1)])
  obtain Y where Y: "adapted (ito_augment M F) Y borel" "AE w in M. \<forall>t. Y t w = Y0 t w"
    "\<And>w. ((continuous_on {0..} (\<lambda>t. Y0 t w) \<and> Y0 0 w = \<xi> w) \<and> (\<forall>t. Y t w = Y0 t w)) \<or>
      (\<forall>t. Y t w = \<xi> w)"
    using ito_augment_modification[OF ad C,
        of "\<lambda>w. continuous_on {0..} (\<lambda>t. Y0 t w) \<and> Y0 0 w = \<xi> w"]
      AE_conjI[OF ito_strong_solution_continuous[OF sol] init] by blast
  show thesis
  proof (rule that[OF _ Y(1)])
    show "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
      by (rule ito_strong_solution_AE_cong[OF sol Y(1)]) (use Y(2) in \<open>auto elim: AE_mp\<close>)
    fix w
    from Y(3)[of w] show "continuous_on {0..} (\<lambda>t. Y t w)"
    proof
      assume "(continuous_on {0..} (\<lambda>t. Y0 t w) \<and> Y0 0 w = \<xi> w) \<and> (\<forall>t. Y t w = Y0 t w)"
      then show ?thesis by simp
    next
      assume "\<forall>t. Y t w = \<xi> w"
      then show ?thesis by simp
    qed
    from Y(3)[of w] show "Y 0 w = \<xi> w" by auto
  qed
qed

lemma AE_summable_integral_tendsto_zero:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes int: "\<And>k. integrable M (f k)" and nn: "\<And>k w. 0 \<le> f k w"
    and sum: "summable (\<lambda>k. \<integral>w. f k w \<partial>M)"
  shows "AE w in M. (\<lambda>k. f k w) \<longlonglongrightarrow> 0"
proof -
  have m: "\<And>k. (\<lambda>w. ennreal (f k w)) \<in> borel_measurable M" using int by measurable
  have "(\<integral>\<^sup>+w. (\<Sum>k. ennreal (f k w)) \<partial>M) = (\<Sum>k. \<integral>\<^sup>+w. ennreal (f k w) \<partial>M)"
    by (rule nn_integral_suminf[OF m])
  also have "\<dots> = (\<Sum>k. ennreal (\<integral>w. f k w \<partial>M))"
    using int nn by (simp add: nn_integral_eq_integral)
  also have "\<dots> = ennreal (\<Sum>k. \<integral>w. f k w \<partial>M)"
    using sum nn by (intro suminf_ennreal2) (auto intro: Bochner_Integration.integral_nonneg)
  finally have "(\<integral>\<^sup>+w. (\<Sum>k. ennreal (f k w)) \<partial>M) \<noteq> \<infinity>" by simp
  then have "AE w in M. (\<Sum>k. ennreal (f k w)) \<noteq> \<infinity>"
    by (intro nn_integral_noteq_infinite) (use m in measurable)
  then show ?thesis
  proof eventually_elim
    fix w assume "(\<Sum>k. ennreal (f k w)) \<noteq> \<infinity>"
    then have "summable (\<lambda>k. f k w)" by (intro summable_suminf_not_top) (use nn in auto)
    then show "(\<lambda>k. f k w) \<longlonglongrightarrow> 0" by (rule summable_LIMSEQ_zero)
  qed
qed

lemma ito_flow_solution_S2:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K" and T: "0 \<le> T"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" "\<xi> \<in> ito_L2_space M"
    and Y: "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
  shows "Y \<in> filtered_probability_space.ito_S2_space M (ito_augment M F) T"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F"
    by (rule relative_brownian_motion_ito_augment)
  interpret p: brownian_picard W "ito_augment M F" T \<xi> b \<sigma> L K
    by (rule A.ito_lipschitz_coeffs_picard[OF coeffs T \<xi>])
  show ?thesis by (rule p.brownian_strong_solution_on_imp_S2[OF ito_strong_solutionD[OF Y T]])
qed

lemma ito_flow_AE_limit:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K"
    and \<xi>s: "\<And>k. \<xi>s k \<in> borel_measurable (ito_augment M F 0)" "\<And>k. \<xi>s k \<in> ito_L2_space M"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" "\<xi> \<in> ito_L2_space M"
    and err: "\<And>k w. w \<in> space M \<Longrightarrow> \<bar>\<xi>s k w - \<xi> w\<bar> \<le> (1/2) ^ k"
    and Ys: "\<And>k. ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<xi>s k) b \<sigma> (Ys k)"
    and Y: "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
  shows "AE w in M. \<forall>t\<ge>0. (\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F"
    by (rule relative_brownian_motion_ito_augment)
  have pm: "AE w in M. \<forall>t\<in>{0..real m}. (\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w" for m :: nat
  proof -
    have m0: "(0::real) \<le> real m" by simp
    obtain C where C: "0 \<le> C"
      and stab: "\<And>\<xi> \<eta> Y Z. \<xi> \<in> borel_measurable (ito_augment M F 0) \<Longrightarrow> \<xi> \<in> ito_L2_space M \<Longrightarrow>
        \<eta> \<in> borel_measurable (ito_augment M F 0) \<Longrightarrow> \<eta> \<in> ito_L2_space M \<Longrightarrow>
        ito_strong_solution_on M (ito_augment M F) X (\<lambda>t _. t) (real m) \<xi> b \<sigma> Y \<Longrightarrow>
        ito_strong_solution_on M (ito_augment M F) X (\<lambda>t _. t) (real m) \<eta> b \<sigma> Z \<Longrightarrow>
        ito_S2_moment M (real m) (\<lambda>t w. Y t w - Z t w) \<le> C * (\<integral>w. (\<xi> w - \<eta> w)\<^sup>2 \<partial>M)"
      by (rule A.ito_flow_L2_stability[OF coeffs m0]) blast
    define f where "f k w = (ito_S2_sup (real m) (\<lambda>t w. Ys k t w - Y t w) w)\<^sup>2" for k w
    have S2: "(\<lambda>t w. Ys k t w - Y t w) \<in> A.ito_S2_space (real m)" for k
      by (rule A.ito_S2_diff[OF m0 ito_flow_solution_S2[OF coeffs m0 \<xi>s(1,2) Ys] ito_flow_solution_S2[OF coeffs m0 \<xi> Y]])
    have fi: "integrable M (f k)" for k
      using A.ito_S2_spaceD(3)[OF S2[of k]] unfolding f_def by (simp add: ito_L2_space_iff)
    have Ei: "integrable M (\<lambda>w. (\<xi>s k w - \<xi> w)\<^sup>2)" for k
      using spaceN_diff[OF \<xi>s(2)[of k] \<xi>(2)] by (simp add: ito_L2_space_iff minus_fun_def)
    have fb: "(\<integral>w. f k w \<partial>M) \<le> C * (1/4) ^ k" for k
    proof -
      have "(\<integral>w. f k w \<partial>M) \<le> C * (\<integral>w. (\<xi>s k w - \<xi> w)\<^sup>2 \<partial>M)"
        using stab[OF \<xi>s(1,2) \<xi> ito_strong_solutionD[OF Ys m0] ito_strong_solutionD[OF Y m0]]
        unfolding f_def ito_S2_moment_def .
      also have "\<dots> \<le> C * (\<integral>w. (1/4) ^ k \<partial>M)"
      proof (intro mult_left_mono C integral_mono Ei)
        show "integrable M (\<lambda>w. (1/4::real) ^ k)" by simp
        fix w assume w: "w \<in> space M"
        have "(\<xi>s k w - \<xi> w)\<^sup>2 = \<bar>\<xi>s k w - \<xi> w\<bar>\<^sup>2" by simp
        also have "\<dots> \<le> ((1/2) ^ k)\<^sup>2" by (rule power_mono[OF err[OF w] abs_ge_zero])
        also have "\<dots> = (1/4) ^ k" by (simp add: power_mult_distrib[symmetric] power_even_eq power2_eq_square flip: power_mult)
        finally show "(\<xi>s k w - \<xi> w)\<^sup>2 \<le> (1/4) ^ k" .
      qed
      also have "\<dots> = C * (1/4) ^ k" by (simp add: natural.prob_space)
      finally show ?thesis .
    qed
    have sum: "summable (\<lambda>k. \<integral>w. f k w \<partial>M)"
    proof (rule summable_comparison_test'[where N=0])
      show "summable (\<lambda>k. C * (1/4::real) ^ k)" by (intro summable_mult summable_geometric) simp
      show "norm (\<integral>w. f k w \<partial>M) \<le> C * (1/4) ^ k" for k
        using fb[of k] by (simp add: f_def)
    qed
    have lim0: "AE w in M. (\<lambda>k. f k w) \<longlonglongrightarrow> 0"
      by (rule AE_summable_integral_tendsto_zero[OF fi _ sum]) (simp add: f_def)
    have cY: "AE w in M. \<forall>k. continuous_on {0..} (\<lambda>t. Ys k t w)"
      unfolding AE_all_countable by (intro allI ito_strong_solution_continuous[OF Ys])
    show ?thesis
      using lim0 cY ito_strong_solution_continuous[OF Y]
    proof eventually_elim
      fix w assume l: "(\<lambda>k. f k w) \<longlonglongrightarrow> 0" and cs: "\<forall>k. continuous_on {0..} (\<lambda>t. Ys k t w)"
        and c: "continuous_on {0..} (\<lambda>t. Y t w)"
      show "\<forall>t\<in>{0..real m}. (\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w"
      proof
        fix t assume t: "t \<in> {0..real m}"
        have sq: "(\<lambda>k. sqrt (f k w)) \<longlonglongrightarrow> 0" using tendsto_real_sqrt[OF l] by simp
        have "(\<lambda>k. Ys k t w - Y t w) \<longlonglongrightarrow> 0"
        proof (rule Lim_null_comparison[OF _ sq])
          show "\<forall>\<^sub>F k in sequentially. norm (Ys k t w - Y t w) \<le> sqrt (f k w)"
          proof (intro always_eventually allI)
            fix k
            have "continuous_on {0..real m} (\<lambda>t. Ys k t w - Y t w)"
              using continuous_on_subset[OF spec[OF cs, of k]] continuous_on_subset[OF c]
              by (intro continuous_intros) auto
            then have "\<bar>Ys k t w - Y t w\<bar> \<le> ito_S2_sup (real m) (\<lambda>t w. Ys k t w - Y t w) w"
              using ito_S2_value_le[OF m0 _ t, where Y="\<lambda>t w. Ys k t w - Y t w" and w=w] by simp
            then show "norm (Ys k t w - Y t w) \<le> sqrt (f k w)" unfolding f_def by simp
          qed
        qed
        then show "(\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w" by (simp add: LIM_zero_iff)
      qed
    qed
  qed
  have "AE w in M. \<forall>m::nat. \<forall>t\<in>{0..real m}. (\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w"
    unfolding AE_all_countable by (intro allI pm)
  then show ?thesis
  proof eventually_elim
    fix w assume w: "\<forall>m::nat. \<forall>t\<in>{0..real m}. (\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w"
    show "\<forall>t\<ge>0. (\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain m :: nat where "t \<le> real m" using real_arch_simple by blast
      then show "(\<lambda>k. Ys k t w) \<longlonglongrightarrow> Y t w" using w t by auto
    qed
  qed
qed

subsection \<open>The flow\<close>

text \<open>A flow of the SDE, for the augmented filtration: every member solves the SDE from
  its initial value, all paths start there, and the flow is continuous in initial value
  and time for every outcome.\<close>

definition ito_flow :: "(real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real \<Rightarrow> real) \<Rightarrow>
    (real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> bool" where
  "ito_flow b \<sigma> \<Phi> \<longleftrightarrow>
    (\<forall>x. ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (\<Phi> x)) \<and>
    (\<forall>x w. \<Phi> x 0 w = x) \<and>
    (\<forall>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi> x t w))"

lemma ito_flow_measurable:
  assumes "ito_flow b \<sigma> \<Phi>"
  shows "(\<lambda>(x, t, w). \<Phi> x (max 0 t) w) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M)"
proof -
  have sol: "\<And>x. ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (\<Phi> x)"
    and cont: "\<And>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi> x t w)"
    using assms unfolding ito_flow_def by blast+
  interpret A: filtered_probability_space M "ito_augment M F" by (rule ito_augment_filtered_probability_space)
  show ?thesis
  proof (rule jointly_measurable_continuous_xt)
    fix x t :: real
    have T: "0 \<le> max 0 t" by simp
    have "ito_strong_solution_on M (ito_augment M F) X (\<lambda>t _. t) (max 0 t) (\<lambda>_. x) b \<sigma> (\<Phi> x)"
      by (rule ito_strong_solutionD[OF sol T])
    then have "adapted_on {0..max 0 t} (ito_augment M F) (\<Phi> x) borel"
      unfolding ito_strong_solution_on_def by blast
    then have "\<Phi> x (max 0 t) \<in> borel_measurable (ito_augment M F (max 0 t))"
      using adapted_onD[of "{0..max 0 t}" "ito_augment M F" "\<Phi> x" borel "max 0 t"] T by simp
    then show "(\<lambda>w. \<Phi> x (max 0 t) w) \<in> borel_measurable M"
      by (rule measurable_from_subalg[OF A.subalgebra_F])
  next
    fix w
    have c: "continuous_on UNIV (\<lambda>p::real \<times> real. (fst p, max 0 (snd p)))" by (intro continuous_intros)
    have sub: "(\<lambda>p::real \<times> real. (fst p, max 0 (snd p))) ` UNIV \<subseteq> UNIV \<times> {0..}" by auto
    have "continuous_on UNIV (\<lambda>p::real \<times> real. case_prod (\<lambda>x t. \<Phi> x t w) (fst p, max 0 (snd p)))"
      by (rule continuous_on_compose2[OF cont[of w] c sub, unfolded o_def])
    then show "continuous_on UNIV (\<lambda>p. \<Phi> (fst p) (max 0 (snd p)) w)" by simp
  qed
qed

theorem ito_flow_exists:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K"
  obtains \<Phi> where "ito_flow b \<sigma> \<Phi>"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  let ?D = "\<lambda>n::nat. dyadic_interval (- real n) (real n)"
  have c0: "(\<lambda>_. x) \<in> borel_measurable (?A 0)" "(\<lambda>_::'a. x) \<in> ito_L2_space M" for x :: real
    by (simp_all add: ito_L2_space_iff)
  have "\<exists>Y. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> Y \<and> adapted ?A Y borel \<and>
      (\<forall>w. continuous_on {0..} (\<lambda>t. Y t w)) \<and> (\<forall>w. Y 0 w = x)" for x
    using ito_lipschitz_solution_continuous[OF coeffs c0[of x]] by metis
  then obtain Y where Ysol: "\<And>x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (Y x)"
    and Yad: "\<And>x. adapted ?A (Y x) borel" and Yc: "\<And>x w. continuous_on {0..} (\<lambda>t. Y x t w)"
    and Y0: "\<And>x w. Y x 0 w = x"
    by metis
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
    by (rule that[of \<Phi>]) (use \<Phi>sol \<Phi>0 \<Phi>c in \<open>simp add: ito_flow_def\<close>)
qed

subsection \<open>Substitution of a random initial value\<close>

text \<open>Pasting on an @{text "F\<^sub>0"} event: if @{term Y} solves from @{term \<xi>} and
  @{term Z} from @{term \<eta>}, then the process that is @{term Y} on an event of
  @{text "F 0"} and @{term Z} off it solves from the correspondingly pasted initial
  value.\<close>

lemma ito_strong_solution_on_F0_paste:
  assumes "ito_strong_solution_on M F X (\<lambda>t _. t) T \<xi> b \<sigma> Y"
    "ito_strong_solution_on M F X (\<lambda>t _. t) T \<eta> b \<sigma> Z" and A: "A \<in> sets (F 0)"
  shows "ito_strong_solution_on M F X (\<lambda>t _. t) T
    (\<lambda>w. if w \<in> A then \<xi> w else \<eta> w) b \<sigma> (\<lambda>t w. if w \<in> A then Y t w else Z t w)"
proof -
  interpret S: ito_horizon M F X "\<lambda>t _. t" T
    using assms(1) unfolding ito_strong_solution_on_def by blast
  obtain P1 J1 where J1: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Y P1 J1"
    and Yeq: "AE w in M. \<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J1 t w"
    and Yad: "adapted_on {0..T} F Y borel" and Yc: "AE w in M. continuous_on {0..T} (\<lambda>t. Y t w)"
    and Yd: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))"
    and \<xi>m: "\<xi> \<in> borel_measurable (F 0)"
    using assms(1) unfolding ito_strong_solution_on_def by blast
  obtain P2 J2 where J2: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> Z P2 J2"
    and Zeq: "AE w in M. \<forall>t\<in>{0..T}. Z t w = \<eta> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + J2 t w"
    and Zad: "adapted_on {0..T} F Z borel" and Zc: "AE w in M. continuous_on {0..T} (\<lambda>t. Z t w)"
    and Zd: "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))"
    and \<eta>m: "\<eta> \<in> borel_measurable (F 0)"
    using assms(2) unfolding ito_strong_solution_on_def by blast
  note j1 = S.ito_sde_integral_witnessD[OF J1] and j2 = S.ito_sde_integral_witnessD[OF J2]
  have p1: "predictable_process M F 0 P1" and p2: "predictable_process M F 0 P2"
    using J1 J2 unfolding ito_sde_integral_witness_def by blast+
  have prog1: "progressive_process M F 0 J1" and prog2: "progressive_process M F 0 J2"
    using J1 J2 unfolding ito_sde_integral_witness_def by blast+
  let ?Ac = "space M - A"
  have A: "A \<in> sets (F 0)" by (rule assms(3))
  have Ac: "?Ac \<in> sets (F 0)" using sets.compl_sets[OF A] by (simp add: space_F)
  have AM: "A \<in> sets M" using A subalgebra_F[of 0] unfolding subalgebra_def by blast
  have AsM: "A \<subseteq> space M" using sets.sets_into_space[OF AM] .
  let ?e = "indicator A :: 'a \<Rightarrow> real" and ?f = "indicator ?Ac :: 'a \<Rightarrow> real"
  have em: "?e \<in> borel_measurable (F 0)" using A by measurable
  have fm: "?f \<in> borel_measurable (F 0)" using Ac by measurable
  have ef: "(w \<in> A \<and> ?e w = 1 \<and> ?f w = 0) \<or> (w \<notin> A \<and> ?e w = 0 \<and> ?f w = 1)" if "w \<in> space M" for w
    using that by (auto simp: indicator_def)
  let ?P = "\<lambda>t w. ?e w * P1 t w + ?f w * P2 t w"
  let ?J = "\<lambda>t w. ?e w * J1 t w + ?f w * J2 t w"
  let ?Y = "\<lambda>t w. if w \<in> A then Y t w else Z t w"
  let ?\<xi> = "\<lambda>w. if w \<in> A then \<xi> w else \<eta> w"
  have predP: "predictable_process M F 0 ?P"
  proof -
    interpret p1: predictable_process M F 0 P1 by (rule p1)
    interpret p2: predictable_process M F 0 P2 by (rule p2)
    have a: "predictable_process M F 0 (\<lambda>t w. ?e w *\<^sub>R P1 t w)" by (rule p1.scaleR_right_const_fun_predictable[OF afp.measurable_predictable_sigma_snd' em])
    have b: "predictable_process M F 0 (\<lambda>t w. ?f w *\<^sub>R P2 t w)" by (rule p2.scaleR_right_const_fun_predictable[OF afp.measurable_predictable_sigma_snd' fm])
    interpret a: predictable_process M F 0 "\<lambda>t w. ?e w *\<^sub>R P1 t w" by (rule a)
    show ?thesis using a.add_predictable[OF b] by simp
  qed
  have progJ: "progressive_process M F 0 ?J"
  proof -
    interpret p1: progressive_process M F 0 J1 by (rule prog1)
    interpret p2: progressive_process M F 0 J2 by (rule prog2)
    have a: "progressive_process M F 0 (\<lambda>t w. ?e w *\<^sub>R J1 t w)" by (rule p1.scaleR_right_const_fun_progressive[OF em])
    have b: "progressive_process M F 0 (\<lambda>t w. ?f w *\<^sub>R J2 t w)" by (rule p2.scaleR_right_const_fun_progressive[OF fm])
    interpret a: progressive_process M F 0 "\<lambda>t w. ?e w *\<^sub>R J1 t w" by (rule a)
    show ?thesis using a.add_progressive[OF b] by simp
  qed
  have cE: "(\<lambda>z. ?e (snd z)) \<in> borel_measurable S.bracket_energy" by (rule S.F0_indicator_energy_measurable[OF A])
  have cF: "(\<lambda>z. ?f (snd z)) \<in> borel_measurable S.bracket_energy" by (rule S.F0_indicator_energy_measurable[OF Ac])
  have h1: "(\<lambda>z. ?e (snd z) * case_prod P1 z) \<in> ito_L2_space S.bracket_energy"
    by (rule ito_L2_bounded_mult[OF cE zero_le_one _ j1(2)]) (auto simp: indicator_def)
  have h2: "(\<lambda>z. ?f (snd z) * case_prod P2 z) \<in> ito_L2_space S.bracket_energy"
    by (rule ito_L2_bounded_mult[OF cF zero_le_one _ j2(2)]) (auto simp: indicator_def)
  have PL2: "case_prod ?P \<in> ito_L2_space S.bracket_energy"
  proof -
    have "case_prod ?P = (\<lambda>z. ?e (snd z) * case_prod P1 z + ?f (snd z) * case_prod P2 z)"
      by (auto simp: fun_eq_iff case_prod_unfold)
    then show ?thesis using spaceN_add[OF h1 h2] by (simp add: plus_fun_def)
  qed
  have witP: "ito_sde_integral_witness M F X (\<lambda>t _. t) T \<sigma> ?Y ?P ?J"
    unfolding ito_sde_integral_witness_def
  proof (intro conjI allI impI ballI)
    show "predictable_process M F 0 ?P" by (rule predP)
    show "progressive_process M F 0 ?J" by (rule progJ)
    show "case_prod ?P \<in> ito_L2_space S.bracket_energy" by (rule PL2)
    show "?J 0 = 0" using j1(3) j2(3) by (simp add: fun_eq_iff zero_fun_def)
    show "?J t = ?J T" if "T \<le> t" for t using j1(4)[OF that] j2(4)[OF that] by simp
    show "AE w in M. \<forall>s\<in>{0..T}. ?P s w = \<sigma> s (?Y s w)"
      using j1(1) j2(1) AE_space by eventually_elim (use ef in fastforce)
    show "AE w in M. continuous_on {0..} (\<lambda>t. ?J t w)"
      using j1(6) j2(6) AE_space
    proof eventually_elim
      fix w assume "continuous_on {0..} (\<lambda>t. J1 t w)" "continuous_on {0..} (\<lambda>t. J2 t w)" "w \<in> space M"
      then show "continuous_on {0..} (\<lambda>t. ?J t w)" using ef[of w] by (auto simp: continuous_on_const)
    qed
    fix t assume t: "t \<in> {0..T}"
    then have t': "0 \<le> t" "t \<le> T" by simp_all
    interpret U: ito_horizon M F X "\<lambda>t _. t" t by unfold_locales (rule t'(1))
    have I1: "(\<lambda>w. ?e w * J1 t w) \<in> U.ito_terminal_integral (ito_L2_class U.bracket_energy (\<lambda>z. ?e (snd z) * case_prod P1 z))"
      by (rule U.ito_terminal_integral_F0_mult[OF S.horizon_input_L2[OF t' j1(2)] A j1(7)[OF t]])
    have I2: "(\<lambda>w. ?f w * J2 t w) \<in> U.ito_terminal_integral (ito_L2_class U.bracket_energy (\<lambda>z. ?f (snd z) * case_prod P2 z))"
      by (rule U.ito_terminal_integral_F0_mult[OF S.horizon_input_L2[OF t' j2(2)] Ac j2(7)[OF t]])
    have hU1: "(\<lambda>z. ?e (snd z) * case_prod P1 z) \<in> ito_L2_space U.bracket_energy" by (rule S.horizon_input_L2[OF t' h1])
    have hU2: "(\<lambda>z. ?f (snd z) * case_prod P2 z) \<in> ito_L2_space U.bracket_energy" by (rule S.horizon_input_L2[OF t' h2])
    have Y2: "(\<lambda>w. ?e w * J1 t w) \<in> ito_L2_space M"
      using I1 unfolding U.ito_terminal_integral_rep[OF hU1] U.ito_terminal_approx_def by blast
    have Z2: "(\<lambda>w. ?f w * J2 t w) \<in> ito_L2_space M"
      using I2 unfolding U.ito_terminal_integral_rep[OF hU2] U.ito_terminal_approx_def by blast
    note eq = U.ito_terminal_integral_linear[OF hU1 hU2 I1 I2, of 1 1]
    have inP: "(\<lambda>w. ?e w * J1 t w + ?f w * J2 t w) \<in> ito_L2_class M (1 *\<^sub>R (\<lambda>w. ?e w * J1 t w) + 1 *\<^sub>R (\<lambda>w. ?f w * J2 t w))"
      using spaceN_add[OF Y2 Z2] by (simp add: ito_L2_class_def plus_fun_def)
    have "case_prod ?P = 1 *\<^sub>R (\<lambda>z. ?e (snd z) * case_prod P1 z) + 1 *\<^sub>R (\<lambda>z. ?f (snd z) * case_prod P2 z)"
      by (auto simp: fun_eq_iff case_prod_unfold)
    then show "?J t \<in> S.ito_integral_at (case_prod ?P) t"
      using inP by (simp only: eq[symmetric])
  qed
  show ?thesis
  proof (rule S.ito_strong_solution_onI[OF _ _ _ _ witP])
    show "?\<xi> \<in> borel_measurable (F 0)"
      by (rule measurable_If_set[OF \<xi>m \<eta>m]) (use A AsM in \<open>simp add: space_F Int_absorb2\<close>)
    show "adapted_on {0..T} F ?Y borel" unfolding adapted_on_def
    proof (intro ballI)
      fix t :: real assume t: "t \<in> {0..T}"
      have At: "A \<in> sets (F t)" using A sets_F_mono[of 0 t] t by auto
      show "?Y t \<in> borel_measurable (F t)"
        by (rule measurable_If_set[OF adapted_onD[OF Yad t] adapted_onD[OF Zad t]])
          (use At AsM in \<open>simp add: space_F Int_absorb2\<close>)
    qed
    show "AE w in M. continuous_on {0..T} (\<lambda>t. ?Y t w)" using Yc Zc by eventually_elim (auto simp: continuous_on_def)
    show "AE w in M. set_integrable lborel {0<..T} (\<lambda>s. b s (?Y s w))" using Yd Zd
    proof eventually_elim
      fix w assume "set_integrable lborel {0<..T} (\<lambda>s. b s (Y s w))" "set_integrable lborel {0<..T} (\<lambda>s. b s (Z s w))"
      then show "set_integrable lborel {0<..T} (\<lambda>s. b s (?Y s w))" by (cases "w \<in> A") simp_all
    qed
    show "AE w in M. \<forall>t\<in>{0..T}. ?Y t w = ?\<xi> w + (LINT s:{0<..t}|lborel. b s (?Y s w)) + ?J t w"
      using Yeq Zeq AE_space
    proof eventually_elim
      fix w assume Yw: "\<forall>t\<in>{0..T}. Y t w = \<xi> w + (LINT s:{0<..t}|lborel. b s (Y s w)) + J1 t w"
        and Zw: "\<forall>t\<in>{0..T}. Z t w = \<eta> w + (LINT s:{0<..t}|lborel. b s (Z s w)) + J2 t w"
        and w: "w \<in> space M"
      show "\<forall>t\<in>{0..T}. ?Y t w = ?\<xi> w + (LINT s:{0<..t}|lborel. b s (?Y s w)) + ?J t w"
        using ef[OF w] Yw Zw by auto
    qed
  qed
qed

lemma ito_flow_locality:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K"
    and \<eta>: "\<eta> \<in> borel_measurable (ito_augment M F 0)" "\<eta> \<in> ito_L2_space M"
    and Y: "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> Y"
    and Z: "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<eta> b \<sigma> Z"
    and E: "E \<in> sets (ito_augment M F 0)" and eq: "\<And>w. w \<in> E \<Longrightarrow> \<xi> w = \<eta> w"
  shows "AE w in M. w \<in> E \<longrightarrow> (\<forall>t\<ge>0. Y t w = Z t w)"
proof -
  interpret A: relative_brownian_motion W "ito_augment M F"
    by (rule relative_brownian_motion_ito_augment)
  have n: "AE w in M. \<forall>t\<in>{0..real n}. (if w \<in> E then Y t w else Z t w) = Z t w" for n :: nat
  proof -
    have n0: "(0::real) \<le> real n" by simp
    interpret p: brownian_picard W "ito_augment M F" "real n" \<eta> b \<sigma> L K
      by (rule A.ito_lipschitz_coeffs_picard[OF coeffs n0 \<eta>])
    have "ito_strong_solution_on M (ito_augment M F) X (\<lambda>t _. t) (real n)
        (\<lambda>w. if w \<in> E then \<xi> w else \<eta> w) b \<sigma> (\<lambda>t w. if w \<in> E then Y t w else Z t w)"
      by (rule A.ito_strong_solution_on_F0_paste[OF ito_strong_solutionD[OF Y n0] ito_strong_solutionD[OF Z n0] E])
    moreover have "(\<lambda>w. if w \<in> E then \<xi> w else \<eta> w) = \<eta>" using eq by auto
    ultimately have P: "ito_strong_solution_on M (ito_augment M F) X (\<lambda>t _. t) (real n) \<eta> b \<sigma>
        (\<lambda>t w. if w \<in> E then Y t w else Z t w)" by simp
    show ?thesis by (rule p.brownian_strong_solution_on_unique[OF P ito_strong_solutionD[OF Z n0]])
  qed
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. (if w \<in> E then Y t w else Z t w) = Z t w"
    unfolding AE_all_countable by (intro allI n)
  then show ?thesis
  proof eventually_elim
    fix w assume w: "\<forall>n::nat. \<forall>t\<in>{0..real n}. (if w \<in> E then Y t w else Z t w) = Z t w"
    show "w \<in> E \<longrightarrow> (\<forall>t\<ge>0. Y t w = Z t w)"
    proof (intro impI allI)
      fix t :: real assume wE: "w \<in> E" and t: "0 \<le> t"
      obtain n :: nat where "t \<le> real n" using real_arch_simple by blast
      then show "Y t w = Z t w" using w wE t by fastforce
    qed
  qed
qed

theorem ito_flow_substitution:
  assumes coeffs: "ito_lipschitz_coeffs b \<sigma> L K" and \<Phi>: "ito_flow b \<sigma> \<Phi>"
    and \<xi>: "\<xi> \<in> borel_measurable (ito_augment M F 0)" "\<xi> \<in> ito_L2_space M"
  shows "ito_strong_solution M (ito_augment M F) X (\<lambda>t _. t) \<xi> b \<sigma> (\<lambda>t w. \<Phi> (\<xi> w) t w)"
proof -
  let ?A = "ito_augment M F"
  interpret A: relative_brownian_motion W ?A by (rule relative_brownian_motion_ito_augment)
  have sol: "\<And>x. ito_strong_solution M ?A X (\<lambda>t _. t) (\<lambda>_. x) b \<sigma> (\<Phi> x)"
    and cont: "\<And>w. continuous_on (UNIV \<times> {0..}) (\<lambda>(x, t). \<Phi> x t w)"
    using \<Phi> unfolding ito_flow_def by blast+
  have c0: "(\<lambda>_. x) \<in> borel_measurable (?A 0)" "(\<lambda>_::'a. x) \<in> ito_L2_space M" for x :: real
    by (simp_all add: ito_L2_space_iff)
  define \<xi>s where "\<xi>s k w = dyadic_floor k (\<xi> w)" for k w
  have df: "dyadic_floor k \<in> borel_measurable borel" for k
    unfolding dyadic_floor_def by measurable
  have \<xi>sm: "\<xi>s k \<in> borel_measurable (?A 0)" for k
    unfolding \<xi>s_def using measurable_compose[OF \<xi>(1) df] by (simp add: comp_def)
  have \<xi>M: "\<xi> \<in> borel_measurable M" by (rule measurable_from_subalg[OF A.subalgebra_F \<xi>(1)])
  have \<xi>sL: "\<xi>s k \<in> ito_L2_space M" for k
  proof -
    have mM: "\<xi>s k \<in> borel_measurable M" by (rule measurable_from_subalg[OF A.subalgebra_F \<xi>sm])
    have i: "integrable M (\<lambda>w. 2 * (\<xi> w)\<^sup>2 + 2)" using \<xi>(2) by (simp add: ito_L2_space_iff)
    have "integrable M (\<lambda>w. (\<xi>s k w)\<^sup>2)"
    proof (rule Bochner_Integration.integrable_bound[OF i])
      show "(\<lambda>w. (\<xi>s k w)\<^sup>2) \<in> borel_measurable M" using mM by measurable
      show "AE w in M. norm ((\<xi>s k w)\<^sup>2) \<le> norm (2 * (\<xi> w)\<^sup>2 + 2)"
      proof (rule AE_I2)
        fix w
        have e: "\<bar>\<xi>s k w - \<xi> w\<bar> \<le> 1"
          using dyadic_floor_abs_err[of k "\<xi> w"] power_le_one[of "1/2::real" k] unfolding \<xi>s_def by simp
        have "(\<xi>s k w)\<^sup>2 = (\<xi> w + (\<xi>s k w - \<xi> w))\<^sup>2" by simp
        also have "\<dots> \<le> 2 * (\<xi> w)\<^sup>2 + 2 * (\<xi>s k w - \<xi> w)\<^sup>2"
          using zero_le_power2[of "\<xi> w - (\<xi>s k w - \<xi> w)"] by (simp add: power2_eq_square algebra_simps)
        also have "\<dots> \<le> 2 * (\<xi> w)\<^sup>2 + 2"
        proof -
          have "\<bar>\<xi>s k w - \<xi> w\<bar>\<^sup>2 \<le> 1\<^sup>2" by (rule power_mono[OF e abs_ge_zero])
          then show ?thesis by simp
        qed
        finally show "norm ((\<xi>s k w)\<^sup>2) \<le> norm (2 * (\<xi> w)\<^sup>2 + 2)" by simp
      qed
    qed
    then show ?thesis using mM by (simp add: ito_L2_space_iff)
  qed
  have pic: "brownian_picard W ?A (real n) \<eta> b \<sigma> L K"
    if "\<eta> \<in> borel_measurable (?A 0)" "\<eta> \<in> ito_L2_space M" for n :: nat and \<eta>
    by (rule A.ito_lipschitz_coeffs_picard[OF coeffs _ that]) simp
  have "\<exists>Z. ito_strong_solution M ?A X (\<lambda>t _. t) (\<xi>s k) b \<sigma> Z" for k
    using A.brownian_strong_solution_exists[OF pic[OF \<xi>sm \<xi>sL]] by metis
  then obtain Zs where Zs: "\<And>k. ito_strong_solution M ?A X (\<lambda>t _. t) (\<xi>s k) b \<sigma> (Zs k)" by metis
  obtain Z where Z: "ito_strong_solution M ?A X (\<lambda>t _. t) \<xi> b \<sigma> Z"
    using A.brownian_strong_solution_exists[OF pic[OF \<xi>]] by metis
  have disc: "AE w in M. \<forall>t\<ge>0. Zs k t w = \<Phi> (\<xi>s k w) t w" for k
  proof -
    have j: "AE w in M. w \<in> {w \<in> space M. \<xi>s k w = real_of_int j / 2 ^ k} \<longrightarrow>
        (\<forall>t\<ge>0. Zs k t w = \<Phi> (real_of_int j / 2 ^ k) t w)" for j :: int
    proof (rule ito_flow_locality[OF coeffs c0 Zs sol])
      show "{w \<in> space M. \<xi>s k w = real_of_int j / 2 ^ k} \<in> sets (?A 0)"
      proof -
        have "{w \<in> space (?A 0). \<xi>s k w = real_of_int j / 2 ^ k} \<in> sets (?A 0)" using \<xi>sm[of k] by measurable
        then show ?thesis by simp
      qed
    qed simp
    have "AE w in M. \<forall>j::int. w \<in> {w \<in> space M. \<xi>s k w = real_of_int j / 2 ^ k} \<longrightarrow>
        (\<forall>t\<ge>0. Zs k t w = \<Phi> (real_of_int j / 2 ^ k) t w)"
      unfolding AE_all_countable by (intro allI j)
    then show ?thesis using AE_space
    proof eventually_elim
      fix w assume h: "\<forall>j::int. w \<in> {w \<in> space M. \<xi>s k w = real_of_int j / 2 ^ k} \<longrightarrow>
          (\<forall>t\<ge>0. Zs k t w = \<Phi> (real_of_int j / 2 ^ k) t w)" and w: "w \<in> space M"
      have "\<xi>s k w = real_of_int \<lfloor>2 ^ k * \<xi> w\<rfloor> / 2 ^ k" unfolding \<xi>s_def dyadic_floor_def ..
      then show "\<forall>t\<ge>0. Zs k t w = \<Phi> (\<xi>s k w) t w" using h[rule_format, of "\<lfloor>2 ^ k * \<xi> w\<rfloor>"] w by auto
    qed
  qed
  have lim: "AE w in M. \<forall>t\<ge>0. (\<lambda>k. Zs k t w) \<longlonglongrightarrow> Z t w"
    by (rule ito_flow_AE_limit[OF coeffs \<xi>sm \<xi>sL \<xi> _ Zs Z]) (simp add: \<xi>s_def dyadic_floor_abs_err)
  have eqAE: "AE w in M. \<forall>t\<ge>0. Z t w = \<Phi> (\<xi> w) t w"
    using lim iffD2[OF AE_all_countable, OF allI[OF disc]]
  proof eventually_elim
    fix w assume l: "\<forall>t\<ge>0. (\<lambda>k. Zs k t w) \<longlonglongrightarrow> Z t w" and d: "\<forall>k. \<forall>t\<ge>0. Zs k t w = \<Phi> (\<xi>s k w) t w"
    show "\<forall>t\<ge>0. Z t w = \<Phi> (\<xi> w) t w"
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      have "((\<lambda>k. (\<lambda>(x, t). \<Phi> x t w) (\<xi>s k w, t)) \<longlonglongrightarrow> (\<lambda>(x, t). \<Phi> x t w) (\<xi> w, t))"
        by (rule continuous_on_tendsto_compose[OF cont])
          (use t in \<open>auto intro!: tendsto_Pair dyadic_floor_lim simp: \<xi>s_def\<close>)
      then have "(\<lambda>k. Zs k t w) \<longlonglongrightarrow> \<Phi> (\<xi> w) t w" using d t by simp
      then show "Z t w = \<Phi> (\<xi> w) t w" using l t by (blast intro: LIMSEQ_unique)
    qed
  qed
  have ad: "adapted ?A (\<lambda>t w. \<Phi> (\<xi> w) t w) borel"
    unfolding adapted_def adapted_on_def
  proof
    fix t :: real assume "t \<in> {0..}"
    then have t: "0 \<le> t" by simp
    have jm: "(\<lambda>(x, s, w). \<Phi> x t w) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M ?A t)"
    proof (rule jointly_measurable_continuous_xt[where f="\<lambda>x (s::real) w. \<Phi> x t w"])
      show "(\<lambda>w. \<Phi> x t w) \<in> borel_measurable (?A t)" for x
        using adaptedD[OF ito_strong_solution_adapted[OF sol[of x]]] t by simp
      fix w
      have c: "continuous_on UNIV (\<lambda>p::real \<times> real. (fst p, t))" by (intro continuous_intros)
      have "continuous_on UNIV (\<lambda>p::real \<times> real. (\<lambda>(x, t). \<Phi> x t w) (fst p, t))"
        by (rule continuous_on_compose2[OF cont[of w] c]) (use t in auto)
      then show "continuous_on UNIV (\<lambda>p::real \<times> real. \<Phi> (fst p) t w)" by simp
    qed
    have \<xi>t: "\<xi> \<in> borel_measurable (?A t)" by (rule A.measurable_F_mono[OF t \<xi>(1)])
    have "(\<lambda>w. (\<xi> w, 0::real, w)) \<in> ?A t \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M ?A t"
      using \<xi>t by measurable
    from measurable_compose[OF this jm] show "(\<lambda>w. \<Phi> (\<xi> w) t w) \<in> borel_measurable (?A t)" by simp
  qed
  show ?thesis by (rule ito_strong_solution_AE_cong[OF Z ad eqAE])
qed

end

end
