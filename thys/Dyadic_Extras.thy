theory Dyadic_Extras
  imports "Kolmogorov_Chentsov.Kolmogorov_Chentsov"
begin

section \<open>Hoelder continuity of random pseudo-distances on dyadic intervals\<close>

text \<open>A pseudo-distance version of the chaining argument behind the
  Kolmogorov-Chentsov theorem. The AFP entry proves its chaining estimate inside the
  locale for processes with Polish values; here the object is a family of random
  pseudo-distances indexed by the points of an arbitrary interval, so that it applies to
  the sup-distance of whole paths without a function-space type. The grids are those
  of @{const dyadic_interval}.\<close>

subsection \<open>Dyadic grids\<close>

lemma dyadic_intervalI:
  assumes "lo \<le> real_of_int k / 2 ^ n" "real_of_int k / 2 ^ n \<le> hi"
  shows "real_of_int k / 2 ^ n \<in> dyadic_interval lo hi"
  by (rule mem_dyadic_intervalI, rule exI[of _ n], rule dyadic_interval_step_memI) (use assms in auto)

lemma dyadic_interval_eventually_int:
  assumes "x \<in> dyadic_interval S T"
  obtains p where "\<And>i. p \<le> i \<Longrightarrow> \<exists>j::int. 2 ^ i * x = real_of_int j"
proof -
  obtain p k where x: "x = real_of_int k / 2 ^ p"
    using assms unfolding mem_dyadic_interval dyadic_interval_step_iff by blast
  have "\<exists>j::int. 2 ^ i * x = real_of_int j" if "p \<le> i" for i
  proof -
    have "(2::real) ^ i = 2 ^ (i - p) * 2 ^ p" using that by (simp add: power_add[symmetric])
    then have "2 ^ i * x = real_of_int (k * 2 ^ (i - p))" unfolding x by simp
    then show ?thesis by blast
  qed
  then show thesis by (rule that)
qed

lemma dyadic_interval_add_pow2:
  assumes x: "x \<in> dyadic_interval S T" and le: "S \<le> x + (1/2) ^ N" "x + (1/2) ^ N \<le> T"
  shows "x + (1/2) ^ N \<in> dyadic_interval S T"
proof -
  obtain m k where xk: "x = real_of_int k / 2 ^ m"
    using x unfolding mem_dyadic_interval dyadic_interval_step_iff by blast
  have "x + (1/2) ^ N = real_of_int (k * 2 ^ N + 2 ^ m) / 2 ^ (m + N)"
    unfolding xk by (simp add: field_simps power_add power_one_over)
  then show ?thesis using dyadic_intervalI[of S "k * 2 ^ N + 2 ^ m" "m + N" T] le by simp
qed

subsection \<open>Deterministic chaining\<close>

lemma ceiling_double_cases:
  fixes z :: real
  shows "\<lceil>2 * z\<rceil> = 2 * \<lceil>z\<rceil> \<or> \<lceil>2 * z\<rceil> = 2 * \<lceil>z\<rceil> - 1"
proof -
  have a: "real_of_int \<lceil>z\<rceil> - 1 < z" "z \<le> real_of_int \<lceil>z\<rceil>" using ceiling_correct[of z] by linarith+
  have b: "real_of_int \<lceil>2 * z\<rceil> - 1 < 2 * z" "2 * z \<le> real_of_int \<lceil>2 * z\<rceil>" using ceiling_correct[of "2 * z"] by linarith+
  have "2 * real_of_int \<lceil>z\<rceil> - 2 < real_of_int \<lceil>2 * z\<rceil>" "real_of_int \<lceil>2 * z\<rceil> < 2 * real_of_int \<lceil>z\<rceil> + 1"
    using a b by linarith+
  then have "real_of_int (2 * \<lceil>z\<rceil> - 2) < real_of_int \<lceil>2 * z\<rceil>" "real_of_int \<lceil>2 * z\<rceil> < real_of_int (2 * \<lceil>z\<rceil> + 1)"
    by simp_all
  then have "2 * \<lceil>z\<rceil> - 2 < \<lceil>2 * z\<rceil>" "\<lceil>2 * z\<rceil> < 2 * \<lceil>z\<rceil> + 1" by (simp_all only: of_int_less_iff)
  then show ?thesis by linarith
qed

lemma floor_double_cases:
  fixes z :: real
  shows "\<lfloor>2 * z\<rfloor> = 2 * \<lfloor>z\<rfloor> \<or> \<lfloor>2 * z\<rfloor> = 2 * \<lfloor>z\<rfloor> + 1"
proof -
  have "\<lfloor>2 * z\<rfloor> = - \<lceil>2 * (- z)\<rceil>" "\<lfloor>z\<rfloor> = - \<lceil>- z\<rceil>" by (simp_all add: ceiling_def)
  then show ?thesis using ceiling_double_cases[of "- z"] by linarith
qed

lemma chain_telescope:
  fixes d :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes tri: "\<And>x y z. d x z \<le> d x y + d y z"
  shows "d (u (j + Suc k)) (u j) \<le> (\<Sum>i<Suc k. d (u (j + Suc i)) (u (j + i)))"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "d (u (j + Suc (Suc k))) (u j) \<le> d (u (j + Suc (Suc k))) (u (j + Suc k)) + d (u (j + Suc k)) (u j)"
    by (rule tri)
  also have "\<dots> \<le> d (u (j + Suc (Suc k))) (u (j + Suc k)) + (\<Sum>i<Suc k. d (u (j + Suc i)) (u (j + i)))"
    using Suc.IH by simp
  finally show ?case by (simp add: add.commute)
qed

lemma chain_geometric_bound:
  fixes d :: "real \<Rightarrow> real \<Rightarrow> real" and r :: real
  assumes tri: "\<And>x y z. d x z \<le> d x y + d y z"
    and r: "0 \<le> r" "r < 1"
    and step: "\<And>i. j \<le> i \<Longrightarrow> d (u (Suc i)) (u i) \<le> r ^ Suc i"
    and stab: "\<And>i. p \<le> i \<Longrightarrow> u i = x" and xx: "d x x = 0"
  shows "d x (u j) \<le> r ^ Suc j / (1 - r)"
proof (cases "p \<le> j")
  case True
  then show ?thesis using stab[OF True] xx r by simp
next
  case False
  then obtain k where p: "p = j + Suc k" by (metis add_Suc_right less_imp_Suc_add not_le)
  have "d x (u j) = d (u (j + Suc k)) (u j)" using stab[of "j + Suc k"] p by simp
  also have "\<dots> \<le> (\<Sum>i<Suc k. d (u (j + Suc i)) (u (j + i)))" by (rule chain_telescope[OF tri])
  also have "\<dots> \<le> (\<Sum>i<Suc k. r ^ Suc j * r ^ i)"
  proof (rule sum_mono)
    fix i assume "i \<in> {..<Suc k}"
    have "d (u (Suc (j + i))) (u (j + i)) \<le> r ^ Suc (j + i)" by (rule step) simp
    then show "d (u (j + Suc i)) (u (j + i)) \<le> r ^ Suc j * r ^ i" by (simp add: power_add)
  qed
  also have "\<dots> = r ^ Suc j * ((1 - r ^ Suc k) / (1 - r))"
  proof -
    have g: "(\<Sum>i<n. r ^ i) = (1 - r ^ n) / (1 - r)" for n using r by (simp add: sum_gp_strict)
    show ?thesis by (simp only: sum_distrib_left[symmetric] g)
  qed
  also have "\<dots> \<le> r ^ Suc j * (1 / (1 - r))"
    using r by (intro mult_left_mono divide_right_mono) auto
  finally show ?thesis by simp
qed

lemma dyadic_scale_exists:
  fixes t :: real
  assumes t: "0 < t" "t \<le> (1/2) ^ N"
  obtains n where "N \<le> n" "(1/2) ^ Suc n < t" "t \<le> (1/2) ^ n"
proof -
  have lim: "(\<lambda>n. (1/2::real) ^ n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_power_zero) simp
  from order_tendstoD(2)[OF lim t(1)] obtain m where m: "\<And>n. m \<le> n \<Longrightarrow> (1/2::real) ^ n < t"
    unfolding eventually_sequentially by blast
  have ex: "\<exists>n. (1/2::real) ^ Suc n < t"
    by (intro exI[of _ m] m) simp
  define n where "n = (LEAST n. (1/2::real) ^ Suc n < t)"
  have n1: "(1/2::real) ^ Suc n < t" unfolding n_def by (rule LeastI_ex[OF ex])
  have n2: "t \<le> (1/2) ^ n"
  proof (cases n)
    case 0
    have "(1/2::real) ^ N \<le> 1" by (simp add: power_le_one)
    then show ?thesis using t 0 by simp
  next
    case (Suc n')
    have "\<not> (1/2::real) ^ Suc n' < t"
      by (rule not_less_Least) (use Suc in \<open>simp add: n_def\<close>)
    then show ?thesis using Suc by simp
  qed
  have n3: "N \<le> n"
  proof (rule ccontr)
    assume "\<not> N \<le> n"
    then have "Suc n \<le> N" by simp
    then have "(1/2::real) ^ N \<le> (1/2) ^ Suc n" by (rule power_decreasing) simp_all
    then show False using n1 t(2) by simp
  qed
  show thesis by (rule that[OF n3 n1 n2])
qed



lemma dyadic_chaining:
  fixes d :: "real \<Rightarrow> real \<Rightarrow> real" and \<gamma> lo hi :: real and N :: nat
  assumes nonneg: "\<And>x y. 0 \<le> d x y" and sym: "\<And>x y. d x y = d y x"
    and tri: "\<And>x y z. d x z \<le> d x y + d y z"
    and refl: "\<And>x. x \<in> dyadic_interval lo hi \<Longrightarrow> d x x = 0"
    and step: "\<And>n k. N \<le> n \<Longrightarrow> lo \<le> real_of_int k / 2 ^ n \<Longrightarrow> real_of_int (k + 1) / 2 ^ n \<le> hi \<Longrightarrow>
       d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) \<le> ((1/2) powr \<gamma>) ^ n"
    and \<gamma>: "0 < \<gamma>"
  shows "\<exists>B. \<forall>x\<in>dyadic_interval lo hi. \<forall>y\<in>dyadic_interval lo hi. d x y \<le> B * \<bar>x - y\<bar> powr \<gamma>"
proof -
  define r where "r = (1/2::real) powr \<gamma>"
  have r: "0 < r" "r < 1" unfolding r_def using \<gamma> by (simp_all add: powr01_less_one)
  have rpow: "r ^ n = ((1/2) ^ n) powr \<gamma>" for n
    unfolding r_def by (simp add: powr_power powr_realpow[symmetric] powr_powr mult.commute)
  have step': "d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) \<le> r ^ n"
    if "N \<le> n" "lo \<le> real_of_int k / 2 ^ n" "real_of_int (k + 1) / 2 ^ n \<le> hi" for n k
    using step[OF that] unfolding r_def .
  have up: "d x (real_of_int \<lceil>2 ^ j * x\<rceil> / 2 ^ j) \<le> r ^ Suc j / (1 - r)"
    if x: "x \<in> dyadic_interval lo hi" and j: "N \<le> j" and h: "real_of_int \<lceil>2 ^ j * x\<rceil> / 2 ^ j \<le> hi" for x j
  proof -
    have xlo: "lo \<le> x" using x by (rule dyadics_geq)
    define u where "u i = real_of_int \<lceil>2 ^ i * x\<rceil> / 2 ^ i" for i :: nat
    have ux: "x \<le> u i" for i unfolding u_def by (rule ceil_pow2_geq)
    have cases: "u (Suc i) = u i \<or> (\<exists>k. u (Suc i) = real_of_int k / 2 ^ Suc i \<and> u i = real_of_int (k + 1) / 2 ^ Suc i)" for i
    proof -
      have cc: "\<lceil>2 * 2 ^ i * x\<rceil> = 2 * \<lceil>2 ^ i * x\<rceil> \<or> \<lceil>2 * 2 ^ i * x\<rceil> = 2 * \<lceil>2 ^ i * x\<rceil> - 1"
        using ceiling_double_cases[of "2 ^ i * x"] by (simp add: mult.assoc)
      have ui: "u i = real_of_int (2 * \<lceil>2 ^ i * x\<rceil>) / 2 ^ Suc i" unfolding u_def by simp
      from cc show ?thesis
      proof
        assume "\<lceil>2 * 2 ^ i * x\<rceil> = 2 * \<lceil>2 ^ i * x\<rceil>"
        then show ?thesis using ui unfolding u_def by simp
      next
        assume c: "\<lceil>2 * 2 ^ i * x\<rceil> = 2 * \<lceil>2 ^ i * x\<rceil> - 1"
        show ?thesis
          by (rule disjI2, rule exI[of _ "\<lceil>2 * 2 ^ i * x\<rceil>"]) (use ui c in \<open>simp add: u_def\<close>)
      qed
    qed
    have mono: "u (Suc i) \<le> u i" for i
      using cases[of i] by (auto simp: divide_right_mono)
    have dec: "u i \<le> u j" if "j \<le> i" for i
      using that by (induction rule: dec_induct) (use mono order_trans in blast)+
    obtain p where p: "\<And>i. p \<le> i \<Longrightarrow> \<exists>m::int. 2 ^ i * x = real_of_int m"
      using dyadic_interval_eventually_int[OF x] by blast
    have stab: "u i = x" if pi: "p \<le> i" for i
    proof -
      obtain m where m: "2 ^ i * x = real_of_int m" using p[OF pi] by blast
      then have "x = real_of_int m / 2 ^ i" by (simp add: field_simps)
      then show ?thesis unfolding u_def m by simp
    qed
    have ulo: "lo \<le> u i" for i using xlo ux[of i] by linarith
    have uin: "u i \<in> dyadic_interval lo hi" if "j \<le> i" for i
      using dyadic_intervalI[of lo "\<lceil>2 ^ i * x\<rceil>" i hi] ulo[of i] dec[OF that] h unfolding u_def by simp
    have st: "d (u (Suc i)) (u i) \<le> r ^ Suc i" if i: "j \<le> i" for i
      using cases[of i]
    proof
      assume eq: "u (Suc i) = u i"
      show ?thesis using refl[OF uin[OF i]] eq r by simp
    next
      assume "\<exists>k. u (Suc i) = real_of_int k / 2 ^ Suc i \<and> u i = real_of_int (k + 1) / 2 ^ Suc i"
      then obtain k where k: "u (Suc i) = real_of_int k / 2 ^ Suc i" "u i = real_of_int (k + 1) / 2 ^ Suc i" by blast
      have "lo \<le> real_of_int k / 2 ^ Suc i" using ulo[of "Suc i"] k(1) by simp
      moreover have "real_of_int (k + 1) / 2 ^ Suc i \<le> hi" using dec[OF i] h k(2) unfolding u_def by simp
      ultimately show ?thesis unfolding k using step'[of "Suc i" k] j i by simp
    qed
    have "d x (u j) \<le> r ^ Suc j / (1 - r)"
      by (rule chain_geometric_bound[where u=u, OF tri less_imp_le[OF r(1)] r(2) st stab refl[OF x]])
    then show ?thesis unfolding u_def .
  qed
  have down: "d y (real_of_int \<lfloor>2 ^ j * y\<rfloor> / 2 ^ j) \<le> r ^ Suc j / (1 - r)"
    if y: "y \<in> dyadic_interval lo hi" and j: "N \<le> j" and l: "lo \<le> real_of_int \<lfloor>2 ^ j * y\<rfloor> / 2 ^ j" for y j
  proof -
    have yhi: "y \<le> hi" using y by (rule dyadics_leq)
    define v where "v i = real_of_int \<lfloor>2 ^ i * y\<rfloor> / 2 ^ i" for i :: nat
    have vy: "v i \<le> y" for i unfolding v_def by (rule floor_pow2_leq)
    have cases: "v (Suc i) = v i \<or> (\<exists>k. v (Suc i) = real_of_int (k + 1) / 2 ^ Suc i \<and> v i = real_of_int k / 2 ^ Suc i)" for i
    proof -
      have cc: "\<lfloor>2 * 2 ^ i * y\<rfloor> = 2 * \<lfloor>2 ^ i * y\<rfloor> \<or> \<lfloor>2 * 2 ^ i * y\<rfloor> = 2 * \<lfloor>2 ^ i * y\<rfloor> + 1"
        using floor_double_cases[of "2 ^ i * y"] by (simp add: mult.assoc)
      have vi: "v i = real_of_int (2 * \<lfloor>2 ^ i * y\<rfloor>) / 2 ^ Suc i" unfolding v_def by simp
      from cc show ?thesis
      proof
        assume "\<lfloor>2 * 2 ^ i * y\<rfloor> = 2 * \<lfloor>2 ^ i * y\<rfloor>"
        then show ?thesis using vi unfolding v_def by simp
      next
        assume c: "\<lfloor>2 * 2 ^ i * y\<rfloor> = 2 * \<lfloor>2 ^ i * y\<rfloor> + 1"
        show ?thesis
          by (rule disjI2, rule exI[of _ "2 * \<lfloor>2 ^ i * y\<rfloor>"]) (use vi c in \<open>simp add: v_def\<close>)
      qed
    qed
    have mono: "v i \<le> v (Suc i)" for i
      using cases[of i] by (auto simp: divide_right_mono)
    have inc: "v j \<le> v i" if "j \<le> i" for i
      using that by (induction rule: dec_induct) (use mono order_trans in blast)+
    obtain p where p: "\<And>i. p \<le> i \<Longrightarrow> \<exists>m::int. 2 ^ i * y = real_of_int m"
      using dyadic_interval_eventually_int[OF y] by blast
    have stab: "v i = y" if pi: "p \<le> i" for i
    proof -
      obtain m where m: "2 ^ i * y = real_of_int m" using p[OF pi] by blast
      then have "y = real_of_int m / 2 ^ i" by (simp add: field_simps)
      then show ?thesis unfolding v_def m by simp
    qed
    have vhi: "v i \<le> hi" for i using yhi vy[of i] by linarith
    have vin: "v i \<in> dyadic_interval lo hi" if "j \<le> i" for i
      using dyadic_intervalI[of lo "\<lfloor>2 ^ i * y\<rfloor>" i hi] vhi[of i] inc[OF that] l unfolding v_def by simp
    have st: "d (v (Suc i)) (v i) \<le> r ^ Suc i" if i: "j \<le> i" for i
      using cases[of i]
    proof
      assume eq: "v (Suc i) = v i"
      show ?thesis using refl[OF vin[OF i]] eq r by simp
    next
      assume "\<exists>k. v (Suc i) = real_of_int (k + 1) / 2 ^ Suc i \<and> v i = real_of_int k / 2 ^ Suc i"
      then obtain k where k: "v (Suc i) = real_of_int (k + 1) / 2 ^ Suc i" "v i = real_of_int k / 2 ^ Suc i" by blast
      have "lo \<le> real_of_int k / 2 ^ Suc i" using inc[OF i] l k(2) unfolding v_def by simp
      moreover have "real_of_int (k + 1) / 2 ^ Suc i \<le> hi" using vhi[of "Suc i"] k(1) by simp
      ultimately show ?thesis unfolding k using step'[of "Suc i" k] j i sym by simp
    qed
    have "d y (v j) \<le> r ^ Suc j / (1 - r)"
      by (rule chain_geometric_bound[where u=v, OF tri less_imp_le[OF r(1)] r(2) st stab refl[OF y]])
    then show ?thesis unfolding v_def .
  qed
  define B0 where "B0 = 2 / (1 - r) + 2"
  have B0: "0 \<le> B0" using r unfolding B0_def by simp
  have close: "d x y \<le> B0 * (y - x) powr \<gamma>"
    if x: "x \<in> dyadic_interval lo hi" and y: "y \<in> dyadic_interval lo hi" and xy: "x < y" "y - x \<le> (1/2) ^ N" for x y
  proof -
    have xlo: "lo \<le> x" and yhi: "y \<le> hi" using dyadics_geq[OF x] dyadics_leq[OF y] .
    obtain n where n: "N \<le> n" "(1/2) ^ Suc n < y - x" "y - x \<le> (1/2) ^ n"
      using dyadic_scale_exists[of "y - x" N] xy by auto
    define k where "k = \<lceil>2 ^ Suc n * x\<rceil>"
    define l where "l = \<lfloor>2 ^ Suc n * y\<rfloor>"
    have p: "(0::real) < 2 ^ Suc n" by simp
    have kx: "x \<le> real_of_int k / 2 ^ Suc n" unfolding k_def by (simp add: pos_le_divide_eq mult.commute)
    have ly: "real_of_int l / 2 ^ Suc n \<le> y" unfolding l_def by (simp add: divide_le_eq mult.commute)
    have k1: "real_of_int k < 2 ^ Suc n * x + 1" "2 ^ Suc n * x \<le> real_of_int k"
      unfolding k_def using ceiling_correct[of "2 ^ Suc n * x"] by linarith+
    have l1: "real_of_int l \<le> 2 ^ Suc n * y" unfolding l_def by simp
    have gap: "1 < 2 ^ Suc n * (y - x)"
    proof -
      have "(1/2::real) ^ Suc n * 2 ^ Suc n = 1" by (simp add: power_mult_distrib[symmetric])
      then show ?thesis using mult_strict_right_mono[OF n(2) p] by (simp add: mult.commute)
    qed
    have gap2: "2 ^ Suc n * (y - x) \<le> 2"
    proof -
      have "(1/2::real) ^ n * 2 ^ Suc n = 2" by (simp add: power_mult_distrib[symmetric])
      then show ?thesis using mult_right_mono[OF n(3) less_imp_le[OF p]] by (simp add: mult.commute)
    qed
    have kl: "k \<le> l"
    proof -
      have "real_of_int k \<le> 2 ^ Suc n * y" using k1(1) gap by (simp add: algebra_simps)
      then show ?thesis unfolding l_def by (simp add: le_floor_iff)
    qed
    have lk: "l \<le> k + 2"
    proof -
      have "real_of_int l \<le> real_of_int k + 2" using l1 k1(2) gap2 by (simp add: algebra_simps)
      then show ?thesis by linarith
    qed
    let ?u = "real_of_int k / 2 ^ Suc n" and ?v = "real_of_int l / 2 ^ Suc n"
    have uv: "?u \<le> ?v" using kl by (simp add: divide_right_mono)
    have ulo: "lo \<le> ?u" using xlo kx by linarith
    have vhi: "?v \<le> hi" using yhi ly by linarith
    have Nn: "N \<le> Suc n" using n(1) by simp
    have du: "d x ?u \<le> r ^ Suc (Suc n) / (1 - r)"
      using up[OF x Nn] uv vhi unfolding k_def by simp
    have dv: "d ?v y \<le> r ^ Suc (Suc n) / (1 - r)"
      using down[OF y Nn] uv ulo sym unfolding l_def by simp
    have duv: "d ?u ?v \<le> 2 * r ^ Suc n"
    proof -
      have r0: "0 \<le> r ^ Suc n" using r by simp
      consider "l = k" | "l = k + 1" | "l = k + 2" using kl lk by linarith
      then show ?thesis
      proof cases
        case 1
        have "d ?u ?u = 0" by (rule refl[OF dyadic_intervalI[OF ulo]]) (use uv vhi in simp)
        then show ?thesis using 1 r0 by simp
      next
        case 2
        have "d ?u ?v \<le> r ^ Suc n" unfolding 2 by (rule step'[OF Nn ulo]) (use vhi 2 in simp)
        then show ?thesis using r0 by simp
      next
        case 3
        let ?m = "real_of_int (k + 1) / 2 ^ Suc n"
        have mv: "?m \<le> ?v" using 3 by (simp add: divide_right_mono)
        have "?u \<le> ?m" by (rule divide_right_mono) simp_all
        then have lm: "lo \<le> ?m" using ulo by linarith
        have a: "d ?u ?m \<le> r ^ Suc n" by (rule step'[OF Nn ulo]) (use mv vhi in simp)
        have b: "d ?m ?v \<le> r ^ Suc n"
          using step'[OF Nn lm] vhi 3 by (simp add: add.assoc)
        show ?thesis using tri[where x="?u" and y="?m" and z="?v"] a b by simp
      qed
    qed
    have "d x y \<le> d x ?u + d ?u ?v + d ?v y" using tri[where x="x" and y="?u" and z="y"] tri[where x="?u" and y="?v" and z="y"] by linarith
    also have "\<dots> \<le> r ^ Suc (Suc n) / (1 - r) + 2 * r ^ Suc n + r ^ Suc (Suc n) / (1 - r)"
      using du duv dv by linarith
    also have "\<dots> \<le> B0 * r ^ Suc n"
    proof -
      have "r ^ Suc (Suc n) \<le> r ^ Suc n" using r by (simp add: mult_left_le_one_le)
      then have h: "r ^ Suc (Suc n) / (1 - r) \<le> r ^ Suc n / (1 - r)" using r by (intro divide_right_mono) auto
      have "B0 * r ^ Suc n = 2 * (r ^ Suc n / (1 - r)) + 2 * r ^ Suc n" unfolding B0_def by (simp add: algebra_simps)
      then show ?thesis using h by linarith
    qed
    also have "\<dots> \<le> B0 * (y - x) powr \<gamma>"
      unfolding rpow using n(2) \<gamma> B0 by (intro mult_left_mono powr_mono2) auto
    finally show ?thesis .
  qed
  define D where "D = B0 * r ^ N"
  have D: "0 \<le> D" unfolding D_def using B0 r by simp
  have closeD: "d x y \<le> D"
    if x: "x \<in> dyadic_interval lo hi" and y: "y \<in> dyadic_interval lo hi" and xy: "x \<le> y" "y - x \<le> (1/2) ^ N" for x y
  proof (cases "x = y")
    case True
    then show ?thesis using refl[OF x] D by simp
  next
    case False
    then have "x < y" using xy by simp
    then have "d x y \<le> B0 * (y - x) powr \<gamma>" by (rule close[OF x y _ xy(2)])
    also have "\<dots> \<le> D" unfolding D_def rpow using xy \<gamma> B0 \<open>x < y\<close> by (intro mult_left_mono powr_mono2) auto
    finally show ?thesis .
  qed
  have far: "d x y \<le> real k * D"
    if "x \<in> dyadic_interval lo hi" "y \<in> dyadic_interval lo hi" "x \<le> y" "y - x \<le> real k * (1/2) ^ N" for k x y
    using that
  proof (induction k arbitrary: x)
    case 0
    then have "x = y" by simp
    then show ?case using refl[OF "0.prems"(1)] by simp
  next
    case (Suc k)
    show ?case
    proof (cases "y - x \<le> (1/2) ^ N")
      case True
      have "d x y \<le> D" by (rule closeD) (use Suc.prems True in auto)
      also have "\<dots> \<le> real (Suc k) * D" using D by (simp add: algebra_simps)
      finally show ?thesis .
    next
      case False
      let ?p = "x + (1/2) ^ N"
      have h: "lo \<le> ?p" using dyadics_geq[OF Suc.prems(1)] by (simp add: add_increasing2)
      have h2: "?p \<le> hi" using False dyadics_leq[OF Suc.prems(2)] by linarith
      have pd: "?p \<in> dyadic_interval lo hi" by (rule dyadic_interval_add_pow2[OF Suc.prems(1) h h2])
      have a: "d x ?p \<le> D" by (rule closeD[OF Suc.prems(1) pd]) auto
      have b: "d ?p y \<le> real k * D"
        by (rule Suc.IH[OF pd Suc.prems(2)]) (use Suc.prems False in \<open>auto simp: algebra_simps\<close>)
      show ?thesis using tri[where x="x" and y="?p" and z="y"] a b by (simp add: algebra_simps)
    qed
  qed
  define Kf where "Kf = nat \<lceil>(hi - lo) * 2 ^ N\<rceil>"
  define B where "B = B0 * (1 + real Kf)"
  have holder: "d x y \<le> B * (y - x) powr \<gamma>"
    if x: "x \<in> dyadic_interval lo hi" and y: "y \<in> dyadic_interval lo hi" and xy: "x < y" for x y
  proof (cases "y - x \<le> (1/2) ^ N")
    case True
    have "d x y \<le> B0 * (y - x) powr \<gamma>" by (rule close[OF x y xy True])
    also have "\<dots> \<le> B * (y - x) powr \<gamma>" unfolding B_def using B0 by (intro mult_right_mono) (auto simp: algebra_simps)
    finally show ?thesis .
  next
    case False
    have "y - x \<le> real Kf * (1/2) ^ N"
    proof -
      have "(hi - lo) * 2 ^ N \<le> real Kf" unfolding Kf_def by (rule real_nat_ceiling_ge)
      then have "(hi - lo) * 2 ^ N * (1/2) ^ N \<le> real Kf * (1/2) ^ N" by (rule mult_right_mono) simp
      then have "hi - lo \<le> real Kf * (1/2) ^ N" by (simp add: power_mult_distrib[symmetric] mult.assoc)
      then show ?thesis using dyadics_geq[OF x] dyadics_leq[OF y] by linarith
    qed
    then have "d x y \<le> real Kf * D" by (rule far[OF x y less_imp_le[OF xy]])
    also have "\<dots> \<le> real Kf * B0 * (y - x) powr \<gamma>"
      unfolding D_def rpow using False \<gamma> B0 by (simp add: mult.assoc; intro mult_left_mono powr_mono2) auto
    also have "\<dots> \<le> B * (y - x) powr \<gamma>" unfolding B_def using B0 by (intro mult_right_mono) (auto simp: algebra_simps)
    finally show ?thesis .
  qed
  show ?thesis
  proof (intro exI[of _ B] ballI)
    fix x y assume x: "x \<in> dyadic_interval lo hi" and y: "y \<in> dyadic_interval lo hi"
    consider "x < y" | "x = y" | "y < x" by linarith
    then show "d x y \<le> B * \<bar>x - y\<bar> powr \<gamma>"
    proof cases
      case 1 then show ?thesis using holder[of x y] x y by (simp add: abs_minus_commute)
    next
      case 2 then show ?thesis using refl[OF x] by simp
    next
      case 3 then show ?thesis using holder[of y x] x y sym[of x y] by simp
    qed
  qed
qed

subsection \<open>The probabilistic estimate\<close>

lemma half_pow_powr: "((1/2::real) ^ n) powr s = ((1/2) powr s) ^ n"
  by (simp add: powr_power powr_realpow[symmetric] powr_powr mult.commute)

lemma (in prob_space) kolmogorov_dyadic_holder:
  fixes d :: "real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and a \<beta> C \<gamma> lo hi :: real
  assumes meas: "\<And>x y. d x y \<in> borel_measurable M"
    and nonneg: "\<And>x y w. 0 \<le> d x y w"
    and sym: "\<And>x y w. d x y w = d y x w"
    and tri: "\<And>x y z w. d x z w \<le> d x y w + d y z w"
    and pos: "0 < a" "0 < \<beta>" "0 \<le> C"
    and moment: "\<And>x y. x \<in> {lo..hi} \<Longrightarrow> y \<in> {lo..hi} \<Longrightarrow>
       (\<integral>\<^sup>+w. ennreal (d x y w powr a) \<partial>M) \<le> ennreal (C * \<bar>x - y\<bar> powr (1 + \<beta>))"
    and \<gamma>: "0 < \<gamma>" "\<gamma> < \<beta> / a"
  shows "AE w in M. \<exists>B. \<forall>x\<in>dyadic_interval lo hi. \<forall>y\<in>dyadic_interval lo hi.
            d x y w \<le> B * \<bar>x - y\<bar> powr \<gamma>"
proof -
  define r where "r = (1/2::real) powr \<gamma>"
  define \<theta> where "\<theta> = \<beta> - \<gamma> * a"
  define q where "q = (1/2::real) powr \<theta>"
  have \<theta>: "0 < \<theta>" using \<gamma>(2) pos(1) unfolding \<theta>_def by (simp add: field_simps)
  have q: "0 < q" "q < 1" unfolding q_def using \<theta> by (simp_all add: powr01_less_one)
  have refl_AE: "AE w in M. \<forall>x\<in>dyadic_interval lo hi. d x x w = 0"
  proof (rule AE_ball_countable')
    show "countable (dyadic_interval lo hi)" by simp
    fix x assume "x \<in> dyadic_interval lo hi"
    then have x: "x \<in> {lo..hi}" using dyadics_geq dyadics_leq by auto
    have m: "(\<lambda>w. ennreal (d x x w powr a)) \<in> borel_measurable M" using meas by measurable
    have "(\<integral>\<^sup>+w. ennreal (d x x w powr a) \<partial>M) \<le> 0" using moment[of x x] x by simp
    then have "(\<integral>\<^sup>+w. ennreal (d x x w powr a) \<partial>M) = 0" by simp
    then have "AE w in M. ennreal (d x x w powr a) = 0" by (simp add: nn_integral_0_iff_AE[OF m])
    then show "AE w in M. d x x w = 0"
    proof eventually_elim
      fix w assume "ennreal (d x x w powr a) = 0"
      then have "d x x w powr a \<le> 0" by (simp add: ennreal_eq_0_iff)
      then show "d x x w = 0" using nonneg[of x x w] by (cases "d x x w = 0") auto
    qed
  qed
  define K where "K n = {k::int. lo \<le> real_of_int k / 2 ^ n \<and> real_of_int (k + 1) / 2 ^ n \<le> hi}" for n :: nat
  define E where "E n = (\<Union>k\<in>K n. {w \<in> space M. r ^ n \<le> d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) w})" for n
  have Ksub: "K n \<subseteq> {\<lceil>lo * 2 ^ n\<rceil> .. \<lfloor>hi * 2 ^ n\<rfloor> - 1}" for n
  proof
    fix k assume "k \<in> K n"
    then have k: "lo * 2 ^ n \<le> real_of_int k" "real_of_int k + 1 \<le> hi * 2 ^ n"
      unfolding K_def by (simp_all add: field_simps)
    then have "\<lceil>lo * 2 ^ n\<rceil> \<le> k" "k + 1 \<le> \<lfloor>hi * 2 ^ n\<rfloor>"
      by (simp_all add: ceiling_le_iff le_floor_iff)
    then show "k \<in> {\<lceil>lo * 2 ^ n\<rceil> .. \<lfloor>hi * 2 ^ n\<rfloor> - 1}" by simp
  qed
  have finK: "finite (K n)" for n by (rule finite_subset[OF Ksub]) simp
  have cardK: "real (card (K n)) \<le> (\<bar>hi - lo\<bar> + 1) * 2 ^ n" for n
  proof -
    have "card (K n) \<le> card {\<lceil>lo * 2 ^ n\<rceil> .. \<lfloor>hi * 2 ^ n\<rfloor> - 1}" by (rule card_mono[OF _ Ksub]) simp
    also have "\<dots> = nat (\<lfloor>hi * 2 ^ n\<rfloor> - \<lceil>lo * 2 ^ n\<rceil>)" by simp
    finally have c: "real (card (K n)) \<le> real (nat (\<lfloor>hi * 2 ^ n\<rfloor> - \<lceil>lo * 2 ^ n\<rceil>))" by simp
    have "real (nat (\<lfloor>hi * 2 ^ n\<rfloor> - \<lceil>lo * 2 ^ n\<rceil>)) \<le> max 0 (hi * 2 ^ n - lo * 2 ^ n)"
    proof (cases "\<lfloor>hi * 2 ^ n\<rfloor> - \<lceil>lo * 2 ^ n\<rceil> \<le> 0")
      case False
      have f1: "real_of_int \<lfloor>hi * 2 ^ n\<rfloor> \<le> hi * 2 ^ n" "lo * 2 ^ n \<le> real_of_int \<lceil>lo * 2 ^ n\<rceil>" by simp_all
      have "real (nat (\<lfloor>hi * 2 ^ n\<rfloor> - \<lceil>lo * 2 ^ n\<rceil>)) = real_of_int \<lfloor>hi * 2 ^ n\<rfloor> - real_of_int \<lceil>lo * 2 ^ n\<rceil>"
        using False by (simp add: of_nat_nat)
      then show ?thesis using f1 by linarith
    qed simp
    also have "\<dots> \<le> (\<bar>hi - lo\<bar> + 1) * 2 ^ n"
    proof (rule max.boundedI)
      have "(hi - lo) * 2 ^ n \<le> (\<bar>hi - lo\<bar> + 1) * 2 ^ n" by (rule mult_right_mono) simp_all
      then show "hi * 2 ^ n - lo * 2 ^ n \<le> (\<bar>hi - lo\<bar> + 1) * 2 ^ n" by (simp add: left_diff_distrib)
    qed simp
    finally show ?thesis using c by linarith
  qed
  have Em: "E n \<in> sets M" for n unfolding E_def using finK meas by measurable
  have single: "emeasure M {w \<in> space M. r ^ n \<le> d x y w} \<le> ennreal (C * q ^ n / 2 ^ n)"
    if xy: "x \<in> {lo..hi}" "y \<in> {lo..hi}" "\<bar>x - y\<bar> = (1/2) ^ n" for x y n
  proof -
    have r0: "0 < r" unfolding r_def by simp
    then have rn: "0 < r ^ n" by simp
    have mono: "mono_on (range (d x y) \<union> {0<..}) (\<lambda>z::real. ennreal (z powr a))"
      by (rule mono_onI) (use pos(1) nonneg in \<open>auto intro!: ennreal_leI powr_mono2\<close>)
    have "emeasure M {w \<in> space M. r ^ n \<le> d x y w} \<le> (\<integral>\<^sup>+w. ennreal (d x y w powr a) \<partial>M) / ennreal ((r ^ n) powr a)"
      by (rule nn_integral_Markov_inequality_extended[OF mono _ rn _ meas]) (use r0 in simp_all)
    also have "\<dots> \<le> ennreal (C * \<bar>x - y\<bar> powr (1 + \<beta>)) / ennreal ((r ^ n) powr a)"
      by (rule divide_right_mono_ennreal[OF moment[OF xy(1,2)]])
    also have "\<dots> = ennreal (C * \<bar>x - y\<bar> powr (1 + \<beta>) / (r ^ n) powr a)"
      using rn r0 pos by (intro divide_ennreal) auto
    also have "C * \<bar>x - y\<bar> powr (1 + \<beta>) / (r ^ n) powr a = C * q ^ n / 2 ^ n"
    proof -
      have a1: "\<bar>x - y\<bar> powr (1 + \<beta>) = ((1/2) powr (1 + \<beta>)) ^ n" unfolding xy(3) by (rule half_pow_powr)
      have a2: "(r ^ n) powr a = ((1/2) powr (\<gamma> * a)) ^ n"
        unfolding r_def half_pow_powr[symmetric] by (simp add: powr_powr)
      have a3: "(1/2) powr (1 + \<beta>) = (1/2) powr (\<gamma> * a) * (q / 2)"
      proof -
        have "(1/2::real) powr (\<gamma> * a + (\<beta> - \<gamma> * a) + 1) = (1/2) powr (\<gamma> * a) * (1/2) powr (\<beta> - \<gamma> * a) * (1/2) powr 1"
          by (simp only: powr_add)
        then show ?thesis unfolding q_def \<theta>_def by (simp add: add.commute)
      qed
      show ?thesis unfolding a1 a2 a3 by (simp add: power_mult_distrib power_divide)
    qed
    finally show ?thesis .
  qed
  have Ebound: "measure M (E n) \<le> C * (\<bar>hi - lo\<bar> + 1) * q ^ n" for n
  proof -
    have "emeasure M (E n) \<le> (\<Sum>k\<in>K n. emeasure M {w \<in> space M. r ^ n \<le> d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) w})"
    proof -
      have mset: "{w \<in> space M. c \<le> d x y w} \<in> sets M" for x y c using meas by measurable
      show ?thesis unfolding E_def by (rule emeasure_subadditive_finite[OF finK]) (use mset in blast)
    qed
    also have "\<dots> \<le> (\<Sum>k\<in>K n. ennreal (C * q ^ n / 2 ^ n))"
    proof (rule sum_mono)
      fix k assume "k \<in> K n"
      then have k: "lo \<le> real_of_int k / 2 ^ n" "real_of_int (k + 1) / 2 ^ n \<le> hi" unfolding K_def by simp_all
      have kk: "real_of_int k / 2 ^ n \<le> real_of_int (k + 1) / 2 ^ n" by (simp add: divide_right_mono)
      show "emeasure M {w \<in> space M. r ^ n \<le> d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) w} \<le> ennreal (C * q ^ n / 2 ^ n)"
        by (rule single) (use k kk in \<open>auto simp: field_simps power_one_over\<close>)
    qed
    also have "\<dots> = ennreal (real (card (K n)) * (C * q ^ n / 2 ^ n))"
      using pos q by (simp add: ennreal_of_nat_eq_real_of_nat ennreal_mult'[symmetric])
    also have "\<dots> \<le> ennreal (C * (\<bar>hi - lo\<bar> + 1) * q ^ n)"
    proof (rule ennreal_leI)
      have "real (card (K n)) * (C * q ^ n / 2 ^ n) \<le> (\<bar>hi - lo\<bar> + 1) * 2 ^ n * (C * q ^ n / 2 ^ n)"
        using cardK[of n] pos q by (intro mult_right_mono) auto
      then show "real (card (K n)) * (C * q ^ n / 2 ^ n) \<le> C * (\<bar>hi - lo\<bar> + 1) * q ^ n" by (simp add: algebra_simps)
    qed
    finally show ?thesis using pos q by (simp add: emeasure_eq_measure)
  qed
  have BC: "AE w in M. \<forall>\<^sub>F n in sequentially. w \<in> space M - E n"
  proof (rule borel_cantelli_AE1[OF Em])
    show "emeasure M (E n) < \<infinity>" for n by (simp add: emeasure_eq_measure)
    show "summable (\<lambda>n. measure M (E n))"
    proof (rule summable_comparison_test'[where N=0])
      show "summable (\<lambda>n. C * (\<bar>hi - lo\<bar> + 1) * q ^ n)" using q by (intro summable_mult summable_geometric) simp
      show "norm (measure M (E n)) \<le> C * (\<bar>hi - lo\<bar> + 1) * q ^ n" for n using Ebound[of n] by simp
    qed
  qed
  show ?thesis
    using BC refl_AE
  proof eventually_elim
    fix w assume ev: "\<forall>\<^sub>F n in sequentially. w \<in> space M - E n"
      and rf: "\<forall>x\<in>dyadic_interval lo hi. d x x w = 0"
    obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> w \<in> space M - E n" using ev unfolding eventually_sequentially by blast
    show "\<exists>B. \<forall>x\<in>dyadic_interval lo hi. \<forall>y\<in>dyadic_interval lo hi. d x y w \<le> B * \<bar>x - y\<bar> powr \<gamma>"
    proof (rule dyadic_chaining[where d="\<lambda>x y. d x y w" and N=N])
      show "\<And>x y. 0 \<le> d x y w" "\<And>x y. d x y w = d y x w" "\<And>x y z. d x z w \<le> d x y w + d y z w"
        using nonneg sym tri by blast+
      show "\<And>x. x \<in> dyadic_interval lo hi \<Longrightarrow> d x x w = 0" using rf by auto
      show "0 < \<gamma>" by (rule \<gamma>(1))
      fix n k assume n: "N \<le> n" and k: "lo \<le> real_of_int k / 2 ^ n" "real_of_int (k + 1) / 2 ^ n \<le> hi"
      have "k \<in> K n" unfolding K_def using k by simp
      moreover have "w \<in> space M" "w \<notin> E n" using N[OF n] by auto
      ultimately have "\<not> r ^ n \<le> d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) w"
        unfolding E_def by blast
      then show "d (real_of_int k / 2 ^ n) (real_of_int (k + 1) / 2 ^ n) w \<le> ((1/2) powr \<gamma>) ^ n"
        unfolding r_def by simp
    qed
  qed
qed

end
