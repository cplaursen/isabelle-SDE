theory Ito_Multi_Formula
  imports Ito_Vector_Integral Ito_Multi_Covariation
begin

section \<open>The multivariate Itô formula for one driver\<close>

subsection \<open>Common subsequences\<close>

lemma finite_subseq_refine:
  fixes P :: "'i \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool"
  assumes S: "finite S"
    and step: "\<And>i r. i \<in> S \<Longrightarrow> strict_mono r \<Longrightarrow> \<exists>q::nat \<Rightarrow> nat. strict_mono q \<and> P i (r \<circ> q)"
    and sub: "\<And>i r (q::nat \<Rightarrow> nat). i \<in> S \<Longrightarrow> P i r \<Longrightarrow> strict_mono q \<Longrightarrow> P i (r \<circ> q)"
  obtains r where "strict_mono r" "\<And>i. i \<in> S \<Longrightarrow> P i r"
proof -
  have "\<exists>r. strict_mono r \<and> (\<forall>i\<in>S'. P i r)" if "S' \<subseteq> S" for S'
    using finite_subset[OF that S] that
  proof (induction S' rule: finite_induct)
    case empty
    show ?case by (rule exI[of _ id]) (simp add: strict_mono_def)
  next
    case (insert x S')
    then obtain r where r: "strict_mono r" "\<forall>i\<in>S'. P i r" by blast
    obtain q where q: "strict_mono q" "P x (r \<circ> q)" using step[of x r] r(1) insert.prems by blast
    have "strict_mono (r \<circ> q)" using r(1) q(1) by (simp add: strict_mono_def)
    moreover have "\<forall>i\<in>insert x S'. P i (r \<circ> q)" using q(2) r(2) sub[OF _ _ q(1)] insert.prems by blast
    ultimately show ?case by blast
  qed
  then show thesis using that by blast
qed

subsection \<open>Second-order Taylor expansion along a segment\<close>

text \<open>The spatial derivatives are Fréchet derivatives: the first is a
  bounded linear functional and the second a bounded bilinear form, given
  as a bounded linear map into the functionals.\<close>

lemma md_taylor_segment:
  fixes f :: "'v::real_normed_vector \<Rightarrow> real"
  assumes dx: "\<And>u. (f has_derivative blinfun_apply (Df u)) (at u)"
    and dxx: "\<And>u. (Df has_derivative blinfun_apply (D2f u)) (at u)"
  obtains \<theta> where "\<theta> \<in> {0..1}"
    "f z = f x + Df x (z - x) + D2f (x + \<theta> *\<^sub>R (z - x)) (z - x) (z - x) / 2"
proof (cases "z = x")
  case True
  show thesis by (rule that[of 0]) (simp_all add: True)
next
  case False
  let ?h = "z - x"
  let ?p = "\<lambda>\<theta>::real. x + \<theta> *\<^sub>R ?h"
  let ?D = "\<lambda>m::nat. if m = 0 then (\<lambda>\<theta>. f (?p \<theta>)) else if m = 1 then (\<lambda>\<theta>. Df (?p \<theta>) ?h)
    else (\<lambda>\<theta>. D2f (?p \<theta>) ?h ?h)"
  have path: "(?p has_derivative (\<lambda>d. d *\<^sub>R ?h)) (at \<theta>)" for \<theta>
    by (auto intro!: derivative_eq_intros)
  have d0: "((\<lambda>\<theta>. f (?p \<theta>)) has_real_derivative Df (?p \<theta>) ?h) (at \<theta>)" for \<theta>
    unfolding has_field_derivative_def
    by (rule has_derivative_eq_rhs[OF has_derivative_compose[OF path dx]])
      (simp add: fun_eq_iff blinfun.scaleR_right)
  have d1: "((\<lambda>\<theta>. Df (?p \<theta>) ?h) has_real_derivative D2f (?p \<theta>) ?h ?h) (at \<theta>)" for \<theta>
    unfolding has_field_derivative_def
    by (rule has_derivative_eq_rhs[OF blinfun.FDERIV[OF has_derivative_compose[OF path dxx] has_derivative_const[of ?h]]])
      (simp add: fun_eq_iff blinfun.scaleR_right blinfun.scaleR_left)
  have der: "\<forall>m t. m < 2 \<and> 0 \<le> t \<and> t \<le> 1 \<longrightarrow> (?D m has_real_derivative ?D (Suc m) t) (at t)"
    using d0 d1 by (auto simp: numeral_2_eq_2 less_Suc_eq)
  obtain t where t: "0 < t" "t < 1"
    and eq: "?D 0 1 = (\<Sum>m<2. ?D m 0 / fact m * (1 - 0) ^ m) + ?D 2 t / fact 2 * (1 - 0) ^ 2"
    using Taylor[of 2 ?D "?D 0" 0 1 0 1, OF _ refl der] by auto
  show thesis
    by (rule that[of t]) (use t eq in \<open>auto simp: numeral_2_eq_2\<close>)
qed

lemma blinfun_bilinear_bound:
  fixes L :: "'v::real_normed_vector \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
  shows "\<bar>L h k\<bar> \<le> norm L * norm h * norm k"
proof -
  have "\<bar>L h k\<bar> \<le> norm (L h) * norm k" using norm_blinfun[of "L h" k] by simp
  also have "\<dots> \<le> norm L * norm h * norm k"
    by (intro mult_right_mono norm_blinfun) simp
  finally show ?thesis .
qed

text \<open>A bilinear form evaluated on a vector, expanded in the basis.\<close>
lemma blinfun_bilinear_Basis:
  fixes L :: "'v::euclidean_space \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
  shows "L h k = (\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. (h \<bullet> b) * (k \<bullet> c) * L b c)"
proof -
  have "L h k = L (\<Sum>b\<in>Basis. (h \<bullet> b) *\<^sub>R b) (\<Sum>c\<in>Basis. (k \<bullet> c) *\<^sub>R c)"
    by (simp only: euclidean_representation)
  also have "\<dots> = (\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. (h \<bullet> b) * (k \<bullet> c) * L b c)"
    by (simp add: blinfun.sum_left blinfun.sum_right blinfun.scaleR_left blinfun.scaleR_right
        sum_distrib_left mult.assoc) (subst sum.swap, simp add: ac_simps)
  finally show ?thesis .
qed

lemma blinfun_linear_Basis:
  fixes L :: "'v::euclidean_space \<Rightarrow>\<^sub>L real"
  shows "L h = (\<Sum>b\<in>Basis. (h \<bullet> b) * L b)"
proof -
  have "L h = L (\<Sum>b\<in>Basis. (h \<bullet> b) *\<^sub>R b)" by (simp only: euclidean_representation)
  then show ?thesis by (simp add: blinfun.sum_right blinfun.scaleR_right)
qed

lemma norm_square_Basis:
  fixes h :: "'v::euclidean_space"
  shows "(norm h)^2 = (\<Sum>b\<in>Basis. (h \<bullet> b)^2)"
  unfolding power2_norm_eq_inner by (subst euclidean_inner) (simp add: power2_eq_square)

subsection \<open>Deterministic capped Taylor expansion in several variables\<close>

definition md_capped_qvar :: "real \<Rightarrow> (real \<Rightarrow> 'v::real_normed_vector) \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "md_capped_qvar T Y n t =
    (let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in \<Sum>k<2^n. (norm (Y (c (Suc k)) - Y (c k)))^2)"

definition md_taylor_remainder ::
  "real \<Rightarrow> (real \<Rightarrow> 'v::real_normed_vector) \<Rightarrow> (real \<Rightarrow> 'v \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> 'v \<Rightarrow> real) \<Rightarrow>
    (real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real) \<Rightarrow> (real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real) \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "md_taylor_remainder T Y f ft Df D2f n t =
    (let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. (f (c (Suc k)) (Y (c (Suc k))) - f (c k) (Y (c (Suc k))) - ft (c k) (Y (c k)) * (c (Suc k) - c k)) +
        (f (c k) (Y (c (Suc k))) - f (c k) (Y (c k)) - blinfun_apply (Df (c k) (Y (c k))) (Y (c (Suc k)) - Y (c k)) -
          blinfun_apply (blinfun_apply (D2f (c k) (Y (c k))) (Y (c (Suc k)) - Y (c k))) (Y (c (Suc k)) - Y (c k)) / 2))"

lemma md_capped_taylor_telescope:
  fixes Y :: "real \<Rightarrow> 'v::real_normed_vector" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
  assumes t: "t \<in> {0..T}"
  shows "f t (Y t) - f 0 (Y 0) =
    capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s)) id n t +
    (let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. Df (c k) (Y (c k)) (Y (c (Suc k)) - Y (c k))) +
    (let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. D2f (c k) (Y (c k)) (Y (c (Suc k)) - Y (c k)) (Y (c (Suc k)) - Y (c k))) / 2 +
    md_taylor_remainder T Y f ft Df D2f n t"
proof -
  let ?c = "\<lambda>k::nat. min t (T * real k / 2^n)"
  let ?F = "\<lambda>k. f (?c k) (Y (?c k))"
  let ?A = "\<lambda>k. ft (?c k) (Y (?c k)) * (?c (Suc k) - ?c k)"
  let ?B = "\<lambda>k. Df (?c k) (Y (?c k)) (Y (?c (Suc k)) - Y (?c k))"
  let ?C = "\<lambda>k. D2f (?c k) (Y (?c k)) (Y (?c (Suc k)) - Y (?c k)) (Y (?c (Suc k)) - Y (?c k))"
  let ?R = "\<lambda>k. (f (?c (Suc k)) (Y (?c (Suc k))) - f (?c k) (Y (?c (Suc k))) - ft (?c k) (Y (?c k)) * (?c (Suc k) - ?c k)) +
        (f (?c k) (Y (?c (Suc k))) - f (?c k) (Y (?c k)) - Df (?c k) (Y (?c k)) (Y (?c (Suc k)) - Y (?c k)) -
          D2f (?c k) (Y (?c k)) (Y (?c (Suc k)) - Y (?c k)) (Y (?c (Suc k)) - Y (?c k)) / 2)"
  have c: "?c 0 = 0" "?c (2^n) = t" using t by (simp_all add: min.absorb1 min.absorb2)
  have "f t (Y t) - f 0 (Y 0) = (\<Sum>k<2^n. ?F (Suc k) - ?F k)"
    by (simp only: sum_lessThan_telescope[where f="?F"] c)
  also have "\<dots> = (\<Sum>k<2^n. ?A k + ?B k + ?C k / 2 + ?R k)"
    by (rule sum.cong[OF refl]) (simp add: algebra_simps)
  also have "\<dots> = (\<Sum>k<2^n. ?A k) + (\<Sum>k<2^n. ?B k) + (\<Sum>k<2^n. ?C k) / 2 + (\<Sum>k<2^n. ?R k)"
    by (simp only: sum.distrib sum_divide_distrib)
  finally show ?thesis
    unfolding capped_dyadic_stieltjes_sum_def md_taylor_remainder_def Let_def using t by simp
qed

context
begin

private lemma md_taylor_time_witness:
  assumes pq: "p \<le> q" and der: "\<And>s. s \<in> {p..q} \<Longrightarrow> ((\<lambda>u. f u z) has_real_derivative ft s z) (at s)"
  obtains s where "s \<in> {p..q}" "f q z - f p z - ft p x * (q - p) = (ft s z - ft p x) * (q - p)"
proof (cases "p = q")
  case True
  show thesis by (rule that[of p]) (simp_all add: True)
next
  case False
  then have lt: "p < q" using pq by simp
  obtain s where s: "p < s" "s < q" and eq: "f q z - f p z = (q - p) * ft s z"
    using MVT2[OF lt, of "\<lambda>u. f u z" "\<lambda>s. ft s z"] der by auto
  show thesis by (rule that[of s]) (use s eq in \<open>auto simp: algebra_simps\<close>)
qed

lemma md_capped_taylor_remainder_bound:
  fixes Y :: "real \<Rightarrow> 'v::real_normed_vector" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
  assumes t: "t \<in> {0..T}" and Y: "Y ` {0..T} \<subseteq> K" and K: "convex K"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and path_osc: "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s \<le> T / 2^n \<Longrightarrow> dist (Y u) (Y s) \<le> hY"
    and time_osc: "\<And>s u x z. (s,x) \<in> {0..T} \<times> K \<Longrightarrow> (u,z) \<in> {0..T} \<times> K \<Longrightarrow>
      dist (u,z) (s,x) \<le> T / 2^n + hY \<Longrightarrow> dist (ft u z) (ft s x) \<le> bt"
    and space_osc: "\<And>s x z. (s,x) \<in> {0..T} \<times> K \<Longrightarrow> (s,z) \<in> {0..T} \<times> K \<Longrightarrow>
      dist z x \<le> hY \<Longrightarrow> dist (D2f s z) (D2f s x) \<le> bx"
  shows "\<bar>md_taylor_remainder T Y f ft Df D2f n t\<bar> \<le> bt * T + bx / 2 * md_capped_qvar T Y n t"
proof -
  let ?p = "\<lambda>k::nat. T * real k / 2^n"
  let ?c = "\<lambda>k. min t (?p k)"
  let ?x = "\<lambda>k. Y (?c k)"
  let ?d = "\<lambda>k. ?c (Suc k) - ?c k" and ?e = "\<lambda>k. ?x (Suc k) - ?x k"
  let ?rt = "\<lambda>k. f (?c (Suc k)) (?x (Suc k)) - f (?c k) (?x (Suc k)) - ft (?c k) (?x k) * ?d k"
  let ?rx = "\<lambda>k. f (?c k) (?x (Suc k)) - f (?c k) (?x k) - Df (?c k) (?x k) (?e k) -
    D2f (?c k) (?x k) (?e k) (?e k) / 2"
  have T: "0 \<le> T" using t by auto
  have p: "mono ?p" using T by (intro monoI) (simp add: divide_right_mono mult_left_mono)
  have c: "mono ?c" by (intro monoI min.mono order_refl monoD[OF p])
  have cv: "?c k \<in> {0..T}" for k using t T by auto
  then have xv: "?x k \<in> K" for k using Y by blast
  have step: "0 \<le> ?d k" "?d k \<le> T / 2^n" for k
  proof -
    show "0 \<le> ?d k" using monoD[OF c, of k "Suc k"] by simp
    have "?d k \<le> ?p (Suc k) - ?p k" using monoD[OF p, of k "Suc k"] by (auto simp: min_def)
    also have "\<dots> = T / 2^n" by (simp add: diff_divide_distrib[symmetric] algebra_simps)
    finally show "?d k \<le> T / 2^n" .
  qed
  have cell: "\<bar>?rt k + ?rx k\<bar> \<le> bt * ?d k + bx / 2 * (norm (?e k))^2" for k
  proof -
    let ?a = "?c k" and ?b = "?c (Suc k)" and ?y = "?x k" and ?z = "?x (Suc k)"
    have ev: "dist ?z ?y \<le> hY" by (rule path_osc[OF cv cv]) (simp only: dist_real_def abs_of_nonneg[OF step(1)] step(2))
    obtain s where s: "s \<in> {?a..?b}" and rt: "?rt k = (ft s ?z - ft ?a ?y) * ?d k"
    proof (rule md_taylor_time_witness)
      show "?a \<le> ?b" by (rule monoD[OF c]) simp
      show "((\<lambda>u. f u ?z) has_real_derivative ft s ?z) (at s)" if "s \<in> {?a..?b}" for s
        by (rule dt) (use cv[of k] cv[of "Suc k"] that in auto)
    qed
    obtain \<theta> where \<theta>: "\<theta> \<in> {0..1}"
      and tay: "f ?a ?z = f ?a ?y + Df ?a ?y (?z - ?y) + D2f ?a (?y + \<theta> *\<^sub>R (?z - ?y)) (?z - ?y) (?z - ?y) / 2"
      by (rule md_taylor_segment[where f="f ?a" and Df="Df ?a" and D2f="D2f ?a", OF dx[OF cv] dxx[OF cv]])
    let ?u = "?y + \<theta> *\<^sub>R (?z - ?y)"
    have uK: "?u \<in> K"
    proof -
      have "?u = (1 - \<theta>) *\<^sub>R ?y + \<theta> *\<^sub>R ?z" by (simp add: algebra_simps)
      then show ?thesis using convexD[OF K xv[of k] xv[of "Suc k"], of "1 - \<theta>" \<theta>] \<theta> by simp
    qed
    have uv: "dist ?u ?y \<le> hY"
    proof -
      have "dist ?u ?y = \<theta> * norm (?z - ?y)" using \<theta> by (simp add: dist_norm)
      also have "\<dots> \<le> norm (?z - ?y)" using \<theta> by (simp add: mult_left_le_one_le)
      finally show ?thesis using ev by (simp add: dist_norm)
    qed
    have rx: "?rx k = (D2f ?a ?u - D2f ?a ?y) (?e k) (?e k) / 2"
      using tay by (simp add: blinfun.diff_left diff_divide_distrib)
    have sr: "s \<in> {0..T}" using s cv[of k] cv[of "Suc k"] by auto
    have sd: "dist s ?a \<le> T / 2^n" using s step(2)[of k] by (auto simp: dist_real_def)
    have dis: "dist (s,?z) (?a,?y) \<le> T / 2^n + hY"
      unfolding dist_Pair_Pair by (rule order_trans[OF sqrt_sum_squares_le_sum add_mono[OF sd ev]]) simp_all
    have at: "\<bar>ft s ?z - ft ?a ?y\<bar> \<le> bt"
      unfolding dist_real_def[symmetric]
      by (rule time_osc[OF _ _ dis]) (use cv[of k] xv[of k] xv[of "Suc k"] sr in simp_all)
    have ax: "norm (D2f ?a ?u - D2f ?a ?y) \<le> bx"
      unfolding dist_norm[symmetric] by (rule space_osc) (use cv[of k] xv[of k] uK uv in auto)
    have "\<bar>?rx k\<bar> \<le> norm (D2f ?a ?u - D2f ?a ?y) * norm (?e k) * norm (?e k) / 2"
      unfolding rx abs_divide by (simp only: abs_numeral, intro divide_right_mono blinfun_bilinear_bound) simp
    also have "\<dots> \<le> bx / 2 * (norm (?e k))^2"
      using mult_right_mono[OF ax, of "norm (?e k) * norm (?e k)"] by (simp add: power2_eq_square mult.assoc)
    finally have bx: "\<bar>?rx k\<bar> \<le> bx / 2 * (norm (?e k))^2" .
    have "\<bar>?rt k\<bar> \<le> bt * ?d k"
      unfolding rt abs_mult abs_of_nonneg[OF step(1)] by (intro mult_right_mono at step(1))
    then show ?thesis using bx by linarith
  qed
  have ends: "?c 0 = 0" "?c (2^n) = t" using t by (simp_all add: min.absorb1 min.absorb2)
  have "\<bar>(\<Sum>k<2^n. ?rt k + ?rx k)\<bar> \<le> (\<Sum>k<2^n. \<bar>?rt k + ?rx k\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>k<2^n. bt * ?d k + bx / 2 * (norm (?e k))^2)" by (intro sum_mono cell)
  also have "\<dots> = bt * t + bx / 2 * md_capped_qvar T Y n t"
    unfolding sum.distrib sum_distrib_left[symmetric] md_capped_qvar_def Let_def
    by (simp only: sum_lessThan_telescope[where f="?c"] ends diff_zero)
  also have "\<dots> \<le> bt * T + bx / 2 * md_capped_qvar T Y n t"
  proof (intro add_right_mono mult_left_mono)
    show "t \<le> T" using t by simp
    have "0 \<le> hY" using path_osc[OF cv[of 0] cv[of 0]] T by simp
    then have "dist (ft 0 (Y 0)) (ft 0 (Y 0)) \<le> bt"
      by (intro time_osc) (use cv[of 0] xv[of 0] T ends in auto)
    then show "0 \<le> bt" by simp
  qed
  finally show ?thesis unfolding md_taylor_remainder_def Let_def .
qed

end

lemma md_capped_taylor_remainder_uniform:
  fixes Y :: "real \<Rightarrow> 'v::euclidean_space" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
  assumes T: "0 \<le> T" and Y: "continuous_on {0..T} Y" "Y ` {0..T} \<subseteq> cball 0 R"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "continuous_on ({0..T} \<times> cball 0 R) (case_prod ft)"
    and cxx: "continuous_on ({0..T} \<times> cball 0 R) (case_prod D2f)"
    and r: "strict_mono r"
    and B: "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. md_capped_qvar T Y (r j) t \<le> B"
  shows "uniform_limit {0..T} (\<lambda>j t. md_taylor_remainder T Y f ft Df D2f (r j) t) (\<lambda>_. 0) sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  let ?Q = "\<lambda>j t. md_capped_qvar T Y (r j) t"
  let ?D = "{0..T} \<times> cball (0::'v) R"
  let ?C = "T + \<bar>B\<bar> + 1"
  let ?a = "e / ?C"
  have C: "0 < ?C" using T by simp
  have a: "0 < ?a" using C e by simp
  have scale: "?a * T + ?a / 2 * B < e"
  proof -
    have "T + B / 2 < ?C" using abs_ge_self[of B] abs_ge_zero[of B] by linarith
    then have "?a * (T + B / 2) < ?a * ?C" by (rule mult_strict_left_mono[OF _ a])
    then have "?a * (T + B / 2) < e"
      by (simp only: times_divide_eq_left nonzero_mult_div_cancel_right[OF less_imp_neq[OF C, symmetric]])
    then show ?thesis by (simp only: distrib_left times_divide_eq_left times_divide_eq_right)
  qed
  have D: "compact ?D" by (intro compact_Times compact_Icc compact_cball)
  obtain dtol where dtol: "0 < dtol"
    and tosc: "\<And>v u. v \<in> ?D \<Longrightarrow> u \<in> ?D \<Longrightarrow> dist u v < dtol \<Longrightarrow> dist (case_prod ft u) (case_prod ft v) < ?a"
    using compact_uniformly_continuous[OF ct D, unfolded uniformly_continuous_on_def, rule_format, OF a] by blast
  obtain xtol where xtol: "0 < xtol"
    and xosc: "\<And>v u. v \<in> ?D \<Longrightarrow> u \<in> ?D \<Longrightarrow> dist u v < xtol \<Longrightarrow> dist (case_prod D2f u) (case_prod D2f v) < ?a"
    using compact_uniformly_continuous[OF cxx D, unfolded uniformly_continuous_on_def, rule_format, OF a] by blast
  let ?hY = "min dtol xtol / 2"
  have hY: "0 < ?hY" using dtol xtol by simp
  obtain h where h: "0 < h" and inc:
    "\<And>s u. s \<in> {0..T} \<Longrightarrow> u \<in> {0..T} \<Longrightarrow> dist u s < h \<Longrightarrow> dist (Y u) (Y s) < ?hY"
    using uniformly_continuous_onE[OF compact_uniformly_continuous[OF Y(1) compact_Icc] hY] by blast
  have hmin: "0 < min h ?hY" using h hY by simp
  have "(\<lambda>n. T / (2::real)^n) \<longlonglongrightarrow> 0" by (rule LIMSEQ_divide_realpow_zero) simp
  from tendstoD[OF this hmin] have mesh: "\<forall>\<^sub>F n in sequentially. T / 2^n < min h ?hY"
    using T by (auto elim!: eventually_mono simp: dist_real_def abs_of_nonneg)
  from eventually_subseq[OF r mesh] B
  show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. dist (md_taylor_remainder T Y f ft Df D2f (r j) t) 0 < e"
  proof eventually_elim
    fix j assume mesh: "T / 2^r j < min h ?hY" and Q: "\<forall>t\<in>{0..T}. ?Q j t \<le> B"
    show "\<forall>t\<in>{0..T}. dist (md_taylor_remainder T Y f ft Df D2f (r j) t) 0 < e"
    proof (intro ballI)
      fix t assume t: "t \<in> {0..T}"
      have "\<bar>md_taylor_remainder T Y f ft Df D2f (r j) t\<bar> \<le> ?a * T + ?a / 2 * ?Q j t"
      proof (rule md_capped_taylor_remainder_bound[OF t Y(2) convex_cball dt dx dxx, where hY="?hY"])
        show "dist (Y u) (Y s) \<le> ?hY" if su: "s \<in> {0..T}" "u \<in> {0..T}" and d: "dist u s \<le> T / 2^r j" for s u
          by (rule less_imp_le[OF inc[OF su]]) (use d mesh in linarith)
        show "dist (ft u z) (ft s x) \<le> ?a" if su: "(s,x) \<in> ?D" "(u,z) \<in> ?D"
          and d: "dist (u,z) (s,x) \<le> T / 2^r j + ?hY" for s u x z
        proof -
          have "dist (u,z) (s,x) < dtol" using d mesh by linarith
          from tosc[OF su this] show ?thesis by simp
        qed
        show "dist (D2f s z) (D2f s x) \<le> ?a" if xz: "(s,x) \<in> ?D" "(s,z) \<in> ?D"
          and d: "dist z x \<le> ?hY" for s x z
        proof -
          have "dist z x < xtol" using d xtol by linarith
          then have "dist (s,z) (s,x) < xtol" by (simp add: dist_Pair_Pair)
          from xosc[OF xz this] show ?thesis by simp
        qed
      qed (simp_all add: dt dx dxx)
      also have "\<dots> \<le> ?a * T + ?a / 2 * B"
        by (intro add_left_mono mult_left_mono Q[rule_format, OF t]) (rule divide_nonneg_nonneg[OF less_imp_le[OF a]], simp only: zero_le_numeral)
      also have "\<dots> < e" by (rule scale)
      finally show "dist (md_taylor_remainder T Y f ft Df D2f (r j) t) 0 < e" by (simp add: dist_real_def)
    qed
  qed
qed

subsection \<open>Coordinate form of the expansion\<close>

definition sgn_bool :: "bool \<Rightarrow> real" where "sgn_bool b = (if b then 1 else -1)"

lemma md_capped_qvar_Basis:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  shows "md_capped_qvar T (\<lambda>s. Y s w) n t = (\<Sum>b\<in>Basis. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T n t w)"
  unfolding md_capped_qvar_def capped_dyadic_qvar_def qvar_def Let_def norm_square_Basis
  by (subst sum.swap) (simp add: inner_diff_left)

lemma md_capped_first_order_Basis:
  fixes Y :: "real \<Rightarrow> 'v::euclidean_space" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
  assumes t: "0 \<le> t"
  shows "(let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. Df (c k) (Y (c k)) (Y (c (Suc k)) - Y (c k))) =
    (\<Sum>b\<in>Basis. capped_dyadic_stieltjes_sum T (\<lambda>s. Df s (Y s) b) (\<lambda>s. Y s \<bullet> b) n t)"
  unfolding capped_dyadic_stieltjes_sum_def Let_def using t
  by (subst blinfun_linear_Basis, subst sum.swap) (simp add: inner_diff_left mult.commute)

lemma md_capped_second_order_Basis:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space" and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
  shows "(let c = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. D2f (c k) (Y (c k) w) (Y (c (Suc k)) w - Y (c k) w) (Y (c (Suc k)) w - Y (c k) w)) =
    (\<Sum>b\<in>Basis. \<Sum>c\<in>Basis.
      (capped_dyadic_weighted_qvar (\<lambda>s w. Y s w \<bullet> b + sgn_bool True * (Y s w \<bullet> c)) T (\<lambda>s w. D2f s (Y s w) b c) n t w -
       capped_dyadic_weighted_qvar (\<lambda>s w. Y s w \<bullet> b + sgn_bool False * (Y s w \<bullet> c)) T (\<lambda>s w. D2f s (Y s w) b c) n t w) / 4)"
proof -
  have polar: "((u' + v') - (u + v))^2 - ((u' - v') - (u - v))^2 = 4 * ((u' - u) * (v' - v))" for u u' v v' :: real
    by algebra
  show ?thesis
    unfolding capped_dyadic_weighted_qvar_def Let_def sgn_bool_def
    apply (subst blinfun_bilinear_Basis)
    apply (simp add: sum_subtractf[symmetric] sum_divide_distrib[symmetric] right_diff_distrib[symmetric] polar)
    apply (simp add: sum_distrib_left sum_distrib_right)
    apply (subst sum.swap, rule sum.cong[OF refl], subst sum.swap, rule sum.cong[OF refl])
    apply (rule sum.cong[OF refl]; simp add: inner_diff_left ac_simps)
    done
qed

subsection \<open>Refining subsequences for dyadic sums\<close>

lemma (in prob_space) tail_AE_subsequence:
  fixes S :: "nat \<Rightarrow> 'a \<Rightarrow> real"
  assumes Sm: "\<And>n. S n \<in> borel_measurable M"
    and tail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
  obtains q where "strict_mono q" "AE w in M. eventually (\<lambda>j. S (q j) w \<le> (1/2)^j) sequentially"
proof -
  let ?a = "\<lambda>j::nat. (1/2::real)^j"
  let ?E = "\<lambda>j n. {w\<in>space M. ?a j < S n w}"
  have Em: "?E j n \<in> sets M" for j n using Sm[of n] by measurable
  have choose: "\<exists>n>b. measure M (?E j n) \<le> ?a j" for j b :: nat
  proof -
    have "eventually (\<lambda>n. measure M (?E j n) < ?a j) sequentially"
      by (rule order_tendstoD(2)[OF tail]) simp_all
    then obtain N where "\<forall>n\<ge>N. measure M (?E j n) < ?a j"
      unfolding eventually_sequentially by blast
    then have "measure M (?E j (max N (Suc b))) < ?a j" by simp
    then show ?thesis by (intro exI[of _ "max N (Suc b)"] conjI less_imp_le) simp_all
  qed
  have "\<exists>r. \<forall>j. measure M (?E j (r j)) \<le> ?a j \<and> r j < r (Suc j)"
    by (rule dependent_nat_choice[where P="\<lambda>j n. measure M (?E j n) \<le> ?a j"]) (use choose in blast)+
  then obtain r where m: "\<And>j. measure M (?E j (r j)) \<le> ?a j" and r: "strict_mono r"
    by (auto simp: strict_mono_Suc_iff)
  have summable: "summable (\<lambda>j. measure M (?E j (r j)))"
    by (rule summable_comparison_test'[where g="?a" and N=0]) (simp_all add: summable_geometric m)
  have ev: "AE w in M. eventually (\<lambda>j. w \<in> space M - ?E j (r j)) sequentially"
    by (rule borel_cantelli_AE1[OF Em _ summable]) (simp add: emeasure_eq_measure)
  show thesis
  proof (rule that[OF r])
    from ev show "AE w in M. eventually (\<lambda>j. S (r j) w \<le> (1/2)^j) sequentially"
      by eventually_elim (auto elim!: eventually_mono)
  qed
qed

lemma (in ito_driver) capped_dyadic_qvar_uniform_AE_refine:
  fixes r :: "nat \<Rightarrow> nat"
  assumes T: "0 \<le> T" and r: "strict_mono r"
  obtains q where "strict_mono q"
    "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r (q j)) t w) (\<lambda>t. A t w) sequentially"
proof -
  obtain S where Sm [measurable]: "\<And>n. S n \<in> borel_measurable M" and S:
    "AE w in M. \<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
    and tail: "\<And>e. 0 < e \<Longrightarrow> (\<lambda>n. measure M {w\<in>space M. e < S n w}) \<longlonglongrightarrow> 0"
    by (rule capped_dyadic_qvar_uniform_in_probability[OF T]) blast
  have tail_r: "(\<lambda>n. measure M {w\<in>space M. e < S (r n) w}) \<longlonglongrightarrow> 0" if "0 < e" for e
    using LIMSEQ_subseq_LIMSEQ[OF tail[OF that] r] by (simp add: comp_def)
  obtain q where q: "strict_mono q" and ev: "AE w in M. eventually (\<lambda>j. S (r (q j)) w \<le> (1/2)^j) sequentially"
    by (rule tail_AE_subsequence[of "\<lambda>n. S (r n)", OF Sm tail_r]) blast
  have a0: "(\<lambda>j. (1/2::real)^j) \<longlonglongrightarrow> 0" by (rule LIMSEQ_power_zero) simp
  show thesis
  proof (rule that[OF q])
    from ev S X_continuous A_paths
    show "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r (q j)) t w) (\<lambda>t. A t w) sequentially"
    proof eventually_elim
      fix w assume ev: "eventually (\<lambda>j. S (r (q j)) w \<le> (1/2)^j) sequentially"
        and S: "\<forall>n. S n w = (SUP t\<in>{0..T}. \<bar>capped_dyadic_qvar X T n t w - A t w\<bar>)"
        and Xc: "continuous_on {0..} (\<lambda>t. X t w)"
        and A: "A 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. A t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> A s w \<le> A t w)"
      have c: "continuous_on {0..T} (\<lambda>t. X t w)" "continuous_on {0..T} (\<lambda>t. A t w)"
        using Xc A by (auto intro: continuous_on_subset)
      have bd: "\<bar>capped_dyadic_qvar X T n t w - A t w\<bar> \<le> S n w" if "t \<in> {0..T}" for n t
        unfolding S[rule_format]
        by (intro cSUP_upper that bounded_imp_bdd_above compact_imp_bounded compact_continuous_image compact_Icc
            continuous_intros capped_dyadic_qvar_continuous[where Y=X and w=w, OF T c(1)] c(2))
      show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar X T (r (q j)) t w) (\<lambda>t. A t w) sequentially"
      proof (rule uniform_limitI)
        fix e :: real assume e: "0 < e"
        from ev order_tendstoD(2)[OF a0 e] show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          dist (capped_dyadic_qvar X T (r (q j)) t w) (A t w) < e"
          by eventually_elim (auto simp: dist_real_def intro: le_less_trans[OF bd] order_trans)
      qed
    qed
  qed
qed

lemma capped_dyadic_cell_points:
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}" and k: "k \<le> 2^n"
  shows "min t (T * real k / 2^n) \<in> {0..T}"
proof -
  have k': "real k \<le> 2^n" using k by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  have "real k / 2^n \<le> 1" using k' by simp
  from mult_left_mono[OF this T] have "T * real k / 2^n \<le> T * 1" by simp
  then show ?thesis using t T by auto
qed

lemma capped_dyadic_weighted_qvar_cong_horizon:
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}" and eq: "\<And>s. s \<in> {0..T} \<Longrightarrow> Y s w = Z s w"
  shows "capped_dyadic_weighted_qvar Y T G n t w = capped_dyadic_weighted_qvar Z T G n t w"
  unfolding capped_dyadic_weighted_qvar_def Let_def
  by (intro sum.cong refl arg_cong2[where f="(*)"] arg_cong[where f="\<lambda>x. x^2"] arg_cong2[where f="(-)"] eq
      capped_dyadic_cell_points[OF T t]) auto

lemma capped_dyadic_stieltjes_sum_cong_horizon:
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}" and eq: "\<And>s. s \<in> {0..T} \<Longrightarrow> v s = u s"
  shows "capped_dyadic_stieltjes_sum T g v n t = capped_dyadic_stieltjes_sum T g u n t"
proof -
  have m: "max 0 t = t" using t by simp
  show ?thesis
    unfolding capped_dyadic_stieltjes_sum_def Let_def m
    by (intro sum.cong refl arg_cong2[where f="(*)"] arg_cong2[where f="(-)"] eq
        capped_dyadic_cell_points[OF T t]) auto
qed

context ito_horizon
begin

text \<open>Weighted quadratic sums of an integral, with a continuous
  finite-variation drift and an initial value added. The integral is
  compared with a driver version along a subsequence on which the driver's
  quadratic sums converge; the weight and the drift are arbitrary.\<close>
lemma integral_weighted_qvar_from_qvar:
  fixes r :: "nat \<Rightarrow> nat"
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
    and L: "\<And>t. t \<in> {0..T} \<Longrightarrow> L t \<in> ito_integral_at (case_prod H) t"
    and Lc: "AE w in M. continuous_on {0..T} (\<lambda>t. L t w)"
    and D: "ito_driver M F J K"
    and Jrep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    and r: "strict_mono r"
    and Q: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar J T (r j) t w) (\<lambda>t. K t w) sequentially"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
        ito_bounded_variation (\<lambda>s. V s w) T \<and> continuous_on {0..T} (\<lambda>s. G s w)"
  shows "AE w in M. continuous_on {0..T} (\<lambda>t. K t w) \<and>
    uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. y w + V s w + L s w) T (r j) t w)
      (\<lambda>t. K t w) sequentially \<and>
    (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)) \<and>
    uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + L s w) T G (r j) t w)
      (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
proof -
  interpret D: ito_driver M F J K by (rule D)
  have Jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using D.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have JL: "AE w in M. \<forall>t\<in>{0..T}. J t w = L t w"
    by (rule ito_integral_process_unique[OF L2 Jrep L Jc Lc])
  have G: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)" using paths by eventually_elim simp
  have W: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w)
    (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) sequentially"
    by (rule D.capped_dyadic_weighted_qvar_AE[OF horizon_nonnegative r Q G])
  note subst = integral_bracket_signed_substitution[OF H D clock G]
  from paths W subst JL Jc Q D.A_paths
  show ?thesis
  proof eventually_elim
    fix w assume paths: "continuous_on {0..T} (\<lambda>s. V s w) \<and>
        ito_bounded_variation (\<lambda>s. V s w) T \<and> continuous_on {0..T} (\<lambda>s. G s w)"
      and W: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) sequentially"
      and subst: "\<forall>t\<in>{0..T}.
        set_integrable (ito_bracket_prefix.bracket_kernel M K T w) {0<..t} (\<lambda>s. G s w) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2) \<and>
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M K T w. G s w) =
          (LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2)"
      and JL: "\<forall>t\<in>{0..T}. J t w = L t w"
      and Jc: "continuous_on {0..T} (\<lambda>t. J t w)"
      and Q: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar J T (r j) t w) (\<lambda>t. K t w) sequentially"
      and K: "K 0 w = 0 \<and> continuous_on {0..} (\<lambda>t. K t w) \<and>
          (\<forall>s t. 0 \<le> s \<longrightarrow> s \<le> t \<longrightarrow> K s w \<le> K t w)"
    let ?E = "\<lambda>G n t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G n t w -
      capped_dyadic_weighted_qvar J T G n t w"
    have Er: "uniform_limit {0..T} (\<lambda>j t. ?E G' (r j) t) (\<lambda>_. 0) sequentially"
      if "continuous_on {0..T} (\<lambda>s. G' s w)" for G'
    proof -
      have E: "uniform_limit {0..T} (?E G') (\<lambda>_. 0) sequentially"
        by (rule capped_dyadic_weighted_qvar_finite_variation_error[where J=J and w=w, OF horizon_nonnegative Jc])
          (use paths that in auto)
      show ?thesis by (rule uniform_limitI, rule eventually_subseq[OF r], rule uniform_limitD[OF E])
    qed
    have cong: "capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G' n t w =
        capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + L s w) T G' n t w" if "t \<in> {0..T}" for n t G'
      by (rule capped_dyadic_weighted_qvar_cong_horizon[OF horizon_nonnegative that]) (use JL in simp)
    have lim: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
      using uniform_limit_add[OF Er[of G, OF paths[THEN conjunct2, THEN conjunct2]] W]
      by (rule uniform_limit_cong'[THEN iffD1, rotated 2]) (use subst in auto)
    have lim1: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + J s w) T (\<lambda>_ _. 1) (r j) t w)
        (\<lambda>t. K t w) sequentially"
      using uniform_limit_add[OF Er[of "\<lambda>_ _. 1", OF continuous_on_const] Q]
      by (rule uniform_limit_cong'[THEN iffD1, rotated 2]) auto
    show "continuous_on {0..T} (\<lambda>t. K t w) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. y w + V s w + L s w) T (r j) t w)
        (\<lambda>t. K t w) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + L s w) T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
    proof (intro conjI)
      show "continuous_on {0..T} (\<lambda>t. K t w)" using K by (auto intro: continuous_on_subset)
      show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. y w + V s w + L s w) T (r j) t w)
        (\<lambda>t. K t w) sequentially"
        using lim1 by (rule uniform_limit_cong'[THEN iffD1, rotated 2]) (simp_all add: cong flip: capped_dyadic_weighted_qvar_one)
      show "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)" using subst by blast
      show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. y w + V s w + L s w) T G (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
        using lim by (rule uniform_limit_cong'[THEN iffD1, rotated 2]) (simp_all add: cong)
    qed
  qed
qed

text \<open>Left Riemann sums of a bounded adapted continuous weight against an
  integral. The limit is the integral of the weight times the integrand
  against the original driver, with an L2 error bound.\<close>
lemma integral_riemann_exists:
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
    and L: "\<And>t. t \<in> {0..T} \<Longrightarrow> L t \<in> ito_integral_at (case_prod H) t"
    and Lc: "AE w in M. continuous_on {0..T} (\<lambda>t. L t w)"
    and G: "adapted_on {0..T} F G borel" and Gc: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and B: "0 \<le> B" and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> B"
  obtains P I D where
    "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
    "(\<lambda>z. case_prod P z * case_prod H z) \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t"
    "\<And>n. D n \<in> ito_L2_space M"
    "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. L s w) n t - I t w\<bar> \<le> D n w"
    "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
proof -
  obtain J K where J: "progressive_process M F 0 J" "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and D: "ito_driver M F J K"
    and clock: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF H L2]) blast
  interpret S: ito_horizon M F J K T
    by (intro ito_horizon.intro[OF D] ito_horizon_axioms.intro horizon_nonnegative)
  obtain P I D where P: "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
    "case_prod P \<in> ito_L2_space S.bracket_energy"
    and I: "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
      "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> S.ito_integral_at (case_prod P) t"
    and Dn: "\<And>n. D n \<in> ito_L2_space M"
      "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. J s w) n t - I t w\<bar> \<le> D n w"
      "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
    by (rule S.bounded_adapted_capped_dyadic_integral[OF G Gc B bound]) blast
  have Jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    using S.X_continuous by eventually_elim (auto intro: continuous_on_subset)
  have JL: "AE w in M. \<forall>t\<in>{0..T}. J t w = L t w"
    by (rule ito_integral_process_unique[OF L2 J(2) L Jc Lc])
  show thesis
  proof (rule that[OF P(1,2) ito_associate_product_L2[OF H D clock P(3)] I(1,2) _ I(4) _ Dn(1) _ Dn(3)])
    show "I t = I T" if "T \<le> t" for t by (rule I(3)[OF that])
    show "I t \<in> ito_integral_at (\<lambda>z. case_prod P z * case_prod H z) t" if t: "t \<in> {0..T}" for t
      using I(5)[OF t] ito_integral_at_associate[OF H L2 D J(2) clock P(3) t] by simp
    from Dn(2) JL show "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. L s w) n t - I t w\<bar> \<le> D n w"
    proof eventually_elim
      fix w assume err: "\<forall>n. \<forall>t\<in>{0..T}.
          \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. J s w) n t - I t w\<bar> \<le> D n w"
        and JL: "\<forall>t\<in>{0..T}. J t w = L t w"
      show "\<forall>n. \<forall>t\<in>{0..T}. \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. L s w) n t - I t w\<bar> \<le> D n w"
      proof (intro allI ballI)
        fix n t assume t: "t \<in> {0..T}"
        have "capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. J s w) n t =
            capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. L s w) n t"
          by (rule capped_dyadic_stieltjes_sum_cong_horizon[OF horizon_nonnegative t]) (use JL in simp)
        with err[rule_format, OF t, of n] show "\<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. L s w) n t - I t w\<bar> \<le> D n w" by simp
      qed
    qed
  qed
qed

end

definition ito_weighted_cross_qvar ::
  "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
    real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
  "ito_weighted_cross_qvar J K T G n t w =
    (capped_dyadic_weighted_qvar (\<lambda>s w. J s w + K s w) T G n t w -
     capped_dyadic_weighted_qvar (\<lambda>s w. J s w - K s w) T G n t w) / 4"

lemma uniform_limit_diff_div4_zero:
  fixes a b :: "nat \<Rightarrow> real \<Rightarrow> real" and l :: "real \<Rightarrow> real"
    and I :: "real set"
  assumes A: "uniform_limit I a l sequentially"
    and B: "uniform_limit I b l sequentially"
  shows "uniform_limit I (\<lambda>j t. (a j t - b j t) / 4) (\<lambda>_. (0::real)) sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  have A': "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>I. dist (a j t) (l t) < 2 * e"
    by (rule uniform_limitD[OF A]) (use e in simp)
  have B': "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>I. dist (b j t) (l t) < 2 * e"
    by (rule uniform_limitD[OF B]) (use e in simp)
  from A' B' show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>I. dist ((a j t - b j t) / 4) 0 < e"
  proof eventually_elim
    fix j assume aj: "\<forall>t\<in>I. dist (a j t) (l t) < 2 * e"
      and bj: "\<forall>t\<in>I. dist (b j t) (l t) < 2 * e"
    show "\<forall>t\<in>I. dist ((a j t - b j t) / 4) 0 < e"
    proof
      fix t assume t: "t \<in> I"
      have tri: "dist (a j t) (b j t) \<le> dist (a j t) (l t) + dist (l t) (b j t)"
        by (rule dist_triangle)
      have co: "dist (l t) (b j t) = dist (b j t) (l t)" by (rule dist_commute)
      have bd: "dist (a j t) (b j t) < 4 * e"
      proof -
        have le: "dist (a j t) (b j t) \<le> dist (a j t) (l t) + dist (b j t) (l t)"
          using tri co by linarith
        have gt: "dist (a j t) (l t) + dist (b j t) (l t) < 2 * e + 2 * e"
          by (intro add_strict_mono aj[rule_format, OF t] bj[rule_format, OF t])
        show ?thesis using le gt by linarith
      qed
      have "dist ((a j t - b j t) / 4) 0 = dist (a j t) (b j t) / 4"
        by (simp add: dist_real_def abs_divide)
      also have "\<dots> < (4 * e) / 4" by (intro divide_strict_right_mono bd) simp
      also have "\<dots> = e" by simp
      finally show "dist ((a j t - b j t) / 4) 0 < e" .
    qed
  qed
qed

lemma uniform_limit_diff_div4:
  fixes a b :: "nat \<Rightarrow> real \<Rightarrow> real" and l m :: "real \<Rightarrow> real"
    and I :: "real set"
  assumes A: "uniform_limit I a l sequentially"
    and B: "uniform_limit I b m sequentially"
  shows "uniform_limit I (\<lambda>j t. (a j t - b j t) / 4) (\<lambda>t. (l t - m t) / 4) sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  have A': "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>I. dist (a j t) (l t) < 2 * e"
    by (rule uniform_limitD[OF A]) (use e in simp)
  have B': "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>I. dist (b j t) (m t) < 2 * e"
    by (rule uniform_limitD[OF B]) (use e in simp)
  from A' B' show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>I.
      dist ((a j t - b j t) / 4) ((l t - m t) / 4) < e"
  proof eventually_elim
    fix j assume aj: "\<forall>t\<in>I. dist (a j t) (l t) < 2 * e"
      and bj: "\<forall>t\<in>I. dist (b j t) (m t) < 2 * e"
    show "\<forall>t\<in>I. dist ((a j t - b j t) / 4) ((l t - m t) / 4) < e"
    proof
      fix t assume t: "t \<in> I"
      have key: "\<bar>(a j t - b j t) / 4 - (l t - m t) / 4\<bar> =
          \<bar>(a j t - b j t) - (l t - m t)\<bar> / 4"
      proof -
        have h1: "(a j t - b j t) / 4 - (l t - m t) / 4 =
            ((a j t - b j t) - (l t - m t)) / 4"
          by (simp add: field_simps)
        show ?thesis by (subst h1, simp add: abs_divide)
      qed
      have dd: "dist ((a j t - b j t) / 4) ((l t - m t) / 4) =
          \<bar>(a j t - b j t) - (l t - m t)\<bar> / 4"
        using key by (simp add: dist_real_def)
      have le: "\<bar>(a j t - b j t) - (l t - m t)\<bar> \<le> \<bar>a j t - l t\<bar> + \<bar>b j t - m t\<bar>"
      proof -
        have "\<bar>(a j t - b j t) - (l t - m t)\<bar> = \<bar>(a j t - l t) + - (b j t - m t)\<bar>"
          by simp
        also have "\<dots> \<le> \<bar>a j t - l t\<bar> + \<bar>-(b j t - m t)\<bar>"
          by (rule abs_triangle_ineq)
        also have "\<dots> = \<bar>a j t - l t\<bar> + \<bar>b j t - m t\<bar>" by simp
        finally show ?thesis .
      qed
      have bd: "\<bar>a j t - l t\<bar> + \<bar>b j t - m t\<bar> < 4 * e"
      proof -
        have lt1: "\<bar>a j t - l t\<bar> < 2 * e" using aj[rule_format, OF t] by (simp add: dist_real_def)
        have lt2: "\<bar>b j t - m t\<bar> < 2 * e" using bj[rule_format, OF t] by (simp add: dist_real_def)
        show ?thesis using lt1 lt2 by linarith
      qed
      have "dist ((a j t - b j t) / 4) ((l t - m t) / 4) =
          \<bar>(a j t - b j t) - (l t - m t)\<bar> / 4"
        by (rule dd)
      also have "\<dots> \<le> (\<bar>a j t - l t\<bar> + \<bar>b j t - m t\<bar>) / 4"
        by (intro divide_right_mono le) simp
      also have "\<dots> < (4 * e) / 4" by (intro divide_strict_right_mono bd) simp
      also have "\<dots> = e" by simp
      finally show "dist ((a j t - b j t) / 4) ((l t - m t) / 4) < e" .
    qed
  qed
qed

lemma (in filtered_probability_space) ito_weighted_cross_qvar_zero_AE_refine:
  fixes r :: "nat \<Rightarrow> nat"
    and J K B D :: "real \<Rightarrow> 'a \<Rightarrow> real" and T :: real
  assumes T: "0 \<le> T" and r: "strict_mono r"
    and drvJ: "ito_driver M F J B" and drvK: "ito_driver M F K D"
    and prod: "martingale M F 0 (\<lambda>t w. J t w * K t w)"
    and G: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)"
  obtains q where "strict_mono q"
    "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. ito_weighted_cross_qvar J K T G (r (q j)) t w)
      (\<lambda>_. (0::real)) sequentially"
proof -
  have sum_drv: "ito_driver M F (\<lambda>t w. J t w + K t w) (\<lambda>t w. B t w + D t w)"
    by (rule ito_driver_sum_diff_shared_bracket[OF drvJ drvK prod])
  have diff_drv: "ito_driver M F (\<lambda>t w. J t w - K t w) (\<lambda>t w. B t w + D t w)"
    by (rule ito_driver_sum_diff_shared_bracket(2)[OF drvJ drvK prod])
  interpret SP: ito_driver M F "\<lambda>t w. J t w + K t w" "\<lambda>t w. B t w + D t w"
    by (rule sum_drv)
  interpret SM: ito_driver M F "\<lambda>t w. J t w - K t w" "\<lambda>t w. B t w + D t w"
    by (rule diff_drv)
  obtain q1 where q1: "strict_mono q1"
    and Q1: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T (r (q1 j)) t w)
      (\<lambda>t. B t w + D t w) sequentially"
    by (rule SP.capped_dyadic_qvar_uniform_AE_refine[OF T r]) blast
  have rq1: "strict_mono (\<lambda>j. r (q1 j))" using r q1 by (simp add: strict_mono_def)
  obtain q2 where q2: "strict_mono q2"
    and Q2: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. J s w - K s w) T (r (q1 (q2 j))) t w)
      (\<lambda>t. B t w + D t w) sequentially"
    by (rule SM.capped_dyadic_qvar_uniform_AE_refine[OF T rq1]) blast
  have rq: "strict_mono (\<lambda>j. r (q1 (q2 j)))" using r q1 q2 by (simp add: strict_mono_def)
  have restrict: "uniform_limit {0..T} (\<lambda>j. h (q2 j)) l sequentially"
    if that: "uniform_limit {0..T} h l sequentially"
    for h :: "nat \<Rightarrow> real \<Rightarrow> real" and l :: "real \<Rightarrow> real"
    by (rule uniform_limitI, rule eventually_subseq[OF q2], rule uniform_limitD[OF that])
  have Q1q: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. J s w + K s w) T (r (q1 (q2 j))) t w)
      (\<lambda>t. B t w + D t w) sequentially"
    using Q1 by eventually_elim (rule restrict)
  have W1: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. J s w + K s w) T G (r (q1 (q2 j))) t w)
      (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t w. B t w + D t w) T w. G s w)
      sequentially"
    by (rule SP.capped_dyadic_weighted_qvar_AE[OF T rq Q1q G])
  have W2: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. J s w - K s w) T G (r (q1 (q2 j))) t w)
      (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t w. B t w + D t w) T w. G s w)
      sequentially"
    by (rule SM.capped_dyadic_weighted_qvar_AE[OF T rq Q2 G])
  have both: "AE w in M.
      uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. J s w + K s w) T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t w. B t w + D t w) T w. G s w)
        sequentially \<and>
      uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. J s w - K s w) T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t w. B t w + D t w) T w. G s w)
        sequentially"
    using W1 W2 by (simp only: AE_conj_iff)
  have final: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. ito_weighted_cross_qvar J K T G (r (q1 (q2 j))) t w)
      (\<lambda>_. (0::real)) sequentially"
    using both
  proof eventually_elim
    fix w
    assume hyp:
      "uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. J s w + K s w) T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t w. B t w + D t w) T w. G s w)
        sequentially \<and>
      uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. J s w - K s w) T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (\<lambda>t w. B t w + D t w) T w. G s w)
        sequentially"
    show "uniform_limit {0..T}
        (\<lambda>j t. ito_weighted_cross_qvar J K T G (r (q1 (q2 j))) t w)
        (\<lambda>_. (0::real)) sequentially"
      unfolding ito_weighted_cross_qvar_def
      by (rule uniform_limit_diff_div4_zero[OF conjunct1[OF hyp] conjunct2[OF hyp]])
  qed
  show thesis
  proof (rule that[of "q1 \<circ> q2"])
    show "strict_mono (q1 \<circ> q2)" using q1 q2 by (simp add: strict_mono_def)
    show "AE w in M. uniform_limit {0..T}
        (\<lambda>j t. ito_weighted_cross_qvar J K T G (r ((q1 \<circ> q2) j)) t w)
        (\<lambda>_. (0::real)) sequentially"
      using final by simp
  qed
qed

lemma ito_weighted_cross_qvar_cells:
  "ito_weighted_cross_qvar J K T G n t w =
    (let p = (\<lambda>k::nat. min t (T * real k / 2^n)) in
      \<Sum>k<2^n. G (p k) w *
        ((J (p (Suc k)) w - J (p k) w) *
         (K (p (Suc k)) w - K (p k) w)))"
proof -
  have cell: "g * ((u' + v') - (u + v))^2 - g * ((u' - v') - (u - v))^2
      = 4 * (g * ((u' - u) * (v' - v)))" for u u' v v' g :: real
    by algebra
  show ?thesis
    unfolding ito_weighted_cross_qvar_def capped_dyadic_weighted_qvar_def Let_def
    by (simp add: sum_subtractf[symmetric] sum_divide_distrib[symmetric] cell
        sum_distrib_left ac_simps)
qed

lemma ito_weighted_cross_qvar_sum:
  fixes J K :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "finite S"
  shows "ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>j\<in>S. K j s w) T G n t w =
    (\<Sum>i\<in>S. \<Sum>j\<in>S. ito_weighted_cross_qvar (J i) (K j) T G n t w)"
proof -
  let ?p = "\<lambda>k::nat. min t (T * real k / 2^n)"
  let ?dJ = "\<lambda>i k. J i (?p (Suc k)) w - J i (?p k) w"
  let ?dK = "\<lambda>j k. K j (?p (Suc k)) w - K j (?p k) w"
  have lhs: "ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>j\<in>S. K j s w) T G n t w =
      (\<Sum>i\<in>S. \<Sum>j\<in>S. \<Sum>k<2^n. G (?p k) w * (?dJ i k * ?dK j k))"
  proof -
    have "ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>j\<in>S. K j s w) T G n t w =
        (\<Sum>k<2^n. G (?p k) w * ((\<Sum>i\<in>S. ?dJ i k) * (\<Sum>j\<in>S. ?dK j k)))"
      by (simp only: ito_weighted_cross_qvar_cells Let_def sum_subtractf[symmetric])
    also have "\<dots> = (\<Sum>k<2^n. G (?p k) w * (\<Sum>i\<in>S. \<Sum>j\<in>S. ?dJ i k * ?dK j k))"
      by (simp add: sum_product)
    also have "\<dots> = (\<Sum>k<2^n. \<Sum>i\<in>S. \<Sum>j\<in>S. G (?p k) w * (?dJ i k * ?dK j k))"
      by (simp add: sum_distrib_left)
    also have "\<dots> = (\<Sum>i\<in>S. \<Sum>j\<in>S. \<Sum>k<2^n. G (?p k) w * (?dJ i k * ?dK j k))"
      by (subst sum.swap, subst sum.swap, rule sum.cong[OF refl], simp)
    finally show ?thesis .
  qed
  have rhs: "(\<Sum>i\<in>S. \<Sum>j\<in>S. ito_weighted_cross_qvar (J i) (K j) T G n t w) =
      (\<Sum>i\<in>S. \<Sum>j\<in>S. \<Sum>k<2^n. G (?p k) w * (?dJ i k * ?dK j k))"
    by (simp add: ito_weighted_cross_qvar_cells Let_def)
  show ?thesis using lhs rhs by simp
qed

lemma ito_weighted_cross_qvar_cong_horizon:
  fixes J J' K K' :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes T: "0 \<le> T" and t: "t \<in> {0..T}"
    and J: "\<And>s. s \<in> {0..T} \<Longrightarrow> J s w = J' s w"
    and K: "\<And>s. s \<in> {0..T} \<Longrightarrow> K s w = K' s w"
  shows "ito_weighted_cross_qvar J K T G n t w = ito_weighted_cross_qvar J' K' T G n t w"
proof -
  have sum: "capped_dyadic_weighted_qvar (\<lambda>s w. J s w + K s w) T G n t w =
      capped_dyadic_weighted_qvar (\<lambda>s w. J' s w + K' s w) T G n t w"
    by (rule capped_dyadic_weighted_qvar_cong_horizon[OF T t]) (simp add: J K)
  have diff: "capped_dyadic_weighted_qvar (\<lambda>s w. J s w - K s w) T G n t w =
      capped_dyadic_weighted_qvar (\<lambda>s w. J' s w - K' s w) T G n t w"
    by (rule capped_dyadic_weighted_qvar_cong_horizon[OF T t]) (simp add: J K)
  show ?thesis
    unfolding ito_weighted_cross_qvar_def using sum diff by simp
qed
lemma (in prob_space) L2_tendsto_AE_refine:
  fixes r :: "nat \<Rightarrow> nat"
  assumes D: "\<And>n. D n \<in> ito_L2_space M"
    and lim: "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0" and r: "strict_mono r"
  obtains q where "strict_mono q" "AE w in M. (\<lambda>j. D (r (q j)) w) \<longlonglongrightarrow> 0"
proof -
  have z: "(0 :: 'a \<Rightarrow> real) \<in> ito_L2_space M" by simp
  have sq: "(ito_L2_dist M (D n) 0)^2 = expectation (\<lambda>w. (D n w)^2)" for n
    unfolding ito_L2_dist_sq[OF D z] by (simp add: zero_fun_def)
  have n0: "(\<lambda>n. ito_L2_dist M (D n) 0) \<longlonglongrightarrow> 0"
    using tendsto_real_sqrt[OF lim] unfolding sq[symmetric] by simp
  have conv: "tendsto_in\<^sub>N (Lp_space 2 M) (\<lambda>j. D (r j)) 0"
    using LIMSEQ_subseq_LIMSEQ[OF n0 r] by (simp add: tendsto_in\<^sub>N_def comp_def)
  obtain q where q: "strict_mono q" and ae: "AE w in M. (\<lambda>j. D (r (q j)) w) \<longlonglongrightarrow> 0"
    using Lp_tendsto_AE_subseq[of 2 M, unfolded ennreal_numeral, OF _ conv D z] by (auto simp: zero_fun_def)
  show thesis by (rule that[OF q ae])
qed

lemma capped_dyadic_stieltjes_sum_add_paths:
  "capped_dyadic_stieltjes_sum T g (\<lambda>s. a + v s + u s) n t =
    capped_dyadic_stieltjes_sum T g v n t + capped_dyadic_stieltjes_sum T g u n t"
  unfolding capped_dyadic_stieltjes_sum_def Let_def sum.distrib[symmetric]
  by (rule sum.cong) (simp_all add: algebra_simps)

lemma capped_dyadic_time_sum_limit:
  assumes T: "0 \<le> T" and g: "continuous_on {0..T} g"
  shows "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T g id)
      (\<lambda>t. LINT s:{0<..t}|lborel. g s) sequentially"
proof -
  let ?Z = "interval_measure (\<lambda>_::real. 0)"
  have zero: "(LINT s:{0<..t}|?Z. g s) = 0" for t
  proof -
    have "{0<..t} \<in> null_sets ?Z"
      by (cases "0 \<le> t") (simp_all add: null_sets_def emeasure_interval_measure_Ioc continuous_const)
    then have "AE s in ?Z. s \<notin> {0<..t}" by (rule AE_not_in)
    then have "AE s in ?Z. indicator {0<..t} s *\<^sub>R g s = 0"
      by eventually_elim (simp add: indicator_def)
    then show ?thesis unfolding set_lebesgue_integral_def by (rule integral_eq_zero_AE)
  qed
  have "uniform_limit {0..T} (capped_dyadic_stieltjes_sum T g id)
      (\<lambda>t. (LINT s:{0<..t}|interval_measure id. g s) - (LINT s:{0<..t}|?Z. g s)) sequentially"
    by (rule capped_dyadic_stieltjes_sum_uniform_signed[OF T g])
      (auto simp: mono_def id_def intro!: continuous_intros)
  then show ?thesis by (simp add: zero lborel_eq_real id_def)
qed

context ito_horizon
begin

lemma ito_integral_at_sum:
  fixes h :: "'i \<Rightarrow> real \<times> 'a \<Rightarrow> real" and Y :: "'i \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "finite S" "S \<noteq> {}" and t: "t \<in> {0..T}"
    and h: "\<And>i. i \<in> S \<Longrightarrow> h i \<in> ito_L2_space bracket_energy"
    and Y: "\<And>i. i \<in> S \<Longrightarrow> Y i \<in> ito_integral_at (h i) t"
  shows "(\<lambda>z. \<Sum>i\<in>S. h i z) \<in> ito_L2_space bracket_energy"
    "(\<lambda>w. \<Sum>i\<in>S. Y i w) \<in> ito_integral_at (\<lambda>z. \<Sum>i\<in>S. h i z) t"
proof -
  have "(\<lambda>z. \<Sum>i\<in>S. h i z) \<in> ito_L2_space bracket_energy \<and>
      (\<lambda>w. \<Sum>i\<in>S. Y i w) \<in> ito_integral_at (\<lambda>z. \<Sum>i\<in>S. h i z) t"
    using S h Y
  proof (induction S rule: finite_ne_induct)
    case (singleton x)
    then show ?case by simp
  next
    case (insert x S)
    then have hx: "h x \<in> ito_L2_space bracket_energy" and Yx: "Y x \<in> ito_integral_at (h x) t"
      and IH: "(\<lambda>z. \<Sum>i\<in>S. h i z) \<in> ito_L2_space bracket_energy"
        "(\<lambda>w. \<Sum>i\<in>S. Y i w) \<in> ito_integral_at (\<lambda>z. \<Sum>i\<in>S. h i z) t" by auto
    have "(\<lambda>w. 1 * Y x w + 1 * (\<Sum>i\<in>S. Y i w)) \<in> ito_integral_at (\<lambda>z. 1 * h x z + 1 * (\<Sum>i\<in>S. h i z)) t"
      by (rule ito_integral_at_input_linear[OF t hx IH(1) Yx IH(2)])
    moreover have "(\<lambda>z. h x z + (\<Sum>i\<in>S. h i z)) \<in> ito_L2_space bracket_energy"
      using spaceN_add[OF hx IH(1)] by (simp add: plus_fun_def)
    ultimately show ?case using insert.hyps by simp
  qed
  then show "(\<lambda>z. \<Sum>i\<in>S. h i z) \<in> ito_L2_space bracket_energy"
    "(\<lambda>w. \<Sum>i\<in>S. Y i w) \<in> ito_integral_at (\<lambda>z. \<Sum>i\<in>S. h i z) t" by blast+
qed


end

subsection \<open>Auxiliary facts\<close>

lemma ito_bounded_variation_lincomb:
  assumes v: "ito_bounded_variation v T" and u: "ito_bounded_variation u T"
  shows "ito_bounded_variation (\<lambda>s. v s + c * u s) T"
proof -
  obtain Cv where Cv: "\<And>x. x \<in> ito_variation_sums v 0 T \<Longrightarrow> x \<le> Cv"
    using v unfolding ito_bounded_variation_def bdd_above_def by blast
  obtain Cu where Cu: "\<And>x. x \<in> ito_variation_sums u 0 T \<Longrightarrow> x \<le> Cu"
    using u unfolding ito_bounded_variation_def bdd_above_def by blast
  show ?thesis
    unfolding ito_bounded_variation_def bdd_above_def
  proof (intro exI ballI)
    fix x assume "x \<in> ito_variation_sums (\<lambda>s. v s + c * u s) 0 T"
    then obtain N p where p: "mono_on {..N} p" "0 \<le> p 0" "p N \<le> T"
      and x: "x = (\<Sum>k<N. \<bar>(v (p (Suc k)) + c * u (p (Suc k))) - (v (p k) + c * u (p k))\<bar>)"
      unfolding ito_variation_sums_def by blast
    have sv: "(\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar>) \<le> Cv"
      by (rule Cv) (unfold ito_variation_sums_def, use p in blast)
    have su: "(\<Sum>k<N. \<bar>u (p (Suc k)) - u (p k)\<bar>) \<le> Cu"
      by (rule Cu) (unfold ito_variation_sums_def, use p in blast)
    have "x \<le> (\<Sum>k<N. \<bar>v (p (Suc k)) - v (p k)\<bar> + \<bar>c\<bar> * \<bar>u (p (Suc k)) - u (p k)\<bar>)"
      unfolding x
    proof (rule sum_mono)
      fix k
      have "\<bar>(v (p (Suc k)) + c * u (p (Suc k))) - (v (p k) + c * u (p k))\<bar> =
          \<bar>(v (p (Suc k)) - v (p k)) + c * (u (p (Suc k)) - u (p k))\<bar>" by (simp add: algebra_simps)
      also have "\<dots> \<le> \<bar>v (p (Suc k)) - v (p k)\<bar> + \<bar>c\<bar> * \<bar>u (p (Suc k)) - u (p k)\<bar>"
        by (metis abs_mult abs_triangle_ineq)
      finally show "\<bar>(v (p (Suc k)) + c * u (p (Suc k))) - (v (p k) + c * u (p k))\<bar> \<le>
          \<bar>v (p (Suc k)) - v (p k)\<bar> + \<bar>c\<bar> * \<bar>u (p (Suc k)) - u (p k)\<bar>" .
    qed
    also have "\<dots> \<le> Cv + \<bar>c\<bar> * Cu"
      unfolding sum.distrib sum_distrib_left[symmetric] by (intro add_mono sv mult_left_mono su) simp
    finally show "x \<le> Cv + \<bar>c\<bar> * Cu" .
  qed
qed

lemma set_integral_finite_sum:
  fixes f :: "'i \<Rightarrow> 'b \<Rightarrow> real"
  assumes "finite I" and int: "\<And>i. i \<in> I \<Longrightarrow> set_integrable N A (f i)"
  shows "set_integrable N A (\<lambda>s. \<Sum>i\<in>I. f i s)"
    "(LINT s:A|N. (\<Sum>i\<in>I. f i s)) = (\<Sum>i\<in>I. LINT s:A|N. f i s)"
proof -
  have eq: "(\<lambda>s. indicator A s *\<^sub>R (\<Sum>i\<in>I. f i s)) = (\<lambda>s. \<Sum>i\<in>I. indicator A s *\<^sub>R f i s)"
    by (simp add: sum_distrib_left)
  show "set_integrable N A (\<lambda>s. \<Sum>i\<in>I. f i s)"
    unfolding set_integrable_def eq by (rule Bochner_Integration.integrable_sum) (use int in \<open>simp add: set_integrable_def\<close>)
  show "(LINT s:A|N. (\<Sum>i\<in>I. f i s)) = (\<Sum>i\<in>I. LINT s:A|N. f i s)"
    unfolding set_lebesgue_integral_def eq by (rule Bochner_Integration.integral_sum) (use int in \<open>simp add: set_integrable_def\<close>)
qed

lemma set_integral_polarization:
  fixes g a c :: "'b \<Rightarrow> real"
  assumes p: "set_integrable N A (\<lambda>s. g s * (a s + sgn_bool True * c s)^2)"
    and m: "set_integrable N A (\<lambda>s. g s * (a s + sgn_bool False * c s)^2)"
  shows "set_integrable N A (\<lambda>s. g s * a s * c s)"
    "((LINT s:A|N. g s * (a s + sgn_bool True * c s)^2) - (LINT s:A|N. g s * (a s + sgn_bool False * c s)^2)) / 4 =
      (LINT s:A|N. g s * a s * c s)"
proof -
  have eq: "(\<lambda>s. g s * a s * c s) = (\<lambda>s. (g s * (a s + sgn_bool True * c s)^2 - g s * (a s + sgn_bool False * c s)^2) / 4)"
    by (rule ext) (simp add: sgn_bool_def power2_eq_square algebra_simps)
  have d: "set_integrable N A (\<lambda>s. g s * (a s + sgn_bool True * c s)^2 - g s * (a s + sgn_bool False * c s)^2)"
    by (rule set_integral_diff(1)[OF p m])
  show "set_integrable N A (\<lambda>s. g s * a s * c s)"
    unfolding eq by (rule set_integrable_divide[OF d])
  show "((LINT s:A|N. g s * (a s + sgn_bool True * c s)^2) - (LINT s:A|N. g s * (a s + sgn_bool False * c s)^2)) / 4 =
      (LINT s:A|N. g s * a s * c s)"
    unfolding eq set_integral_divide_zero set_integral_diff(2)[OF p m] ..
qed

context ito_horizon
begin

lemma weighted_qvar_signed_AE_refine:
  fixes H J G :: "real \<Rightarrow> 'a \<Rightarrow> real" and r :: "nat \<Rightarrow> nat"
  assumes req: "strict_mono r"
    and Hpred: "predictable_process M F 0 H"
    and Heng: "case_prod H \<in> ito_L2_space bracket_energy"
    and Jprep: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and Jcts: "AE w in M. continuous_on {0..T} (\<lambda>s. J s w)"
    and wts: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)"
  obtains q where "strict_mono q"
    "AE w in M.
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)) \<and>
      uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r (q j)) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
proof -
  let ?y0 = "\<lambda>_::'a. (0::real)"
  let ?v0 = "\<lambda>_::real. \<lambda>_::'a. (0::real)"
  have bv0: "ito_bounded_variation (\<lambda>s. (0::real)) T"
    unfolding ito_bounded_variation_def bdd_above_def
    by (intro exI[of _ 0] ballI) (auto simp: ito_variation_sums_def)
  have paths0: "AE w in M. continuous_on {0..T} (\<lambda>s. ?v0 s w) \<and>
      ito_bounded_variation (\<lambda>s. ?v0 s w) T \<and> continuous_on {0..T} (\<lambda>s. G s w)"
    using wts by eventually_elim (auto intro: continuous_on_const simp: bv0)
  obtain Jt K where
    Jt0: "Jt 0 = 0" and K0: "K 0 = 0"
    and JtT: "\<And>t. T \<le> t \<Longrightarrow> Jt t = Jt T" and KT: "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
    and Jt_prog: "progressive_process M F 0 Jt"
    and Jt_cls: "\<And>t. t \<in> {0..T} \<Longrightarrow> Jt t \<in> ito_integral_at (case_prod H) t"
    and Jt_drv: "ito_driver M F Jt K"
    and Jt_clk: "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy H (min t T) w < top \<and>
      K t w = enn2real (bracket.ito_path_energy H (min t T) w)"
    by (rule ito_integral_process_bracket_exists[OF Hpred Heng]) blast
  interpret D: ito_driver M F Jt K by (rule Jt_drv)
  obtain q where q: "strict_mono q"
    and Q: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_qvar Jt T (r (q j)) t w) (\<lambda>t. K t w) sequentially"
    by (rule D.capped_dyadic_qvar_uniform_AE_refine[OF horizon_nonnegative req]) blast
  have rq: "strict_mono (\<lambda>j. r (q j))" using req q by (simp add: strict_mono_def)
  have raw: "AE w in M.
      continuous_on {0..T} (\<lambda>t. K t w) \<and>
      uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. ?y0 w + ?v0 s w + J s w) T (r (q j)) t w)
        (\<lambda>t. K t w) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)) \<and>
      uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. ?y0 w + ?v0 s w + J s w) T G (r (q j)) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
    by (rule integral_weighted_qvar_from_qvar[OF Hpred Heng Jprep Jcts Jt_drv Jt_cls Jt_clk
          rq Q paths0, of ?y0])
  have eqfun: "(\<lambda>s w. ?y0 w + ?v0 s w + J s w) = J"
    by (rule ext)+ simp
  have I1: "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)"
    using raw by eventually_elim blast
  have W1: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. ?y0 w + ?v0 s w + J s w) T G (r (q j)) t w)
      (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
    using raw by eventually_elim blast
  have W2: "AE w in M. uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r (q j)) t w)
      (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
    using W1 by eventually_elim (simp only: eqfun)
  show thesis
  proof (rule that[of q])
    show "strict_mono q" by (rule q)
    show "AE w in M.
        (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H s w)^2)) \<and>
        uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar J T G (r (q j)) t w)
          (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (H s w)^2) sequentially"
      using I1 W2 by (simp only: AE_conj_iff)
  qed
qed

lemma ito_integral_weighted_cross_qvar_AE_refine:
  fixes H1 H2 J1 J2 G :: "real \<Rightarrow> 'a \<Rightarrow> real" and r :: "nat \<Rightarrow> nat"
  assumes r: "strict_mono r"
    and pred1: "predictable_process M F 0 H1"
    and pred2: "predictable_process M F 0 H2"
    and eng1: "case_prod H1 \<in> ito_L2_space bracket_energy"
    and eng2: "case_prod H2 \<in> ito_L2_space bracket_energy"
    and prep1: "\<And>t. t \<in> {0..T} \<Longrightarrow> J1 t \<in> ito_integral_at (case_prod H1) t"
    and prep2: "\<And>t. t \<in> {0..T} \<Longrightarrow> J2 t \<in> ito_integral_at (case_prod H2) t"
    and rep1: "AE w in M. continuous_on {0..T} (\<lambda>s. J1 s w)"
    and rep2: "AE w in M. continuous_on {0..T} (\<lambda>s. J2 s w)"
    and wts: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)"
  obtains q where "strict_mono q"
    "AE w in M.
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)) \<and>
      uniform_limit {0..T}
        (\<lambda>j t. ito_weighted_cross_qvar J1 J2 T G (r (q j)) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * H1 s w * H2 s w) sequentially"
proof -
  let ?Hp = "\<lambda>s w. H1 s w + H2 s w"
  let ?Hm = "\<lambda>s w. H1 s w - H2 s w"
  let ?Jp = "\<lambda>s w. J1 s w + J2 s w"
  let ?Jm = "\<lambda>s w. J1 s w - J2 s w"
  have predP: "predictable_process M F 0 ?Hp"
  proof -
    have "case_prod ?Hp \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF pred1] predictable_process.predictable[OF pred2]
      unfolding case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have predM: "predictable_process M F 0 ?Hm"
  proof -
    have "case_prod ?Hm \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF pred1] predictable_process.predictable[OF pred2]
      unfolding case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have engP: "case_prod ?Hp \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF eng1 eng2] by (simp add: plus_fun_def case_prod_unfold)
  have engM: "case_prod ?Hm \<in> ito_L2_space bracket_energy"
    using spaceN_add[OF eng1 spaceN_cmult[OF eng2, of "-1"]]
    by (simp add: plus_fun_def scaleR_fun_def case_prod_unfold)
  have prepP: "\<And>t. t \<in> {0..T} \<Longrightarrow> ?Jp t \<in> ito_integral_at (case_prod ?Hp) t"
  proof -
    fix t assume t: "t \<in> {0..T}"
    show "?Jp t \<in> ito_integral_at (case_prod ?Hp) t"
      using ito_integral_at_input_linear[OF t eng1 eng2 prep1[OF t] prep2[OF t], of 1 1]
      by (simp add: case_prod_unfold)
  qed
  have prepM: "\<And>t. t \<in> {0..T} \<Longrightarrow> ?Jm t \<in> ito_integral_at (case_prod ?Hm) t"
  proof -
    fix t assume t: "t \<in> {0..T}"
    show "?Jm t \<in> ito_integral_at (case_prod ?Hm) t"
      using ito_integral_at_input_linear[OF t eng1 eng2 prep1[OF t] prep2[OF t], of 1 "-1"]
      by (simp add: case_prod_unfold)
  qed
  have ctsP: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Jp t w)"
    using rep1 rep2 by eventually_elim (intro continuous_intros)
  have ctsM: "AE w in M. continuous_on {0..T} (\<lambda>t. ?Jm t w)"
    using rep1 rep2 by eventually_elim (intro continuous_intros)
  obtain q1 where q1: "strict_mono q1"
    and Up: "AE w in M.
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 j)) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
    by (rule weighted_qvar_signed_AE_refine[OF r predP engP prepP ctsP wts])
  have rq1: "strict_mono (\<lambda>j. r (q1 j))" using r q1 by (simp add: strict_mono_def)
  obtain q2 where q2: "strict_mono q2"
    and Um: "AE w in M.
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hm s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jm T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hm s w)^2) sequentially"
    by (rule weighted_qvar_signed_AE_refine[OF rq1 predM engM prepM ctsM wts])
  have restrict: "uniform_limit {0..T} (\<lambda>j. h (q2 j)) l sequentially"
    if that: "uniform_limit {0..T} h l sequentially"
    for h :: "nat \<Rightarrow> real \<Rightarrow> real" and l :: "real \<Rightarrow> real"
    by (rule uniform_limitI, rule eventually_subseq[OF q2], rule uniform_limitD[OF that])
  have Up': "AE w in M.
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
    using Up
  proof eventually_elim
    fix w
    assume h: "(\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 j)) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
    show "(\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
    proof (rule conjI)
      show "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)"
        using h by (rule conjunct1)
      show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
          (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
      proof -
        have lim: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 j)) t w)
            (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
          using h by (rule conjunct2)
        show ?thesis using lim by (rule restrict)
      qed
    qed
  qed
  have Up1: "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)"
    using Up' by eventually_elim blast
  have Up2: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
      (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially"
    using Up' by eventually_elim blast
  have Um1: "AE w in M. \<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hm s w)^2)"
    using Um by eventually_elim blast
  have Um2: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jm T G (r (q1 (q2 j))) t w)
      (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hm s w)^2) sequentially"
    using Um by eventually_elim blast
  have both: "AE w in M.
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jm T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hm s w)^2) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)) \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hm s w)^2))"
    using Up2 Um2 Up1 Um1 by (simp only: AE_conj_iff)
  have final: "AE w in M.
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)) \<and>
      uniform_limit {0..T} (\<lambda>j t. ito_weighted_cross_qvar J1 J2 T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * H1 s w * H2 s w) sequentially"
    using both
  proof eventually_elim
    fix w
    assume hyp: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) sequentially \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jm T G (r (q1 (q2 j))) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * (?Hm s w)^2) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)) \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hm s w)^2))"
    let ?LpT = "\<lambda>t. (LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2)"
    let ?LmT = "\<lambda>t. (LINT s:{0<..t}|bracket_kernel w. G s w * (?Hm s w)^2)"
    let ?X = "\<lambda>j t. (capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w -
      capped_dyadic_weighted_qvar ?Jm T G (r (q1 (q2 j))) t w) / 4"
    let ?Yc = "\<lambda>t. (LINT s:{0<..t}|bracket_kernel w. G s w * H1 s w * H2 s w)"
    have up: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jp T G (r (q1 (q2 j))) t w)
        ?LpT sequentially"
      using hyp by blast
    have um: "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar ?Jm T G (r (q1 (q2 j))) t w)
        ?LmT sequentially"
      using hyp by blast
    have integp: "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)"
      using hyp by blast
    have integm: "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hm s w)^2)"
      using hyp by blast
    have prem: "\<And>t. t \<in> {0..T} \<Longrightarrow>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool True * H2 s w)^2) \<and>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool False * H2 s w)^2)"
    proof -
      fix t assume t: "t \<in> {0..T}"
      have hp: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hp s w)^2)"
        using integp t by blast
      have hm: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (?Hm s w)^2)"
        using integm t by blast
      have p: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool True * H2 s w)^2)"
        using hp by (simp add: sgn_bool_def)
      have m: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool False * H2 s w)^2)"
        using hm by (simp add: sgn_bool_def)
      show "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool True * H2 s w)^2) \<and>
          set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool False * H2 s w)^2)"
        by (intro conjI p m)
    qed
    have pol1: "\<And>t. t \<in> {0..T} \<Longrightarrow>
        set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)"
    proof -
      fix t assume t: "t \<in> {0..T}"
      have p: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool True * H2 s w)^2)"
        using prem[OF t] by (rule conjunct1)
      have m: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool False * H2 s w)^2)"
        using prem[OF t] by (rule conjunct2)
      show "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)"
        using set_integral_polarization[of "bracket_kernel w" "{0<..t}" "\<lambda>s. G s w"
            "\<lambda>s. H1 s w" "\<lambda>s. H2 s w"] p m by blast
    qed
    have pol2: "\<And>t. t \<in> {0..T} \<Longrightarrow> (?LpT t - ?LmT t) / 4 = ?Yc t"
    proof -
      fix t assume t: "t \<in> {0..T}"
      have p: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool True * H2 s w)^2)"
        using prem[OF t] by (rule conjunct1)
      have m: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * (H1 s w + sgn_bool False * H2 s w)^2)"
        using prem[OF t] by (rule conjunct2)
      have pol: "((LINT s:{0<..t}|bracket_kernel w. G s w * (H1 s w + sgn_bool True * H2 s w)^2) -
          (LINT s:{0<..t}|bracket_kernel w. G s w * (H1 s w + sgn_bool False * H2 s w)^2)) / 4 =
          (LINT s:{0<..t}|bracket_kernel w. G s w * H1 s w * H2 s w)"
        using set_integral_polarization[of "bracket_kernel w" "{0<..t}" "\<lambda>s. G s w"
            "\<lambda>s. H1 s w" "\<lambda>s. H2 s w"] p m by blast
      have pLp: "(LINT s:{0<..t}|bracket_kernel w. G s w * (?Hp s w)^2) =
          (LINT s:{0<..t}|bracket_kernel w. G s w * (H1 s w + sgn_bool True * H2 s w)^2)"
        by (simp add: sgn_bool_def)
      have pLm: "(LINT s:{0<..t}|bracket_kernel w. G s w * (?Hm s w)^2) =
          (LINT s:{0<..t}|bracket_kernel w. G s w * (H1 s w + sgn_bool False * H2 s w)^2)"
        by (simp add: sgn_bool_def)
      show "(?LpT t - ?LmT t) / 4 = ?Yc t"
        using pol by (simp add: pLp pLm)
    qed
    have raw_lim: "uniform_limit {0..T} ?X (\<lambda>t. (?LpT t - ?LmT t) / 4) sequentially"
      by (rule uniform_limit_diff_div4[OF up um])
    show "(\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)) \<and>
        uniform_limit {0..T} (\<lambda>j t. ito_weighted_cross_qvar J1 J2 T G (r (q1 (q2 j))) t w) ?Yc sequentially"
    proof (intro conjI)
      show "\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)"
        by (rule ballI, rule pol1)
      show "uniform_limit {0..T} (\<lambda>j t. ito_weighted_cross_qvar J1 J2 T G (r (q1 (q2 j))) t w) ?Yc sequentially"
        unfolding ito_weighted_cross_qvar_def
      proof (rule uniform_limitI)
        fix e :: real assume e: "0 < e"
        from uniform_limitD[OF raw_lim e]
        show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. dist (?X j t) (?Yc t) < e"
        proof eventually_elim
          fix j assume j: "\<forall>t\<in>{0..T}. dist (?X j t) ((?LpT t - ?LmT t) / 4) < e"
          show "\<forall>t\<in>{0..T}. dist (?X j t) (?Yc t) < e"
          proof
            fix t assume t: "t \<in> {0..T}"
            have val: "(?LpT t - ?LmT t) / 4 = ?Yc t" by (rule pol2[OF t])
            have "dist (?X j t) (?Yc t) = dist (?X j t) ((?LpT t - ?LmT t) / 4)"
              using val by simp
            also have "\<dots> < e" using j[rule_format, OF t] .
            finally show "dist (?X j t) (?Yc t) < e" .
          qed
        qed
      qed
    qed
  qed
  show thesis
  proof (rule that[of "\<lambda>j. q1 (q2 j)"])
    show "strict_mono (\<lambda>j. q1 (q2 j))" using q1 q2 by (simp add: strict_mono_def)
    show "AE w in M.
        (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. G s w * H1 s w * H2 s w)) \<and>
        uniform_limit {0..T} (\<lambda>j t. ito_weighted_cross_qvar J1 J2 T G (r ((\<lambda>j. q1 (q2 j)) j)) t w)
          (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. G s w * H1 s w * H2 s w) sequentially"
      using final by simp
  qed
qed

end

lemma continuous_on_path_weight:
  fixes g :: "real \<Rightarrow> 'v::topological_space \<Rightarrow> 'c::topological_space"
  assumes Y: "continuous_on {0..T} Y" "Y ` {0..T} \<subseteq> K"
    and G: "continuous_on ({0..T} \<times> K) (case_prod g)"
  shows "continuous_on {0..T} (\<lambda>s. g s (Y s))"
  using continuous_on_compose2[OF G continuous_on_Pair[OF continuous_on_id Y(1)]] Y(2)
  by auto


lemma (in ito_orthogonal_drivers)
  ito_integral_weighted_cross_qvar_distinct_AE_refine:
  fixes H1 H2 :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and J K G :: "real \<Rightarrow> 'a \<Rightarrow> real" and r :: "nat \<Rightarrow> nat" and T :: real
  assumes T: "0 \<le> T" and r: "strict_mono r" and ij: "i \<noteq> j"
    and pred1: "predictable_process M F 0 H1"
    and pred2: "predictable_process M F 0 H2"
    and L2a: "case_prod H1 \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and L2b: "case_prod H2 \<in> ito_L2_space (ito_horizon.bracket_energy M F (A j) T)"
    and clsJ: "\<And>t. t \<in> {0..T} \<Longrightarrow>
      J t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod H1) t"
    and clsK: "\<And>t. t \<in> {0..T} \<Longrightarrow>
      K t \<in> ito_horizon.ito_integral_at M F (X j) (A j) (case_prod H2) t"
    and contJ: "AE w in M. continuous_on {0..T} (\<lambda>s. J s w)"
    and contK: "AE w in M. continuous_on {0..T} (\<lambda>s. K s w)"
    and contG: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)"
  obtains q where "strict_mono q"
    and "AE w in M. uniform_limit {0..T}
      (\<lambda>d t. ito_weighted_cross_qvar J K T G (r (q d)) t w)
      (\<lambda>_. (0::real)) sequentially"
proof -
  interpret I: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro T)
  interpret L: ito_horizon M F "X j" "A j" T
    by (intro ito_horizon.intro[OF driver[of j]] ito_horizon_axioms.intro T)
  obtain J1 where J1: "J1 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J1 t = J1 T"
      "progressive_process M F 0 J1" "adapted F J1 borel"
      "AE w in M. continuous_on {0..} (\<lambda>t. J1 t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J1 t \<in> I.ito_integral_at (case_prod H1) t"
    by (rule I.ito_integral_process_progressive_exists[OF L2a]) blast
  obtain B1 where B1: "ito_driver M F J1 B1"
    by (rule I.ito_integral_process_bracket[OF pred1 L2a J1(3) J1(2) J1(6) J1(5)]) blast
  obtain J2 where J2: "J2 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J2 t = J2 T"
      "progressive_process M F 0 J2" "adapted F J2 borel"
      "AE w in M. continuous_on {0..} (\<lambda>t. J2 t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> J2 t \<in> L.ito_integral_at (case_prod H2) t"
    by (rule L.ito_integral_process_progressive_exists[OF L2b]) blast
  obtain B2 where B2: "ito_driver M F J2 B2"
    by (rule L.ito_integral_process_bracket[OF pred2 L2b J2(3) J2(2) J2(6) J2(5)]) blast
  have prod: "martingale M F 0 (\<lambda>t w. J1 t w * J2 t w)"
    by (rule ito_integral_process_distinct_drivers_product_martingale
      [OF ij T L2a L2b J1(4) J1(2) J1(6) J2(4) J2(2) J2(6)])
  obtain q where q: "strict_mono q"
    and lim: "AE w in M. uniform_limit {0..T}
      (\<lambda>d t. ito_weighted_cross_qvar J1 J2 T G (r (q d)) t w)
      (\<lambda>_. (0::real)) sequentially"
    by (rule ito_weighted_cross_qvar_zero_AE_refine[OF T r B1 B2 prod contG]) blast
  have cJ1: "AE w in M. continuous_on {0..T} (\<lambda>t. J1 t w)"
    using J1(5) by eventually_elim (auto intro: continuous_on_subset)
  have cJ2: "AE w in M. continuous_on {0..T} (\<lambda>t. J2 t w)"
    using J2(5) by eventually_elim (auto intro: continuous_on_subset)
  have uJ: "AE w in M. \<forall>t\<in>{0..T}. J t w = J1 t w"
    by (rule I.ito_integral_process_unique[OF L2a clsJ J1(6) contJ cJ1])
  have uK: "AE w in M. \<forall>t\<in>{0..T}. K t w = J2 t w"
    by (rule L.ito_integral_process_unique[OF L2b clsK J2(6) contK cJ2])
  have main: "AE w in M. uniform_limit {0..T}
      (\<lambda>d t. ito_weighted_cross_qvar J K T G (r (q d)) t w)
      (\<lambda>_. (0::real)) sequentially"
    using lim uJ uK
  proof eventually_elim
    fix w
    assume l: "uniform_limit {0..T}
        (\<lambda>d t. ito_weighted_cross_qvar J1 J2 T G (r (q d)) t w) (\<lambda>_. 0) sequentially"
      and eJ: "\<forall>t\<in>{0..T}. J t w = J1 t w"
      and eK: "\<forall>t\<in>{0..T}. K t w = J2 t w"
    show "uniform_limit {0..T}
        (\<lambda>d t. ito_weighted_cross_qvar J K T G (r (q d)) t w) (\<lambda>_. (0::real)) sequentially"
    proof (rule uniform_limitI)
      fix e :: real assume e: "0 < e"
      from uniform_limitD[OF l e] show "\<forall>\<^sub>F d in sequentially.
          \<forall>t\<in>{0..T}. dist (ito_weighted_cross_qvar J K T G (r (q d)) t w) 0 < e"
      proof (rule eventually_mono)
        fix d
        assume d: "\<forall>t\<in>{0..T}. dist (ito_weighted_cross_qvar J1 J2 T G (r (q d)) t w) 0 < e"
        show "\<forall>t\<in>{0..T}. dist (ito_weighted_cross_qvar J K T G (r (q d)) t w) 0 < e"
        proof
          fix t assume t: "t \<in> {0..T}"
          have eq: "ito_weighted_cross_qvar J K T G (r (q d)) t w =
              ito_weighted_cross_qvar J1 J2 T G (r (q d)) t w"
            by (rule ito_weighted_cross_qvar_cong_horizon[OF T t]) (use eJ eK in auto)
          show "dist (ito_weighted_cross_qvar J K T G (r (q d)) t w) 0 < e"
            unfolding eq by (rule d[rule_format, OF t])
        qed
      qed
    qed
  qed
  show thesis by (rule that[OF q main])
qed

lemma uniform_limit_subseq:
  fixes f :: "nat \<Rightarrow> 'x \<Rightarrow> real" and l :: "'x \<Rightarrow> real" and I :: "'x set"
    and v :: "nat \<Rightarrow> nat"
  assumes v: "strict_mono v" and lim: "uniform_limit I f l sequentially"
  shows "uniform_limit I (\<lambda>k. f (v k)) l sequentially"
proof (rule uniform_limitI)
  fix e :: real assume e: "0 < e"
  from uniform_limitD[OF lim e] show "\<forall>\<^sub>F k in sequentially. \<forall>x\<in>I. dist (f (v k) x) (l x) < e"
    by (rule eventually_subseq[OF v])
qed

lemma uniform_limit_finite_sum:
  fixes a :: "'i \<Rightarrow> nat \<Rightarrow> 'x \<Rightarrow> real" and b :: "'i \<Rightarrow> 'x \<Rightarrow> real"
    and B :: "'i set" and I :: "'x set"
  assumes B: "finite B"
    and lim: "\<And>i. i \<in> B \<Longrightarrow> uniform_limit I (a i) (b i) sequentially"
  shows "uniform_limit I (\<lambda>k x. \<Sum>i\<in>B. a i k x) (\<lambda>x. \<Sum>i\<in>B. b i x) sequentially"
  using B lim
proof (induction B rule: finite_induct)
  case empty
  show ?case by (rule uniform_limitI) simp
next
  case (insert x B)
  then have hxB: "finite B" "x \<notin> B"
    and Lx: "uniform_limit I (a x) (b x) sequentially"
    and IH: "uniform_limit I (\<lambda>k y. \<Sum>j\<in>B. a j k y) (\<lambda>y. \<Sum>j\<in>B. b j y) sequentially"
    by auto
  have add: "uniform_limit I (\<lambda>k y. a x k y + (\<Sum>j\<in>B. a j k y))
      (\<lambda>y. b x y + (\<Sum>j\<in>B. b j y)) sequentially"
    by (rule uniform_limit_add[OF Lx IH])
  show ?case using add hxB by simp
qed
lemma (in ito_orthogonal_drivers) ito_integral_sum_weighted_cross_qvar_AE_refine:
  fixes S :: "'i set" and T :: real and r :: "nat \<Rightarrow> nat"
    and H L J K :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and G :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "finite S" and T: "0 \<le> T" and r: "strict_mono r"
    and predH: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (H i)"
    and predL: "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (L i)"
    and engH: "\<And>i. i \<in> S \<Longrightarrow>
      case_prod (H i) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and engL: "\<And>i. i \<in> S \<Longrightarrow>
      case_prod (L i) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and clsJ: "\<And>i t. i \<in> S \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      J i t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (H i)) t"
    and clsK: "\<And>i t. i \<in> S \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      K i t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (L i)) t"
    and contJ: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..T} (\<lambda>s. J i s w)"
    and contK: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..T} (\<lambda>s. K i s w)"
    and contG: "AE w in M. continuous_on {0..T} (\<lambda>s. G s w)"
  obtains q where "strict_mono q"
    and "AE w in M.
      (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
        (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
        (\<lambda>s. G s w * H i s w * L i s w)) \<and>
      uniform_limit {0..T}
        (\<lambda>k t. ito_weighted_cross_qvar
          (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>i\<in>S. K i s w) T G (r (q k)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G s w * H i s w * L i s w)) sequentially"
proof -
  let ?pairs = "S \<times> S"
  let ?Rc = "\<lambda>a b u w. (b = a \<longrightarrow>
      (\<forall>t\<in>{0..T}. set_integrable (ito_bracket_prefix.bracket_kernel M (A a) T w) {0<..t}
        (\<lambda>s. G s w * H a s w * L a s w))) \<and>
    uniform_limit {0..T}
      (\<lambda>k t. ito_weighted_cross_qvar (J a) (K b) T G (r (u k)) t w)
      (\<lambda>t. if b = a then
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A a) T w.
          G s w * H a s w * L a s w) else 0) sequentially"
  let ?R = "\<lambda>p u w. ?Rc (fst p) (snd p) u w"
  have fin: "finite ?pairs" using S by simp
  have step: "\<exists>v::nat \<Rightarrow> nat. strict_mono v \<and> (AE w in M. ?R p (u \<circ> v) w)"
    if p: "p \<in> ?pairs" and u: "strict_mono u" for p and u
  proof -
    obtain i j where pj: "p = (i, j)" by (cases p) blast
    have i: "i \<in> S" and j: "j \<in> S" using p pj by auto
    have ru: "strict_mono (\<lambda>k. r (u k))" using r u by (simp add: strict_mono_def)
    show ?thesis
    proof (cases "j = i")
      case True
      interpret I: ito_horizon M F "X i" "A i" T
        by (intro ito_horizon.intro[OF driver[of i]] ito_horizon_axioms.intro T)
      obtain v where v: "strict_mono v"
        and ae: "AE w in M.
          (\<forall>t\<in>{0..T}. set_integrable (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G s w * H i s w * L i s w)) \<and>
          uniform_limit {0..T} (\<lambda>k t. ito_weighted_cross_qvar (J i) (K i) T G (r (u (v k))) t w)
            (\<lambda>t. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G s w * H i s w * L i s w) sequentially"
        by (rule I.ito_integral_weighted_cross_qvar_AE_refine
          [OF ru predH[OF i] predL[OF i] engH[OF i] engL[OF i]
            clsJ[OF i] clsK[OF i] contJ[OF i] contK[OF i] contG])
      from v ae show ?thesis by (intro exI[of _ v]) (simp add: pj True comp_def)
    next
      case False
      have ij: "i \<noteq> j" using False by blast
      obtain v where v: "strict_mono v"
        and ae: "AE w in M. uniform_limit {0..T}
          (\<lambda>k t. ito_weighted_cross_qvar (J i) (K j) T G (r (u (v k))) t w)
          (\<lambda>_. (0::real)) sequentially"
        by (rule ito_integral_weighted_cross_qvar_distinct_AE_refine
          [OF T ru ij predH[OF i] predL[OF j] engH[OF i] engL[OF j]
            clsJ[OF i] clsK[OF j] contJ[OF i] contK[OF j] contG])
      from v ae show ?thesis by (intro exI[of _ v]) (simp add: pj False comp_def)
    qed
  qed
  have sub: "AE w in M. ?R p (u \<circ> v) w"
    if "p \<in> ?pairs" and P: "AE w in M. ?R p u w" and v: "strict_mono v" for p u v
    using P
  proof eventually_elim
    fix w assume h: "?R p u w"
    have lim_sub: "uniform_limit {0..T}
      (\<lambda>k t. ito_weighted_cross_qvar (J (fst p)) (K (snd p)) T G (r (u (v k))) t w)
      (\<lambda>t. if snd p = fst p then
        (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A (fst p)) T w.
          G s w * H (fst p) s w * L (fst p) s w) else 0) sequentially"
      by (rule uniform_limit_subseq[OF v conjunct2[OF h]])
    from conjunct1[OF h] lim_sub show "?R p (u \<circ> v) w"
      unfolding comp_def by (rule conjI)
  qed
  have ex_refine: "\<exists>q. strict_mono q \<and> (\<forall>p\<in>?pairs. AE w in M. ?R p q w)"
  proof (cases "S = {}")
    case True
    show ?thesis by (intro exI[of _ id]) (simp add: True strict_mono_def)
  next
    case False
    show ?thesis
    proof (rule finite_subseq_refine[of ?pairs "\<lambda>p u. AE w in M. ?R p u w"])
      show "finite ?pairs" by (rule fin)
    next
      show "\<And>p u. p \<in> ?pairs \<Longrightarrow> strict_mono (u :: nat \<Rightarrow> nat) \<Longrightarrow>
          (\<exists>v::nat \<Rightarrow> nat. strict_mono v \<and> (AE w in M. ?R p (u \<circ> v) w))"
        by (rule step, assumption+)
    next
      show "\<And>p u v. p \<in> ?pairs \<Longrightarrow> (AE w in M. ?R p (u :: nat \<Rightarrow> nat) w) \<Longrightarrow>
          strict_mono (v :: nat \<Rightarrow> nat) \<Longrightarrow> (AE w in M. ?R p (u \<circ> v) w)"
        by (rule sub, assumption+)
    next
      fix rr assume rr: "strict_mono rr" and rp: "\<And>p. p \<in> ?pairs \<Longrightarrow> AE w in M. ?R p rr w"
      show ?thesis
      proof (intro exI[of _ rr] conjI)
        show "strict_mono rr" by (rule rr)
        show "\<forall>p\<in>?pairs. AE w in M. ?R p rr w"
          by (rule ballI, rule rp)
      qed
    qed
  qed
  from ex_refine obtain q where q: "strict_mono q"
    and q_pair: "\<And>p. p \<in> ?pairs \<Longrightarrow> AE w in M. ?R p q w" by blast
  have ae_pairs: "AE w in M. \<forall>p\<in>?pairs. ?R p q w"
    by (rule AE_finite_allI[OF fin]) (rule q_pair)
  have result: "AE w in M. (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
        (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
        (\<lambda>s. G s w * H i s w * L i s w)) \<and>
      uniform_limit {0..T}
        (\<lambda>k t. ito_weighted_cross_qvar
          (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>i\<in>S. K i s w) T G (r (q k)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G s w * H i s w * L i s w)) sequentially"
    using ae_pairs
  proof eventually_elim
    fix w
    assume path: "\<forall>p\<in>?pairs. ?R p q w"
    have pair: "?Rc i j q w" if i: "i \<in> S" and j: "j \<in> S" for i j
    proof -
      have mem: "(i, j) \<in> ?pairs" using i j by simp
      have h: "?R (i, j) q w" by (rule path[rule_format, OF mem])
      have limfun: "(\<lambda>t. if j = i then (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A (fst (i, j))) T w.
            G s w * H (fst (i, j)) s w * L (fst (i, j)) s w) else 0) =
          (\<lambda>t. if j = i then (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G s w * H i s w * L i s w) else 0)"
        by (rule ext, simp)
      have cross: "?Rc (fst (i, j)) (snd (i, j)) q w = ?Rc i j q w"
        using limfun by simp
      show ?thesis by (subst cross[symmetric], rule h)
    qed
    have diag: "\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
        (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
        (\<lambda>s. G s w * H i s w * L i s w)"
    proof (rule ballI)
      fix i assume i: "i \<in> S"
      from conjunct1[OF pair[OF i i]] show "\<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G s w * H i s w * L i s w)" by simp
    qed
    have inner: "uniform_limit {0..T}
        (\<lambda>k t. \<Sum>j\<in>S. ito_weighted_cross_qvar (J i) (K j) T G (r (q k)) t w)
        (\<lambda>t. \<Sum>j\<in>S. (if j = i then
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G s w * H i s w * L i s w) else 0)) sequentially" if i: "i \<in> S" for i
    proof (rule uniform_limit_finite_sum[OF S])
      fix j assume j: "j \<in> S"
      show "uniform_limit {0..T}
          (\<lambda>k t. ito_weighted_cross_qvar (J i) (K j) T G (r (q k)) t w)
          (\<lambda>t. if j = i then (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G s w * H i s w * L i s w) else 0) sequentially"
        by (rule conjunct2[OF pair[OF i j]])
    qed
    have summed: "uniform_limit {0..T}
        (\<lambda>k t. \<Sum>i\<in>S. \<Sum>j\<in>S. ito_weighted_cross_qvar (J i) (K j) T G (r (q k)) t w)
        (\<lambda>t. \<Sum>i\<in>S. \<Sum>j\<in>S. (if j = i then
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G s w * H i s w * L i s w) else 0)) sequentially"
    proof (rule uniform_limit_finite_sum[OF S])
      fix i assume i: "i \<in> S"
      show "uniform_limit {0..T}
          (\<lambda>k t. \<Sum>j\<in>S. ito_weighted_cross_qvar (J i) (K j) T G (r (q k)) t w)
          (\<lambda>t. \<Sum>j\<in>S. (if j = i then
            (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G s w * H i s w * L i s w) else 0)) sequentially"
        by (rule inner[OF i])
    qed
    have expand: "(\<lambda>k t. ito_weighted_cross_qvar
          (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>i\<in>S. K i s w) T G (r (q k)) t w) =
        (\<lambda>k t. \<Sum>i\<in>S. \<Sum>j\<in>S. ito_weighted_cross_qvar (J i) (K j) T G (r (q k)) t w)"
      by (rule ext)+ (rule ito_weighted_cross_qvar_sum[OF S])
    have collapse: "(\<lambda>t. \<Sum>i\<in>S. \<Sum>j\<in>S. (if j = i then
          (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G s w * H i s w * L i s w) else 0)) =
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G s w * H i s w * L i s w))"
    proof (rule ext)
      fix t
      show "(\<Sum>i\<in>S. \<Sum>j\<in>S. (if j = i then
            (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G s w * H i s w * L i s w) else 0)) =
          (\<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G s w * H i s w * L i s w))"
      proof (rule sum.cong[OF refl])
        fix i assume i: "i \<in> S"
        show "(\<Sum>j\<in>S. (if j = i then
              (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
                G s w * H i s w * L i s w) else 0)) =
            (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G s w * H i s w * L i s w)"
          by (subst sum.delta[OF S], simp add: i)
      qed
    qed
    have limit: "uniform_limit {0..T}
        (\<lambda>k t. ito_weighted_cross_qvar
          (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>i\<in>S. K i s w) T G (r (q k)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G s w * H i s w * L i s w)) sequentially"
      using summed by (simp only: expand collapse)
    show "(\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
        (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
        (\<lambda>s. G s w * H i s w * L i s w)) \<and>
      uniform_limit {0..T}
        (\<lambda>k t. ito_weighted_cross_qvar
          (\<lambda>s w. \<Sum>i\<in>S. J i s w) (\<lambda>s w. \<Sum>i\<in>S. K i s w) T G (r (q k)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G s w * H i s w * L i s w)) sequentially"
      by (rule conjI[OF diag limit])
  qed
  show thesis by (rule that[OF q result])
qed

lemma ito_weighted_cross_qvar_finite_variation_error:
  fixes U W V Z G :: "real \<Rightarrow> 'a \<Rightarrow> real"
    and a b :: "'a \<Rightarrow> real"
  assumes T: "0 \<le> T"
    and U: "continuous_on {0..T} (\<lambda>s. U s w)"
    and W: "continuous_on {0..T} (\<lambda>s. W s w)"
    and V: "continuous_on {0..T} (\<lambda>s. V s w)"
           "ito_bounded_variation (\<lambda>s. V s w) T"
    and Z: "continuous_on {0..T} (\<lambda>s. Z s w)"
           "ito_bounded_variation (\<lambda>s. Z s w) T"
    and G: "continuous_on {0..T} (\<lambda>s. G s w)"
  shows "uniform_limit {0..T} (\<lambda>n t.
    ito_weighted_cross_qvar (\<lambda>s w. a w + V s w + U s w)
      (\<lambda>s w. b w + Z s w + W s w) T G n t w -
    ito_weighted_cross_qvar U W T G n t w) (\<lambda>_. 0) sequentially"
proof -
  have bvP: "ito_bounded_variation (\<lambda>s. V s w + Z s w) T"
  proof -
    have "ito_bounded_variation (\<lambda>s. V s w + 1 * Z s w) T"
      by (rule ito_bounded_variation_lincomb) (use V Z in auto)
    then show ?thesis by simp
  qed
  have bvM: "ito_bounded_variation (\<lambda>s. V s w - Z s w) T"
  proof -
    have "ito_bounded_variation (\<lambda>s. V s w + (- 1) * Z s w) T"
      by (rule ito_bounded_variation_lincomb) (use V Z in auto)
    then show ?thesis by simp
  qed
  have cP: "continuous_on {0..T} (\<lambda>s. V s w + Z s w)"
    using V Z by (intro continuous_on_add)
  have cM: "continuous_on {0..T} (\<lambda>s. V s w - Z s w)"
    using V Z by (intro continuous_on_diff)
  have nP: "continuous_on {0..T} (\<lambda>s. U s w + W s w)"
    using U W by (intro continuous_on_add)
  have nM: "continuous_on {0..T} (\<lambda>s. U s w - W s w)"
    using U W by (intro continuous_on_diff)
  have plus: "uniform_limit {0..T} (\<lambda>n t.
      capped_dyadic_weighted_qvar (\<lambda>s w. (a w + b w) + (V s w + Z s w) + (U s w + W s w)) T G n t w -
      capped_dyadic_weighted_qvar (\<lambda>s w. U s w + W s w) T G n t w)
      (\<lambda>_. 0) sequentially"
    using T nP cP bvP G by (rule capped_dyadic_weighted_qvar_finite_variation_error)
  have minus: "uniform_limit {0..T} (\<lambda>n t.
      capped_dyadic_weighted_qvar (\<lambda>s w. (a w - b w) + (V s w - Z s w) + (U s w - W s w)) T G n t w -
      capped_dyadic_weighted_qvar (\<lambda>s w. U s w - W s w) T G n t w)
      (\<lambda>_. 0) sequentially"
    using T nM cM bvM G by (rule capped_dyadic_weighted_qvar_finite_variation_error)
  have e1: "\<And>n t. capped_dyadic_weighted_qvar (\<lambda>s w. a w + V s w + U s w + (b w + Z s w + W s w)) T G n t w =
      capped_dyadic_weighted_qvar (\<lambda>s w. (a w + b w) + (V s w + Z s w) + (U s w + W s w)) T G n t w"
  proof -
    fix n :: nat and t :: real
    show "capped_dyadic_weighted_qvar (\<lambda>s w. a w + V s w + U s w + (b w + Z s w + W s w)) T G n t w =
        capped_dyadic_weighted_qvar (\<lambda>s w. (a w + b w) + (V s w + Z s w) + (U s w + W s w)) T G n t w"
      unfolding capped_dyadic_weighted_qvar_def Let_def
      by (rule sum.cong[OF refl]) algebra
  qed
  have e2: "\<And>n t. capped_dyadic_weighted_qvar (\<lambda>s w. a w + V s w + U s w - (b w + Z s w + W s w)) T G n t w =
      capped_dyadic_weighted_qvar (\<lambda>s w. (a w - b w) + (V s w - Z s w) + (U s w - W s w)) T G n t w"
  proof -
    fix n :: nat and t :: real
    show "capped_dyadic_weighted_qvar (\<lambda>s w. a w + V s w + U s w - (b w + Z s w + W s w)) T G n t w =
        capped_dyadic_weighted_qvar (\<lambda>s w. (a w - b w) + (V s w - Z s w) + (U s w - W s w)) T G n t w"
      unfolding capped_dyadic_weighted_qvar_def Let_def
      by (rule sum.cong[OF refl]) algebra
  qed
  have lim: "uniform_limit {0..T} (\<lambda>n t.
      ((capped_dyadic_weighted_qvar (\<lambda>s w. (a w + b w) + (V s w + Z s w) + (U s w + W s w)) T G n t w -
        capped_dyadic_weighted_qvar (\<lambda>s w. U s w + W s w) T G n t w) -
       (capped_dyadic_weighted_qvar (\<lambda>s w. (a w - b w) + (V s w - Z s w) + (U s w - W s w)) T G n t w -
        capped_dyadic_weighted_qvar (\<lambda>s w. U s w - W s w) T G n t w)) / 4)
      (\<lambda>_. 0) sequentially"
    by (rule uniform_limit_diff_div4_zero[OF plus minus])
  have feq: "(\<lambda>n t. ito_weighted_cross_qvar (\<lambda>s w. a w + V s w + U s w) (\<lambda>s w. b w + Z s w + W s w) T G n t w -
        ito_weighted_cross_qvar U W T G n t w) =
      (\<lambda>n t.
      ((capped_dyadic_weighted_qvar (\<lambda>s w. (a w + b w) + (V s w + Z s w) + (U s w + W s w)) T G n t w -
        capped_dyadic_weighted_qvar (\<lambda>s w. U s w + W s w) T G n t w) -
       (capped_dyadic_weighted_qvar (\<lambda>s w. (a w - b w) + (V s w - Z s w) + (U s w - W s w)) T G n t w -
        capped_dyadic_weighted_qvar (\<lambda>s w. U s w - W s w) T G n t w)) / 4)"
  proof (rule ext)+
    fix n :: nat and t :: real
    show "ito_weighted_cross_qvar (\<lambda>s w. a w + V s w + U s w) (\<lambda>s w. b w + Z s w + W s w) T G n t w -
        ito_weighted_cross_qvar U W T G n t w =
      ((capped_dyadic_weighted_qvar (\<lambda>s w. (a w + b w) + (V s w + Z s w) + (U s w + W s w)) T G n t w -
        capped_dyadic_weighted_qvar (\<lambda>s w. U s w + W s w) T G n t w) -
       (capped_dyadic_weighted_qvar (\<lambda>s w. (a w - b w) + (V s w - Z s w) + (U s w - W s w)) T G n t w -
        capped_dyadic_weighted_qvar (\<lambda>s w. U s w - W s w) T G n t w)) / 4"
      by (simp only: ito_weighted_cross_qvar_def e1 e2) (simp add: diff_divide_distrib ac_simps)
  qed
  show ?thesis using lim feq by simp
qed

lemma ito_weighted_cross_qvar_self_one:
  fixes X :: "real \<Rightarrow> 'a \<Rightarrow> real"
  shows "ito_weighted_cross_qvar X X T (\<lambda>_ _. 1) n t w = capped_dyadic_qvar X T n t w"
  by (simp add: ito_weighted_cross_qvar_cells capped_dyadic_qvar_def qvar_def power2_eq_square)

lemma (in ito_orthogonal_drivers) md_noise_sum_cross_qvar_AE_refine:
  fixes S :: "'i set" and T :: real and r :: "nat \<Rightarrow> nat"
    and H J :: "'i \<Rightarrow> 'v::euclidean_space \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and G :: "'v \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes S: "finite S" and T: "0 \<le> T" and r: "strict_mono r"
    and pred: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      predictable_process M F 0 (H i b)"
    and energy: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      case_prod (H i b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and cls: "\<And>i b t. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      J i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (H i b)) t"
    and cont: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..T} (\<lambda>s. J i b s w)"
    and G: "\<And>b c. b \<in> Basis \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..T} (\<lambda>s. G b c s w)"
  obtains q where "strict_mono q"
    and "AE w in M.
      (\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
            (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially) \<and>
      (\<forall>b\<in>Basis. uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q j)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          H i b s w * H i b s w)) sequentially)"
proof -

  let ?PP = "\<lambda>p :: 'v \<times> 'v. \<lambda>u :: nat \<Rightarrow> nat. \<lambda>w.
    (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
      (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
      (\<lambda>s. G (fst p) (snd p) s w * H i (fst p) s w * H i (snd p) s w)) \<and>
    uniform_limit {0..T}
      (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i (fst p) s w)
        (\<lambda>s w. \<Sum>i\<in>S. J i (snd p) s w) T (G (fst p) (snd p)) (r (u j)) t w)
      (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
        G (fst p) (snd p) s w * H i (fst p) s w * H i (snd p) s w)) sequentially"

  have pair_step: "\<exists>v::nat \<Rightarrow> nat. strict_mono v \<and> (AE w in M. ?PP p (u \<circ> v) w)"
    if p: "p \<in> (Basis :: 'v set) \<times> Basis" and u: "strict_mono u" for p u
  proof -
    obtain b c where bc: "p = (b, c)" "b \<in> Basis" "c \<in> Basis" using p by (cases p) auto
    have ru: "strict_mono (r \<circ> u)" using r u by (simp add: strict_mono_def)
    note predb = pred[OF _ bc(2)] and predc = pred[OF _ bc(3)]
    note engb = energy[OF _ bc(2)] and engc = energy[OF _ bc(3)]
    note clsb = cls[OF _ bc(2)] and clsc = cls[OF _ bc(3)]
    note contb = cont[OF _ bc(2)] and contc = cont[OF _ bc(3)]
    have gbc: "AE w in M. continuous_on {0..T} (\<lambda>s. G b c s w)" by (rule G[OF bc(2) bc(3)])
    obtain v where v: "strict_mono v"
      and ae: "AE w in M. ((\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
          uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) ((r \<circ> u) (v j)) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially)"
      by (rule ito_integral_sum_weighted_cross_qvar_AE_refine
        [OF S T ru predb predc engb engc clsb clsc contb contc gbc])
    have conv: "AE w in M. ?PP p (u \<circ> v) w"
      using ae by (rule eventually_mono) (simp add: bc o_apply)
    from v conv show ?thesis by (intro exI[of _ v] conjI)
  qed

  have pair_sub: "AE w in M. ?PP p (u \<circ> v) w"
    if p: "p \<in> (Basis :: 'v set) \<times> Basis" and P: "AE w in M. ?PP p u w" and v: "strict_mono v" for p u v
    using P
  proof (rule eventually_mono)
    fix w assume h: "?PP p u w"
    have h1: "(\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
        (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
        (\<lambda>s. G (fst p) (snd p) s w * H i (fst p) s w * H i (snd p) s w))"
      using h by (rule conjunct1)
    have h2: "uniform_limit {0..T}
        (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i (fst p) s w)
          (\<lambda>s w. \<Sum>i\<in>S. J i (snd p) s w) T (G (fst p) (snd p)) (r (u j)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G (fst p) (snd p) s w * H i (fst p) s w * H i (snd p) s w)) sequentially"
      using h by (rule conjunct2)
    have h3: "uniform_limit {0..T}
        (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i (fst p) s w)
          (\<lambda>s w. \<Sum>i\<in>S. J i (snd p) s w) T (G (fst p) (snd p)) (r (u (v j))) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          G (fst p) (snd p) s w * H i (fst p) s w * H i (snd p) s w)) sequentially"
      by (rule uniform_limit_subseq[OF v h2])
    show "?PP p (u \<circ> v) w" using h1 h3 by (intro conjI, simp_all add: o_apply)
  qed

  have ex_pair: "\<exists>q1. strict_mono q1 \<and> (\<forall>p\<in>(Basis :: 'v set) \<times> Basis. AE w in M. ?PP p q1 w)"
  proof (rule finite_subseq_refine[of "(Basis :: 'v set) \<times> Basis" "\<lambda>p u. AE w in M. ?PP p u w"])
    show "finite ((Basis :: 'v set) \<times> Basis)" by simp
  next
    fix p :: "'v \<times> 'v" and u :: "nat \<Rightarrow> nat"
    assume "p \<in> (Basis :: 'v set) \<times> Basis" and "strict_mono u"
    then show "\<exists>v::nat \<Rightarrow> nat. strict_mono v \<and> (AE w in M. ?PP p (u \<circ> v) w)"
      by (rule pair_step)
  next
    fix p :: "'v \<times> 'v" and u v :: "nat \<Rightarrow> nat"
    assume "p \<in> (Basis :: 'v set) \<times> Basis" and "AE w in M. ?PP p u w" and "strict_mono v"
    then show "AE w in M. ?PP p (u \<circ> v) w" by (rule pair_sub)
  next
    fix rr :: "nat \<Rightarrow> nat"
    assume rr: "strict_mono rr" and rp: "\<And>p. p \<in> (Basis :: 'v set) \<times> Basis \<Longrightarrow> AE w in M. ?PP p rr w"
    show "\<exists>q1. strict_mono q1 \<and> (\<forall>p\<in>(Basis :: 'v set) \<times> Basis. AE w in M. ?PP p q1 w)"
      by (intro exI[of _ rr] conjI rr ballI rp)
  qed
  obtain q1 where q1: "strict_mono q1"
    and q1P: "\<And>p. p \<in> (Basis :: 'v set) \<times> Basis \<Longrightarrow> AE w in M. ?PP p q1 w"
    using ex_pair by blast

  let ?PO = "\<lambda>b :: 'v. \<lambda>u :: nat \<Rightarrow> nat. \<lambda>w.
    uniform_limit {0..T}
      (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q1 (u j))) t w)
      (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
        H i b s w * H i b s w)) sequentially"

  have one_step: "\<exists>v::nat \<Rightarrow> nat. strict_mono v \<and> (AE w in M. ?PO b (u \<circ> v) w)"
    if b: "b \<in> Basis" and u: "strict_mono u" for b u
  proof -
    have ru: "strict_mono (\<lambda>j. r (q1 (u j)))" using r q1 u by (simp add: strict_mono_def)
    note predb = pred[OF _ b] and engb = energy[OF _ b]
    note clsb = cls[OF _ b] and contb = cont[OF _ b]
    have cG1: "AE w in M. continuous_on {0..T} (\<lambda>s. (\<lambda>_ _. 1) s w)"
      by (simp add: continuous_on_const)
    obtain v where v: "strict_mono v"
      and ae: "AE w in M. ((\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. (\<lambda>_ _. 1) s w * H i b s w * H i b s w)) \<and>
          uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (\<lambda>_ _. 1) ((\<lambda>j. r (q1 (u j))) (v j)) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              (\<lambda>_ _. 1) s w * H i b s w * H i b s w)) sequentially)"
      by (rule ito_integral_sum_weighted_cross_qvar_AE_refine
        [OF S T ru predb predb engb engb clsb clsb contb contb cG1])
    have ae2: "AE w in M. uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
            (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (\<lambda>_ _. 1) ((\<lambda>j. r (q1 (u j))) (v j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            (\<lambda>_ _. 1) s w * H i b s w * H i b s w)) sequentially"
      using ae by (rule eventually_mono) (rule conjunct2)
    have conv: "AE w in M. ?PO b (u \<circ> v) w"
      using ae2
    proof eventually_elim
      case (elim w)
      have lim1: "(\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            (\<lambda>_ _. 1) s w * H i b s w * H i b s w)) =
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            H i b s w * H i b s w))"
        by (rule ext, rule sum.cong[OF refl]) simp
      show "?PO b (u \<circ> v) w" using elim
        by (rule uniform_limit_cong'[THEN iffD1, rotated 2])
           (simp_all add: lim1 ito_weighted_cross_qvar_self_one o_apply)
    qed
    from v conv show ?thesis by (intro exI[of _ v] conjI)
  qed

  have one_sub: "AE w in M. ?PO b (u \<circ> v) w"
    if b: "b \<in> Basis" and P: "AE w in M. ?PO b u w" and v: "strict_mono v" for b u v
    using P
  proof (rule eventually_mono)
    fix w assume h: "?PO b u w"
    have h2: "uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q1 (u (v j)))) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          H i b s w * H i b s w)) sequentially"
      by (rule uniform_limit_subseq[OF v h])
    show "?PO b (u \<circ> v) w" using h2 by simp
  qed

  have ex_one: "\<exists>q2. strict_mono q2 \<and> (\<forall>b\<in>Basis. AE w in M. ?PO b q2 w)"
  proof (rule finite_subseq_refine[of "Basis :: 'v set" "\<lambda>b u. AE w in M. ?PO b u w"])
    show "finite (Basis :: 'v set)" by simp
  next
    fix b :: 'v and u :: "nat \<Rightarrow> nat"
    assume "b \<in> Basis" and "strict_mono u"
    then show "\<exists>v::nat \<Rightarrow> nat. strict_mono v \<and> (AE w in M. ?PO b (u \<circ> v) w)"
      by (rule one_step)
  next
    fix b :: 'v and u v :: "nat \<Rightarrow> nat"
    assume "b \<in> Basis" and "AE w in M. ?PO b u w" and "strict_mono v"
    then show "AE w in M. ?PO b (u \<circ> v) w" by (rule one_sub)
  next
    fix rr :: "nat \<Rightarrow> nat"
    assume rr: "strict_mono rr" and rp: "\<And>b. b \<in> Basis \<Longrightarrow> AE w in M. ?PO b rr w"
    show "\<exists>q2. strict_mono q2 \<and> (\<forall>b\<in>Basis. AE w in M. ?PO b q2 w)"
      by (intro exI[of _ rr] conjI rr ballI rp)
  qed
  obtain q2 where q2: "strict_mono q2"
    and q2P: "\<And>b. b \<in> Basis \<Longrightarrow> AE w in M. ?PO b q2 w"
    using ex_one by blast

  have fin_pair: "finite ((Basis :: 'v set) \<times> Basis)" by simp
  have P1: "AE w in M. \<forall>p\<in>(Basis :: 'v set) \<times> Basis. ?PP p q1 w"
    by (rule AE_finite_allI[OF fin_pair]) (rule q1P)
  have P2: "AE w in M. \<forall>b\<in>Basis. ?PO b q2 w"
    by (rule AE_finite_allI[OF finite_Basis]) (rule q2P)
  have result: "AE w in M.
      (\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
            (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q1 (q2 j))) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially) \<and>
      (\<forall>b\<in>Basis. uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q1 (q2 j))) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          H i b s w * H i b s w)) sequentially)"
    using P1 P2
  proof eventually_elim
    case (elim w)
    show "(\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
            (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q1 (q2 j))) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially) \<and>
      (\<forall>b\<in>Basis. uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q1 (q2 j))) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          H i b s w * H i b s w)) sequentially)"
    proof (rule conjI)
      show "\<forall>b\<in>Basis. \<forall>c\<in>Basis.
          (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
          uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q1 (q2 j))) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
      proof ((rule ballI)+)
        fix b c :: 'v
        assume b: "b \<in> Basis" and c: "c \<in> Basis"
        have pbc0: "?PP (b, c) q1 w" using elim(1) b c by blast
        note pbc = pbc0[simplified]
        have integ1: "(\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G b c s w * H i b s w * H i c s w))"
          using pbc by (rule conjunct1)
        have lim1q: "uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q1 j)) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
          using pbc by (rule conjunct2)
        have lim1r: "uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q1 (q2 j))) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
          by (rule uniform_limit_subseq[OF q2 lim1q])
        show "(\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
          uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q1 (q2 j))) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
          using integ1 lim1r by (rule conjI)
      qed
      show "\<forall>b\<in>Basis. uniform_limit {0..T}
          (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q1 (q2 j))) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            H i b s w * H i b s w)) sequentially"
      proof (rule ballI)
        fix b :: 'v assume b: "b \<in> Basis"
        have ob: "?PO b q2 w" using elim(2) b by blast
        show "uniform_limit {0..T}
          (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q1 (q2 j))) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            H i b s w * H i b s w)) sequentially"
          using ob by simp
      qed
    qed
  qed

  have qq: "strict_mono (\<lambda>j. q1 (q2 j))" using q1 q2 by (simp add: strict_mono_def)
  show thesis by (rule that[OF qq result])
qed

lemma (in ito_orthogonal_drivers) md_state_weighted_cross_qvar_AE_refine:
  fixes S :: "'i set" and T :: real and r :: "nat \<Rightarrow> nat"
    and H J :: "'i \<Rightarrow> 'v::euclidean_space \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and G :: "'v \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and Y V :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and y :: "'a \<Rightarrow> 'v"
  assumes S: "finite S" and T: "0 \<le> T" and r: "strict_mono r"
    and pred: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      predictable_process M F 0 (H i b)"
    and energy: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      case_prod (H i b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and cls: "\<And>i b t. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      J i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (H i b)) t"
    and cont: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..T} (\<lambda>s. J i b s w)"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    and coord: "AE w in M. \<forall>b\<in>Basis. \<forall>s\<in>{0..T}.
      Y s w \<bullet> b = y w \<bullet> b + V s w \<bullet> b + (\<Sum>i\<in>S. J i b s w)"
    and G: "\<And>b c. b \<in> Basis \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      AE w in M. continuous_on {0..T} (\<lambda>s. G b c s w)"
  obtains q where "strict_mono q"
    and "AE w in M.
      (\<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> B) \<and>
      (\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
            T (G b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially)"
proof -
  obtain q where q: "strict_mono q"
    and noise: "AE w in M.
      (\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
            (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially) \<and>
      (\<forall>b\<in>Basis. uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q j)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          H i b s w * H i b s w)) sequentially)"
    by (rule md_noise_sum_cross_qvar_AE_refine[OF S T r pred energy cls cont G]) blast
  have cont_all: "AE w in M. \<forall>b\<in>Basis. \<forall>i\<in>S. continuous_on {0..T} (\<lambda>s. J i b s w)"
  proof (rule AE_finite_allI[OF finite_Basis])
    fix b :: 'v assume b: "b \<in> Basis"
    show "AE w in M. \<forall>i\<in>S. continuous_on {0..T} (\<lambda>s. J i b s w)"
      by (rule AE_finite_allI[OF S]) (rule cont[OF _ b])
  qed
  have Gall: "AE w in M. \<forall>b\<in>Basis. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>s. G b c s w)"
  proof (rule AE_finite_allI[OF finite_Basis])
    fix b :: 'v assume b: "b \<in> Basis"
    show "AE w in M. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>s. G b c s w)"
      by (rule AE_finite_allI[OF finite_Basis]) (rule G[OF b])
  qed
  let ?NZ = "\<lambda>w. (\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
            (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially) \<and>
      (\<forall>b\<in>Basis. uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q j)) t w)
        (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          H i b s w * H i b s w)) sequentially)"
  let ?PA = "\<lambda>w. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
  let ?CO = "\<lambda>w. \<forall>b\<in>Basis. \<forall>s\<in>{0..T}.
      Y s w \<bullet> b = y w \<bullet> b + V s w \<bullet> b + (\<Sum>i\<in>S. J i b s w)"
  let ?CA = "\<lambda>w. \<forall>b\<in>Basis. \<forall>i\<in>S. continuous_on {0..T} (\<lambda>s. J i b s w)"
  let ?GA = "\<lambda>w. \<forall>b\<in>Basis. \<forall>c\<in>Basis. continuous_on {0..T} (\<lambda>s. G b c s w)"
  have main_ev: "AE w in M. ?NZ w \<and> ?PA w \<and> ?CO w \<and> ?CA w \<and> ?GA w"
    using noise paths coord cont_all Gall by (simp add: eventually_conj_iff)
  have diag_b: "\<And>w b. ?NZ w \<Longrightarrow> ?PA w \<Longrightarrow> ?CO w \<Longrightarrow> ?CA w \<Longrightarrow> b \<in> Basis \<Longrightarrow>
    uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w)
    (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      H i b s w * H i b s w)) sequentially"
  proof -
    fix w b
    let ?U = "\<lambda>s w. \<Sum>i\<in>S. J i b s w"
    let ?K = "\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      H i b s w * H i b s w)"
    assume nz: "?NZ w" and pa: "?PA w" and co: "?CO w" and ca: "?CA w" and b: "b \<in> Basis"
    have cU: "continuous_on {0..T} (\<lambda>s. ?U s w)"
      using ca b by (intro continuous_on_sum) auto
    have cV: "continuous_on {0..T} (\<lambda>s. V s w \<bullet> b)"
      using conjunct1[OF pa] by (intro continuous_intros)
    have bv: "ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T"
      using conjunct2[OF pa] b by (rule bspec)
    have c1: "continuous_on {0..T} (\<lambda>s. (\<lambda>_ _. 1) s w)"
      by (simp add: continuous_on_const)
    have err: "uniform_limit {0..T} (\<lambda>n t.
        ito_weighted_cross_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w)
          (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T (\<lambda>_ _. 1) n t w -
        ito_weighted_cross_qvar ?U ?U T (\<lambda>_ _. 1) n t w) (\<lambda>_. 0) sequentially"
      by (rule ito_weighted_cross_qvar_finite_variation_error
        [where U="?U" and W="?U" and V="\<lambda>s w. V s w \<bullet> b"
          and Z="\<lambda>s w. V s w \<bullet> b" and a="\<lambda>w. y w \<bullet> b"
          and b="\<lambda>w. y w \<bullet> b" and G="\<lambda>_ _. 1" and w=w,
          OF T cU cU cV bv cV bv c1])
    have err2: "uniform_limit {0..T} (\<lambda>n t.
        capped_dyadic_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T n t w -
        capped_dyadic_qvar ?U T n t w) (\<lambda>_. 0) sequentially"
      using err by (simp add: ito_weighted_cross_qvar_self_one)
    have rq: "strict_mono (\<lambda>j. r (q j))" using r q by (simp add: strict_mono_def)
    have errq: "uniform_limit {0..T} (\<lambda>j t.
        capped_dyadic_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T (r (q j)) t w -
        capped_dyadic_qvar ?U T (r (q j)) t w) (\<lambda>_. 0) sequentially"
    proof (rule uniform_limitI)
      fix e :: real assume e: "0 < e"
      from uniform_limitD[OF err2 e]
      show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        dist (capped_dyadic_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T (r (q j)) t w -
          capped_dyadic_qvar ?U T (r (q j)) t w) 0 < e"
        by (rule eventually_subseq[OF rq])
    qed
    have limU: "uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w) T (r (q j)) t w) ?K sequentially"
      using conjunct2[OF nz] b by (rule bspec)
    have add: "uniform_limit {0..T} (\<lambda>j t.
        (capped_dyadic_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T (r (q j)) t w -
         capped_dyadic_qvar ?U T (r (q j)) t w) +
        capped_dyadic_qvar ?U T (r (q j)) t w) (\<lambda>t. 0 + ?K t) sequentially"
      by (rule uniform_limit_add[OF errq limU])
    have cq: "\<And>n t. t \<in> {0..T} \<Longrightarrow>
      capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T n t w =
      capped_dyadic_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T n t w"
    proof -
      fix n t assume t: "t \<in> {0..T}"
      have "capped_dyadic_weighted_qvar (\<lambda>s w. Y s w \<bullet> b) T (\<lambda>_ _. 1) n t w =
          capped_dyadic_weighted_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T (\<lambda>_ _. 1) n t w"
        by (rule capped_dyadic_weighted_qvar_cong_horizon[OF T t]) (use co b in auto)
      then show "capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T n t w =
        capped_dyadic_qvar (\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?U s w) T n t w" by simp
    qed
    show "uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w)
    (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      H i b s w * H i b s w)) sequentially"
      using add by (rule uniform_limit_cong'[THEN iffD1, rotated 2]) (simp_all add: cq)
  qed
  have bnd_b: "\<And>w b. ?NZ w \<Longrightarrow> ?PA w \<Longrightarrow> ?CO w \<Longrightarrow> ?CA w \<Longrightarrow> b \<in> Basis \<Longrightarrow>
    \<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
      capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w \<le> B"
  proof -
    fix w b
    let ?K = "\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      H i b s w * H i b s w)"
    assume nz: "?NZ w" and pa: "?PA w" and co: "?CO w" and ca: "?CA w" and b: "b \<in> Basis"
    have diag: "uniform_limit {0..T}
        (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w) ?K sequentially"
      using nz pa co ca b by (rule diag_b)
    have csum: "continuous_on {0..T} (\<lambda>s. \<Sum>i\<in>S. J i b s w)"
      using ca b by (intro continuous_on_sum) auto
    have cV: "continuous_on {0..T} (\<lambda>s. V s w \<bullet> b)"
      using conjunct1[OF pa] by (intro continuous_intros)
    have cdr: "continuous_on {0..T} (\<lambda>s. y w \<bullet> b + V s w \<bullet> b + (\<Sum>i\<in>S. J i b s w))"
      by (intro continuous_on_add continuous_on_const cV csum)
    have jeq: "\<And>x. x \<in> {0..T} \<Longrightarrow> Y x w \<bullet> b = y w \<bullet> b + V x w \<bullet> b + (\<Sum>i\<in>S. J i b x w)"
      using co b by auto
    have Yeq: "continuous_on {0..T} (\<lambda>s. Y s w \<bullet> b) =
      continuous_on {0..T} (\<lambda>s. y w \<bullet> b + V s w \<bullet> b + (\<Sum>i\<in>S. J i b s w))"
      by (rule continuous_on_cong[OF refl]) (use jeq in auto)
    have Yc: "continuous_on {0..T} (\<lambda>s. Y s w \<bullet> b)"
      using Yeq cdr by simp
    have tc: "\<And>j. continuous_on {0..T}
        (\<lambda>t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w)"
    proof -
      fix j
      show "continuous_on {0..T} (\<lambda>t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w)"
        by (rule capped_dyadic_qvar_continuous
          [where Y="\<lambda>s w. Y s w \<bullet> b" and w=w and n="r (q j)", OF T Yc])
    qed
    have Kc: "continuous_on {0..T} ?K"
      by (rule uniform_limit_theorem[OF _ diag]) (simp_all add: tc)
    show "\<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w \<le> B"
      using capped_dyadic_qvar_eventually_bounded[OF Kc diag] by blast
  qed
  have cross_bc: "\<And>w b c. ?NZ w \<Longrightarrow> ?PA w \<Longrightarrow> ?CO w \<Longrightarrow> ?CA w \<Longrightarrow> ?GA w \<Longrightarrow>
    b \<in> Basis \<Longrightarrow> c \<in> Basis \<Longrightarrow>
    uniform_limit {0..T} (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b)
      (\<lambda>s w. Y s w \<bullet> c) T (G b c) (r (q j)) t w)
    (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      G b c s w * H i b s w * H i c s w)) sequentially"
  proof -
    fix w b c
    let ?Ub = "\<lambda>s w. \<Sum>i\<in>S. J i b s w"
    let ?Uc = "\<lambda>s w. \<Sum>i\<in>S. J i c s w"
    let ?Db = "\<lambda>s w. y w \<bullet> b + V s w \<bullet> b + ?Ub s w"
    let ?Dc = "\<lambda>s w. y w \<bullet> c + V s w \<bullet> c + ?Uc s w"
    let ?K = "\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
      G b c s w * H i b s w * H i c s w)"
    assume nz: "?NZ w" and pa: "?PA w" and co: "?CO w" and ca: "?CA w" and ga: "?GA w"
      and b: "b \<in> Basis" and c: "c \<in> Basis"
    have cUb: "continuous_on {0..T} (\<lambda>s. ?Ub s w)"
      using ca b by (intro continuous_on_sum) auto
    have cUc: "continuous_on {0..T} (\<lambda>s. ?Uc s w)"
      using ca c by (intro continuous_on_sum) auto
    have cVb: "continuous_on {0..T} (\<lambda>s. V s w \<bullet> b)"
      using conjunct1[OF pa] by (intro continuous_intros)
    have cVc: "continuous_on {0..T} (\<lambda>s. V s w \<bullet> c)"
      using conjunct1[OF pa] by (intro continuous_intros)
    have bvb: "ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T"
      using conjunct2[OF pa] b by (rule bspec)
    have bvc: "ito_bounded_variation (\<lambda>s. V s w \<bullet> c) T"
      using conjunct2[OF pa] c by (rule bspec)
    have cG: "continuous_on {0..T} (\<lambda>s. G b c s w)"
      by (rule bspec[OF bspec[OF ga b] c])
    have err: "uniform_limit {0..T} (\<lambda>n t.
        ito_weighted_cross_qvar ?Db ?Dc T (G b c) n t w -
        ito_weighted_cross_qvar ?Ub ?Uc T (G b c) n t w) (\<lambda>_. 0) sequentially"
      by (rule ito_weighted_cross_qvar_finite_variation_error
        [where U="?Ub" and W="?Uc" and V="\<lambda>s w. V s w \<bullet> b" and Z="\<lambda>s w. V s w \<bullet> c"
          and a="\<lambda>w. y w \<bullet> b" and b="\<lambda>w. y w \<bullet> c" and G="G b c" and w=w,
          OF T cUb cUc cVb bvb cVc bvc cG])
    have rq: "strict_mono (\<lambda>j. r (q j))" using r q by (simp add: strict_mono_def)
    have errq: "uniform_limit {0..T} (\<lambda>j t.
        ito_weighted_cross_qvar ?Db ?Dc T (G b c) (r (q j)) t w -
        ito_weighted_cross_qvar ?Ub ?Uc T (G b c) (r (q j)) t w) (\<lambda>_. 0) sequentially"
    proof (rule uniform_limitI)
      fix e :: real assume e: "0 < e"
      from uniform_limitD[OF err e]
      show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        dist (ito_weighted_cross_qvar ?Db ?Dc T (G b c) (r (q j)) t w -
          ito_weighted_cross_qvar ?Ub ?Uc T (G b c) (r (q j)) t w) 0 < e"
        by (rule eventually_subseq[OF rq])
    qed
    have limU: "uniform_limit {0..T}
        (\<lambda>j t. ito_weighted_cross_qvar ?Ub ?Uc T (G b c) (r (q j)) t w) ?K sequentially"
      by (rule conjunct2[OF bspec[OF bspec[OF conjunct1[OF nz] b] c]])
    have add: "uniform_limit {0..T} (\<lambda>j t.
        (ito_weighted_cross_qvar ?Db ?Dc T (G b c) (r (q j)) t w -
         ito_weighted_cross_qvar ?Ub ?Uc T (G b c) (r (q j)) t w) +
        ito_weighted_cross_qvar ?Ub ?Uc T (G b c) (r (q j)) t w)
        (\<lambda>t. 0 + ?K t) sequentially"
      by (rule uniform_limit_add[OF errq limU])
    have cq: "\<And>n t. t \<in> {0..T} \<Longrightarrow>
      ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c) T (G b c) n t w =
      ito_weighted_cross_qvar ?Db ?Dc T (G b c) n t w"
    proof -
      fix n t assume t: "t \<in> {0..T}"
      show "ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c) T (G b c) n t w =
        ito_weighted_cross_qvar ?Db ?Dc T (G b c) n t w"
        by (rule ito_weighted_cross_qvar_cong_horizon[OF T t]) (use co b c in auto)
    qed
    show "uniform_limit {0..T} (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b)
        (\<lambda>s w. Y s w \<bullet> c) T (G b c) (r (q j)) t w)
      (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
        G b c s w * H i b s w * H i c s w)) sequentially"
      using add by (rule uniform_limit_cong'[THEN iffD1, rotated 2]) (simp_all add: cq)
  qed
  have ae: "AE w in M.
      (\<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> B) \<and>
      (\<forall>b\<in>(Basis :: 'v set). \<forall>c\<in>(Basis :: 'v set).
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
            T (G b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially)"
    using main_ev
  proof eventually_elim
    case (elim w)
    note nz = conjunct1[OF elim]
    note pa = conjunct1[OF conjunct2[OF elim]]
    note co = conjunct1[OF conjunct2[OF conjunct2[OF elim]]]
    note ca = conjunct1[OF conjunct2[OF conjunct2[OF conjunct2[OF elim]]]]
    note ga = conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF elim]]]]
    have hb: "\<forall>b\<in>(Basis :: 'v set). \<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w \<le> B"
    proof (rule ballI)
      fix b assume b: "b \<in> (Basis :: 'v set)"
      show "\<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w \<le> B"
        using nz pa co ca b by (rule bnd_b)
    qed
    obtain Bb where Bb: "\<forall>b\<in>(Basis :: 'v set). \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w \<le> Bb b"
      using bchoice[OF hb] by blast
    have evb: "\<forall>\<^sub>F j in sequentially. \<forall>b\<in>(Basis :: 'v set). \<forall>t\<in>{0..T}.
        capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w \<le> Bb b"
      using Bb by (rule eventually_ball_finite[OF finite_Basis])
    show ?case
    proof (rule conjI)
      show "\<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> B"
      proof (rule exI[of _ "\<Sum>b\<in>(Basis :: 'v set). Bb b"])
        show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
            md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> (\<Sum>b\<in>(Basis :: 'v set). Bb b)"
          using evb
        proof eventually_elim
          case (elim j)
          show ?case
          proof (intro ballI)
            fix t assume t: "t \<in> {0..T}"
            have eq: "md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t =
                (\<Sum>b\<in>(Basis :: 'v set). capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T (r (q j)) t w)"
              by (rule md_capped_qvar_Basis)
            also have "\<dots> \<le> (\<Sum>b\<in>(Basis :: 'v set). Bb b)"
              by (intro sum_mono) (use elim t in auto)
            finally show "md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> (\<Sum>b\<in>(Basis :: 'v set). Bb b)" .
          qed
        qed
      qed
    next
      show "\<forall>b\<in>(Basis :: 'v set). \<forall>c\<in>(Basis :: 'v set).
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
            T (G b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            G b c s w * H i b s w * H i c s w)) sequentially"
      proof ((rule ballI)+)
        fix b c assume b: "b \<in> (Basis :: 'v set)" and c: "c \<in> (Basis :: 'v set)"
        have hbc: "(\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
          uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. \<Sum>i\<in>S. J i b s w)
              (\<lambda>s w. \<Sum>i\<in>S. J i c s w) T (G b c) (r (q j)) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
          by (rule bspec[OF bspec[OF conjunct1[OF nz] b] c])
        have lim: "uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
              T (G b c) (r (q j)) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
          using nz pa co ca ga b c by (rule cross_bc)
        show "(\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
            (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
            (\<lambda>s. G b c s w * H i b s w * H i c s w)) \<and>
          uniform_limit {0..T}
            (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
              T (G b c) (r (q j)) t w)
            (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
              G b c s w * H i b s w * H i c s w)) sequentially"
          using conjunct1[OF hbc] lim by (rule conjI)
      qed
    qed
  qed
  from q ae show thesis by (rule that)
qed

subsection \<open>Finite-horizon multivariate Itô formula\<close>

lemma continuous_path_cball:
  fixes Y :: "real \<Rightarrow> 'v::real_normed_vector"
  assumes "continuous_on {0..T} Y"
  obtains R where "Y ` {0..T} \<subseteq> cball 0 R"
proof -
  obtain B where B: "\<And>s. s \<in> {0..T} \<Longrightarrow> norm (Y s) \<le> B"
    by (rule continuous_on_compact_bound[OF compact_Icc assms]) blast
  show thesis by (rule that[of B]) (use B in \<open>auto simp: mem_cball_0\<close>)
qed

context ito_horizon
begin

text \<open>The state is @{text "Y = y + V + J"} in a Euclidean space, with
  @{text V} continuous of bounded variation in each coordinate and each
  coordinate of @{text J} the integral of the matching coordinate of
  @{text H} against the single driver. The function may depend on time; its
  spatial derivatives are Fréchet derivatives, and only the first one needs
  a deterministic almost-sure bound along the state path. The quadratic term
  is the second derivative in the direction of the integrand, integrated
  against the driver's bracket.\<close>
theorem md_ito_formula_finite:
  fixes f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V J H Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes H: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)"
    and L2: "\<And>b. b \<in> Basis \<Longrightarrow> (\<lambda>(s, w). H s w \<bullet> b) \<in> ito_L2_space bracket_energy"
    and J: "\<And>b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> (\<lambda>w. J t w \<bullet> b) \<in> ito_integral_at (\<lambda>(s, w). H s w \<bullet> b) t"
    and Ja: "adapted_on {0..T} F J borel" and Jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
    and bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. norm (Df s (Y s w)) \<le> B"
  obtains Q I where
    "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = Df s (Y s w) (H s w)"
    "case_prod Q \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod Q) t"
    "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
        (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
proof -
  let ?Ix = "Basis \<times> Basis \<times> (UNIV :: bool set)"
  let ?G = "\<lambda>b c \<sigma> s w. H s w \<bullet> b + sgn_bool \<sigma> * (H s w \<bullet> c)"
  let ?L = "\<lambda>b c \<sigma> t w. J t w \<bullet> b + sgn_bool \<sigma> * (J t w \<bullet> c)"
  let ?y = "\<lambda>b c \<sigma> w. y w \<bullet> b + sgn_bool \<sigma> * (y w \<bullet> c)"
  let ?V = "\<lambda>b c \<sigma> s w. V s w \<bullet> b + sgn_bool \<sigma> * (V s w \<bullet> c)"
  let ?g = "\<lambda>b c s w. D2f s (Y s w) b c"
  let ?w = "\<lambda>b s w. Df s (Y s w) b"
  have Ix: "finite ?Ix" by simp
  \<comment> \<open>Measurability and continuity of the state and the weights.\<close>
  have Ym: "Y s \<in> borel_measurable (F s)" if s: "s \<in> {0..T}" for s
    unfolding Y_def using s
    by (intro borel_measurable_add measurable_F_mono[OF _ y] adapted_onD[OF V s] adapted_onD[OF Ja s]) auto
  have Yc: "AE w in M. continuous_on {0..T} (\<lambda>s. Y s w)"
    using paths Jc by eventually_elim (unfold Y_def, intro continuous_intros, auto)
  have cxw: "continuous_on UNIV (\<lambda>x. Df s x b)" if s: "s \<in> {0..T}" for s b
    by (intro continuous_at_imp_continuous_on ballI continuous_intros has_derivative_continuous[OF dxx[OF s]])
  have wa: "adapted_on {0..T} F (?w b) borel" for b
    unfolding adapted_on_def by (intro ballI borel_measurable_continuous_on[OF cxw Ym])
  have Dc: "continuous_on {0..T} (\<lambda>s. Df s (Y s w)) \<and> continuous_on {0..T} (\<lambda>s. D2f s (Y s w))"
    if c: "continuous_on {0..T} (\<lambda>s. Y s w)" for w
  proof -
    obtain R where R: "(\<lambda>s. Y s w) ` {0..T} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF c])
    show ?thesis
      by (intro conjI continuous_on_path_weight[OF c R] cx cxx compact_cball)
  qed
  have wc: "AE w in M. continuous_on {0..T} (\<lambda>s. ?w b s w)" for b
    using Yc by eventually_elim (intro blinfun.continuous_on continuous_on_const Dc[THEN conjunct1])
  have gc: "AE w in M. continuous_on {0..T} (\<lambda>s. ?g b c s w)" for b c
    using Yc by eventually_elim (intro blinfun.continuous_on continuous_on_const Dc[THEN conjunct2])
  obtain B where B: "0 \<le> B" and Bd: "AE w in M. \<forall>s\<in>{0..T}. norm (Df s (Y s w)) \<le> B"
    using bound by blast
  have wb: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?w b s w\<bar> \<le> B" if b: "b \<in> Basis" for b
    using Bd
  proof eventually_elim
    fix w assume "\<forall>s\<in>{0..T}. norm (Df s (Y s w)) \<le> B"
    then show "\<forall>s\<in>{0..T}. \<bar>?w b s w\<bar> \<le> B"
      using norm_blinfun[of "Df _ (Y _ w)" b] norm_Basis[OF b] by (auto intro: order_trans)
  qed
  \<comment> \<open>The combined integrands and their integrals.\<close>
  have Gp: "predictable_process M F 0 (?G b c \<sigma>)" if bc: "b \<in> Basis" "c \<in> Basis" for b c \<sigma>
  proof -
    have "case_prod (?G b c \<sigma>) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      using predictable_process.predictable[OF H[OF bc(1)]] predictable_process.predictable[OF H[OF bc(2)]]
      unfolding case_prod_unfold by measurable
    then show ?thesis by unfold_locales
  qed
  have G2: "case_prod (?G b c \<sigma>) \<in> ito_L2_space bracket_energy" if bc: "b \<in> Basis" "c \<in> Basis" for b c \<sigma>
    using spaceN_add[OF L2[OF bc(1)] spaceN_cmult[OF L2[OF bc(2)], of "sgn_bool \<sigma>"]]
    by (simp add: plus_fun_def scaleR_fun_def case_prod_unfold)
  have Lrep: "?L b c \<sigma> t \<in> ito_integral_at (case_prod (?G b c \<sigma>)) t"
    if bc: "b \<in> Basis" "c \<in> Basis" and t: "t \<in> {0..T}" for b c \<sigma> t
    using ito_integral_at_input_linear[OF t L2[OF bc(1)] L2[OF bc(2)] J[OF bc(1) t] J[OF bc(2) t], of 1 "sgn_bool \<sigma>"]
    by (simp add: case_prod_unfold)
  have Lc: "AE w in M. continuous_on {0..T} (\<lambda>t. ?L b c \<sigma> t w)" for b c \<sigma>
    using Jc by eventually_elim (intro continuous_intros)
  have Jbc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w \<bullet> b)" for b
    using Jc by eventually_elim (intro continuous_intros)
  \<comment> \<open>Driver versions of the combined integrals.\<close>
  have "\<forall>i\<in>?Ix. \<exists>JK. (\<forall>t\<in>{0..T}. fst JK t \<in> ito_integral_at (case_prod (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>)) t) \<and>
      ito_driver M F (fst JK) (snd JK) \<and>
      (AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w < top \<and>
        snd JK t w = enn2real (bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w))"
  proof
    fix i :: "'v \<times> 'v \<times> bool" assume i: "i \<in> ?Ix"
    obtain b c \<sigma> where i': "i = (b, c, \<sigma>)" "b \<in> Basis" "c \<in> Basis" using i by auto
    obtain J' K where "J' 0 = 0" "K 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> J' t = J' T" "\<And>t. T \<le> t \<Longrightarrow> K t = K T"
      "progressive_process M F 0 J'" "\<And>t. t \<in> {0..T} \<Longrightarrow> J' t \<in> ito_integral_at (case_prod (?G b c \<sigma>)) t"
      "ito_driver M F J' K"
      "AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (?G b c \<sigma>) (min t T) w < top \<and>
        K t w = enn2real (bracket.ito_path_energy (?G b c \<sigma>) (min t T) w)"
      by (rule ito_integral_process_bracket_exists[OF Gp[of b c \<sigma>, OF i'(2,3)] G2[of b c \<sigma>, OF i'(2,3)]]) blast
    then show "\<exists>JK. (\<forall>t\<in>{0..T}. fst JK t \<in> ito_integral_at (case_prod (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>)) t) \<and>
      ito_driver M F (fst JK) (snd JK) \<and>
      (AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w < top \<and>
        snd JK t w = enn2real (bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w))"
      by (intro exI[of _ "(J', K)"]) (simp add: i')
  qed
  from bchoice[OF this] obtain JK where JK0: "\<forall>i\<in>?Ix. (\<forall>t\<in>{0..T}. fst (JK i) t \<in> ito_integral_at (case_prod (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>)) t) \<and>
      ito_driver M F (fst (JK i)) (snd (JK i)) \<and>
      (AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w < top \<and>
        snd (JK i) t w = enn2real (bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w))" ..
  have JK: "\<And>i t. i \<in> ?Ix \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        fst (JK i) t \<in> ito_integral_at (case_prod (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>)) t"
      "\<And>i. i \<in> ?Ix \<Longrightarrow> ito_driver M F (fst (JK i)) (snd (JK i))"
      "\<And>i. i \<in> ?Ix \<Longrightarrow> AE w in M. \<forall>t\<ge>0. bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w < top \<and>
        snd (JK i) t w = enn2real (bracket.ito_path_energy (case i of (b, c, \<sigma>) \<Rightarrow> ?G b c \<sigma>) (min t T) w)"
    using JK0 by blast+
  \<comment> \<open>Riemann sums of the first-order weights against the coordinates.\<close>
  have "\<forall>b\<in>Basis. \<exists>PID. predictable_process M F 0 (fst PID) \<and> (AE w in M. \<forall>t\<in>{0..T}. fst PID t w = ?w b t w) \<and>
      (\<lambda>z. case_prod (fst PID) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) \<in> ito_L2_space bracket_energy \<and>
      progressive_process M F 0 (fst (snd PID)) \<and> fst (snd PID) 0 = 0 \<and> (\<forall>t\<ge>T. fst (snd PID) t = fst (snd PID) T) \<and>
      (AE w in M. continuous_on {0..} (\<lambda>t. fst (snd PID) t w)) \<and>
      (\<forall>t\<in>{0..T}. fst (snd PID) t \<in> ito_integral_at (\<lambda>z. case_prod (fst PID) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) t) \<and>
      (\<forall>n. snd (snd PID) n \<in> ito_L2_space M) \<and>
      (AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J s w \<bullet> b) n t - fst (snd PID) t w\<bar> \<le> snd (snd PID) n w) \<and>
      (\<lambda>n. expectation (\<lambda>w. (snd (snd PID) n w)^2)) \<longlonglongrightarrow> 0"
  proof
    fix b :: 'v assume b: "b \<in> Basis"
    obtain P I D where PID: "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = ?w b t w"
      "(\<lambda>z. case_prod P z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) \<in> ito_L2_space bracket_energy"
      "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
      "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (\<lambda>z. case_prod P z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) t"
      "\<And>n. D n \<in> ito_L2_space M"
      "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J s w \<bullet> b) n t - I t w\<bar> \<le> D n w"
      "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
      by (rule integral_riemann_exists[OF H[OF b] L2[OF b] J[OF b] Jbc wa wc B wb[OF b]]) blast+
    show "\<exists>PID. predictable_process M F 0 (fst PID) \<and> (AE w in M. \<forall>t\<in>{0..T}. fst PID t w = ?w b t w) \<and>
      (\<lambda>z. case_prod (fst PID) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) \<in> ito_L2_space bracket_energy \<and>
      progressive_process M F 0 (fst (snd PID)) \<and> fst (snd PID) 0 = 0 \<and> (\<forall>t\<ge>T. fst (snd PID) t = fst (snd PID) T) \<and>
      (AE w in M. continuous_on {0..} (\<lambda>t. fst (snd PID) t w)) \<and>
      (\<forall>t\<in>{0..T}. fst (snd PID) t \<in> ito_integral_at (\<lambda>z. case_prod (fst PID) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) t) \<and>
      (\<forall>n. snd (snd PID) n \<in> ito_L2_space M) \<and>
      (AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J s w \<bullet> b) n t - fst (snd PID) t w\<bar> \<le> snd (snd PID) n w) \<and>
      (\<lambda>n. expectation (\<lambda>w. (snd (snd PID) n w)^2)) \<longlonglongrightarrow> 0"
      by (rule exI[of _ "(P, I, D)"], unfold fst_conv snd_conv, intro conjI allI impI ballI; (rule PID, (assumption | simp)?))
  qed
  from bchoice[OF this] obtain PID where PID0: "\<forall>b\<in>Basis. predictable_process M F 0 (fst (PID b)) \<and> (AE w in M. \<forall>t\<in>{0..T}. fst (PID b) t w = ?w b t w) \<and>
      (\<lambda>z. case_prod (fst (PID b)) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) \<in> ito_L2_space bracket_energy \<and>
      progressive_process M F 0 (fst (snd (PID b))) \<and> fst (snd (PID b)) 0 = 0 \<and> (\<forall>t\<ge>T. fst (snd (PID b)) t = fst (snd (PID b)) T) \<and>
      (AE w in M. continuous_on {0..} (\<lambda>t. fst (snd (PID b)) t w)) \<and>
      (\<forall>t\<in>{0..T}. fst (snd (PID b)) t \<in> ito_integral_at (\<lambda>z. case_prod (fst (PID b)) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) t) \<and>
      (\<forall>n. snd (snd (PID b)) n \<in> ito_L2_space M) \<and>
      (AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J s w \<bullet> b) n t - fst (snd (PID b)) t w\<bar> \<le> snd (snd (PID b)) n w) \<and>
      (\<lambda>n. expectation (\<lambda>w. (snd (snd (PID b)) n w)^2)) \<longlonglongrightarrow> 0" ..
  have PID: "\<And>b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (fst (PID b))"
      "\<And>b. b \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. fst (PID b) t w = ?w b t w"
      "\<And>b. b \<in> Basis \<Longrightarrow> (\<lambda>z. case_prod (fst (PID b)) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) \<in> ito_L2_space bracket_energy"
      "\<And>b. b \<in> Basis \<Longrightarrow> progressive_process M F 0 (fst (snd (PID b)))"
      "\<And>b. b \<in> Basis \<Longrightarrow> fst (snd (PID b)) 0 = 0"
      "\<And>b t. b \<in> Basis \<Longrightarrow> T \<le> t \<Longrightarrow> fst (snd (PID b)) t = fst (snd (PID b)) T"
      "\<And>b. b \<in> Basis \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. fst (snd (PID b)) t w)"
      "\<And>b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        fst (snd (PID b)) t \<in> ito_integral_at (\<lambda>z. case_prod (fst (PID b)) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)) t"
      "\<And>b n. b \<in> Basis \<Longrightarrow> snd (snd (PID b)) n \<in> ito_L2_space M"
      "\<And>b. b \<in> Basis \<Longrightarrow> AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J s w \<bullet> b) n t - fst (snd (PID b)) t w\<bar> \<le> snd (snd (PID b)) n w"
      "\<And>b. b \<in> Basis \<Longrightarrow> (\<lambda>n. expectation (\<lambda>w. (snd (snd (PID b)) n w)^2)) \<longlonglongrightarrow> 0"
    using PID0 by blast+
  \<comment> \<open>One subsequence for all quadratic sums and all Riemann sums.\<close>
  let ?Pr = "\<lambda>k (r :: nat \<Rightarrow> nat). case k of
      Inl i \<Rightarrow> AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (fst (JK i)) T (r j) t w)
        (\<lambda>t. snd (JK i) t w) sequentially
    | Inr b \<Rightarrow> AE w in M. (\<lambda>j. snd (snd (PID b)) (r j) w) \<longlonglongrightarrow> 0"
  obtain r where r: "strict_mono r" and rP: "\<And>k :: ('v \<times> 'v \<times> bool) + 'v. k \<in> Inl ` ?Ix \<union> Inr ` Basis \<Longrightarrow> ?Pr k r"
  proof (rule finite_subseq_refine[of "Inl ` ?Ix \<union> Inr ` Basis" ?Pr])
    show "finite (Inl ` ?Ix \<union> Inr ` (Basis :: 'v set))" by simp
  next
    fix k :: "('v \<times> 'v \<times> bool) + 'v" and r :: "nat \<Rightarrow> nat" assume k: "k \<in> Inl ` ?Ix \<union> Inr ` Basis" and r: "strict_mono r"
    show "\<exists>q::nat \<Rightarrow> nat. strict_mono q \<and> ?Pr k (r \<circ> q)"
    proof (cases k)
      case (Inl i)
      with k have i: "i \<in> ?Ix" by auto
      obtain q where "strict_mono q" "AE w in M. uniform_limit {0..T}
          (\<lambda>j t. capped_dyadic_qvar (fst (JK i)) T (r (q j)) t w) (\<lambda>t. snd (JK i) t w) sequentially"
        by (rule ito_driver.capped_dyadic_qvar_uniform_AE_refine[OF JK(2)[OF i] horizon_nonnegative r]) blast
      then show ?thesis using Inl by (intro exI[of _ q]) simp
    next
      case (Inr b)
      with k have b: "b \<in> Basis" by auto
      obtain q where "strict_mono q" "AE w in M. (\<lambda>j. snd (snd (PID b)) (r (q j)) w) \<longlonglongrightarrow> 0"
        by (rule L2_tendsto_AE_refine[OF PID(9)[OF b] PID(11)[OF b] r]) blast
      then show ?thesis using Inr by (intro exI[of _ q]) simp
    qed
  next
    fix k :: "('v \<times> 'v \<times> bool) + 'v" and r q :: "nat \<Rightarrow> nat" assume k: "k \<in> Inl ` ?Ix \<union> Inr ` Basis" and P: "?Pr k r" and q: "strict_mono q"
    show "?Pr k (r \<circ> q)"
    proof (cases k)
      case (Inl i)
      with P show ?thesis
        by (simp, elim AE_mp, intro AE_I2 impI uniform_limitI)
          (simp add: comp_def, rule eventually_subseq[OF q], erule uniform_limitD, assumption)
    next
      case (Inr b)
      with P show ?thesis
        by (simp, elim AE_mp, intro AE_I2 impI) (simp add: comp_def, rule LIMSEQ_subseq_LIMSEQ[OF _ q, unfolded comp_def])
    qed
  qed (rule that, assumption+)
  have rQ: "AE w in M. uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (fst (JK i)) T (r j) t w)
        (\<lambda>t. snd (JK i) t w) sequentially" if "i \<in> ?Ix" for i
    using rP[of "Inl i"] that by simp
  have rD: "AE w in M. (\<lambda>j. snd (snd (PID b)) (r j) w) \<longlonglongrightarrow> 0" if "b \<in> Basis" for b
    using rP[of "Inr b"] that by simp
  \<comment> \<open>Quadratic sums of the combined coordinates along the subsequence.\<close>
  have Yeq: "(\<lambda>s w. Y s w \<bullet> b + sgn_bool \<sigma> * (Y s w \<bullet> c)) = (\<lambda>s w. ?y b c \<sigma> w + ?V b c \<sigma> s w + ?L b c \<sigma> s w)"
    for b c :: 'v and \<sigma> by (simp add: Y_def inner_add_left algebra_simps fun_eq_iff)
  have QV: "AE w in M. \<forall>i\<in>?Ix. case i of (b, c, \<sigma>) \<Rightarrow>
      continuous_on {0..T} (\<lambda>t. snd (JK i) t w) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b + sgn_bool \<sigma> * (Y s w \<bullet> c)) T (r j) t w)
        (\<lambda>t. snd (JK i) t w) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. ?g b c s w * (?G b c \<sigma> s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. Y s w \<bullet> b + sgn_bool \<sigma> * (Y s w \<bullet> c)) T (?g b c) (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. ?g b c s w * (?G b c \<sigma> s w)^2) sequentially"
  proof (rule AE_finite_allI[OF Ix])
    fix i :: "'v \<times> 'v \<times> bool" assume i: "i \<in> ?Ix"
    obtain b c \<sigma> where i': "i = (b, c, \<sigma>)" and bc: "b \<in> Basis" "c \<in> Basis" using i by auto
    have pathsV: "AE w in M. continuous_on {0..T} (\<lambda>s. ?V b c \<sigma> s w) \<and>
        ito_bounded_variation (\<lambda>s. ?V b c \<sigma> s w) T \<and> continuous_on {0..T} (\<lambda>s. ?g b c s w)"
      using paths gc[of b c]
    proof eventually_elim
      fix w assume p: "continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
        and g: "continuous_on {0..T} (\<lambda>s. ?g b c s w)"
      show "continuous_on {0..T} (\<lambda>s. ?V b c \<sigma> s w) \<and>
        ito_bounded_variation (\<lambda>s. ?V b c \<sigma> s w) T \<and> continuous_on {0..T} (\<lambda>s. ?g b c s w)"
        using p bc by (intro conjI g ito_bounded_variation_lincomb continuous_on_add continuous_on_mult
          continuous_on_const continuous_on_inner continuous_on_id) auto
    qed
    have i2: "(b, c, \<sigma>) \<in> ?Ix" using bc by simp
    from integral_weighted_qvar_from_qvar[OF Gp[OF bc] G2[OF bc] Lrep[OF bc] Lc
        JK(2)[OF i2] JK(1)[OF i2, unfolded prod.case] JK(3)[OF i2, unfolded prod.case] r rQ[OF i2] pathsV,
        of "?y b c \<sigma>"]
    show "AE w in M. case i of (b, c, \<sigma>) \<Rightarrow>
      continuous_on {0..T} (\<lambda>t. snd (JK i) t w) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b + sgn_bool \<sigma> * (Y s w \<bullet> c)) T (r j) t w)
        (\<lambda>t. snd (JK i) t w) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. ?g b c s w * (?G b c \<sigma> s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (\<lambda>s w. Y s w \<bullet> b + sgn_bool \<sigma> * (Y s w \<bullet> c)) T (?g b c) (r j) t w)
        (\<lambda>t. LINT s:{0<..t}|bracket_kernel w. ?g b c s w * (?G b c \<sigma> s w)^2) sequentially"
      unfolding i' prod.case Yeq .
  qed
  \<comment> \<open>The pathwise limit.\<close>
  let ?wp = "\<lambda>b w s. Df s (Y s w) b"
  let ?Yb = "\<lambda>b c \<sigma> s w. Y s w \<bullet> b + sgn_bool \<sigma> * (Y s w \<bullet> c)"
  let ?QQ = "\<lambda>b c \<sigma> w t. LINT s:{0<..t}|bracket_kernel w. ?g b c s w * (?G b c \<sigma> s w)^2"
  have restrict: "uniform_limit {0..T} (\<lambda>j. h (r j)) l sequentially"
    if "uniform_limit {0..T} h l sequentially" for h :: "nat \<Rightarrow> real \<Rightarrow> real" and l
    by (rule uniform_limitI, rule eventually_subseq[OF r], rule uniform_limitD[OF that])
  have RBall: "AE w in M. \<forall>b\<in>Basis. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J s w \<bullet> b) n t - fst (snd (PID b)) t w\<bar> \<le> snd (snd (PID b)) n w"
    by (rule AE_finite_allI[OF finite_Basis]) (rule PID(10))
  have rDall: "AE w in M. \<forall>b\<in>Basis. (\<lambda>j. snd (snd (PID b)) (r j) w) \<longlonglongrightarrow> 0"
    by (rule AE_finite_allI[OF finite_Basis]) (rule rD)
  have formula: "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>b\<in>Basis. fst (snd (PID b)) t w) +
      (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
    using paths Yc Jc QV RBall rDall
  proof eventually_elim
    case (elim w)
    have Vc: "continuous_on {0..T} (\<lambda>s. V s w)" and BV: "\<And>b. b \<in> Basis \<Longrightarrow> ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T"
      using elim(1) by blast+
    have Yc: "continuous_on {0..T} (\<lambda>s. Y s w)" by (rule elim(2))
    have QVb: "continuous_on {0..T} (\<lambda>t. snd (JK (b, c, \<sigma>)) t w) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_qvar (?Yb b c \<sigma>) T (r j) t w)
        (\<lambda>t. snd (JK (b, c, \<sigma>)) t w) sequentially \<and>
      (\<forall>t\<in>{0..T}. set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. ?g b c s w * (?G b c \<sigma> s w)^2)) \<and>
      uniform_limit {0..T} (\<lambda>j t. capped_dyadic_weighted_qvar (?Yb b c \<sigma>) T (?g b c) (r j) t w)
        (?QQ b c \<sigma> w) sequentially" if bc: "b \<in> Basis" "c \<in> Basis" for b c \<sigma>
      using bspec[OF elim(4), of "(b, c, \<sigma>)"] bc by simp
    have RB: "\<And>b n t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        \<bar>capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J s w \<bullet> b) n t - fst (snd (PID b)) t w\<bar> \<le> snd (snd (PID b)) n w"
      using elim(5) by blast
    have RD: "\<And>b. b \<in> Basis \<Longrightarrow> (\<lambda>j. snd (snd (PID b)) (r j) w) \<longlonglongrightarrow> 0" using elim(6) by blast
    obtain R where R: "(\<lambda>s. Y s w) ` {0..T} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF Yc])
    have DcY: "continuous_on {0..T} (\<lambda>s. Df s (Y s w))"
      by (rule continuous_on_path_weight[OF Yc R cx[OF compact_cball]])
    have wpc: "continuous_on {0..T} (?wp b w)" for b
      by (intro blinfun.continuous_on continuous_on_const DcY)
    have TL: "uniform_limit {0..T} (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s w)) id (r j))
        (\<lambda>t. LINT s:{0<..t}|lborel. ft s (Y s w)) sequentially"
      by (rule restrict, rule capped_dyadic_time_sum_limit[OF horizon_nonnegative],
          rule continuous_on_path_weight[OF Yc R ct[OF compact_cball]])
    have DL: "uniform_limit {0..T} (\<lambda>j. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. V s w \<bullet> b) (r j))
        (signed_stieltjes_integral T (?wp b w) (\<lambda>s. V s w \<bullet> b)) sequentially" if b: "b \<in> Basis" for b
      by (rule restrict, rule signed_stieltjes_integral_uniform[OF horizon_nonnegative wpc])
        (intro continuous_intros Vc, rule BV[OF b])
    have RL: "uniform_limit {0..T} (\<lambda>j. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J s w \<bullet> b) (r j))
        (\<lambda>t. fst (snd (PID b)) t w) sequentially" if b: "b \<in> Basis" for b
    proof (rule uniform_limitI)
      fix e :: real assume e: "0 < e"
      from order_tendstoD(2)[OF RD[OF b] e]
      show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          dist (capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J s w \<bullet> b) (r j) t) (fst (snd (PID b)) t w) < e"
        by eventually_elim (auto simp: dist_real_def intro: le_less_trans[OF RB[OF b]])
    qed
    have double: "capped_dyadic_qvar (?Yb b b True) T n t w = 4 * capped_dyadic_qvar (\<lambda>s w. Y s w \<bullet> b) T n t w" for b n t
      unfolding capped_dyadic_qvar_def qvar_def sgn_bool_def
      by (simp add: sum_distrib_left power2_eq_square algebra_simps)
    have "\<forall>b\<in>Basis. \<exists>C. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar (?Yb b b True) T (r j) t w \<le> C"
    proof
      fix b :: 'v assume b: "b \<in> Basis"
      from QVb[OF b b, of True] show "\<exists>C. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar (?Yb b b True) T (r j) t w \<le> C"
        using capped_dyadic_qvar_eventually_bounded[of T "\<lambda>t. snd (JK (b, b, True)) t w" "?Yb b b True" r w] by blast
    qed
    from bchoice[OF this] obtain C where C0: "\<forall>b\<in>Basis. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar (?Yb b b True) T (r j) t w \<le> C b" ..
    then have C: "\<And>b. b \<in> Basis \<Longrightarrow> \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. capped_dyadic_qvar (?Yb b b True) T (r j) t w \<le> C b"
      by blast
    have Cev: "\<forall>\<^sub>F j in sequentially. \<forall>b\<in>Basis. \<forall>t\<in>{0..T}. capped_dyadic_qvar (?Yb b b True) T (r j) t w \<le> C b"
      by (rule eventually_ball_finite[OF finite_Basis]) (use C in blast)
    have Bq: "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. md_capped_qvar T (\<lambda>s. Y s w) (r j) t \<le> (\<Sum>b\<in>Basis. C b / 4)"
      using Cev
    proof eventually_elim
      case (elim j)
      show ?case
      proof
        fix t assume t: "t \<in> {0..T}"
        have "md_capped_qvar T (\<lambda>s. Y s w) (r j) t = (\<Sum>b\<in>Basis. capped_dyadic_qvar (?Yb b b True) T (r j) t w / 4)"
          by (simp add: md_capped_qvar_Basis double)
        also have "\<dots> \<le> (\<Sum>b\<in>Basis. C b / 4)"
          by (intro sum_mono divide_right_mono) (use elim t in auto)
        finally show "md_capped_qvar T (\<lambda>s. Y s w) (r j) t \<le> (\<Sum>b\<in>Basis. C b / 4)" .
      qed
    qed
    have RemL: "uniform_limit {0..T} (\<lambda>j t. md_taylor_remainder T (\<lambda>s. Y s w) f ft Df D2f (r j) t) (\<lambda>_. 0) sequentially"
      by (rule md_capped_taylor_remainder_uniform[OF horizon_nonnegative Yc R dt dx dxx ct[OF compact_cball]
            cxx[OF compact_cball] r Bq])
    have Ycoord: "(\<lambda>s. Y s w \<bullet> b) = (\<lambda>s. y w \<bullet> b + V s w \<bullet> b + J s w \<bullet> b)" for b
      by (simp add: Y_def inner_add_left fun_eq_iff)
    show "\<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>b\<in>Basis. fst (snd (PID b)) t w) +
      (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
    proof
      fix t assume t: "t \<in> {0..T}"
      let ?time = "\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s w)) id (r j) t"
      let ?drift = "\<lambda>j. \<Sum>b\<in>Basis. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. V s w \<bullet> b) (r j) t"
      let ?mart = "\<lambda>j. \<Sum>b\<in>Basis. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J s w \<bullet> b) (r j) t"
      let ?quad = "\<lambda>j. \<Sum>b\<in>Basis. \<Sum>c\<in>Basis.
        (capped_dyadic_weighted_qvar (?Yb b c True) T (?g b c) (r j) t w -
         capped_dyadic_weighted_qvar (?Yb b c False) T (?g b c) (r j) t w) / 4"
      let ?rem = "\<lambda>j. md_taylor_remainder T (\<lambda>s. Y s w) f ft Df D2f (r j) t"
      have eq: "?time j + (?drift j + ?mart j) + ?quad j / 2 + ?rem j = f t (Y t w) - f 0 (Y 0 w)" for j
      proof -
        have first: "(let c = (\<lambda>k::nat. min t (T * real k / 2^(r j))) in
            \<Sum>k<2^(r j). Df (c k) (Y (c k) w) (Y (c (Suc k)) w - Y (c k) w)) = ?drift j + ?mart j"
          unfolding md_capped_first_order_Basis[where t=t and T=T and n="r j" and Y="\<lambda>s. Y s w" and Df=Df,
            OF t[THEN atLeastAtMost_iff[THEN iffD1], THEN conjunct1]]
          by (simp add: Ycoord capped_dyadic_stieltjes_sum_add_paths sum.distrib)
        show ?thesis
          using md_capped_taylor_telescope[OF t, where f=f and Y="\<lambda>s. Y s w" and ft=ft and n="r j" and Df=Df and D2f=D2f]
            md_capped_second_order_Basis[where D2f=D2f and Y=Y and w=w and t=t and T=T and n="r j"]
          by (simp only: first)
      qed
      have lim: "(\<lambda>j. ?time j + (?drift j + ?mart j) + ?quad j / 2 + ?rem j) \<longlonglongrightarrow>
          (LINT s:{0<..t}|lborel. ft s (Y s w)) +
          ((\<Sum>b\<in>Basis. signed_stieltjes_integral T (?wp b w) (\<lambda>s. V s w \<bullet> b) t) +
           (\<Sum>b\<in>Basis. fst (snd (PID b)) t w)) +
          (\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. (?QQ b c True w t - ?QQ b c False w t) / 4) / 2 + 0"
        by (intro tendsto_add tendsto_divide tendsto_sum tendsto_diff tendsto_const
            tendsto_uniform_limitI[OF TL t] tendsto_uniform_limitI[OF DL t] tendsto_uniform_limitI[OF RL t]
            tendsto_uniform_limitI[OF QVb[THEN conjunct2, THEN conjunct2, THEN conjunct2] t]
            tendsto_uniform_limitI[OF RemL t]) simp_all
      have quad: "(\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. (?QQ b c True w t - ?QQ b c False w t) / 4) =
          (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w))"
      proof -
        let ?h = "\<lambda>b c s. ?g b c s w * (H s w \<bullet> b) * (H s w \<bullet> c)"
        have pol: "set_integrable (bracket_kernel w) {0<..t} (?h b c) \<and>
            (?QQ b c True w t - ?QQ b c False w t) / 4 = (LINT s:{0<..t}|bracket_kernel w. ?h b c s)"
          if bc: "b \<in> Basis" "c \<in> Basis" for b c
          using set_integral_polarization[of "bracket_kernel w" "{0<..t}" "\<lambda>s. ?g b c s w" "\<lambda>s. H s w \<bullet> b" "\<lambda>s. H s w \<bullet> c"]
            QVb[OF bc, of True] QVb[OF bc, of False] t by blast
        have inner: "set_integrable (bracket_kernel w) {0<..t} (\<lambda>s. \<Sum>c\<in>Basis. ?h b c s) \<and>
            (\<Sum>c\<in>Basis. (?QQ b c True w t - ?QQ b c False w t) / 4) =
            (LINT s:{0<..t}|bracket_kernel w. \<Sum>c\<in>Basis. ?h b c s)" if b: "b \<in> Basis" for b
          using set_integral_finite_sum[OF finite_Basis, of "bracket_kernel w" "{0<..t}" "?h b"] pol[OF b] by simp
        have "(\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. (?QQ b c True w t - ?QQ b c False w t) / 4) =
            (LINT s:{0<..t}|bracket_kernel w. \<Sum>b\<in>Basis. \<Sum>c\<in>Basis. ?h b c s)"
          using set_integral_finite_sum[OF finite_Basis, of "bracket_kernel w" "{0<..t}" "\<lambda>b s. \<Sum>c\<in>Basis. ?h b c s"]
            inner by simp
        also have "\<dots> = (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w))"
          by (subst (2) blinfun_bilinear_Basis) (simp add: ac_simps)
        finally show ?thesis .
      qed
      show "f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
        (\<Sum>b\<in>Basis. fst (snd (PID b)) t w) +
        (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
        using LIMSEQ_unique[OF lim[unfolded eq] tendsto_const] by (simp add: quad)
    qed
  qed
  \<comment> \<open>The stochastic term: the sum of the coordinate integrals.\<close>
  let ?Q = "\<lambda>s w. \<Sum>b\<in>Basis. fst (PID b) s w * (H s w \<bullet> b)"
  let ?I = "\<lambda>t w. \<Sum>b\<in>Basis. fst (snd (PID b)) t w"
  let ?h = "\<lambda>b z. case_prod (fst (PID b)) z * (case z of (s, w) \<Rightarrow> H s w \<bullet> b)"
  have Qcase: "case_prod ?Q = (\<lambda>z. \<Sum>b\<in>Basis. ?h b z)" by (simp add: fun_eq_iff split_beta)
  obtain b0 :: 'v where b0: "b0 \<in> Basis" using nonempty_Basis by blast
  have fm: "filtered_measure M F 0" by (rule progressive_process.axioms(1)[OF PID(4)[OF b0]])
  show thesis
  proof (rule that[of ?Q ?I])
    have "(\<lambda>z. \<Sum>b\<in>Basis. ?h b z) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
    proof (intro borel_measurable_sum borel_measurable_times)
      fix b :: 'v assume b: "b \<in> Basis"
      show "case_prod (fst (PID b)) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
        by (rule predictable_process.predictable[OF PID(1)[OF b]])
      show "(\<lambda>z. case z of (s, w) \<Rightarrow> H s w \<bullet> b) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
        by (rule predictable_process.predictable[OF H[OF b]])
    qed
    then show "predictable_process M F 0 ?Q" unfolding Qcase[symmetric] by unfold_locales
    have "AE w in M. \<forall>b\<in>Basis. \<forall>t\<in>{0..T}. fst (PID b) t w = ?w b t w"
      by (rule AE_finite_allI[OF finite_Basis]) (rule PID(2))
    then show "AE w in M. \<forall>s\<in>{0..T}. ?Q s w = Df s (Y s w) (H s w)"
    proof eventually_elim
      case (elim w)
      show ?case
      proof
        fix s assume s: "s \<in> {0..T}"
        have "?Q s w = (\<Sum>b\<in>Basis. (H s w \<bullet> b) * Df s (Y s w) b)"
          by (intro sum.cong refl) (use elim s in auto)
        also have "\<dots> = Df s (Y s w) (H s w)" by (rule blinfun_linear_Basis[symmetric])
        finally show "?Q s w = Df s (Y s w) (H s w)" .
      qed
    qed
    show "case_prod ?Q \<in> ito_L2_space bracket_energy"
      unfolding Qcase by (rule ito_integral_at_sum(1)[OF finite_Basis nonempty_Basis _ PID(3) PID(8)])
        (use horizon_nonnegative in auto)
    show "progressive_process M F 0 ?I"
    proof (intro progressive_process.intro fm progressive_process_axioms.intro)
      fix t :: real assume t: "0 \<le> t"
      have "(\<lambda>p. \<Sum>b\<in>Basis. (\<lambda>(s, w). fst (snd (PID b)) s w) p) \<in>
          borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
        by (intro borel_measurable_sum progressive_process.progressive[OF PID(4)] t) assumption
      then show "(\<lambda>(s, w). ?I s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
        by (simp add: case_prod_beta)
    qed
    show "?I 0 = 0" by (simp add: PID(5) fun_eq_iff)
    show "?I t = ?I T" if "T \<le> t" for t
      by (rule ext, rule sum.cong[OF refl]) (simp only: PID(6)[OF _ that])
    have "AE w in M. \<forall>b\<in>Basis. continuous_on {0..} (\<lambda>t. fst (snd (PID b)) t w)"
      by (rule AE_finite_allI[OF finite_Basis]) (rule PID(7))
    then show "AE w in M. continuous_on {0..} (\<lambda>t. ?I t w)"
      by eventually_elim (intro continuous_on_sum, blast)
    show "?I t \<in> ito_integral_at (case_prod ?Q) t" if t: "t \<in> {0..T}" for t
      unfolding Qcase by (rule ito_integral_at_sum(2)[OF finite_Basis nonempty_Basis t PID(3) PID(8)[OF _ t]])
    show "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + ?I t w +
        (LINT s:{0<..t}|bracket_kernel w. D2f s (Y s w) (H s w) (H s w)) / 2"
      by (rule formula)
  qed
qed

end

subsection \<open>The scalar formula as the one-dimensional instance\<close>

lemma compact_real_subset_Icc:
  fixes K :: "real set"
  assumes "compact K"
  obtains L U where "K \<subseteq> {L..U}"
proof -
  obtain a where a: "\<And>x. x \<in> K \<Longrightarrow> \<bar>x\<bar> \<le> a"
    using compact_imp_bounded[OF assms] unfolding bounded_real by blast
  show thesis by (rule that[of "-a" a]) (use a in \<open>force simp: abs_le_iff\<close>)
qed

context ito_horizon
begin

text \<open>With @{typ real} as the state space the multivariate formula is the
  scalar formula: the derivatives are multiplications, the basis has one
  element and the quadratic term is the second derivative times the square
  of the integrand.\<close>
corollary md_ito_formula_finite_real:
  fixes f ft fx fxx :: "real \<Rightarrow> real \<Rightarrow> real"
    and y :: "'a \<Rightarrow> real" and V J H Y :: "real \<Rightarrow> 'a \<Rightarrow> real"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + J s w"
  assumes H: "predictable_process M F 0 H" and L2: "case_prod H \<in> ito_L2_space bracket_energy"
    and J: "\<And>t. t \<in> {0..T} \<Longrightarrow> J t \<in> ito_integral_at (case_prod H) t"
    and Ja: "adapted_on {0..T} F J borel" and Jc: "AE w in M. continuous_on {0..T} (\<lambda>t. J t w)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and> ito_bounded_variation (\<lambda>s. V s w) T"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_real_derivative fx s x) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (fx s has_real_derivative fxx s x) (at x)"
    and ct: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod ft)"
    and cx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fx)"
    and cxx: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod fxx)"
    and bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. \<bar>fx s (Y s w)\<bar> \<le> B"
  obtains Q I where
    "predictable_process M F 0 Q" "AE w in M. \<forall>s\<in>{0..T}. Q s w = fx s (Y s w) * H s w"
    "case_prod Q \<in> ito_L2_space bracket_energy"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod Q) t"
    "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|bracket_kernel w. fxx s (Y s w) * (H s w)^2) / 2"
proof -
  let ?Df = "\<lambda>s x. blinfun_mult_right (fx s x)"
  let ?D2f = "\<lambda>s x. blinfun_scaleR_left (blinfun_mult_right (fxx s x))"
  have lin: "continuous_on UNIV (blinfun_mult_right :: real \<Rightarrow> _)"
    by (rule linear_continuous_on[OF bounded_linear_blinfun_mult_right])
  have lin2: "continuous_on UNIV (\<lambda>c::real. blinfun_scaleR_left (blinfun_mult_right c))"
    by (intro linear_continuous_on bounded_linear_compose[OF bounded_linear_blinfun_scaleR_left]
        bounded_linear_blinfun_mult_right)
  have compK: "continuous_on ({0..T} \<times> K) (case_prod g)" if K: "compact K"
    and g: "\<And>L U. continuous_on ({0..T} \<times> {L..U}) (case_prod g)" for K and g :: "real \<Rightarrow> real \<Rightarrow> real"
  proof -
    obtain L U where "K \<subseteq> {L..U}" by (rule compact_real_subset_Icc[OF K])
    then show ?thesis by (intro continuous_on_subset[OF g[of L U]]) auto
  qed
  have dx': "(f s has_derivative blinfun_apply (?Df s x)) (at x)" if "s \<in> {0..T}" for s x
    using dx[OF that] by (simp add: has_field_derivative_def blinfun_mult_right.rep_eq)
  have dxx': "(?Df s has_derivative blinfun_apply (?D2f s x)) (at x)" if "s \<in> {0..T}" for s x
  proof -
    have "((\<lambda>x. blinfun_mult_right (fx s x)) has_derivative (\<lambda>h. blinfun_mult_right (fxx s x * h))) (at x)"
      using bounded_linear.has_derivative[OF bounded_linear_blinfun_mult_right dxx[OF that, unfolded has_field_derivative_def]] .
    moreover have "(\<lambda>h. blinfun_mult_right (fxx s x * h)) = blinfun_apply (?D2f s x)"
      by (rule ext, rule blinfun_eqI) (simp add: blinfun_mult_right.rep_eq blinfun_scaleR_left.rep_eq blinfun.scaleR_left mult_ac)
    ultimately show ?thesis by simp
  qed
  have cx': "continuous_on ({0..T} \<times> K) (case_prod ?Df)" if "compact K" for K
    using continuous_on_compose2[OF lin compK[OF that cx] subset_UNIV]
    by (simp add: case_prod_beta')
  have cxx': "continuous_on ({0..T} \<times> K) (case_prod ?D2f)" if "compact K" for K
    using continuous_on_compose2[OF lin2 compK[OF that cxx] subset_UNIV]
    by (simp add: case_prod_beta')
  have nrm: "norm (blinfun_mult_right c) \<le> \<bar>c\<bar>" for c :: real
    by (rule norm_blinfun_bound) (simp_all add: blinfun_mult_right.rep_eq abs_mult)
  have bound': "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. norm (?Df s (Y s w)) \<le> B"
  proof -
    obtain B where B: "0 \<le> B" "AE w in M. \<forall>s\<in>{0..T}. \<bar>fx s (Y s w)\<bar> \<le> B" using bound by blast
    have "AE w in M. \<forall>s\<in>{0..T}. norm (?Df s (Y s w)) \<le> B"
      using B(2) by eventually_elim (blast intro: order_trans[OF nrm])
    with B(1) show ?thesis by blast
  qed
  have Yeq: "y w + V s w + J s w = Y s w" for s w by (simp add: Y_def)
  have ctK: "continuous_on ({0..T} \<times> K) (case_prod ft)" if "compact K" for K
    by (rule compK[OF that ct])
  obtain Q I where Q: "predictable_process M F 0 Q"
      "AE w in M. \<forall>s\<in>{0..T}. Q s w = ?Df s (Y s w) (H s w)"
      "case_prod Q \<in> ito_L2_space bracket_energy"
    and I: "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
      "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
      "\<And>t. t \<in> {0..T} \<Longrightarrow> I t \<in> ito_integral_at (case_prod Q) t"
    and form: "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. ?Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) + I t w +
        (LINT s:{0<..t}|bracket_kernel w. ?D2f s (Y s w) (H s w) (H s w)) / 2"
  proof (rule md_ito_formula_finite[where f=f and ft=ft and Df="?Df" and D2f="?D2f" and y=y and V=V and J=J and H=H,
        unfolded Yeq])
    show "predictable_process M F 0 (\<lambda>s w. H s w \<bullet> b)" if "b \<in> Basis" for b using that H by simp
    show "(\<lambda>(s, w). H s w \<bullet> b) \<in> ito_L2_space bracket_energy" if "b \<in> Basis" for b using that L2 by simp
    show "(\<lambda>w. J t w \<bullet> b) \<in> ito_integral_at (\<lambda>(s, w). H s w \<bullet> b) t" if "b \<in> Basis" "t \<in> {0..T}" for b t
      using that J by simp
    show "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and> (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
      using paths by simp
  qed (rule Ja Jc y V bound' | (rule dt dx' dxx' ctK cx' cxx', assumption) | blast)+
  show thesis
  proof (rule that[OF Q(1) _ Q(3) I])
    show "AE w in M. \<forall>s\<in>{0..T}. Q s w = fx s (Y s w) * H s w"
      using Q(2) by (simp add: blinfun_mult_right.rep_eq mult.commute)
    show "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        signed_stieltjes_integral T (\<lambda>s. fx s (Y s w)) (\<lambda>s. V s w) t + I t w +
        (LINT s:{0<..t}|bracket_kernel w. fxx s (Y s w) * (H s w)^2) / 2"
      using form by (simp add: blinfun_mult_right.rep_eq blinfun_scaleR_left.rep_eq blinfun.scaleR_left power2_eq_square mult_ac)
  qed
qed

end

subsection \<open>Several orthogonal drivers\<close>

text \<open>Helpers for the multi-driver formula: Stieltjes sums split over a finite sum of paths, and the
  Riemann-sum approximation of a weighted integral against the driver @{term "X i"}.\<close>

lemma capped_dyadic_stieltjes_sum_add_sum_paths:
  assumes "finite S"
  shows "capped_dyadic_stieltjes_sum T g (\<lambda>s. a + v s + (\<Sum>i\<in>S. u i s)) n t =
    capped_dyadic_stieltjes_sum T g v n t + (\<Sum>i\<in>S. capped_dyadic_stieltjes_sum T g (u i) n t)"
  unfolding capped_dyadic_stieltjes_sum_def Let_def
  by (simp add: sum_distrib_left sum.distrib sum_subtractf algebra_simps sum.swap[of _ S])

lemma (in ito_orthogonal_drivers) multi_integral_riemann_exists:
  fixes i :: 'i and T B :: real and Hb Lb G :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes T: "0 \<le> T"
    and H: "predictable_process M F 0 Hb"
    and L2: "case_prod Hb \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and L: "\<And>t. t \<in> {0..T} \<Longrightarrow> Lb t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod Hb) t"
    and Lc: "AE w in M. continuous_on {0..T} (\<lambda>t. Lb t w)"
    and G: "adapted_on {0..T} F G borel" and Gc: "AE w in M. continuous_on {0..T} (\<lambda>u. G u w)"
    and B: "0 \<le> B" and bound: "AE w in M. \<forall>t\<in>{0..T}. \<bar>G t w\<bar> \<le> B"
  obtains P I D where
    "predictable_process M F 0 P" "AE w in M. \<forall>t\<in>{0..T}. P t w = G t w"
    "(\<lambda>z. case_prod P z * case_prod Hb z) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    "progressive_process M F 0 I" "I 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> I t = I T"
    "AE w in M. continuous_on {0..} (\<lambda>t. I t w)"
    "\<And>t. t \<in> {0..T} \<Longrightarrow>
      I t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (\<lambda>z. case_prod P z * case_prod Hb z) t"
    "\<And>n. D n \<in> ito_L2_space M"
    "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. G s w) (\<lambda>s. Lb s w) n t - I t w\<bar> \<le> D n w"
    "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
proof -
  interpret Hi: ito_horizon M F "X i" "A i" T
    by (intro ito_horizon.intro driver ito_horizon_axioms.intro T)
  show thesis
    apply (rule Hi.integral_riemann_exists[OF H L2 L Lc G Gc B bound])
    apply assumption
    apply (rule that)
    apply assumption+
    done
qed

text \<open>MD.3 for a finite set @{term S} of orthogonal drivers: the state is
  @{text "Y = y + V + (\<Sum>i\<in>S. J i)"}, each coordinate of @{term "J i"} the integral of the matching
  coordinate of @{term "H i"} against the driver @{term "X i"} with its own bracket @{term "A i"}.
  The quadratic term is the sum over the drivers of the second derivative in the direction of
  @{term "H i"} against the bracket of @{term "X i"}; the cross terms vanish
  (@{text md_state_weighted_cross_qvar_AE_refine}).\<close>

theorem (in ito_orthogonal_drivers) md_multi_ito_formula_finite:
  fixes S :: "'i set" and T :: real
    and f ft :: "real \<Rightarrow> 'v::euclidean_space \<Rightarrow> real" and Df :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L real"
    and D2f :: "real \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow>\<^sub>L 'v \<Rightarrow>\<^sub>L real"
    and y :: "'a \<Rightarrow> 'v" and V Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v" and H J :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v"
  defines "Y \<equiv> \<lambda>s w. y w + V s w + (\<Sum>i\<in>S. J i s w)"
  assumes S: "finite S" and T: "0 \<le> T"
    and H: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow>
      (\<lambda>(s, w). H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "\<And>i b t. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      (\<lambda>w. J i t w \<bullet> b) \<in> ito_horizon.ito_integral_at M F (X i) (A i) (\<lambda>(s, w). H i s w \<bullet> b) t"
    and Ja: "\<And>i. i \<in> S \<Longrightarrow> adapted_on {0..T} F (J i) borel"
    and Jc: "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..T} (\<lambda>t. J i t w)"
    and y: "y \<in> borel_measurable (F 0)" and V: "adapted_on {0..T} F V borel"
    and paths: "AE w in M. continuous_on {0..T} (\<lambda>s. V s w) \<and>
      (\<forall>b\<in>Basis. ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T)"
    and dt: "\<And>s x. s \<in> {0..T} \<Longrightarrow> ((\<lambda>u. f u x) has_real_derivative ft s x) (at s)"
    and dx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (f s has_derivative blinfun_apply (Df s x)) (at x)"
    and dxx: "\<And>s x. s \<in> {0..T} \<Longrightarrow> (Df s has_derivative blinfun_apply (D2f s x)) (at x)"
    and ct: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod ft)"
    and cx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod Df)"
    and cxx: "\<And>K. compact K \<Longrightarrow> continuous_on ({0..T} \<times> K) (case_prod D2f)"
    and bound: "\<exists>B\<ge>0. AE w in M. \<forall>s\<in>{0..T}. norm (Df s (Y s w)) \<le> B"
  obtains Q I where
    "\<And>i. i \<in> S \<Longrightarrow> predictable_process M F 0 (Q i)"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. \<forall>s\<in>{0..T}. Q i s w = Df s (Y s w) (H i s w)"
    "\<And>i. i \<in> S \<Longrightarrow> case_prod (Q i) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    "\<And>i. i \<in> S \<Longrightarrow> progressive_process M F 0 (I i)"
    "\<And>i. i \<in> S \<Longrightarrow> I i 0 = 0"
    "\<And>i t. i \<in> S \<Longrightarrow> T \<le> t \<Longrightarrow> I i t = I i T"
    "\<And>i. i \<in> S \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. I i t w)"
    "\<And>i t. i \<in> S \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (Q i)) t"
    "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
        (\<Sum>i\<in>S. I i t w) +
        (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          D2f s (Y s w) (H i s w) (H i s w)) / 2"
proof -
  let ?w = "\<lambda>b s w. Df s (Y s w) b"
  let ?g = "\<lambda>b c s w. D2f s (Y s w) b c"
  \<comment> \<open>Measurability and continuity of the state and the weights.\<close>
  have Ym: "Y s \<in> borel_measurable (F s)" if s: "s \<in> {0..T}" for s
    unfolding Y_def using s
    by (intro borel_measurable_add measurable_F_mono[OF _ y] adapted_onD[OF V s] borel_measurable_sum)
      (auto intro: adapted_onD[OF Ja])
  have Jall: "AE w in M. \<forall>i\<in>S. continuous_on {0..T} (\<lambda>t. J i t w)"
    by (rule AE_finite_allI[OF S]) (rule Jc)
  have Yc: "AE w in M. continuous_on {0..T} (\<lambda>s. Y s w)"
    using paths Jall by eventually_elim (unfold Y_def, intro continuous_intros continuous_on_sum, auto)
  have cxw: "continuous_on UNIV (\<lambda>x. Df s x b)" if s: "s \<in> {0..T}" for s b
    by (intro continuous_at_imp_continuous_on ballI continuous_intros has_derivative_continuous[OF dxx[OF s]])
  have wa: "adapted_on {0..T} F (?w b) borel" for b
    unfolding adapted_on_def by (intro ballI borel_measurable_continuous_on[OF cxw Ym])
  have Dc: "continuous_on {0..T} (\<lambda>s. Df s (Y s w)) \<and> continuous_on {0..T} (\<lambda>s. D2f s (Y s w))"
    if c: "continuous_on {0..T} (\<lambda>s. Y s w)" for w
  proof -
    obtain R where R: "(\<lambda>s. Y s w) ` {0..T} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF c])
    show ?thesis
      by (intro conjI continuous_on_path_weight[OF c R] cx cxx compact_cball)
  qed
  have wc: "AE w in M. continuous_on {0..T} (\<lambda>s. ?w b s w)" for b
    using Yc by eventually_elim (intro blinfun.continuous_on continuous_on_const Dc[THEN conjunct1])
  have gc: "AE w in M. continuous_on {0..T} (\<lambda>s. ?g b c s w)" for b c
    using Yc by eventually_elim (intro blinfun.continuous_on continuous_on_const Dc[THEN conjunct2])
  obtain B where B: "0 \<le> B" and Bd: "AE w in M. \<forall>s\<in>{0..T}. norm (Df s (Y s w)) \<le> B"
    using bound by blast
  have wb: "AE w in M. \<forall>s\<in>{0..T}. \<bar>?w b s w\<bar> \<le> B" if b: "b \<in> Basis" for b
    using Bd
  proof eventually_elim
    fix w assume "\<forall>s\<in>{0..T}. norm (Df s (Y s w)) \<le> B"
    then show "\<forall>s\<in>{0..T}. \<bar>?w b s w\<bar> \<le> B"
      using norm_blinfun[of "Df _ (Y _ w)" b] norm_Basis[OF b] by (auto intro: order_trans)
  qed
  \<comment> \<open>Riemann sums of the first-order weights against each driver coordinate.\<close>
  define PR where "PR = (\<lambda>i b PID.
      predictable_process M F 0 (fst PID) \<and> (AE w in M. \<forall>t\<in>{0..T}. fst PID t w = ?w b t w) \<and>
      (\<lambda>z. case_prod (fst PID) z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b))
        \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T) \<and>
      progressive_process M F 0 (fst (snd PID)) \<and> fst (snd PID) 0 = 0 \<and>
      (\<forall>t\<ge>T. fst (snd PID) t = fst (snd PID) T) \<and>
      (AE w in M. continuous_on {0..} (\<lambda>t. fst (snd PID) t w)) \<and>
      (\<forall>t\<in>{0..T}. fst (snd PID) t \<in> ito_horizon.ito_integral_at M F (X i) (A i)
        (\<lambda>z. case_prod (fst PID) z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b)) t) \<and>
      (\<forall>n. snd (snd PID) n \<in> ito_L2_space M) \<and>
      (AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J i s w \<bullet> b) n t - fst (snd PID) t w\<bar>
          \<le> snd (snd PID) n w) \<and>
      (\<lambda>n. expectation (\<lambda>w. (snd (snd PID) n w)^2)) \<longlonglongrightarrow> 0)"
  have PRex: "\<exists>PID. PR i b PID" if i: "i \<in> S" and b: "b \<in> Basis" for i b
  proof -
    have Jbc: "AE w in M. continuous_on {0..T} (\<lambda>t. J i t w \<bullet> b)"
      using Jc[OF i] by eventually_elim (intro continuous_intros)
    obtain P Ik D where p1: "predictable_process M F 0 P" and p2: "AE w in M. \<forall>t\<in>{0..T}. P t w = ?w b t w"
      and p3: "(\<lambda>z. case_prod P z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b))
        \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
      and p4: "progressive_process M F 0 Ik" "Ik 0 = 0" "\<And>t. T \<le> t \<Longrightarrow> Ik t = Ik T"
      and p5: "AE w in M. continuous_on {0..} (\<lambda>t. Ik t w)"
      and p6: "\<And>t. t \<in> {0..T} \<Longrightarrow> Ik t \<in> ito_horizon.ito_integral_at M F (X i) (A i)
        (\<lambda>z. case_prod P z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b)) t"
      and p7: "\<And>n. D n \<in> ito_L2_space M"
      and p8: "AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J i s w \<bullet> b) n t - Ik t w\<bar> \<le> D n w"
      and p9: "(\<lambda>n. expectation (\<lambda>w. (D n w)^2)) \<longlonglongrightarrow> 0"
      by (rule multi_integral_riemann_exists[OF T H[OF i b] L2[OF i b] J[OF i b] Jbc wa wc B wb[OF b]]) blast+
    show ?thesis
      unfolding PR_def by (rule exI[of _ "(P, Ik, D)"]) (simp only: fst_conv snd_conv; intro conjI allI impI ballI; blast intro: p1 p2 p3 p4 p5 p6 p7 p8 p9)
  qed
  have "\<forall>k\<in>S \<times> Basis. \<exists>PID. PR (fst k) (snd k) PID"
    using PRex by auto
  from bchoice[OF this] obtain PIDk where PIDk: "\<forall>k\<in>S \<times> Basis. PR (fst k) (snd k) (PIDk k)" ..
  define PID where "PID = (\<lambda>i b. PIDk (i, b))"
  have PIDpr: "PR i b (PID i b)" if "i \<in> S" "b \<in> Basis" for i b
    using PIDk that unfolding PID_def by auto
  let ?P = "\<lambda>i b. fst (PID i b)"
  let ?Ik = "\<lambda>i b. fst (snd (PID i b))"
  let ?Dn = "\<lambda>i b. snd (snd (PID i b))"
  have PID: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> predictable_process M F 0 (?P i b)"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> AE w in M. \<forall>t\<in>{0..T}. ?P i b t w = ?w b t w"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> (\<lambda>z. case_prod (?P i b) z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b))
        \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> progressive_process M F 0 (?Ik i b)"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> ?Ik i b 0 = 0"
      "\<And>i b t. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> T \<le> t \<Longrightarrow> ?Ik i b t = ?Ik i b T"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. ?Ik i b t w)"
      "\<And>i b t. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> ?Ik i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i)
        (\<lambda>z. case_prod (?P i b) z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b)) t"
      "\<And>i b n. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> ?Dn i b n \<in> ito_L2_space M"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> AE w in M. \<forall>n. \<forall>t\<in>{0..T}.
        \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J i s w \<bullet> b) n t - ?Ik i b t w\<bar> \<le> ?Dn i b n w"
      "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> (\<lambda>n. expectation (\<lambda>w. (?Dn i b n w)^2)) \<longlonglongrightarrow> 0"
    using PIDpr unfolding PR_def by blast+
  \<comment> \<open>One subsequence for all Riemann error terms.\<close>
  obtain r where r: "strict_mono r"
    and rD: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> AE w in M. (\<lambda>j. ?Dn i b (r j) w) \<longlonglongrightarrow> 0"
  proof (rule finite_subseq_refine[of "S \<times> Basis" "\<lambda>k r. AE w in M. (\<lambda>j. ?Dn (fst k) (snd k) (r j) w) \<longlonglongrightarrow> 0"])
    show "finite (S \<times> (Basis :: 'v set))" using S by simp
  next
    fix k :: "'i \<times> 'v" and r :: "nat \<Rightarrow> nat" assume k: "k \<in> S \<times> Basis" and r: "strict_mono r"
    obtain i b where kk: "k = (i, b)" "i \<in> S" "b \<in> Basis" using k by (cases k) auto
    obtain q where "strict_mono q" "AE w in M. (\<lambda>j. ?Dn i b (r (q j)) w) \<longlonglongrightarrow> 0"
      by (rule L2_tendsto_AE_refine[OF PID(9)[OF kk(2,3)] PID(11)[OF kk(2,3)] r]) blast
    then show "\<exists>q::nat \<Rightarrow> nat. strict_mono q \<and> (AE w in M. (\<lambda>j. ?Dn (fst k) (snd k) ((r \<circ> q) j) w) \<longlonglongrightarrow> 0)"
      using kk by (intro exI[of _ q]) (simp add: comp_def)
  next
    fix k :: "'i \<times> 'v" and r q :: "nat \<Rightarrow> nat" assume k: "k \<in> S \<times> Basis"
      and P: "AE w in M. (\<lambda>j. ?Dn (fst k) (snd k) (r j) w) \<longlonglongrightarrow> 0" and q: "strict_mono q"
    from P show "AE w in M. (\<lambda>j. ?Dn (fst k) (snd k) ((r \<circ> q) j) w) \<longlonglongrightarrow> 0"
      by (elim AE_mp, intro AE_I2 impI) (simp add: comp_def, rule LIMSEQ_subseq_LIMSEQ[OF _ q, unfolded comp_def])
  next
    fix r :: "nat \<Rightarrow> nat" assume "strict_mono r" "\<And>k. k \<in> S \<times> Basis \<Longrightarrow> AE w in M. (\<lambda>j. ?Dn (fst k) (snd k) (r j) w) \<longlonglongrightarrow> 0"
    then show thesis by (intro that) auto
  qed
    \<comment> \<open>Cross brackets: the quadratic sums of the state along a further subsequence.\<close>
  have coord: "AE w in M. \<forall>b\<in>Basis. \<forall>s\<in>{0..T}.
      Y s w \<bullet> b = y w \<bullet> b + V s w \<bullet> b + (\<Sum>i\<in>S. J i s w \<bullet> b)"
    by (simp add: Y_def inner_add_left inner_sum_left)
  have Jb: "AE w in M. continuous_on {0..T} (\<lambda>s. J i s w \<bullet> b)" if i: "i \<in> S" for i b
    using Jc[OF i] by eventually_elim (intro continuous_intros)
  obtain q where q: "strict_mono q"
    and cross: "AE w in M.
      (\<exists>B. \<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
        md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> B) \<and>
      (\<forall>b\<in>Basis. \<forall>c\<in>Basis.
        (\<forall>i\<in>S. \<forall>t\<in>{0..T}. set_integrable
          (ito_bracket_prefix.bracket_kernel M (A i) T w) {0<..t}
          (\<lambda>s. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c))) \<and>
        uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
            T (?g b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
            ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c))) sequentially)"
    by (rule md_state_weighted_cross_qvar_AE_refine[where H="\<lambda>i b s w. H i s w \<bullet> b"
          and J="\<lambda>i b s w. J i s w \<bullet> b" and G="\<lambda>b c s w. D2f s (Y s w) b c" and Y=Y and V=V and y=y,
          OF S T r H L2 J Jb paths coord gc]) blast
  have rq: "strict_mono (\<lambda>j. r (q j))" using r q by (simp add: strict_mono_def)
  have rDq: "AE w in M. \<forall>i\<in>S. \<forall>b\<in>Basis. (\<lambda>j. ?Dn i b (r (q j)) w) \<longlonglongrightarrow> 0"
  proof (rule AE_finite_allI[OF S])
    fix i assume i: "i \<in> S"
    show "AE w in M. \<forall>b\<in>Basis. (\<lambda>j. ?Dn i b (r (q j)) w) \<longlonglongrightarrow> 0"
    proof (rule AE_finite_allI[OF finite_Basis])
      fix b :: 'v assume b: "b \<in> Basis"
      show "AE w in M. (\<lambda>j. ?Dn i b (r (q j)) w) \<longlonglongrightarrow> 0"
        using rD[OF i b] by eventually_elim (rule LIMSEQ_subseq_LIMSEQ[OF _ q, unfolded comp_def])
    qed
  qed
  have RBall: "AE w in M. \<forall>i\<in>S. \<forall>b\<in>Basis. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J i s w \<bullet> b) n t - ?Ik i b t w\<bar> \<le> ?Dn i b n w"
  proof (rule AE_finite_allI[OF S])
    fix i assume i: "i \<in> S"
    show "AE w in M. \<forall>b\<in>Basis. \<forall>n. \<forall>t\<in>{0..T}.
      \<bar>capped_dyadic_stieltjes_sum T (\<lambda>s. ?w b s w) (\<lambda>s. J i s w \<bullet> b) n t - ?Ik i b t w\<bar> \<le> ?Dn i b n w"
      by (rule AE_finite_allI[OF finite_Basis]) (rule PID(10)[OF i])
  qed
  have restrict: "uniform_limit {0..T} (\<lambda>j. h (r (q j))) l sequentially"
    if "uniform_limit {0..T} h l sequentially" for h :: "nat \<Rightarrow> real \<Rightarrow> real" and l
    by (rule uniform_limitI, rule eventually_subseq[OF rq], rule uniform_limitD[OF that])
  have formula: "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
      (LINT s:{0<..t}|lborel. ft s (Y s w)) +
      (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
      (\<Sum>i\<in>S. \<Sum>b\<in>Basis. ?Ik i b t w) +
      (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
        D2f s (Y s w) (H i s w) (H i s w)) / 2"
    using paths Yc cross RBall rDq
  proof eventually_elim
    case (elim w)
    let ?wp = "\<lambda>b w s. Df s (Y s w) b"
    let ?K = "\<lambda>i. ito_bracket_prefix.bracket_kernel M (A i) T w"
    have Vc: "continuous_on {0..T} (\<lambda>s. V s w)" and BV: "\<And>b. b \<in> Basis \<Longrightarrow> ito_bounded_variation (\<lambda>s. V s w \<bullet> b) T"
      using elim(1) by blast+
    have Yc: "continuous_on {0..T} (\<lambda>s. Y s w)" by (rule elim(2))
    obtain Bq where Bq: "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}. md_capped_qvar T (\<lambda>s. Y s w) (r (q j)) t \<le> Bq"
      using conjunct1[OF elim(3)] by blast
    have CRi: "\<And>b c i t. b \<in> Basis \<Longrightarrow> c \<in> Basis \<Longrightarrow> i \<in> S \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        set_integrable (?K i) {0<..t} (\<lambda>s. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c))"
      using conjunct2[OF elim(3)] by blast
    have CRu: "\<And>b c. b \<in> Basis \<Longrightarrow> c \<in> Basis \<Longrightarrow> uniform_limit {0..T}
          (\<lambda>j t. ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c)
            T (?g b c) (r (q j)) t w)
          (\<lambda>t. \<Sum>i\<in>S. (LINT s:{0<..t}|?K i. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c))) sequentially"
      using conjunct2[OF elim(3)] by blast
    have RB: "\<And>i b n t. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        \<bar>capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J i s w \<bullet> b) n t - ?Ik i b t w\<bar> \<le> ?Dn i b n w"
      using elim(4) by blast
    have RD: "\<And>i b. i \<in> S \<Longrightarrow> b \<in> Basis \<Longrightarrow> (\<lambda>j. ?Dn i b (r (q j)) w) \<longlonglongrightarrow> 0"
      using elim(5) by blast
    obtain R where R: "(\<lambda>s. Y s w) ` {0..T} \<subseteq> cball 0 R" by (rule continuous_path_cball[OF Yc])
    have DcY: "continuous_on {0..T} (\<lambda>s. Df s (Y s w))"
      by (rule continuous_on_path_weight[OF Yc R cx[OF compact_cball]])
    have wpc: "continuous_on {0..T} (?wp b w)" for b
      by (intro blinfun.continuous_on continuous_on_const DcY)
    have TL: "uniform_limit {0..T} (\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s w)) id (r (q j)))
        (\<lambda>t. LINT s:{0<..t}|lborel. ft s (Y s w)) sequentially"
      by (rule restrict, rule capped_dyadic_time_sum_limit[OF T],
          rule continuous_on_path_weight[OF Yc R ct[OF compact_cball]])
    have DL: "uniform_limit {0..T} (\<lambda>j. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. V s w \<bullet> b) (r (q j)))
        (signed_stieltjes_integral T (?wp b w) (\<lambda>s. V s w \<bullet> b)) sequentially" if b: "b \<in> Basis" for b
      by (rule restrict, rule signed_stieltjes_integral_uniform[OF T wpc])
        (intro continuous_intros Vc, rule BV[OF b])
    have RL: "uniform_limit {0..T} (\<lambda>j. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J i s w \<bullet> b) (r (q j)))
        (\<lambda>t. ?Ik i b t w) sequentially" if i: "i \<in> S" and b: "b \<in> Basis" for i b
    proof (rule uniform_limitI)
      fix e :: real assume e: "0 < e"
      from order_tendstoD(2)[OF RD[OF i b] e]
      show "\<forall>\<^sub>F j in sequentially. \<forall>t\<in>{0..T}.
          dist (capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J i s w \<bullet> b) (r (q j)) t) (?Ik i b t w) < e"
        by eventually_elim (auto simp: dist_real_def intro: le_less_trans[OF RB[OF i b]])
    qed
    have RemL: "uniform_limit {0..T} (\<lambda>j t. md_taylor_remainder T (\<lambda>s. Y s w) f ft Df D2f (r (q j)) t) (\<lambda>_. 0) sequentially"
      by (rule md_capped_taylor_remainder_uniform[OF T Yc R dt dx dxx ct[OF compact_cball]
            cxx[OF compact_cball] rq Bq])
    have Ycoord: "(\<lambda>s. Y s w \<bullet> b) = (\<lambda>s. y w \<bullet> b + V s w \<bullet> b + (\<Sum>i\<in>S. J i s w \<bullet> b))" for b
      by (simp add: Y_def inner_add_left inner_sum_left fun_eq_iff)
    show ?case
    proof
      fix t assume t: "t \<in> {0..T}"
      let ?time = "\<lambda>j. capped_dyadic_stieltjes_sum T (\<lambda>s. ft s (Y s w)) id (r (q j)) t"
      let ?drift = "\<lambda>j. \<Sum>b\<in>Basis. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. V s w \<bullet> b) (r (q j)) t"
      let ?mart = "\<lambda>j. \<Sum>i\<in>S. \<Sum>b\<in>Basis. capped_dyadic_stieltjes_sum T (?wp b w) (\<lambda>s. J i s w \<bullet> b) (r (q j)) t"
      let ?quad = "\<lambda>j. \<Sum>b\<in>Basis. \<Sum>c\<in>Basis.
        ito_weighted_cross_qvar (\<lambda>s w. Y s w \<bullet> b) (\<lambda>s w. Y s w \<bullet> c) T (?g b c) (r (q j)) t w"
      let ?rem = "\<lambda>j. md_taylor_remainder T (\<lambda>s. Y s w) f ft Df D2f (r (q j)) t"
      have eq: "?time j + (?drift j + ?mart j) + ?quad j / 2 + ?rem j = f t (Y t w) - f 0 (Y 0 w)" for j
      proof -
        have first: "(let c = (\<lambda>k::nat. min t (T * real k / 2^(r (q j)))) in
            \<Sum>k<2^(r (q j)). Df (c k) (Y (c k) w) (Y (c (Suc k)) w - Y (c k) w)) = ?drift j + ?mart j"
          unfolding md_capped_first_order_Basis[where t=t and T=T and n="r (q j)" and Y="\<lambda>s. Y s w" and Df=Df,
            OF t[THEN atLeastAtMost_iff[THEN iffD1], THEN conjunct1]]
          by (simp add: Ycoord capped_dyadic_stieltjes_sum_add_sum_paths[OF S] sum.distrib)
            (rule sum.swap)
        have second: "(let c = (\<lambda>k::nat. min t (T * real k / 2^(r (q j)))) in
            \<Sum>k<2^(r (q j)). D2f (c k) (Y (c k) w) (Y (c (Suc k)) w - Y (c k) w) (Y (c (Suc k)) w - Y (c k) w)) = ?quad j"
          by (rule trans[OF md_capped_second_order_Basis[where D2f=D2f and Y=Y and w=w and t=t and T=T and n="r (q j)"]])
            (simp add: ito_weighted_cross_qvar_def sgn_bool_def)
        show ?thesis
          using md_capped_taylor_telescope[OF t, where f=f and Y="\<lambda>s. Y s w" and ft=ft and n="r (q j)" and Df=Df and D2f=D2f]
          by (simp only: first second)
      qed
      have t_time: "?time \<longlonglongrightarrow> (LINT s:{0<..t}|lborel. ft s (Y s w))"
        by (rule tendsto_uniform_limitI[OF TL t])
      have t_drift: "?drift \<longlonglongrightarrow> (\<Sum>b\<in>Basis. signed_stieltjes_integral T (?wp b w) (\<lambda>s. V s w \<bullet> b) t)"
        by (intro tendsto_sum tendsto_uniform_limitI[OF DL t]) simp
      have t_mart: "?mart \<longlonglongrightarrow> (\<Sum>i\<in>S. \<Sum>b\<in>Basis. ?Ik i b t w)"
        by (intro tendsto_sum tendsto_uniform_limitI[OF RL t]) simp_all
      have t_quad: "?quad \<longlonglongrightarrow> (\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. \<Sum>i\<in>S. LINT s:{0<..t}|?K i. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c))"
        by (intro tendsto_sum tendsto_uniform_limitI[OF CRu t]) simp_all
      have t_rem: "?rem \<longlonglongrightarrow> 0"
        by (rule tendsto_uniform_limitI[OF RemL t])
      have lim: "(\<lambda>j. ?time j + (?drift j + ?mart j) + ?quad j / 2 + ?rem j) \<longlonglongrightarrow>
          (LINT s:{0<..t}|lborel. ft s (Y s w)) +
          ((\<Sum>b\<in>Basis. signed_stieltjes_integral T (?wp b w) (\<lambda>s. V s w \<bullet> b) t) + (\<Sum>i\<in>S. \<Sum>b\<in>Basis. ?Ik i b t w)) +
          (\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. \<Sum>i\<in>S. LINT s:{0<..t}|?K i. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c)) / 2 + 0"
        by (intro tendsto_add tendsto_divide tendsto_const t_time t_drift t_mart t_quad t_rem) simp
      have quad: "(\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. \<Sum>i\<in>S. LINT s:{0<..t}|?K i. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c)) =
          (\<Sum>i\<in>S. LINT s:{0<..t}|?K i. D2f s (Y s w) (H i s w) (H i s w))"
      proof -
        let ?h = "\<lambda>i b c s. ?g b c s w * (H i s w \<bullet> b) * (H i s w \<bullet> c)"
        have per: "(\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. LINT s:{0<..t}|?K i. ?h i b c s) =
            (LINT s:{0<..t}|?K i. D2f s (Y s w) (H i s w) (H i s w))" if i: "i \<in> S" for i
        proof -
          have inner: "set_integrable (?K i) {0<..t} (\<lambda>s. \<Sum>c\<in>Basis. ?h i b c s) \<and>
              (\<Sum>c\<in>Basis. LINT s:{0<..t}|?K i. ?h i b c s) = (LINT s:{0<..t}|?K i. \<Sum>c\<in>Basis. ?h i b c s)"
            if b: "b \<in> Basis" for b
            using set_integral_finite_sum[OF finite_Basis, of "?K i" "{0<..t}" "?h i b"] CRi[OF b _ i t] by simp
          have "(\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. LINT s:{0<..t}|?K i. ?h i b c s) =
              (LINT s:{0<..t}|?K i. \<Sum>b\<in>Basis. \<Sum>c\<in>Basis. ?h i b c s)"
            using set_integral_finite_sum[OF finite_Basis, of "?K i" "{0<..t}" "\<lambda>b s. \<Sum>c\<in>Basis. ?h i b c s"]
              inner by simp
          also have "\<dots> = (LINT s:{0<..t}|?K i. D2f s (Y s w) (H i s w) (H i s w))"
            by (subst (2) blinfun_bilinear_Basis) (simp add: ac_simps)
          finally show ?thesis .
        qed
        have "(\<Sum>b\<in>Basis. \<Sum>c\<in>Basis. \<Sum>i\<in>S. LINT s:{0<..t}|?K i. ?h i b c s) =
            (\<Sum>b\<in>Basis. \<Sum>i\<in>S. \<Sum>c\<in>Basis. LINT s:{0<..t}|?K i. ?h i b c s)"
          by (intro sum.cong[OF refl]) (rule sum.swap)
        also have "\<dots> = (\<Sum>i\<in>S. \<Sum>b\<in>Basis. \<Sum>c\<in>Basis. LINT s:{0<..t}|?K i. ?h i b c s)"
          by (rule sum.swap)
        also have "\<dots> = (\<Sum>i\<in>S. LINT s:{0<..t}|?K i. D2f s (Y s w) (H i s w) (H i s w))"
          by (intro sum.cong[OF refl] per)
        finally show ?thesis .
      qed
      show "f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
        (\<Sum>i\<in>S. \<Sum>b\<in>Basis. ?Ik i b t w) +
        (\<Sum>i\<in>S. LINT s:{0<..t}|?K i. D2f s (Y s w) (H i s w) (H i s w)) / 2"
        using LIMSEQ_unique[OF lim[unfolded eq] tendsto_const] by (simp add: quad)
    qed
  qed
    \<comment> \<open>The stochastic terms: for each driver the sum of the coordinate integrals.\<close>
  let ?Q = "\<lambda>i s w. \<Sum>b\<in>Basis. ?P i b s w * (H i s w \<bullet> b)"
  let ?I = "\<lambda>i t w. \<Sum>b\<in>Basis. ?Ik i b t w"
  let ?h = "\<lambda>i b z. case_prod (?P i b) z * (case z of (s, w) \<Rightarrow> H i s w \<bullet> b)"
  have Qcase: "case_prod (?Q i) = (\<lambda>z. \<Sum>b\<in>Basis. ?h i b z)" for i
    by (simp add: fun_eq_iff split_beta)
  obtain b0 :: 'v where b0: "b0 \<in> Basis" using nonempty_Basis by blast
  show thesis
  proof (rule that[of ?Q ?I])
    show "predictable_process M F 0 (?Q i)" if i: "i \<in> S" for i
    proof -
      have fm: "filtered_measure M F 0" by (rule progressive_process.axioms(1)[OF PID(4)[OF i b0]])
      have "(\<lambda>z. \<Sum>b\<in>Basis. ?h i b z) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
      proof (intro borel_measurable_sum borel_measurable_times)
        fix b :: 'v assume b: "b \<in> Basis"
        show "case_prod (?P i b) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
          by (rule predictable_process.predictable[OF PID(1)[OF i b]])
        show "(\<lambda>z. case z of (s, w) \<Rightarrow> H i s w \<bullet> b) \<in> borel_measurable afp.\<Sigma>\<^sub>P"
          by (rule predictable_process.predictable[OF H[OF i b]])
      qed
      then show ?thesis unfolding Qcase[symmetric] by unfold_locales
    qed
    show "AE w in M. \<forall>s\<in>{0..T}. ?Q i s w = Df s (Y s w) (H i s w)" if i: "i \<in> S" for i
    proof -
      have "AE w in M. \<forall>b\<in>Basis. \<forall>t\<in>{0..T}. ?P i b t w = Df t (Y t w) b"
        by (rule AE_finite_allI[OF finite_Basis]) (rule PID(2)[OF i])
      then show ?thesis
      proof eventually_elim
        case (elim w)
        show ?case
        proof
          fix s assume s: "s \<in> {0..T}"
          have "?Q i s w = (\<Sum>b\<in>Basis. (H i s w \<bullet> b) * Df s (Y s w) b)"
            by (intro sum.cong refl) (use elim s in auto)
          also have "\<dots> = Df s (Y s w) (H i s w)" by (rule blinfun_linear_Basis[symmetric])
          finally show "?Q i s w = Df s (Y s w) (H i s w)" .
        qed
      qed
    qed
    show "case_prod (?Q i) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)" if i: "i \<in> S" for i
    proof -
      interpret Hi: ito_horizon M F "X i" "A i" T
        by (intro ito_horizon.intro driver ito_horizon_axioms.intro T)
      show ?thesis
        unfolding Qcase by (rule Hi.ito_integral_at_sum(1)[OF finite_Basis nonempty_Basis _ PID(3)[OF i] PID(8)[OF i]])
          (use T in auto)
    qed
    show "progressive_process M F 0 (?I i)" if i: "i \<in> S" for i
    proof (intro progressive_process.intro progressive_process_axioms.intro)
      show "filtered_measure M F 0" by (rule progressive_process.axioms(1)[OF PID(4)[OF i b0]])
      fix t :: real assume t: "0 \<le> t"
      have "(\<lambda>p. \<Sum>b\<in>Basis. (\<lambda>(s, w). ?Ik i b s w) p) \<in>
          borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
        by (intro borel_measurable_sum progressive_process.progressive[OF PID(4)[OF i]] t) assumption
      then show "(\<lambda>(s, w). ?I i s w) \<in> borel_measurable (restrict_space borel {0..t} \<Otimes>\<^sub>M F t)"
        by (simp add: case_prod_beta)
    qed
    show "?I i 0 = 0" if i: "i \<in> S" for i by (simp add: PID(5)[OF i] fun_eq_iff)
    show "?I i t = ?I i T" if i: "i \<in> S" and tT: "T \<le> t" for i t
      by (rule ext, rule sum.cong[OF refl]) (simp only: PID(6)[OF i _ tT])
    show "AE w in M. continuous_on {0..} (\<lambda>t. ?I i t w)" if i: "i \<in> S" for i
    proof -
      have "AE w in M. \<forall>b\<in>Basis. continuous_on {0..} (\<lambda>t. ?Ik i b t w)"
        by (rule AE_finite_allI[OF finite_Basis]) (rule PID(7)[OF i])
      then show ?thesis by eventually_elim (intro continuous_on_sum, blast)
    qed
    show "?I i t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (?Q i)) t"
      if i: "i \<in> S" and t: "t \<in> {0..T}" for i t
    proof -
      interpret Hi: ito_horizon M F "X i" "A i" T
        by (intro ito_horizon.intro driver ito_horizon_axioms.intro T)
      show ?thesis
        unfolding Qcase by (rule Hi.ito_integral_at_sum(2)[OF finite_Basis nonempty_Basis t PID(3)[OF i] PID(8)[OF i _ t]])
    qed
    show "AE w in M. \<forall>t\<in>{0..T}. f t (Y t w) - f 0 (Y 0 w) =
        (LINT s:{0<..t}|lborel. ft s (Y s w)) +
        (\<Sum>b\<in>Basis. signed_stieltjes_integral T (\<lambda>s. Df s (Y s w) b) (\<lambda>s. V s w \<bullet> b) t) +
        (\<Sum>i\<in>S. ?I i t w) +
        (\<Sum>i\<in>S. LINT s:{0<..t}|ito_bracket_prefix.bracket_kernel M (A i) T w.
          D2f s (Y s w) (H i s w) (H i s w)) / 2"
      by (rule formula)
  qed
qed

end
