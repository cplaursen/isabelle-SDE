theory Ito_Vector_Integral_Local
  imports Ito_S2_Vector Ito_Local_Bridge
begin

section \<open>Local integrals of L2 integrands lie in the L2 integral\<close>

context ito_horizon
begin

lemma ito_horizon_cut_local_integral_at:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
    and L: "local_ito_integral_rep M F X A (ito_horizon_cut T P) L" and t: "t \<in> {0..T}"
  shows "L t \<in> ito_integral_at (case_prod P) t"
proof -
  obtain K where K: "\<And>t. t \<in> {0..T} \<Longrightarrow> K t \<in> ito_integral_at (case_prod P) t"
    "AE w in M. \<forall>t\<in>{0..T}. L t w = K t w"
    by (rule ito_horizon_cut_local_integral_normalized[OF P L2]) (use L in blast)
  have t0: "0 \<le> t" using t by simp
  have prog: "progressive_process M F 0 L" using L unfolding local_ito_integral_rep_def by blast
  interpret Pr: progressive_process M F 0 L by (rule prog)
  have "L t \<in> borel_measurable (F t)" using Pr.adapted[OF t0] by simp
  then have meas: "L t \<in> borel_measurable M"
    by (rule measurable_from_subalg[OF subalgebra_F])
  show ?thesis
    by (rule ito_integral_at_AE_cong[OF L2 t K(1)[OF t] meas]) (use K(2) t in \<open>auto elim: eventually_mono\<close>)
qed

lemma local_ito_integral_rep_integral_at:
  assumes P: "predictable_process M F 0 P" and L2: "case_prod P \<in> ito_L2_space bracket_energy"
    and J: "local_ito_integral_rep M F X A P J" and t: "t \<in> {0..T}"
  shows "J t \<in> ito_integral_at (case_prod P) t"
proof -
  obtain L where L: "local_ito_integral_rep M F X A (ito_horizon_cut T P) L"
    using ito_horizon_cut_local_integral_exists[OF P L2] by blast
  have agree: "AE w in M. \<forall>s\<in>{0<..T}. P s w = ito_horizon_cut T P s w"
    by (rule AE_I2) (simp add: ito_horizon_cut_def)
  have JL: "AE w in M. \<forall>t\<in>{0..T}. J t w = L t w"
    by (rule bracket.local_ito_integral_rep_compare_horizon[OF J L P predictable_ito_horizon_cut[OF P]
          horizon_nonnegative agree])
  have t0: "0 \<le> t" using t by simp
  have prog: "progressive_process M F 0 J" using J unfolding local_ito_integral_rep_def by blast
  interpret Pr: progressive_process M F 0 J by (rule prog)
  have "J t \<in> borel_measurable (F t)" using Pr.adapted[OF t0] by simp
  then have meas: "J t \<in> borel_measurable M"
    by (rule measurable_from_subalg[OF subalgebra_F])
  show ?thesis
    by (rule ito_integral_at_AE_cong[OF L2 t ito_horizon_cut_local_integral_at[OF P L2 L t] meas])
      (use JL t in \<open>auto elim: eventually_mono\<close>)
qed

end

section \<open>Vector horizon cut and comparison\<close>

definition ito_vec_horizon_cut ::
  "real \<Rightarrow> ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::zero) \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "ito_vec_horizon_cut T H i s w = (if s \<in> {0<..T} then H i s w else 0)"

lemma ito_vec_horizon_cut_inner:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  shows "(\<lambda>s w. ito_vec_horizon_cut T H i s w \<bullet> b) = ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)"
  by (auto simp: fun_eq_iff ito_vec_horizon_cut_def ito_horizon_cut_def)

theorem ito_vec_integral_rep_compare_horizon:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H G :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and K: "ito_vec_integral_rep M F X A G K"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and G: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. G i s w \<bullet> b)"
    and T: "0 \<le> T" and agree: "AE w in M. \<forall>i. \<forall>s\<in>{0<..T}. H i s w = G i s w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = K t w"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  obtain L where L: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. G i s w \<bullet> b) (L i b)"
    and Keq: "\<And>t w. K t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. L i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF K]) blast
  have each: "AE w in M. \<forall>t\<in>{0..T}. I i b t w = L i b t w" if b: "b \<in> Basis" for i b
  proof -
    interpret B: ito_bracket M F "A i" using drivers[of i] unfolding ito_local_driver_def by blast
    show ?thesis
      by (rule B.local_ito_integral_rep_compare_horizon[OF I[OF b] L[OF b] H[OF b] G[OF b] T])
        (use agree in \<open>auto elim: eventually_mono\<close>)
  qed
  have "AE w in M. \<forall>i\<in>UNIV. \<forall>b\<in>Basis. \<forall>t\<in>{0..T}. I i b t w = L i b t w"
    by (rule AE_finite_allI, simp, rule AE_finite_allI, simp, rule each)
  then show ?thesis
    by eventually_elim (simp add: Jeq Keq)
qed

theorem ito_vec_integral_rep_compare_stop:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H G :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and K: "ito_vec_integral_rep M F X A G K"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and G: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. G i s w \<bullet> b)"
    and T: "0 \<le> T" and a: "ito_stopping_time M F a"
    and agree: "AE w in M. \<forall>i. \<forall>s\<in>{0<..ito_stop a T w}. H i s w = G i s w"
  shows "AE w in M. \<forall>t\<in>{0..T}. J (ito_stop a t w) w = K (ito_stop a t w) w"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  obtain L where L: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. G i s w \<bullet> b) (L i b)"
    and Keq: "\<And>t w. K t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. L i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF K]) blast
  have each: "AE w in M. \<forall>t\<in>{0..T}. I i b (ito_stop a t w) w = L i b (ito_stop a t w) w" if b: "b \<in> Basis" for i b
  proof -
    interpret B: ito_bracket M F "A i" using drivers[of i] unfolding ito_local_driver_def by blast
    show ?thesis
      by (rule B.local_ito_integral_rep_compare_stop[OF I[OF b] L[OF b] H[OF b] G[OF b] T a])
        (use agree in \<open>auto elim: eventually_mono\<close>)
  qed
  have "AE w in M. \<forall>i\<in>UNIV. \<forall>b\<in>Basis. \<forall>t\<in>{0..T}. I i b (ito_stop a t w) w = L i b (ito_stop a t w) w"
    by (rule AE_finite_allI, simp, rule AE_finite_allI, simp, rule each)
  then show ?thesis
    by eventually_elim (simp add: Jeq Keq)
qed

lemma ito_vec_integrable_horizon_cut:
  fixes A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes brackets: "\<And>i. ito_bracket M F (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b. b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) T w < top"
  shows "ito_vec_integrable M F A (ito_vec_horizon_cut T H)"
  unfolding ito_vec_integrable_def
proof (intro allI ballI conjI)
  fix i and b :: 'v assume b: "b \<in> Basis"
  interpret B: ito_bracket M F "A i" by (rule brackets)
  show "predictable_process M F 0 (\<lambda>s w. ito_vec_horizon_cut T H i s w \<bullet> b)"
    unfolding ito_vec_horizon_cut_inner by (rule B.predictable_ito_horizon_cut[OF H[OF b]])
  fix n :: nat
  show "AE w in M. ito_bracket.ito_path_energy M (A i)
      (\<lambda>s w. ito_vec_horizon_cut T H i s w \<bullet> b) (real (Suc n)) w < top"
    unfolding ito_vec_horizon_cut_inner
    using B.ito_horizon_cut_path_energy_finite[OF H[OF b] T fin[OF b]] by auto
qed

theorem ito_vec_integral_rep_horizon_cut_exists:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and fin: "\<And>i b. b \<in> Basis \<Longrightarrow>
      AE w in M. ito_bracket.ito_path_energy M (A i) (\<lambda>s w. H i s w \<bullet> b) T w < top"
  obtains J where "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"
proof -
  have br: "\<And>i. ito_bracket M F (A i)" using drivers unfolding ito_local_driver_def by blast
  have integ: "ito_vec_integrable M F A (ito_vec_horizon_cut T H)"
    by (rule ito_vec_integrable_horizon_cut[OF br T H fin])
  show thesis using ito_vec_integral_rep_exists[OF drivers integ] that by blast
qed

corollary ito_vec_integral_rep_horizon_cut_agree:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and J: "ito_vec_integral_rep M F X A H J"
    and K: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) K"
  shows "AE w in M. \<forall>t\<in>{0..T}. J t w = K t w"
proof -
  have G: "\<And>i b. b \<in> Basis \<Longrightarrow>
      predictable_process M F 0 (\<lambda>s w. ito_vec_horizon_cut T H i s w \<bullet> b)"
  proof -
    fix i and b :: 'v assume b: "b \<in> Basis"
    interpret B: ito_bracket M F "A i" using drivers[of i] unfolding ito_local_driver_def by blast
    show "predictable_process M F 0 (\<lambda>s w. ito_vec_horizon_cut T H i s w \<bullet> b)"
      unfolding ito_vec_horizon_cut_inner by (rule B.predictable_ito_horizon_cut[OF H[OF b]])
  qed
  show ?thesis
    apply (rule ito_vec_integral_rep_compare_horizon[OF drivers J K _ _ T])
    subgoal using H by blast
    subgoal using G by blast
    subgoal by (rule AE_I2) (simp add: ito_vec_horizon_cut_def)
    done
qed

corollary ito_vec_integral_rep_horizon_cut_restrict:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)" and S: "0 \<le> S" "S \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and J: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"
    and K: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut S H) K"
  shows "AE w in M. \<forall>t\<in>{0..S}. J t w = K t w"
proof -
  have G: "\<And>U i b. b \<in> Basis \<Longrightarrow>
      predictable_process M F 0 (\<lambda>s w. ito_vec_horizon_cut U H i s w \<bullet> b)"
  proof -
    fix U i and b :: 'v assume b: "b \<in> Basis"
    interpret B: ito_bracket M F "A i" using drivers[of i] unfolding ito_local_driver_def by blast
    show "predictable_process M F 0 (\<lambda>s w. ito_vec_horizon_cut U H i s w \<bullet> b)"
      unfolding ito_vec_horizon_cut_inner by (rule B.predictable_ito_horizon_cut[OF H[OF b]])
  qed
  show ?thesis
    apply (rule ito_vec_integral_rep_compare_horizon[OF drivers J K _ _ S(1)])
    subgoal using G by blast
    subgoal using G by blast
    subgoal by (rule AE_I2) (use S(2) in \<open>auto simp: ito_vec_horizon_cut_def\<close>)
    done
qed

section \<open>The L2 form on a finite horizon\<close>

theorem ito_vec_integral_rep_integral_at:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "ito_vec_integral_rep M F X A H J"
  obtains I where
    "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jb: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    by (rule ito_vec_integral_repE[OF J]) blast
  have at: "I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    if b: "b \<in> Basis" and t: "t \<in> {0..T}" for i b t
  proof -
    interpret Hi: ito_horizon M F "X i" "A i" T
      by (intro ito_horizon.intro drivers ito_horizon_axioms.intro T)
    show ?thesis by (rule Hi.local_ito_integral_rep_integral_at[OF H[OF b] L2[OF b] I[OF b] t])
  qed
  show thesis by (rule that[OF I at Jb])
qed

theorem ito_vec_horizon_cut_integral_at:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_driver M F (X i) (A i)" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"
  obtains I where
    "\<And>i b. b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)) (I i b)"
    "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow>
      local_ito_integral_rep M F (X i) (A i) (ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)) (I i b)"
    and Jb: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    by (rule ito_vec_integral_repE[OF J]) (simp only: ito_vec_horizon_cut_inner, blast)
  have at: "I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    if b: "b \<in> Basis" and t: "t \<in> {0..T}" for i b t
  proof -
    interpret Hi: ito_horizon M F "X i" "A i" T
      by (intro ito_horizon.intro drivers ito_horizon_axioms.intro T)
    show ?thesis by (rule Hi.ito_horizon_cut_local_integral_at[OF H[OF b] L2[OF b] I[OF b] t])
  qed
  show thesis by (rule that[OF I at Jb])
qed

section \<open>Stopping commutes with the vector integral\<close>

definition ito_vec_cutoff ::
  "'a measure \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> ('i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::zero) \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "ito_vec_cutoff M a H i s w = (if (s, w) \<in> ito_stop_event M a then H i s w else 0)"

lemma ito_vec_cutoff_inner:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  shows "(\<lambda>s w. ito_vec_cutoff M a H i s w \<bullet> b) = (\<lambda>s w. ito_cutoff M a (case_prod (\<lambda>s w. H i s w \<bullet> b)) (s, w))"
  by (auto simp: fun_eq_iff ito_vec_cutoff_def ito_cutoff_def)

lemma predictable_ito_vec_cutoff:
  assumes "filtered_probability_space M F" "ito_stopping_time M F a"
    "predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
  shows "predictable_process M F 0 (\<lambda>s w. ito_vec_cutoff M a H i s w \<bullet> b)"
proof -
  interpret filtered_probability_space M F by fact
  have e: "(\<lambda>s w. ito_vec_cutoff M a H i s w \<bullet> b) =
      (\<lambda>s w. ito_cutoff M a (\<lambda>(r, v). H i r v \<bullet> b) (s, w))"
    by (auto simp: fun_eq_iff ito_vec_cutoff_def ito_cutoff_def)
  show ?thesis
    by (subst e) (rule predictable_ito_cutoff[OF assms(2,3)])
qed

theorem ito_vec_integral_rep_stop:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and a: "ito_stopping_time M F a"
  obtains V where "ito_vec_integral_rep M F X A (ito_vec_cutoff M a H) V"
    "AE w in M. \<forall>t\<ge>0. V t w = J (ito_stop a t w) w"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  have "\<forall>p. \<exists>V. snd p \<in> Basis \<longrightarrow> local_ito_integral_rep M F (X (fst p)) (A (fst p))
      (\<lambda>s w. ito_cutoff M a (case_prod (\<lambda>s w. H (fst p) s w \<bullet> snd p)) (s, w)) V"
  proof
    fix p :: "'i \<times> 'v"
    show "\<exists>V. snd p \<in> Basis \<longrightarrow> local_ito_integral_rep M F (X (fst p)) (A (fst p))
      (\<lambda>s w. ito_cutoff M a (case_prod (\<lambda>s w. H (fst p) s w \<bullet> snd p)) (s, w)) V"
    proof (cases "snd p \<in> Basis")
      case True
      interpret B: ito_bracket M F "A (fst p)"
        using drivers[of "fst p"] unfolding ito_local_driver_def by blast
      show ?thesis using B.local_ito_integral_rep_cutoff_exists[OF I[OF True, of "fst p"] a] by blast
    qed simp
  qed
  then obtain Vc where Vc: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i)
      (\<lambda>s w. ito_cutoff M a (case_prod (\<lambda>s w. H i s w \<bullet> b)) (s, w)) (Vc (i, b))"
    by (metis fst_conv snd_conv)
  have each: "AE w in M. \<forall>t\<ge>0. Vc (i, b) t w = I i b (ito_stop a t w) w" if b: "b \<in> Basis" for i b
  proof -
    interpret B: ito_bracket M F "A i"
      using drivers[of i] unfolding ito_local_driver_def by blast
    have "\<And>n::nat. AE w in M. \<forall>t\<in>{0..real n}. Vc (i, b) t w = I i b (ito_stop a t w) w"
      by (rule B.local_ito_integral_rep_cutoff[OF I[OF b] a Vc[OF b]]) simp
    then have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. Vc (i, b) t w = I i b (ito_stop a t w) w"
      by (subst AE_all_countable) blast
    then show ?thesis
    proof eventually_elim
      case (elim w)
      show ?case
      proof (intro allI impI)
        fix t :: real assume "0 \<le> t"
        obtain k :: nat where "t < real (Suc k)" using B.ito_integer_horizon_gt by blast
        then show "Vc (i, b) t w = I i b (ito_stop a t w) w"
          using elim \<open>0 \<le> t\<close> by (meson atLeastAtMost_iff less_eq_real_def)
      qed
    qed
  qed
  have all: "AE w in M. \<forall>i\<in>UNIV. \<forall>b\<in>Basis. \<forall>t\<ge>0. Vc (i, b) t w = I i b (ito_stop a t w) w"
    by (rule AE_finite_allI, simp, rule AE_finite_allI, simp, rule each)
  let ?V = "\<lambda>t w. \<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. Vc (i, b) t w) *\<^sub>R b"
  have rep: "ito_vec_integral_rep M F X A (ito_vec_cutoff M a H) ?V"
    unfolding ito_vec_integral_rep_def
    by (rule exI[of _ "\<lambda>i b. Vc (i, b)"]) (simp add: ito_vec_cutoff_inner Vc)
  show thesis
    by (rule that[OF rep]) (use all in \<open>eventually_elim, simp add: Jeq\<close>)
qed

text \<open>Exact form of @{thm [source] ito_vec_integral_rep_stop}. A process stopped at a
  stopping time stays progressive (compose with the progressive map
  @{term "\<lambda>(s, w). (ito_stop \<tau> s w, w)"}), so the stopped representative itself is a
  representative of the cut-off integrand, not only up to indistinguishability.\<close>

context filtered_probability_space
begin

lemma progressive_ito_stop:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'b::{second_countable_topology, banach}"
  assumes stop: "ito_stopping_time M F \<tau>" and Y: "progressive_process M F 0 Y"
  shows "progressive_process M F 0 (\<lambda>t w. Y (ito_stop \<tau> t w) w)"
proof -
  have S: "progressive_process M F 0 (ito_stop \<tau>)"
  proof -
    have "adapted F (ito_stop \<tau>) borel"
      unfolding adapted_def adapted_on_def using ito_stop_measurable[OF stop] by simp
    from continuous_adapted_predictable[OF this continuous_ito_stop]
    interpret predictable_process M F 0 "ito_stop \<tau>" .
    show ?thesis by (rule progressive_process_axioms)
  qed
  interpret S: progressive_process M F 0 "ito_stop \<tau>" by (rule S)
  interpret Y: progressive_process M F 0 Y by (rule Y)
  show ?thesis
  proof (unfold_locales)
    fix t :: real assume t: "0 \<le> t"
    let ?R = "restrict_space borel {0..t} \<Otimes>\<^sub>M F t"
    have f: "(\<lambda>(s, w). ito_stop \<tau> s w) \<in> ?R \<rightarrow>\<^sub>M restrict_space borel {0..t}"
      by (rule measurable_restrict_space2[OF _ S.progressive[OF t]])
        (auto simp: space_pair_measure space_restrict_space intro: order_trans[OF ito_stop_le])
    have "(\<lambda>x. (case x of (s, w) \<Rightarrow> ito_stop \<tau> s w, snd x)) \<in> ?R \<rightarrow>\<^sub>M ?R"
      by (intro measurable_Pair f measurable_snd)
    from measurable_compose[OF this Y.progressive[OF t]]
    show "(\<lambda>(s, w). Y (ito_stop \<tau> s w) w) \<in> borel_measurable ?R"
      by (simp add: case_prod_unfold)
  qed
qed

end

context ito_bracket
begin

lemma local_ito_integral_rep_AE_cong:
  assumes J: "local_ito_integral_rep M F X A H J" and K: "progressive_process M F 0 K"
    and K0: "K 0 = 0" and Kc: "AE w in M. continuous_on {0..} (\<lambda>t. K t w)"
    and eq: "AE w in M. \<forall>t\<ge>0. J t w = K t w"
  shows "local_ito_integral_rep M F X A H K"
proof -
  obtain \<tau> U B where st: "local_ito_integral_stages M F X A H \<tau> U B"
    and j: "\<And>i t. 0 \<le> t \<Longrightarrow> (\<lambda>w. J (ito_stop (\<tau> i) t w) w)
      \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
    using J unfolding local_ito_integral_rep_def by blast
  note stage = local_ito_integral_stagesD[OF st]
  have cls: "(\<lambda>w. K (ito_stop (\<tau> i) t w) w) \<in> ito_horizon.ito_integral_at M F (U i) (B i) (case_prod H) t"
    if t: "0 \<le> t" for i t
  proof -
    interpret T: ito_horizon M F "U i" "B i" t
      by (intro ito_horizon.intro[OF stage(4)] ito_horizon_axioms.intro t)
    have a: "adapted F (\<lambda>t w. K (ito_stop (\<tau> i) t w) w) borel"
      by (rule progressive_ito_stop_adapted[OF stage(1) K])
    have m: "(\<lambda>w. K (ito_stop (\<tau> i) t w) w) \<in> borel_measurable M"
      by (rule measurable_F_imp_M[OF adaptedD[OF a t]])
    have e: "AE w in M. J (ito_stop (\<tau> i) t w) w = K (ito_stop (\<tau> i) t w) w"
      using eq by eventually_elim simp
    show ?thesis by (rule T.ito_integral_at_AE_cong[OF stage(6)[OF t] _ j[OF t] m e]) (simp add: t)
  qed
  show ?thesis unfolding local_ito_integral_rep_def using K K0 Kc st cls by blast
qed

lemma local_ito_integral_rep_cutoff_exact:
  assumes J: "local_ito_integral_rep M F X A H J" and a: "ito_stopping_time M F a"
  shows "local_ito_integral_rep M F X A (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w))
    (\<lambda>t w. J (ito_stop a t w) w)"
proof -
  obtain V where V: "local_ito_integral_rep M F X A (\<lambda>s w. ito_cutoff M a (case_prod H) (s,w)) V"
    using local_ito_integral_rep_cutoff_exists[OF J a] by blast
  have "AE w in M. \<forall>n::nat. \<forall>t\<in>{0..real n}. V t w = J (ito_stop a t w) w"
    unfolding AE_all_countable by (intro allI local_ito_integral_rep_cutoff[OF J a V]) simp
  then have eq: "AE w in M. \<forall>t\<ge>0. V t w = J (ito_stop a t w) w"
  proof eventually_elim
    case (elim w)
    show ?case
    proof (intro allI impI)
      fix t :: real assume t: "0 \<le> t"
      obtain k :: nat where "t \<in> {0..real (Suc k)}" by (rule ito_integer_horizon[OF t])
      then show "V t w = J (ito_stop a t w) w" using elim by blast
    qed
  qed
  have p: "progressive_process M F 0 J" and J0: "J 0 = 0"
    and jc: "AE w in M. continuous_on {0..} (\<lambda>t. J t w)"
    using J unfolding local_ito_integral_rep_def by blast+
  show ?thesis
  proof (rule local_ito_integral_rep_AE_cong[OF V progressive_ito_stop[OF a p] _ _ eq])
    show "(\<lambda>w. J (ito_stop a 0 w) w) = 0" by (simp add: J0 fun_eq_iff)
    show "AE w in M. continuous_on {0..} (\<lambda>t. J (ito_stop a t w) w)"
      using jc by eventually_elim (rule continuous_on_ito_stop)
  qed
qed

end

theorem ito_vec_integral_rep_stop_exact:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J" and a: "ito_stopping_time M F a"
  shows "ito_vec_integral_rep M F X A (ito_vec_cutoff M a H) (\<lambda>t w. J (ito_stop a t w) w)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  show ?thesis unfolding ito_vec_integral_rep_def
  proof (intro exI[of _ "\<lambda>i b t w. I i b (ito_stop a t w) w"] conjI allI ballI)
    fix i and b :: 'v assume b: "b \<in> Basis"
    interpret B: ito_bracket M F "A i"
      using drivers[of i] unfolding ito_local_driver_def by blast
    show "local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. ito_vec_cutoff M a H i s w \<bullet> b)
      (\<lambda>t w. I i b (ito_stop a t w) w)"
      unfolding ito_vec_cutoff_inner by (rule B.local_ito_integral_rep_cutoff_exact[OF I[OF b] a])
  qed (simp add: Jeq)
qed

section \<open>Closure of local martingale witnesses\<close>

context filtered_probability_space
begin

lemma ito_raw_local_martingale_witness_zero:
  "ito_raw_local_martingale_witness M F (\<lambda>t w. 0)"
  by (rule martingale_imp_ito_raw_local_martingale_witness) (rule afp.martingale_zero)

lemma ito_raw_local_martingale_witness_scale:
  fixes c :: real
  assumes "ito_raw_local_martingale_witness M F Z"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. c * Z t w)"
proof -
  obtain \<rho> U where r: "\<And>n::nat. ito_stopping_time M F (\<rho> n)" "\<And>w. mono (\<lambda>n. \<rho> n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" "\<And>n. martingale M F 0 (U n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U n t w = Z (ito_stop (\<rho> n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF assms]) blast
  show ?thesis unfolding ito_raw_local_martingale_witness_def
  proof (rule exI[of _ \<rho>], rule exI[of _ "\<lambda>n t w. c * U n t w"], intro conjI allI)
    show "ito_stopping_time M F (\<rho> n)" for n by (rule r(1))
    show "mono (\<lambda>n. \<rho> n w)" for w by (rule r(2))
    show "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w" by (rule r(3))
    show "martingale M F 0 (\<lambda>t w. c * U n t w)" for n by (rule martingale_scale[OF r(4)])
    show "AE w in M. \<forall>t\<ge>0. c * U n t w = c * Z (ito_stop (\<rho> n) t w) w" for n
      using r(5)[of n] by eventually_elim simp
  qed
qed

end

context filtered_probability_space
begin

lemma ito_raw_local_martingale_witness_add:
  assumes Y: "ito_raw_local_martingale_witness M F Y" and Z: "ito_raw_local_martingale_witness M F Z"
    and Yc: "AE w in M. continuous_on {0..} (\<lambda>t. Y t w)"
    and Zc: "AE w in M. continuous_on {0..} (\<lambda>t. Z t w)"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. Y t w + Z t w)"
proof -
  obtain \<rho>1 U1 where r1: "\<And>n::nat. ito_stopping_time M F (\<rho>1 n)" "\<And>w. mono (\<lambda>n. \<rho>1 n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho>1 n w" "\<And>n. martingale M F 0 (U1 n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U1 n t w = Y (ito_stop (\<rho>1 n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF Y]) blast
  obtain \<rho>2 U2 where r2: "\<And>n::nat. ito_stopping_time M F (\<rho>2 n)" "\<And>w. mono (\<lambda>n. \<rho>2 n w)"
    "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho>2 n w" "\<And>n. martingale M F 0 (U2 n)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. U2 n t w = Z (ito_stop (\<rho>2 n) t w) w"
    by (rule ito_raw_local_martingale_witnessE[OF Z]) blast
  define \<rho> where "\<rho> n w = min (\<rho>1 n w) (\<rho>2 n w)" for n :: nat and w
  have stop: "ito_stopping_time M F (\<rho> n)" for n
    unfolding \<rho>_def by (rule ito_stopping_time_min[OF r1(1) r2(1)])
  have m1: "(\<lambda>w. min (\<rho> n w) (\<rho>1 n w)) = \<rho> n" for n
    by (auto simp: fun_eq_iff \<rho>_def min_def)
  have m2: "(\<lambda>w. min (\<rho> n w) (\<rho>2 n w)) = \<rho> n" for n
    by (auto simp: fun_eq_iff \<rho>_def min_def)
  have aux: "\<exists>Y'. martingale M F 0 (\<lambda>t w. Y' (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y' (ito_stop (\<rho> n) t w) w = U (ito_stop (\<rho> n) t w) w)"
    if U: "martingale M F 0 U" "AE w in M. continuous_on {0..} (\<lambda>t. U t w)"
    for U :: "real \<Rightarrow> 'a \<Rightarrow> real" and n
  proof -
    obtain Y' where "martingale M F 0 (\<lambda>t w. Y' (ito_stop (\<rho> n) t w) w)"
      "AE w in M. \<forall>t\<ge>0. Y' (ito_stop (\<rho> n) t w) w = U (ito_stop (\<rho> n) t w) w"
      by (rule martingale_ito_stop_predictable_version[OF stop[of n] U(1) U(2)]) blast
    then show ?thesis by blast
  qed
  have cont: "AE w in M. continuous_on {0..} (\<lambda>t. V t w)"
    if H: "AE w in M. \<forall>t\<ge>0. V t w = G (ito_stop \<sigma> t w) w"
      and Gc: "AE w in M. continuous_on {0..} (\<lambda>t. G t w)" for V G \<sigma>
    using H Gc by eventually_elim
      (subst continuous_on_cong[where g="\<lambda>t. G (ito_stop \<sigma> t w) w"],
        auto intro: continuous_on_ito_stop)
  have "\<forall>n. \<exists>Y'. martingale M F 0 (\<lambda>t w. Y' (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y' (ito_stop (\<rho> n) t w) w = U1 n (ito_stop (\<rho> n) t w) w)"
  proof
    fix n :: nat
    show "\<exists>Y'. martingale M F 0 (\<lambda>t w. Y' (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y' (ito_stop (\<rho> n) t w) w = U1 n (ito_stop (\<rho> n) t w) w)"
      by (rule aux[OF r1(4)[of n] cont[OF r1(5)[of n] Yc]])
  qed
  then obtain Y1 where Y1all: "\<forall>n. martingale M F 0 (\<lambda>t w. Y1 n (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y1 n (ito_stop (\<rho> n) t w) w = U1 n (ito_stop (\<rho> n) t w) w)"
    by (rule choice[THEN exE]) blast
  have Y1: "\<And>n. martingale M F 0 (\<lambda>t w. Y1 n (ito_stop (\<rho> n) t w) w)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. Y1 n (ito_stop (\<rho> n) t w) w = U1 n (ito_stop (\<rho> n) t w) w"
    using Y1all by blast+
  have "\<forall>n. \<exists>Y'. martingale M F 0 (\<lambda>t w. Y' (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y' (ito_stop (\<rho> n) t w) w = U2 n (ito_stop (\<rho> n) t w) w)"
  proof
    fix n :: nat
    show "\<exists>Y'. martingale M F 0 (\<lambda>t w. Y' (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y' (ito_stop (\<rho> n) t w) w = U2 n (ito_stop (\<rho> n) t w) w)"
      by (rule aux[OF r2(4)[of n] cont[OF r2(5)[of n] Zc]])
  qed
  then obtain Y2 where Y2all: "\<forall>n. martingale M F 0 (\<lambda>t w. Y2 n (ito_stop (\<rho> n) t w) w) \<and>
      (AE w in M. \<forall>t\<ge>0. Y2 n (ito_stop (\<rho> n) t w) w = U2 n (ito_stop (\<rho> n) t w) w)"
    by (rule choice[THEN exE]) blast
  have Y2: "\<And>n. martingale M F 0 (\<lambda>t w. Y2 n (ito_stop (\<rho> n) t w) w)"
    "\<And>n. AE w in M. \<forall>t\<ge>0. Y2 n (ito_stop (\<rho> n) t w) w = U2 n (ito_stop (\<rho> n) t w) w"
    using Y2all by blast+
  show ?thesis unfolding ito_raw_local_martingale_witness_def
  proof (rule exI[of _ \<rho>], rule exI[of _ "\<lambda>n t w. Y1 n (ito_stop (\<rho> n) t w) w + Y2 n (ito_stop (\<rho> n) t w) w"],
      intro conjI allI)
    show "ito_stopping_time M F (\<rho> n)" for n by (rule stop)
    show "mono (\<lambda>n. \<rho> n w)" for w
      unfolding \<rho>_def by (intro monoI min.mono) (auto dest: monoD[OF r1(2)[of w]] monoD[OF r2(2)[of w]])
    show "AE w in M. \<forall>t\<ge>0. \<exists>n. ennreal t < \<rho> n w"
      using r1(3) r2(3)
    proof eventually_elim
      case (elim w)
      show ?case
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        obtain n1 where n1: "ennreal t < \<rho>1 n1 w" using elim(1) t by blast
        obtain n2 where n2: "ennreal t < \<rho>2 n2 w" using elim(2) t by blast
        have "ennreal t < \<rho> (max n1 n2) w"
          unfolding \<rho>_def using r1(2)[of w] r2(2)[of w] n1 n2
          by (auto simp: mono_def intro: less_le_trans[of _ "\<rho>1 n1 w"] less_le_trans[of _ "\<rho>2 n2 w"])
        then show "\<exists>n. ennreal t < \<rho> n w" by blast
      qed
    qed
    show "martingale M F 0 (\<lambda>t w. Y1 n (ito_stop (\<rho> n) t w) w + Y2 n (ito_stop (\<rho> n) t w) w)" for n
      by (rule martingale.add[OF Y1(1) Y2(1)])
    show "AE w in M. \<forall>t\<ge>0. Y1 n (ito_stop (\<rho> n) t w) w + Y2 n (ito_stop (\<rho> n) t w) w =
        Y (ito_stop (\<rho> n) t w) w + Z (ito_stop (\<rho> n) t w) w" for n
      using Y1(2)[of n] Y2(2)[of n] r1(5)[of n] r2(5)[of n]
    proof eventually_elim
      case (elim w)
      show ?case
      proof (intro allI impI)
        fix t :: real assume t: "0 \<le> t"
        have s: "0 \<le> ito_stop (\<rho> n) t w" by simp
        have e1: "U1 n (ito_stop (\<rho> n) t w) w = Y (ito_stop (\<rho> n) t w) w"
          using elim(3)[rule_format, OF s] by (simp add: ito_stop_min m1)
        have e2: "U2 n (ito_stop (\<rho> n) t w) w = Z (ito_stop (\<rho> n) t w) w"
          using elim(4)[rule_format, OF s] by (simp add: ito_stop_min m2)
        show "Y1 n (ito_stop (\<rho> n) t w) w + Y2 n (ito_stop (\<rho> n) t w) w =
          Y (ito_stop (\<rho> n) t w) w + Z (ito_stop (\<rho> n) t w) w"
          using elim(1)[rule_format, OF t] elim(2)[rule_format, OF t] e1 e2 by simp
      qed
    qed
  qed
qed


lemma ito_raw_local_martingale_witness_sum:
  assumes S: "finite S"
    and Z: "\<And>k. k \<in> S \<Longrightarrow> ito_raw_local_martingale_witness M F (Z k)"
    and Zc: "\<And>k. k \<in> S \<Longrightarrow> AE w in M. continuous_on {0..} (\<lambda>t. Z k t w)"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. \<Sum>k\<in>S. Z k t w)"
  using S Z Zc
proof (induction S rule: finite_induct)
  case empty
  then show ?case using ito_raw_local_martingale_witness_zero by simp
next
  case (insert k S)
  have rest: "AE w in M. continuous_on {0..} (\<lambda>t. \<Sum>j\<in>S. Z j t w)"
  proof -
    have "AE w in M. \<forall>j\<in>S. continuous_on {0..} (\<lambda>t. Z j t w)"
      by (rule AE_finite_allI[OF insert.hyps(1)]) (use insert.prems in blast)
    then show ?thesis by eventually_elim (auto intro: continuous_on_sum)
  qed
  have "ito_raw_local_martingale_witness M F (\<lambda>t w. Z k t w + (\<Sum>j\<in>S. Z j t w))"
    by (rule ito_raw_local_martingale_witness_add[OF insert.prems(1)[of k] insert.IH
          insert.prems(2)[of k] rest])
      (use insert.prems in blast)+
  moreover have "(\<lambda>t w. \<Sum>j\<in>insert k S. Z j t w) = (\<lambda>t w. Z k t w + (\<Sum>j\<in>S. Z j t w))"
    by (simp add: fun_eq_iff insert.hyps)
  ultimately show ?case by simp
qed

end

section \<open>Local martingale property of vector integrals\<close>

lemma local_ito_integral_rep_raw_local_martingale_witness:
  assumes ito: "ito_bracket M F A" and J: "local_ito_integral_rep M F X A H J"
  shows "ito_raw_local_martingale_witness M F J"
proof -
  interpret B: ito_bracket M F A by (rule ito)
  obtain \<tau> :: "nat \<Rightarrow> 'a \<Rightarrow> ennreal" where t: "\<And>i. ito_stopping_time M F (\<tau> i)"
    "\<And>w. mono (\<lambda>i. \<tau> i w)" "AE w in M. \<forall>t\<ge>0. \<exists>i. ennreal t < \<tau> i w"
    "\<And>i. martingale M F 0 (\<lambda>t w. J (ito_stop (\<tau> i) t w) w)"
    by (rule B.local_ito_integral_rep_local_martingale[OF J]) blast
  show ?thesis unfolding ito_raw_local_martingale_witness_def
    by (rule exI[of _ \<tau>], rule exI[of _ "\<lambda>i t w. J (ito_stop (\<tau> i) t w) w"]) (use t in auto)
qed

theorem ito_vec_integral_rep_local_martingale:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and v :: 'v
  assumes drivers: "\<And>i. ito_local_driver M F (X i) (A i)"
    and J: "ito_vec_integral_rep M F X A H J"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w \<bullet> v)"
proof -
  obtain I where I: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
    and Jeq: "\<And>t w. J t w = (\<Sum>b\<in>Basis. (\<Sum>i\<in>UNIV. I i b t w) *\<^sub>R b)"
    by (rule ito_vec_integral_repE[OF J]) blast
  have expand: "(\<lambda>t w. J t w \<bullet> v) = (\<lambda>t w. \<Sum>p\<in>UNIV \<times> Basis. (v \<bullet> snd p) * I (fst p) (snd p) t w)"
  proof (intro ext)
    fix t w
    have "J t w \<bullet> v = (\<Sum>b\<in>Basis. (v \<bullet> b) * (\<Sum>i\<in>UNIV. I i b t w))"
      by (simp add: Jeq inner_sum_right inner_commute mult.commute)
    also have "\<dots> = (\<Sum>b\<in>Basis. \<Sum>i\<in>UNIV. (v \<bullet> b) * I i b t w)"
      by (simp add: sum_distrib_left)
    also have "\<dots> = (\<Sum>p\<in>UNIV \<times> Basis. (v \<bullet> snd p) * I (fst p) (snd p) t w)"
      by (subst sum.swap, subst sum.cartesian_product) (simp add: case_prod_unfold)
    finally show "J t w \<bullet> v = (\<Sum>p\<in>UNIV \<times> Basis. (v \<bullet> snd p) * I (fst p) (snd p) t w)" .
  qed
  have wit: "ito_raw_local_martingale_witness M F (\<lambda>t w. I i b t w)" if b: "b \<in> Basis" for i b
    by (rule local_ito_integral_rep_raw_local_martingale_witness[OF _ I[OF b]])
      (use drivers[of i] in \<open>unfold ito_local_driver_def, blast\<close>)
  have ctn: "AE w in M. continuous_on {0..} (\<lambda>t. I i b t w)" if b: "b \<in> Basis" for i b
    using I[OF b] unfolding local_ito_integral_rep_def by blast
  have fpsM: "filtered_probability_space M F"
    using drivers[of undefined] unfolding ito_local_driver_def ito_bracket_def by blast
  interpret fps: filtered_probability_space M F by (rule fpsM)
  have "ito_raw_local_martingale_witness M F
      (\<lambda>t w. \<Sum>p\<in>UNIV \<times> Basis. (v \<bullet> snd p) * I (fst p) (snd p) t w)"
  proof -
    have sc: "ito_raw_local_martingale_witness M F (\<lambda>t w. (v \<bullet> snd p) * I (fst p) (snd p) t w)"
      if p: "p \<in> UNIV \<times> (Basis :: 'v set)" for p :: "'i \<times> 'v"
      using p by (intro fps.ito_raw_local_martingale_witness_scale[OF wit]) auto
    have co: "AE w in M. continuous_on {0..} (\<lambda>t. (v \<bullet> snd p) * I (fst p) (snd p) t w)"
      if p: "p \<in> UNIV \<times> (Basis :: 'v set)" for p :: "'i \<times> 'v"
    proof -
      have "snd p \<in> Basis" using p by (simp add: mem_Times_iff)
      from ctn[OF this, of "fst p"] show ?thesis
        by eventually_elim (intro continuous_intros, assumption)
    qed
    show ?thesis
      by (rule fps.ito_raw_local_martingale_witness_sum[of "UNIV \<times> Basis"
          "\<lambda>p t w. (v \<bullet> snd p) * I (fst p) (snd p) t w", OF finite_cartesian_product sc co])
        simp_all
  qed
  then show ?thesis by (simp only: expand)
qed

corollary ito_vec_integral_rep_coordinate_local_martingale:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes "\<And>i. ito_local_driver M F (X i) (A i)" "ito_vec_integral_rep M F X A H J" "b \<in> Basis"
  shows "ito_raw_local_martingale_witness M F (\<lambda>t w. J t w \<bullet> b)"
  by (rule ito_vec_integral_rep_local_martingale[OF assms(1,2)])

context relative_multi_brownian
begin

corollary brownian_vec_integral_local_martingale:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  shows "brownian_vec_integral_rep H J \<Longrightarrow> ito_raw_local_martingale_witness M F (\<lambda>t w. J t w \<bullet> v)"
  by (rule ito_vec_integral_rep_local_martingale[OF component_local_driver])

end

section \<open>Isometry and S2 bound for vector integrals\<close>

lemma ito_vec_integral_rep_isometry_core:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and J :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes orth: "ito_orthogonal_drivers M F X A" and u: "0 \<le> u"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
    and cls: "\<And>i b. b \<in> Basis \<Longrightarrow>
      I i b u \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) u"
    and coord: "\<And>w b. b \<in> Basis \<Longrightarrow> J u w \<bullet> b = (\<Sum>i\<in>UNIV. I i b u w)"
  shows "integrable M (\<lambda>w. (norm (J u w))^2)"
    and "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
proof -
  interpret ito_orthogonal_drivers M F X A by (rule orth)
  have finUNIV: "finite (UNIV :: 'i set)" by simp
  have L2': "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
    using L2 by blast
  have cls': "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      I i c u \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> c)) u"
    using cls by blast
  have coord': "\<And>c w. c \<in> Basis \<Longrightarrow> J u w \<bullet> c = (\<Sum>i\<in>UNIV. I i c u w)"
    using coord by blast
  have r: "integrable M (\<lambda>w. (norm (J u w))^2) \<and> expectation (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
    using ito_vec_integral_at_prefix_isometry[of UNIV u "\<lambda>i c s w. H i s w \<bullet> c" "\<lambda>i c. I i c u" "J u",
          OF finUNIV u L2' cls' coord']
    by blast
  show "integrable M (\<lambda>w. (norm (J u w))^2)" using r by blast
  show "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) = (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))" using r by blast
qed


lemma ito_vec_integral_rep_S2_core:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
    and I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and G :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    and J :: "real \<Rightarrow> 'a \<Rightarrow> 'v"
  assumes orth: "ito_orthogonal_drivers M F X A" and T: "0 \<le> T"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and Iloc: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (G i b) (I i b)"
    and cls: "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
    and coord: "\<And>t w b. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
  shows "J \<in> filtered_probability_space.ito_S2v_space M F T"
    and "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
proof -
  interpret ito_orthogonal_drivers M F X A by (rule orth)
  have finUNIV: "finite (UNIV :: 'i set)" by simp
  have L2': "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> c) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    using L2 by blast
  have ad: "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow> adapted_on {0..T} F (I i c) borel"
  proof -
    fix i and c :: 'v assume c: "c \<in> Basis"
    have "progressive_process M F 0 (I i c)" using Iloc[OF c] unfolding local_ito_integral_rep_def by blast
    then interpret Pr: progressive_process M F 0 "I i c" .
    show "adapted_on {0..T} F (I i c) borel"
      unfolding adapted_on_def using Pr.adapted by (auto simp: adapted_def adapted_on_def)
  qed
  have cont: "\<And>i c. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow> AE w in M. continuous_on {0..T} (\<lambda>t. I i c t w)"
  proof -
    fix i and c :: 'v assume c: "c \<in> Basis"
    have "AE w in M. continuous_on {0..} (\<lambda>t. I i c t w)"
      using Iloc[OF c] unfolding local_ito_integral_rep_def by blast
    then show "AE w in M. continuous_on {0..T} (\<lambda>t. I i c t w)"
      by eventually_elim (auto intro: continuous_on_subset)
  qed
  have cls': "\<And>i c t. i \<in> UNIV \<Longrightarrow> c \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
      I i c t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> c)) t"
    using cls by blast
  have coord': "\<And>c t w. c \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow> J t w \<bullet> c = (\<Sum>i\<in>UNIV. I i c t w)"
    using coord by blast
  note r = ito_vec_integral_process_prefix_S2[of UNIV T "\<lambda>i c s w. H i s w \<bullet> c" I J,
      OF finUNIV T L2' ad cont cls' coord']
  show "J \<in> ito_S2v_space T" using r by blast
  show "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))" using r by blast
qed

theorem ito_vec_integral_rep_isometry:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes orth: "ito_orthogonal_drivers M F X A" and u: "0 \<le> u"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
    and J: "ito_vec_integral_rep M F X A H J"
  shows "integrable M (\<lambda>w. (norm (J u w))^2)"
    and "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
proof -
  have drivers: "\<And>i. ito_driver M F (X i) (A i)" using orth unfolding ito_orthogonal_drivers_def ito_orthogonal_drivers_axioms_def by blast
  have key: "integrable M (\<lambda>w. (norm (J u w))^2) \<and> prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
  proof (rule ito_vec_integral_rep_integral_at[OF drivers u H L2 J])
    fix I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    assume I1: "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..u} \<Longrightarrow>
        I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
      and I2: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    have c1: "\<And>i b. b \<in> Basis \<Longrightarrow>
        I i b u \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) u"
      using I1 u by simp
    show "integrable M (\<lambda>w. (norm (J u w))^2) \<and> prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
      using ito_vec_integral_rep_isometry_core[where H=H and I=I and J=J, OF orth u H L2 c1 I2[where t=u]] by blast
  qed
  show "integrable M (\<lambda>w. (norm (J u w))^2)" using key by blast
  show "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) = (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))" using key by blast
qed


theorem ito_vec_integral_rep_S2:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes orth: "ito_orthogonal_drivers M F X A" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "ito_vec_integral_rep M F X A H J"
  shows "J \<in> filtered_probability_space.ito_S2v_space M F T"
    and "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
proof -
  have drivers: "\<And>i. ito_driver M F (X i) (A i)"
    using orth unfolding ito_orthogonal_drivers_def ito_orthogonal_drivers_axioms_def by blast
  have key: "J \<in> filtered_probability_space.ito_S2v_space M F T \<and> ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
  proof (rule ito_vec_integral_rep_integral_at[OF drivers T H L2 J])
    fix I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    assume I0: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (\<lambda>s w. H i s w \<bullet> b) (I i b)"
      and I1: "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
      and I2: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    show "J \<in> filtered_probability_space.ito_S2v_space M F T \<and> ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
      using ito_vec_integral_rep_S2_core[where H=H and I=I and J=J and G="\<lambda>i b s w. H i s w \<bullet> b", OF orth T L2 I0 I1 I2] by blast
  qed
  show "J \<in> filtered_probability_space.ito_S2v_space M F T" using key by blast
  show "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))" using key by blast
qed

theorem ito_vec_horizon_cut_isometry:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes orth: "ito_orthogonal_drivers M F X A" and u: "0 \<le> u"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) u)"
    and J: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut u H) J"
  shows "integrable M (\<lambda>w. (norm (J u w))^2)"
    and "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
proof -
  have drivers: "\<And>i. ito_driver M F (X i) (A i)"
    using orth unfolding ito_orthogonal_drivers_def ito_orthogonal_drivers_axioms_def by blast
  have key: "integrable M (\<lambda>w. (norm (J u w))^2) \<and> prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
  proof (rule ito_vec_horizon_cut_integral_at[OF drivers u H L2 J])
    fix I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    assume I0: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (ito_horizon_cut u (\<lambda>s w. H i s w \<bullet> b)) (I i b)"
      and I1: "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..u} \<Longrightarrow>
        I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
      and I2: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    have c1: "\<And>i b. b \<in> Basis \<Longrightarrow>
        I i b u \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) u"
      using I1 u by simp
    show "integrable M (\<lambda>w. (norm (J u w))^2) \<and> prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
      using ito_vec_integral_rep_isometry_core[where H=H and I=I and J=J, OF orth u H L2 c1 I2[where t=u]] by blast
  qed
  show "integrable M (\<lambda>w. (norm (J u w))^2)" using key by blast
  show "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) = (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))" using key by blast
qed

theorem ito_vec_horizon_cut_S2:
  fixes X A :: "'i::finite \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" and H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes orth: "ito_orthogonal_drivers M F X A" and T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (A i) T)"
    and J: "ito_vec_integral_rep M F X A (ito_vec_horizon_cut T H) J"
  shows "J \<in> filtered_probability_space.ito_S2v_space M F T"
    and "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
proof -
  have drivers: "\<And>i. ito_driver M F (X i) (A i)"
    using orth unfolding ito_orthogonal_drivers_def ito_orthogonal_drivers_axioms_def by blast
  have key: "J \<in> filtered_probability_space.ito_S2v_space M F T \<and> ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
  proof (rule ito_vec_horizon_cut_integral_at[OF drivers T H L2 J])
    fix I :: "'i \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
    assume I0: "\<And>i b. b \<in> Basis \<Longrightarrow> local_ito_integral_rep M F (X i) (A i) (ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)) (I i b)"
      and I1: "\<And>i b t. b \<in> Basis \<Longrightarrow> t \<in> {0..T} \<Longrightarrow>
        I i b t \<in> ito_horizon.ito_integral_at M F (X i) (A i) (case_prod (\<lambda>s w. H i s w \<bullet> b)) t"
      and I2: "\<And>t w b. b \<in> Basis \<Longrightarrow> J t w \<bullet> b = (\<Sum>i\<in>UNIV. I i b t w)"
    show "J \<in> filtered_probability_space.ito_S2v_space M F T \<and> ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
      using ito_vec_integral_rep_S2_core[where H=H and I=I and J=J and G="\<lambda>i b. ito_horizon_cut T (\<lambda>s w. H i s w \<bullet> b)", OF orth T L2 I0 I1 I2] by blast
  qed
  show "J \<in> filtered_probability_space.ito_S2v_space M F T" using key by blast
  show "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (A i) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))" using key by blast
qed


context relative_multi_brownian
begin

lemma orthogonal_drivers_brownian: "ito_orthogonal_drivers M F X (\<lambda>_ t _. t)"
  by (intro ito_orthogonal_drivers.intro filtered_probability_space_axioms
      ito_orthogonal_drivers_axioms.intro component_driver cross_martingale)

theorem brownian_vec_integral_isometry:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes u: "0 \<le> u"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)"
    and J: "brownian_vec_integral_rep H J"
  shows "integrable M (\<lambda>w. (norm (J u w))^2)"
    and "prob_space.expectation M (\<lambda>w. (norm (J u w))^2) =
      (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (\<lambda>t _. t) u)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
  using ito_vec_integral_rep_isometry[OF orthogonal_drivers_brownian u H L2 J] by blast+

theorem brownian_vec_integral_S2:
  fixes H :: "'i \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes T: "0 \<le> T"
    and H: "\<And>i b. b \<in> Basis \<Longrightarrow> predictable_process M F 0 (\<lambda>s w. H i s w \<bullet> b)"
    and L2: "\<And>i b. b \<in> Basis \<Longrightarrow>
      case_prod (\<lambda>s w. H i s w \<bullet> b) \<in> ito_L2_space (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)"
    and J: "brownian_vec_integral_rep H J"
  shows "J \<in> ito_S2v_space T"
    and "ito_S2v_moment M T J \<le> 4 * (\<Sum>i\<in>UNIV. \<Sum>c\<in>Basis. integral\<^sup>L (ito_horizon.bracket_energy M F (\<lambda>t _. t) T)
        (\<lambda>z. (case_prod (\<lambda>s w. H i s w \<bullet> c) z)^2))"
  using ito_vec_integral_rep_S2[OF orthogonal_drivers_brownian T H L2 J] by blast+

end

end
