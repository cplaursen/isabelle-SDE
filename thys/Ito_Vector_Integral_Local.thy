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

end
