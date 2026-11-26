theory Ito_Elementary
  imports Ito_Driver
begin

section \<open>Elementary predictable integrals\<close>

text \<open>The raw finite sum below explicitly takes its driver X. It uses a
  finite list of interval/coefficient triples (a,b,xi), and clips the driver
  increments at the evaluation time t. It does not assert that the intervals
  form a partition, that t is nonnegative, or that coefficients are predictable
  or integrable. Those validity predicates and representation-independence
  proofs remain to be implemented. No completed integral is defined here.\<close>

definition ito_elementary_sum ::
  "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow>
   (real \<times> real \<times> ('a \<Rightarrow> real)) list \<Rightarrow>
   real \<Rightarrow> 'a \<Rightarrow> real"
where
  "ito_elementary_sum X steps t w =
    sum_list (map (\<lambda>(a,b,xi). xi w * (X (min t b) w - X (min t a) w)) steps)"

lemma ito_elementary_sum_empty [simp]:
  "ito_elementary_sum X [] t w = 0"
  by (simp add: ito_elementary_sum_def)

end
