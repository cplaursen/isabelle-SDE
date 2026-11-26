theory Ito_Brownian
  imports Ito_Driver "Brownian_Motion.Brownian_Motion"
begin

section \<open>Brownian drivers as an instance\<close>

text \<open>Skeleton: bridge the existing Brownian locale to the generic driver
  interface, with bracket equal to time. Require independence of future
  increments from the chosen past sigma-algebra. Prove this for the raw
  natural filtration and instantiate the interface with brownian_process.
  Adaptedness to an arbitrary filtration is not enough. Generic integral
  theories must not import this adapter.\<close>

end
