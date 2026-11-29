# Vendored continuous-time martingale results

Source: [dtraytel/relative_arbitrage](https://github.com/dtraytel/relative_arbitrage),
revision `bf6f5177b4e40a6f469dc16e5aba9ad78d67bfad`. These are the six theories
in the local import closure of `Doob_Inequality`, plus `Optional_Sampling`
for dominated stopping and `Vitali_Convergence` and `Conditional_UI` for
capped L¹ optional sampling. No upstream session is needed.

To extract the originals into the current directory from an upstream clone
(at `$UPSTREAM`), run:

```sh
git -C "$UPSTREAM" archive bf6f5177b4e40a6f469dc16e5aba9ad78d67bfad \
  Continuous_Time_Martingales/Power_Inequalities.thy \
  Continuous_Time_Martingales/Quadratic_Variation.thy \
  Continuous_Time_Martingales/Sampled_Martingale.thy \
  Continuous_Time_Martingales/Sampled_Quadratic_Variation.thy \
  Continuous_Time_Martingales/Time_Discretisation.thy \
  Continuous_Time_Martingales/Doob_Inequality.thy \
  Continuous_Time_Martingales/Optional_Sampling.thy \
  Continuous_Time_Martingales/Vitali_Convergence.thy \
  Continuous_Time_Martingales/Conditional_UI.thy |
  tar -xf - --strip-components=1
```

Local document adaptations: three `@{theory ...}` references use the
`Ito_Integral` session namespace. The `Williams` citation is written out
using the bibliographic entry in upstream `Continuous_Time_Martingales/document/root.bib`.
The `KaratzasShreve` citation in `Optional_Sampling` is rendered as Karatzas
and Shreve.

`Vitali_Convergence` specializes a simplifier rewrite for the triangle
estimate to avoid a command timeout. `Conditional_UI` imports the local
`Vitali_Convergence` and AFP `Martingales.Conditional_Expectation_Banach`
instead of the upstream `Increment_Moments` dependency. Its one use of
`expectation_cond_exp` is replaced by `cond_exp_set_integral` on `space M`
and `set_integral_space`. The finite-range averaging argument in
`Ito_Localization` follows the pinned `Stopping_Time_Sampling` proof model,
using HOL `filtration.pre_sigma` directly; `Stopping_Time_Sampling` itself
is not imported.
