# MD.7 weighted two-sum cross-qvar refinement and BV drift error

Design record for the two accepted proof units landed in
`thys/Ito_Multi_Formula.thy` on top of commit `0cc1792`. Both units were
proved and replayed in a resident I/R REPL by the MD.7 workers and then
checked once as source by `ic2 check`; this note records the interface and the
intended consumers, not a plan-status claim.

## Landing

Theory level in `thys/Ito_Multi_Formula.thy`, between the distinct-driver
weighted bridge (`ito_integral_weighted_cross_qvar_distinct_AE_refine`, qed at
L1468) and the finite-formula subsection (L1819):

- L1470–L1726: the 257-line two-sum batch
  (`/tmp/md7_sum_weighted_cross_ACCEPTED.thy`, 14095 bytes).
- L1728–L1817: the 90-line deterministic BV error lemma
  (`/tmp/md7_weighted_bv_01_lemma.thy` without the deployment comment, with
  the public `lemma` keyword).

No import, `ROOT`, locale or other theory changes. The helpers are deliberately
theory level, not locale-private, so later MD.3/MD.7 consumers and the
`ito_orthogonal_drivers` instance interpretation can both see them.

## A. Generic uniform-limit helpers

`uniform_limit_subseq` transports a uniform limit along a strictly monotone
subsequence (`eventually_subseq`). `uniform_limit_finite_sum` lifts finitely
many uniform limits to their pointwise finite sum (`uniform_limit_add` over
`finite_induct`). Both are independent of any integral or locale structure and
are reusable for later finite-index refinements.

## B. `ito_integral_sum_weighted_cross_qvar_AE_refine`

Stated as `lemma (in ito_orthogonal_drivers)`, so the fact is
`ito_orthogonal_drivers.ito_integral_sum_weighted_cross_qvar_AE_refine` with
the locale predicate as its first premise. For a finite index set `S`, a
strictly monotone `r`, per-index predictable `H i`, `L i`, bracket-energy
membership, per-index `ito_integral_at` representations `J i`, `K i`,
path-continuity of `J i`, `K i`, `G`, and `0 <= T`, it produces `q` with

- `strict_mono q`, and
- almost surely, diagonal-path integrability
  `set_integrable (bracket_kernel M (A i) T w) {0<..t} (G * H i * L i)` for all
  `i ∈ S`, `t ∈ {0..T}`, together with
  `uniform_limit {0..T} (sum_i J i, sum_i K i cross-qvar along r ∘ q)`
  against `sum_i (LINT s:{0<..t}|bracket_kernel M (A i) T w. G * H i * L i)`.

Each pair `(i, j)` of `S × S` keeps its own clock and bracket `A i`, `A j` and
its own coefficients: the diagonal `(i, i)` goes through the landed
`I.ito_integral_weighted_cross_qvar_AE_refine` in `ito_horizon M F (X i) (A i) T`,
the off-diagonal `(i, j)` through
`ito_integral_weighted_cross_qvar_distinct_AE_refine`. The pairs are combined
by `finite_subseq_refine` over the finite `S × S` (with `AE_finite_allI`), so
the single `q` is a common refinement of the per-pair subsequences supplied by
the bridges; it is not a new diagonal extraction. Empty `S` is handled by the
`S = {}` case with `q = id` and needs no integrability work. The pair facts are
rewritten to the `(i, j)` form by the explicit `limfun`/`cross` equations
before `sum.delta` collapses the double sum; inlining that equation regresses
because `simp` cannot rewrite `fst (i, j)` under the `LINT` inside the
`uniform_limit` lambda.

This is an existence statement about a subsequence and an a.s. refinement. It
makes no pathwise quadratic-variation limit claim, no convergence-rate claim,
and no statement about the qvar of the summed coefficient beyond the displayed
`uniform_limit`.

## C. `ito_weighted_cross_qvar_finite_variation_error`

Theory-level, with the path variable `w` implicitly fixed by the statement.
Given `0 <= T`, continuity on `{0..T}` of the four paths `U, W, V, Z` and `G`,
and bounded variation of `V` and `Z`, the full sequence

```
lambda n t. ito_weighted_cross_qvar (a + V + U) (b + Z + W) T G n t w
          - ito_weighted_cross_qvar U W T G n t w
```

converges uniformly on `{0..T}` to `0`. The proof obtains BV of `V ± Z` from
`ito_bounded_variation_lincomb` at `1`/`-1`, applies
`capped_dyadic_weighted_qvar_finite_variation_error` to the two polarized paths
against `U ± W` with the same `T`, `G` and capped endpoints, divides the
difference by `4` and regroups with the unconditional capped-qvar equalities.
The conclusion is a full-sequence error limit, not a subsequence statement, and
it assumes no bound on either qvar; the constant drift `a`, `b` is absorbed
pathwise. The regrouping step needs `simp only: ito_weighted_cross_qvar_def e1
e2` followed by `simp add: diff_divide_distrib ac_simps`; `algebra` hangs on
the residual `/4`.

This lemma registers the deterministic BV drift/diffusion seam that the later
MD.7 assembly and the basis-covariance step consume. It does not assert
existence of the qvar limit itself, nor any fixed point or uniqueness.

## Verification

- `ic2 check thys/Ito_Picard_Vector.thy --command-timeout 10` on `ito_md7`
  (Isabelle2025-2, `Brownian_Motion` parent, threads=2): `ok 3722ms` for the
  MD.5 unit-1 commit `0cc1792`; diagnostics 0, no `sorry`/`oops`.
- `ic2 check thys/Ito_Multi_Formula.thy --command-timeout 10`: `ok 13880ms`;
  `query diagnostics` 0, `query sorry` 0.
- Contextual `thm` probes after the inserted blocks returned exactly the two
  helper statements, the refinement theorem (with the `ito_orthogonal_drivers`
  premise) and the BV error statement above.
- Guard `/tmp/ito-md7-guard.log` stayed at 5.9–6.6 GiB Windows-available; no
  server restart, no new heap, no Sledgehammer, no Isabelle2026 build.

## Consumer anchors (as of this commit)

- `md_ito_formula_finite` starts at L1842 inside `context ito_horizon`
  (L1831–L2310); its proof closes at L2308.
- Existing finite-subsequence construction in that proof: L2021.
- Existing Taylor-remainder uniform limit in that proof: L2180.
- Basis expansion facts available earlier: `md_capped_qvar_Basis` L349,
  `md_capped_first_order_Basis` L355, `md_capped_second_order_Basis` L364.

The next Taylor/Basis-covariance batch should land inside that proof, not in
this block, and should consume the two seams through their displayed
statements. The Isabelle2026 integration build remains pending beyond
`fdc6ce0`.
