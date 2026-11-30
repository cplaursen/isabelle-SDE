# Sol proof statistics

Coverage starts at step 15, alongside `LUNA_STATS.md`. Steps 01–14 were run under a different workflow; they are outside this series. Sol normally receives only Luna's remaining goals, so raw closure rates and proof lengths are not a head-to-head comparison.

Use the same declaration and proof-line counting rules as `LUNA_STATS.md`. At each Sol handoff record public targets received, closed and still open by name. Identify any newly added targets and helpers separately. List `name:lines` for each Sol-finished checked proof; flag inherited partials (the length is of the final proof, not necessarily all Sol-authored lines). Never count a proof as Sol-finished merely because Sol verified or committed it. If Sol did earlier work before Luna on step 15, identify that separately rather than treating it as a Luna escalation. Use `skipped` when no Sol pass was needed, `n/a` for unknown data, and `—` for a known empty list.

For summaries report Sol's public closures / targets received, unresolved public targets, helper counts and mean length (total measured lines / measured proofs). Exclude skipped steps from Sol's attempted-step and proof-length denominators. Include the row(s) with the corresponding verified milestone; if blocked preserve the handoff counts without claiming verification of the step.

| Step / pass | Public targets received | Public closed by Sol | Public still open | Helpers closed / open | Sol proof lengths (name:lines) | Verification and attribution |
|---|---|---|---|---|---|---|
| 15 / Luna escalation | `brownian_geometric_strong_solution_on`, `brownian_geometric_strong_solution` | `brownian_geometric_strong_solution_on` | — | — / — | `brownian_geometric_strong_solution_on`:71 | Finite-horizon inherited partial; pre-Luna scaffold attribution n/a. Preserved Luna's adaptedness, continuity and formula side-condition proofs. Sol fixed witness instantiation and supplied explicit locale premises for the cutoff comparison. The inherited all-time proof (`brownian_geometric_strong_solution`, 3 lines) checked unchanged once the finite-horizon proof closed; not counted as Sol-finished. No new public targets or helpers. Terminal Isabelle2025-2 `ok`; separate Isabelle2026 build passed. |

Through step 15: 1/2 public targets closed by Sol, 1 inherited proof verified unchanged, 0 unresolved, 0 helpers closed or open. Mean Sol-finished proof length: 71 lines / 1 proof = 71 lines.
