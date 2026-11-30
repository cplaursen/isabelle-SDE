# Sol proof statistics

Coverage starts at step 15, alongside `LUNA_STATS.md`. No completed sample recorded yet. Steps 01–14 were run under a different workflow; they are outside this series. Sol normally receives only Luna's remaining goals, so raw closure rates and proof lengths are not a head-to-head comparison.

Use the same declaration and proof-line counting rules as `LUNA_STATS.md`. At each Sol handoff record public targets received, closed and still open by name. Identify any newly added targets and helpers separately. List `name:lines` for each Sol-finished checked proof; flag inherited partials (the length is of the final proof, not necessarily all Sol-authored lines). Never count a proof as Sol-finished merely because Sol verified or committed it. If Sol did earlier work before Luna on step 15, identify that separately rather than treating it as a Luna escalation. Use `skipped` when no Sol pass was needed, `n/a` for unknown data, and `—` for a known empty list.

For summaries report Sol's public closures / targets received, unresolved public targets, helper counts and mean length (total measured lines / measured proofs). Exclude skipped steps from Sol's attempted-step and proof-length denominators. Include the row(s) with the corresponding verified milestone; if blocked preserve the handoff counts without claiming verification of the step.

| Step / pass | Public targets received | Public closed by Sol | Public still open | Helpers closed / open | Sol proof lengths (name:lines) | Verification and attribution |
|---|---|---|---|---|---|---|
