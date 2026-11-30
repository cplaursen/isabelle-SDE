# Luna proof statistics

Coverage starts at step 15, the first Luna pass. No completed Luna sample at initialization. This is a descriptive log, not a comparison against Sol running the same problems.

Record one row per step at the Luna handoff (or verified commit if no handoff). In the public-target columns list names, using `—` for none; count one named theorem or lemma declaration once, not each conclusion. Use the Astra design as the target list; explain renamed or consolidated targets. Record helpers separately. Distinguish proofs finished by Luna from inherited complete proofs; flag inherited partials that Luna finished. A proof counts as closed only if checked in its theory context. On handoff distinguish **sent to Sol** from **later closed by Sol**. Do not infer authorship from the final commit alone.

For each Luna-finished declaration list `name:lines`: nonblank proof-body source lines from the opening proof command (`by`, `using`, `unfolding`, `proof`, etc.) through closure, including `qed`, excluding standalone comments and statement-only lines. A one-line `by` proof counts as 1 even when inline. Measure at Luna handoff; don't substitute Sol's later proof length. Overall mean length = total measured lines / number of measured proofs, not the mean of step means. Report public-target closure and handoff counts separately from helper counts. Record unavailable data as `n/a`, not zero.

| Step | Public closed by Luna | Public sent to Sol | Helpers closed / sent | Luna proof lengths (name:lines) | Verification, attribution, Sol outcome |
|---|---|---|---|---|---|
