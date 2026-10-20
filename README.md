# Lovász's perfect graph theorems in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A finite simple graph `G` is *perfect* (`PerfectGraphTheorem.IsPerfect`) if every induced subgraph
`G[S]` has chromatic number equal to its clique number (Mathlib's `chromaticNumber` and
`cliqueNum`). All statements are in the namespace `PerfectGraphTheorem`:

1. `isPerfect_iff_card_le`, **Lovász (1972), the α·ω characterization.** `G` is perfect if and only
   if every vertex set `S` satisfies `|S| ≤ α(G[S]) · ω(G[S])` (with Mathlib's `indepNum` and
   `cliqueNum`).
2. `isPerfect_compl_iff`, **the perfect graph theorem (Lovász 1972), conjectured by Berge.** `G` is
   perfect if and only if its complement is perfect.

The definition `IsPerfect` is stated in `Challenge.lean`; `comparator.json` selects only the
theorems, and the definition enters the check only as part of the theorem statements that use it.
Mathlib has chromatic, clique and independence numbers but no perfect graphs.

## Files

- [`Challenge.lean`](Challenge.lean): the definition and the audited statements. It imports only
  Mathlib.
- [`Solution.lean`](Solution.lean) and [`PerfectLib/`](PerfectLib): the proofs.
- [`comparator.json`](comparator.json): the theorems that are compared.
- [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md): verbatim copies of the Mathlib definitions
  used.
- [`formalization.yaml`](formalization.yaml): provenance, sources and process.

## How the proofs go

The proof is Gasparian's linear-algebra proof of Lovász's characterization (`PerfectLib/Gasparian.lean`).

* **Easy direction.** If `G[S]` is `ω(G[S])`-colourable, its colour classes are independent, so
  `|S| ≤ α(G[S]) · ω(G[S])`.
* **Gasparian's lemma.** Let `G[S]` be minimally imperfect (not `ω`-colourable, every proper
  induced subgraph perfect), with `α = α(G[S])` and `ω = ω(G[S])`. A maximum independent set and
  `ω`-colourings of `G[S] − v` for each of its vertices give `αω + 1` independent sets; each has a
  disjoint `ω`-clique. Their incidence matrices `M, N` satisfy `M Nᵀ = J − I`, which is invertible
  (explicit inverse `(1/(m−1)) J − I`), so `αω + 1 ≤ |S|`.
* **Characterization.** By strong induction on `S`, the inequality `|S| ≤ αω` for every `S` rules
  out minimally imperfect induced subgraphs.
* **Complement.** `α(Gᶜ[S]) = ω(G[S])` and `ω(Gᶜ[S]) = α(G[S])`, so the characterization is
  symmetric under complementation.

## Sources

* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972)
  253–267, doi:10.1016/0012-365X(72)90006-4.
* L. Lovász, *A characterization of perfect graphs*, J. Combin. Theory Ser. B 13 (1972) 95–98,
  doi:10.1016/0095-8956(72)90045-7.
* G. S. Gasparian, *Minimal imperfect graphs: a simple approach*, Combinatorica 16 (1996)
  209–212, doi:10.1007/BF01844846.

## Authorship and use of AI

The author chose the results. The statements and proof plan were written with Claude in Claude
Code (both equivalences were first checked by brute force on all 1,252 graphs with at most seven
vertices). Harmonic's Aristotle produced the proofs, which were audited and rebuilt locally. Lean
checks everything mechanically. See `formalization.yaml`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```bash
lake exe cache get
lake build
```
