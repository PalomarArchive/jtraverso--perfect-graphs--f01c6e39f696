/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import PerfectLib.Perfect

/-!
# Proofs of the statements in `Challenge.lean`

The theorems are proved in `PerfectLib/` (namespace `PerfectGraph`). `Gasparian.lean` restates
perfection as `ω(G[S])`-colourability of every induced subgraph, bounds `|S| ≤ α(G[S]) k` for a
`k`-colourable `G[S]`, and proves Gasparian's lemma: a minimally imperfect `G[S]` has
`|S| ≥ αω + 1`, via `αω + 1` independent sets and `ω`-cliques whose incidence matrices satisfy
`M N = J − I`, inverted explicitly by `(1/(m−1)) J − I`. The α·ω characterization follows by strong
induction on `S`, and the complement theorem from `α(Gᶜ[S]) = ω(G[S])` and `ω(Gᶜ[S]) = α(G[S])`.
The definition below is the same as `PerfectGraph.IsPerfect` in the library.
-/

@[expose] public section

open SimpleGraph

namespace PerfectGraphTheorem

variable {V : Type*}

/-- `G` is perfect: every induced subgraph has chromatic number equal to its clique number. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (G.induce S).chromaticNumber = (G.induce S).cliqueNum

/-- **Lovász (1972).** A finite graph is perfect if and only if `|S| ≤ α(G[S]) ω(G[S])` for every
vertex set `S`. -/
theorem isPerfect_iff_card_le [Finite V] (G : SimpleGraph V) :
    IsPerfect G ↔ ∀ S : Finset V,
      S.card ≤ (G.induce (S : Set V)).indepNum * (G.induce (S : Set V)).cliqueNum :=
  PerfectGraph.isPerfect_iff_card_le G

/-- **The perfect graph theorem (Lovász 1972).** A finite graph is perfect if and only if its
complement is perfect. -/
theorem isPerfect_compl_iff [Finite V] (G : SimpleGraph V) : IsPerfect Gᶜ ↔ IsPerfect G :=
  PerfectGraph.isPerfect_compl_iff G

end PerfectGraphTheorem
