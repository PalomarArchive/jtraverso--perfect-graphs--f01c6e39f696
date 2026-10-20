/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Lovász's perfect graph theorems

A finite simple graph `G` is *perfect* (`PerfectGraphTheorem.IsPerfect`) if every induced subgraph
`G[S]` has chromatic number equal to its clique number.

* `PerfectGraphTheorem.isPerfect_iff_card_le`: **Lovász (1972), the α·ω characterization.** `G` is
  perfect if and only if every vertex set `S` satisfies `|S| ≤ α(G[S]) · ω(G[S])`.
* `PerfectGraphTheorem.isPerfect_compl_iff`: **the (weak) perfect graph theorem (Lovász 1972).** `G` is
  perfect if and only if its complement is perfect.

The Mathlib definitions used in these statements are reproduced verbatim, with file and line at the
pinned Mathlib revision, in `MATHLIB_DEFINITIONS.md` at the root of this repository.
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
      S.card ≤ (G.induce (S : Set V)).indepNum * (G.induce (S : Set V)).cliqueNum := by
  sorry

/-- **The perfect graph theorem (Lovász 1972).** A finite graph is perfect if and only if its
complement is perfect. -/
theorem isPerfect_compl_iff [Finite V] (G : SimpleGraph V) : IsPerfect Gᶜ ↔ IsPerfect G := by
  sorry

end PerfectGraphTheorem
