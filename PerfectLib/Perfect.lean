/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import PerfectLib.Gasparian

/-!
# Lovász's perfect graph theorems

A finite simple graph `G` is *perfect* (`PerfectGraph.IsPerfect`) if every induced subgraph
`G[S]` has chromatic number equal to its clique number.

* `PerfectGraph.isPerfect_iff_card_le`: **Lovász (1972), the α·ω characterization.** `G` is
  perfect if and only if every vertex set `S` satisfies `|S| ≤ α(G[S]) · ω(G[S])`.
* `PerfectGraph.isPerfect_compl_iff`: **the (weak) perfect graph theorem (Lovász 1972).** `G` is
  perfect if and only if its complement is perfect.
-/

@[expose] public section

open SimpleGraph

namespace PerfectGraph

variable {V : Type*}

/-- `G` is perfect: every induced subgraph has chromatic number equal to its clique number. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (G.induce S).chromaticNumber = (G.induce S).cliqueNum

/-- **Lovász (1972).** A finite graph is perfect if and only if `|S| ≤ α(G[S]) ω(G[S])` for every
vertex set `S`. -/
theorem isPerfect_iff_card_le [Finite V] (G : SimpleGraph V) :
    IsPerfect G ↔ ∀ S : Finset V,
      S.card ≤ (G.induce (S : Set V)).indepNum * (G.induce (S : Set V)).cliqueNum := by
  classical
  have hP : IsPerfect G ↔ ∀ S : Finset V, IsColOn G S (G.induce (S : Set V)).cliqueNum := by
    constructor
    · intro h S
      exact (chromaticNumber_eq_iff_isColOn G S).1 (h S)
    · intro h S
      obtain ⟨F, rfl⟩ := S.toFinite.exists_finset_coe
      exact (chromaticNumber_eq_iff_isColOn G F).2 (h F)
  rw [hP]
  constructor
  · intro h S
    exact card_le_of_isColOn G (h S)
  · intro h S
    induction S using Finset.strongInduction with
    | H S ih =>
      by_contra hn
      have h1 := gasparian G hn ih
      have h2 := h S
      omega

/-- **The perfect graph theorem (Lovász 1972).** A finite graph is perfect if and only if its
complement is perfect. -/
theorem isPerfect_compl_iff [Finite V] (G : SimpleGraph V) : IsPerfect Gᶜ ↔ IsPerfect G := by
  rw [isPerfect_iff_card_le, isPerfect_iff_card_le]
  refine forall_congr' fun S => ?_
  rw [compl_induce_eq, indepNum_compl, cliqueNum_compl, mul_comm]

end PerfectGraph
