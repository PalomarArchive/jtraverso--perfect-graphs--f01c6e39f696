/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Auxiliary lemmas for Lovász's perfect graph theorems

Vertex-set level descriptions of clique number, independence number and colourability of
induced subgraphs, and Gasparian's lemma for minimally imperfect vertex sets.
-/

@[expose] public section

open SimpleGraph Finset

namespace PerfectGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Colourability of `G[S]` with `k` colours, phrased on the ambient vertex type. -/
def IsColOn (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

lemma colorable_induce_iff (S : Finset V) (k : ℕ) :
    (G.induce (S : Set V)).Colorable k ↔ IsColOn G S k := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨fun v => if h : v ∈ S then (f ⟨v, by simpa using h⟩ : ℕ) else 0, ?_, ?_⟩
    · intro v hv
      simp [hv]
    · intro u hu v hv huv
      simp only [hu, hv, dite_true]
      intro h
      exact f.valid (v := ⟨u, by simpa using hu⟩) (w := ⟨v, by simpa using hv⟩)
        (by simpa using huv) (Fin.ext h)
  · rintro ⟨c, hc, hv⟩
    exact ⟨Coloring.mk (fun v => ⟨c v, hc v (by simp)⟩) (fun {a b} hab h =>
      hv a (by simp) b (by simp) (by simpa using hab)
        (by simpa using congrArg Fin.val h))⟩

lemma IsColOn.mono {S : Finset V} {k l : ℕ} (h : IsColOn G S k) (hkl : k ≤ l) :
    IsColOn G S l := by
  obtain ⟨c, hc, hv⟩ := h
  exact ⟨c, fun v hv => (hc v hv).trans_le hkl, hv⟩

lemma card_le_cliqueNum_induce [Finite V] {S K : Finset V} (hKS : K ⊆ S)
    (hK : G.IsClique (K : Set V)) :
    K.card ≤ (G.induce (S : Set V)).cliqueNum := by
  classical
  let K' : Finset (S : Set V) := K.subtype (· ∈ (S : Set V))
  have hc : K'.card = K.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => by simpa using hKS hx)]
  have : (G.induce (S : Set V)).IsClique (K' : Set _) := by
    intro x hx y hy hxy
    simp only [K', Finset.mem_coe, Finset.mem_subtype] at hx hy
    simpa using hK hx hy (Subtype.coe_injective.ne hxy)
  rw [← hc]
  exact this.card_le_cliqueNum

lemma exists_clique_card_eq_cliqueNum_induce (S : Finset V) :
    ∃ K ⊆ S, G.IsClique (K : Set V) ∧ K.card = (G.induce (S : Set V)).cliqueNum := by
  obtain ⟨s, hs⟩ := (G.induce (S : Set V)).exists_isNClique_cliqueNum
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    have := hs.isClique hx hy (fun h => hxy (congrArg Subtype.val h))
    simpa using this
  · simp [hs.card_eq]

lemma compl_induce_eq (S : Set V) : Gᶜ.induce S = (G.induce S)ᶜ := by
  ext x y
  simp [Subtype.coe_injective.ne_iff]

lemma indepNum_induce_eq (S : Finset V) :
    (G.induce (S : Set V)).indepNum = (Gᶜ.induce (S : Set V)).cliqueNum := by
  rw [compl_induce_eq, cliqueNum_compl]

lemma card_le_indepNum_induce [Finite V] {S K : Finset V} (hKS : K ⊆ S)
    (hK : G.IsIndepSet (K : Set V)) :
    K.card ≤ (G.induce (S : Set V)).indepNum := by
  rw [indepNum_induce_eq]
  exact card_le_cliqueNum_induce Gᶜ hKS (by simpa using hK)

lemma exists_indepSet_card_eq_indepNum_induce (S : Finset V) :
    ∃ K ⊆ S, G.IsIndepSet (K : Set V) ∧ K.card = (G.induce (S : Set V)).indepNum := by
  obtain ⟨K, hKS, hK, hc⟩ := exists_clique_card_eq_cliqueNum_induce Gᶜ S
  exact ⟨K, hKS, by simpa using hK, by rw [hc, indepNum_induce_eq]⟩

lemma cliqueNum_induce_mono [Finite V] {S T : Finset V} (h : T ⊆ S) :
    (G.induce (T : Set V)).cliqueNum ≤ (G.induce (S : Set V)).cliqueNum := by
  obtain ⟨K, hKT, hK, hc⟩ := exists_clique_card_eq_cliqueNum_induce G T
  rw [← hc]
  exact card_le_cliqueNum_induce G (hKT.trans h) hK

lemma card_inter_le_one [DecidableEq V] {K A : Finset V} (hK : G.IsClique (K : Set V))
    (hA : G.IsIndepSet (A : Set V)) : (K ∩ A).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rw [Finset.mem_inter] at ha hb
  exact hA ha.2 hb.2 hab (hK ha.1 hb.1 hab)

lemma sum_indicator_eq_card {S X : Finset V} (hX : X ⊆ S) [DecidablePred (· ∈ X)] :
    ∑ u : S, (if (u : V) ∈ X then (1 : ℚ) else 0) = X.card := by
  rw [Finset.sum_coe_sort S (fun u => if u ∈ X then (1 : ℚ) else 0), Finset.sum_boole]
  congr 2
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩

/-- **Gasparian's lemma.** If `G[S]` is not `ω(G[S])`-colourable but every proper subset `T` of
`S` has `G[T]` `ω(G[T])`-colourable, then `|S| ≥ α(G[S]) ω(G[S]) + 1`. -/
theorem gasparian [Finite V] {S : Finset V}
    (hnot : ¬ IsColOn G S (G.induce (S : Set V)).cliqueNum)
    (hmin : ∀ T ⊂ S, IsColOn G T (G.induce (T : Set V)).cliqueNum) :
    (G.induce (S : Set V)).indepNum * (G.induce (S : Set V)).cliqueNum + 1 ≤ S.card := by
  classical
  set ω := (G.induce (S : Set V)).cliqueNum with hω
  set α := (G.induce (S : Set V)).indepNum with hα
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hnot ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨v0, hv0⟩ := hSne
  have hω1 : 1 ≤ ω := by
    have := card_le_cliqueNum_induce G (Finset.singleton_subset_iff.2 hv0) (by simp)
    simpa using this
  have hα1 : 1 ≤ α := by
    have := card_le_indepNum_induce G (Finset.singleton_subset_iff.2 hv0) (by simp)
    simpa using this
  -- (b): every independent set misses some maximum clique
  have hb : ∀ A ⊆ S, G.IsIndepSet (A : Set V) →
      ∃ C ⊆ S, G.IsClique (C : Set V) ∧ C.card = ω ∧ Disjoint C A := by
    intro A hAS hA
    by_cases hA0 : A = ∅
    · subst hA0
      obtain ⟨K, hKS, hK, hc⟩ := exists_clique_card_eq_cliqueNum_induce G S
      exact ⟨K, hKS, hK, hc, Finset.disjoint_empty_right _⟩
    · have hT : S \ A ⊂ S := Finset.sdiff_ssubset hAS (Finset.nonempty_iff_ne_empty.2 hA0)
      obtain ⟨c, hc, hcv⟩ := hmin _ hT
      have hge : ω ≤ (G.induce ((S \ A : Finset V) : Set V)).cliqueNum := by
        by_contra hlt
        push Not at hlt
        apply hnot
        refine ⟨fun v => if v ∈ A then ω - 1 else c v, ?_, ?_⟩
        · intro v hv
          beta_reduce
          split_ifs with h
          · omega
          · have := hc v (Finset.mem_sdiff.2 ⟨hv, h⟩)
            omega
        · intro u hu v hv huv
          beta_reduce
          split_ifs with h1 h2 h2
          · exact absurd huv (hA h1 h2 (G.ne_of_adj huv))
          · have := hc v (Finset.mem_sdiff.2 ⟨hv, h2⟩)
            omega
          · have := hc u (Finset.mem_sdiff.2 ⟨hu, h1⟩)
            omega
          · exact hcv u (Finset.mem_sdiff.2 ⟨hu, h1⟩) v (Finset.mem_sdiff.2 ⟨hv, h2⟩) huv
      obtain ⟨K, hKT, hK, hcK⟩ := exists_clique_card_eq_cliqueNum_induce G (S \ A)
      have hle := cliqueNum_induce_mono G (Finset.sdiff_subset : S \ A ⊆ S)
      exact ⟨K, hKT.trans Finset.sdiff_subset, hK, by omega,
        Finset.disjoint_of_subset_left hKT Finset.sdiff_disjoint⟩
  -- (a): colourings of `S - v` with `ω` colours
  have ha : ∀ v ∈ S, ∃ c : V → ℕ, (∀ u ∈ S.erase v, c u < ω) ∧
      ∀ u ∈ S.erase v, ∀ w ∈ S.erase v, G.Adj u w → c u ≠ c w := by
    intro v hv
    obtain ⟨c, hc, hcv⟩ := hmin _ (Finset.erase_ssubset hv)
    exact ⟨c, fun u hu => (hc u hu).trans_le
      (cliqueNum_induce_mono G (Finset.erase_subset _ _)), hcv⟩
  choose col hcol hcolv using ha
  obtain ⟨A0, hA0S, hA0, hA0c⟩ := exists_indepSet_card_eq_indepNum_induce G S
  let Aset : Option (A0 × Fin ω) → Finset V := fun j => j.elim A0
    (fun p => (S.erase p.1).filter (fun u => col p.1 (hA0S p.1.2) u = p.2))
  have hAS : ∀ j, Aset j ⊆ S := by
    rintro (_ | ⟨v, k⟩)
    · exact hA0S
    · exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hAind : ∀ j, G.IsIndepSet (Aset j : Set V) := by
    rintro (_ | ⟨v, k⟩)
    · exact hA0
    · intro u hu w hw _ huw
      simp only [Aset, Option.elim, Finset.coe_filter, Set.mem_ofPred_eq] at hu hw
      exact hcolv v (hA0S v.2) u hu.1 w hw.1 huw (hu.2.trans hw.2.symm)
  choose C hCS hC hCc hCd using fun j => hb (Aset j) (hAS j) (hAind j)
  -- (d): counting
  have hsum : ∀ K ⊆ S, G.IsClique (K : Set V) → K.card = ω →
      ∑ j, (K ∩ Aset j).card = α * ω := by
    intro K hKS hK hKc
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have h1 : ∀ v : A0, ∑ k : Fin ω, (K ∩ Aset (some (v, k))).card = (K.erase v).card := by
      intro v
      change ∑ k : Fin ω, (K ∩ (S.erase v).filter (fun u => col v (hA0S v.2) u = k)).card = _
      rw [Fin.sum_univ_eq_sum_range (fun k => (K ∩ (S.erase v).filter
        (fun u => col v (hA0S v.2) u = k)).card) ω]
      rw [Finset.card_eq_sum_card_fiberwise (f := col v (hA0S v.2)) (s := K.erase v)
        (t := Finset.range ω)]
      · apply Finset.sum_congr rfl
        intro k _
        congr 1
        ext u
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨huK, ⟨huv, -⟩, hk⟩
          exact ⟨⟨huv, huK⟩, hk⟩
        · rintro ⟨⟨huv, huK⟩, hk⟩
          exact ⟨huK, ⟨huv, hKS huK⟩, hk⟩
      · intro u hu
        exact Finset.mem_range.2 (hcol v (hA0S v.2) u (Finset.erase_subset_erase _ hKS hu))
    simp only [h1]
    have h2 : ∀ v : A0, (K.erase v).card + (if (v : V) ∈ K then 1 else 0) = ω := by
      intro v
      split_ifs with h
      · rw [Finset.card_erase_add_one h, hKc]
      · rw [Finset.erase_eq_of_notMem h, hKc, add_zero]
    have h3 : (K ∩ Aset none).card = ∑ v : A0, (if (v : V) ∈ K then 1 else 0) := by
      rw [Finset.sum_coe_sort A0 (fun v => if v ∈ K then 1 else 0), Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.inter_comm]
      simp [Aset]
    rw [h3, add_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun v _ => h2 v),
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, hA0c, smul_eq_mul]
  have hcardι : Fintype.card (Option (A0 × Fin ω)) = α * ω + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hA0c]
  have hone : ∀ j i, i ≠ j → (C j ∩ Aset i).card = 1 := by
    intro j i hij
    have hs := hsum (C j) (hCS j) (hC j) (hCc j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.disjoint_iff_inter_eq_empty.1 (hCd j), Finset.card_empty, zero_add] at hs
    by_contra hne
    have hlt : ∑ x ∈ Finset.univ.erase j, (C j ∩ Aset x).card <
        ∑ x ∈ Finset.univ.erase j, 1 := by
      apply Finset.sum_lt_sum
      · intro x _
        exact card_inter_le_one G (hC j) (hAind x)
      · refine ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩, ?_⟩
        have := card_inter_le_one G (hC j) (hAind i)
        omega
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hcardι, smul_eq_mul, mul_one] at hlt
    omega
  -- (e): linear algebra
  let M : Matrix (Option (A0 × Fin ω)) S ℚ := Matrix.of fun i u => if (u : V) ∈ Aset i then 1 else 0
  let N : Matrix S (Option (A0 × Fin ω)) ℚ := Matrix.of fun u j => if (u : V) ∈ C j then 1 else 0
  let J : Matrix (Option (A0 × Fin ω)) (Option (A0 × Fin ω)) ℚ := Matrix.of fun _ _ => 1
  have hMN : M * N = J - 1 := by
    ext i j
    simp only [Matrix.mul_apply, M, N, J, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ← ite_and]
    have : ∀ u : S, ((u : V) ∈ C j ∧ (u : V) ∈ Aset i) ↔ (u : V) ∈ Aset i ∩ C j := by
      intro u
      rw [Finset.mem_inter, and_comm]
    simp only [this]
    rw [sum_indicator_eq_card (Finset.inter_subset_left.trans (hAS i))]
    split_ifs with h
    · subst h
      rw [Finset.inter_comm, Finset.disjoint_iff_inter_eq_empty.1 (hCd i)]
      simp
    · rw [Finset.inter_comm, hone j i h]
      simp
  set m : ℚ := (Fintype.card (Option (A0 × Fin ω)) : ℚ) with hm
  have hJJ : J * J = m • J := by
    ext i j
    simp [J, Matrix.mul_apply, hm]
  have hm1 : m - 1 ≠ 0 := by
    rw [hm, hcardι]
    have : (1 : ℚ) ≤ α * ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    push_cast
    intro h
    nlinarith
  have hinv : (J - 1) * ((m - 1)⁻¹ • J - 1) = 1 := by
    have hc : (m - 1)⁻¹ * m = 1 + (m - 1)⁻¹ := by
      field_simp
      ring
    rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, hJJ, smul_smul, hc, add_smul, one_smul,
      mul_one, one_mul, one_mul]
    abel
  have hrank : Fintype.card (Option (A0 × Fin ω)) ≤ Fintype.card S := by
    calc Fintype.card (Option (A0 × Fin ω))
        = (1 : Matrix (Option (A0 × Fin ω)) (Option (A0 × Fin ω)) ℚ).rank :=
          (Matrix.rank_one).symm
      _ = (M * N * ((m - 1)⁻¹ • J - 1)).rank := by rw [hMN, hinv]
      _ ≤ (M * N).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card S := Matrix.rank_le_card_width _
  rw [hcardι, Fintype.card_coe] at hrank
  exact hrank

lemma chromaticNumber_eq_iff_isColOn (S : Finset V) :
    (G.induce (S : Set V)).chromaticNumber = (G.induce (S : Set V)).cliqueNum ↔
      IsColOn G S (G.induce (S : Set V)).cliqueNum := by
  rw [← colorable_induce_iff, ← chromaticNumber_le_iff_colorable]
  exact ⟨fun h => h.le, fun h => le_antisymm h cliqueNum_le_chromaticNumber⟩

lemma card_le_of_isColOn [Finite V] {S : Finset V} {k : ℕ} (h : IsColOn G S k) :
    S.card ≤ (G.induce (S : Set V)).indepNum * k := by
  classical
  obtain ⟨c, hc, hcv⟩ := h
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.range k)
    (fun v hv => Finset.mem_range.2 (hc v hv))]
  calc ∑ i ∈ Finset.range k, (S.filter (fun v => c v = i)).card
      ≤ ∑ _i ∈ Finset.range k, (G.induce (S : Set V)).indepNum := by
        apply Finset.sum_le_sum
        intro i _
        apply card_le_indepNum_induce G (Finset.filter_subset _ _)
        intro u hu w hw _ huw
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hw
        exact hcv u hu.1 w hw.1 huw (hu.2.trans hw.2.symm)
    _ = (G.induce (S : Set V)).indepNum * k := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

end PerfectGraph
