/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Supplement
import BrualdiLean.InterchangeV5.ClassIsos
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Remarks in Sections 1, 2.1 and 2.2 of the paper

The bipartite obstruction to Hamilton-connectedness, the small interchange graphs,
Brualdi's first question conditional on Corollary 1.2, elementary Cartesian-product
facts, complete transposition graphs and hypercubes, and the remaining symmetries
and invariant-free assertion for permutation-matrix classes.

Matrix maps and the sign coloring are reused from `ClassIsos` and `ColemanDefs`.
Only the two connectivity applications use the cited Ryser theorem.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

namespace Rem

lemma bipartite_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsBipartite H) : IsBipartite G := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun v => c (e v), fun u v huv => hc _ _ (e.map_rel_iff.mpr huv)⟩

lemma singleton_path {V : Type} [DecidableEq V] [Subsingleton V]
    (G : SimpleGraph V) (v : V) : HasHamPath G v v := by
  refine ⟨.nil, ?_⟩
  intro w
  simp [Subsingleton.elim w v]

lemma hamiltonian_color_parity {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {col : V → Bool} (hc : IsProper2Coloring G col)
    {u v : V} (hp : HasHamPath G u v) :
    Even (Fintype.card V - 1) ↔ col u = col v := by
  obtain ⟨p, hp⟩ := hp
  let c : G.Coloring Bool := SimpleGraph.Coloring.mk col (fun h => hc _ _ h)
  have h := c.even_length_iff_congr p
  rw [hp.length_eq] at h
  exact h.trans Bool.eq_iff_iff.symm

lemma two_vertices_cover {V : Type} [Fintype V]
    (hcard : Fintype.card V = 2) {x y : V} (hxy : x ≠ y) (z : V) :
    z = x ∨ z = y := by
  classical
  have hu : ({x, y} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hxy, hcard])
  have hz : z ∈ ({x, y} : Finset V) := hu.symm ▸ Finset.mem_univ z
  simpa using hz

lemma adj_iff_ne_of_two_edge {V : Type} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 2) (he : ∃ u v, G.Adj u v)
    (x y : V) : G.Adj x y ↔ x ≠ y := by
  refine ⟨G.ne_of_adj, ?_⟩
  intro hxy
  obtain ⟨u, v, huv⟩ := he
  rcases two_vertices_cover hcard hxy u with rfl | rfl <;>
    rcases two_vertices_cover hcard hxy v with rfl | rfl
  · exact (G.irrefl huv).elim
  · exact huv
  · exact huv.symm
  · exact (G.irrefl huv).elim

noncomputable def complete_iso {V : Type} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (hcard : Fintype.card V = n)
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y) : G ≃g (⊤ : SimpleGraph (Fin n)) where
  toEquiv := Fintype.equivFinOfCardEq hcard
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.top_adj, hadj]
    exact not_congr (Fintype.equivFinOfCardEq hcard).injective.eq_iff

lemma isSwap_conjugate {α : Type} [DecidableEq α] (σ : Equiv.Perm α)
    {τ : Equiv.Perm α} (hτ : τ.IsSwap) : (σ * τ * σ⁻¹).IsSwap := by
  obtain ⟨i, j, hij, rfl⟩ := hτ
  exact ⟨σ i, σ j, σ.injective.ne hij, (Equiv.swap_apply_apply σ i j).symm⟩

lemma isSwap_left_right {α : Type} [DecidableEq α] (σ τ : Equiv.Perm α) :
    (τ * σ⁻¹).IsSwap ↔ (σ⁻¹ * τ).IsSwap := by
  constructor
  · intro h
    simpa [mul_assoc] using isSwap_conjugate σ⁻¹ h
  · intro h
    simpa [← mul_assoc] using isSwap_conjugate σ h

lemma differing_coordinate_iff {α : Type} [Fintype α]
    (x y : α → Bool) :
    (Finset.univ.filter (fun i => x i ≠ y i)).card = 1 ↔
      ∃ k, x k ≠ y k ∧ ∀ l, l ≠ k → x l = y l := by
  classical
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    have hdiff : x k ≠ y k := by
      have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) := by rw [hk]; simp
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨k, hdiff, ?_⟩
    intro l hl
    by_contra hne
    have hmem : l ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hne]
    rw [hk, Finset.mem_singleton] at hmem
    exact hl hmem
  · rintro ⟨k, hk, hrest⟩
    apply Finset.card_eq_one.mpr
    refine ⟨k, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hl
      exact hne (hrest l hl)
    · rintro rfl
      exact hk

end Rem

/-- Section 1: a bipartite graph with at least three vertices is not Hamilton-connected. -/
theorem remarkBipartiteNotHC : RemarkBipartiteNotHC := by
  rintro W _ _ G ⟨col, hcol⟩ h3 hhc
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card W)
  have hpar (u v : W) (huv : u ≠ v) := Rem.hamiltonian_color_parity hcol (hhc u v huv)
  -- This is the printed color-alternation argument expressed using path-length
  -- parity. Equal Hamilton-path lengths replace the explicit color-class counts.
  by_cases heven : Even (Fintype.card W - 1)
  · obtain ⟨p, _⟩ := hhc a b hab
    have hadj := p.adj_snd (p.not_nil_of_ne hab)
    exact hcol _ _ hadj ((hpar _ _ hadj.ne).mp heven)
  · have h₁ : col a ≠ col b := fun h => heven ((hpar a b hab).mpr h)
    have h₂ : col a ≠ col c := fun h => heven ((hpar a c hac).mpr h)
    have h₃ : col b ≠ col c := fun h => heven ((hpar b c hbc).mpr h)
    cases ha : col a <;> cases hb : col b <;> cases hc : col c <;> simp_all

/-- Section 1: a class consisting of two matrices has interchange graph `K₂`. -/
theorem remarkTwoMatrices : RemarkTwoMatrices := by
  intro ι κ _ _ _ _ r s hcard
  have hne : Nonempty (Cls r s) := Fintype.card_pos_iff.mp (by omega)
  letI : Nontrivial (Cls r s) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := hne
  obtain ⟨y, hxy⟩ := (ryser_connected ι κ r s ⟨x⟩).preconnected.exists_adj_of_nontrivial x
  exact ⟨Rem.complete_iso (IG r s) hcard
    (Rem.adj_iff_ne_of_two_edge hcard ⟨x, y, hxy⟩)⟩

/-- Section 1: Corollary 1.2 answers Brualdi's first question for classes of size at least three. -/
theorem brualdiFirstQuestion_of (h12 : Corollary12) : BrualdiFirstQuestion := by
  intro ι κ _ _ _ _ r s h3
  have hne : Nonempty (Cls r s) := Fintype.card_pos_iff.mp (by omega)
  letI : Nontrivial (Cls r s) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := hne
  obtain ⟨y, hxy⟩ := (ryser_connected ι κ r s ⟨x⟩).preconnected.exists_adj_of_nontrivial x
  obtain ⟨p, hp, _⟩ := h12 ι κ r s h3 x y hxy
  exact ⟨x, p, hp⟩

/-- Section 2.1: `K₁` and `K₂` are bipartite and Hamilton-laceable. -/
theorem remarkK1K2 : RemarkK1K2 := by
  let c₁ : Fin 1 → Bool := fun _ => false
  have hc₁ : IsProper2Coloring (⊤ : SimpleGraph (Fin 1)) c₁ := by
    intro u v huv
    exact (huv (Subsingleton.elim u v)).elim
  have hl₁ : IsHamLaceable (⊤ : SimpleGraph (Fin 1)) c₁ := by
    intro u v huv
    exact (huv rfl).elim
  have hc₂ : IsProper2Coloring (⊤ : SimpleGraph (Fin 2)) finTwoEquiv := by
    intro u v huv
    exact finTwoEquiv.injective.ne huv
  refine ⟨⟨c₁, hc₁⟩, ⟨SimpleGraph.connected_top, c₁, hc₁, hl₁⟩,
    ⟨finTwoEquiv, hc₂⟩, SimpleGraph.connected_top, finTwoEquiv, hc₂, ?_⟩
  exact laceable_card_two finTwoEquiv (Fintype.card_fin 2)
    ⟨0, 1, by simp⟩

/-- Section 1: permutation-matrix interchange graphs are bipartite, including order zero. -/
theorem remarkPermutationBipartite : RemarkPermutationBipartite := by
  intro a
  exact Rem.bipartite_of_iso (Iso.permutationIso a).symm
    ⟨CompleteTranspositionColor a, completeTransposition_balanced a⟩

/-- Section 2.1: every nonempty maximally Hamiltonian graph has a Hamilton path. -/
theorem remarkMHHasPath : RemarkMHHasPath := by
  intro W _ _ G hne hmh
  rcases hmh with hc | ⟨c, _, hs, hl⟩
  · rcases subsingleton_or_nontrivial W with hsub | hnon
    · letI := hsub
      obtain ⟨w⟩ := hne
      exact ⟨w, w, Rem.singleton_path G w⟩
    · obtain ⟨u, v, huv⟩ := hnon.exists_pair_ne
      exact ⟨u, v, hc u v huv⟩
  · obtain ⟨u, hu⟩ := hs false
    obtain ⟨v, hv⟩ := hs true
    exact ⟨u, v, hl u v (by simp [hu, hv])⟩

/-- Section 2.1: commutativity, associativity, and connectivity of Cartesian products. -/
theorem remarkProductBasics : RemarkProductBasics := by
  intro U W X A B C
  exact ⟨⟨SimpleGraph.boxProdComm A B⟩, ⟨SimpleGraph.boxProdAssoc A B C⟩,
    fun hA hB => hA.boxProd hB⟩

/-- Section 2.1: a product of two nonempty graphs is bipartite exactly when both factors are. -/
theorem remarkProductBipartite : RemarkProductBipartite := by
  rintro U W A B ⟨u₀⟩ ⟨w₀⟩
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨fun u => c (u, w₀), fun u v huv =>
      hc _ _ (SimpleGraph.boxProd_adj_left.mpr huv)⟩,
      ⟨fun w => c (u₀, w), fun u v huv =>
        hc _ _ (SimpleGraph.boxProd_adj_right.mpr huv)⟩⟩
  · rintro ⟨⟨cA, hA⟩, ⟨cB, hB⟩⟩
    refine ⟨fun p => Bool.xor (cA p.1) (cB p.2), ?_⟩
    rintro ⟨a, b⟩ ⟨a', b'⟩ hadj heq
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · have := hA a a' ha
      cases cA a <;> cases cA a' <;> cases cB b <;> simp_all
    · have := hB b b' hb
      cases cB b <;> cases cB b' <;> cases cA a <;> simp_all

/-- Section 2.1: left and right transpositions, the sign coloring, and `CT₁`, `CT₂`. -/
theorem remarkCT : RemarkCT := by
  refine ⟨?_, completeTransposition_balanced, ?_, ?_⟩
  · intro a
    ext σ τ
    simp only [SimpleGraph.fromRel_adj, CompleteTranspositionGraph,
      Rem.isSwap_left_right]
  · refine ⟨Rem.complete_iso (CompleteTranspositionGraph 1) ?_ ?_⟩
    · simp
    · intro σ τ
      simp [Subsingleton.elim σ τ]
  · have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by simp [Fintype.card_perm]
    have hedge : (CompleteTranspositionGraph 2).Adj 1 (Equiv.swap 0 1) := by
      rw [CompleteTranspositionGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ?_⟩
      · intro h
        have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
        simp at this
      · exact ⟨0, 1, by decide, by simp⟩
    exact ⟨Rem.complete_iso (CompleteTranspositionGraph 2) hcard
      (Rem.adj_iff_ne_of_two_edge hcard ⟨1, Equiv.swap 0 1, hedge⟩)⟩

/-- Section 2.1: bit words identify the hypercube with the product of copies of `K₂`. -/
theorem remarkHypercube : RemarkHypercube := by
  intro t
  refine ⟨{ toEquiv := Equiv.refl _
            map_rel_iff' := ?_ }⟩
  intro x y
  simp only [Equiv.refl_apply, piBox, hypercube, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj, Rem.differing_coordinate_iff]

/-- Section 2.2: arbitrary column permutations induce the stated isomorphism of classes. -/
theorem fact22ColPerm : Fact22ColPerm := by
  intro ι κ κ' _ _ _ _ _ _ r s σ
  exact ⟨Iso.reindexIso (Equiv.refl ι) σ.symm r s, fun _ => rfl⟩

/-- Section 2.2: complementing permutation matrices gives the class with margins `a - 1`. -/
theorem fact22ComplementPermutation : Fact22ComplementPermutation := by
  intro a
  let r : Fin a → ℕ := fun _ => 1
  have hne : Nonempty (Cls r r) := ⟨Iso.permClass (Equiv.refl (Fin a))⟩
  -- Reverse the complement map out of the permutation class. This also handles
  -- `a = 0` directly, without simplifying a double natural-number subtraction.
  have e : IG (fun _ : Fin a => Fintype.card (Fin a) - 1)
      (fun _ : Fin a => Fintype.card (Fin a) - 1) ≃g CompleteTranspositionGraph a :=
    (Iso.complIso r r hne).symm.trans (Iso.permutationIso a).symm
  rw [Fintype.card_fin] at e
  exact ⟨e⟩

/-- Section 2.2: every cell of a permutation-matrix class of order at least two is variable. -/
theorem remarkPermutationInvariantFree : RemarkPermutationInvariantFree := by
  intro a ha
  letI : Nontrivial (Fin a) := Fintype.one_lt_card_iff_nontrivial.mp (by
    simp only [Fintype.card_fin]; omega)
  refine ⟨⟨Iso.permClass (Equiv.refl (Fin a))⟩, ?_⟩
  intro i j
  obtain ⟨k, hkj⟩ := exists_ne j
  refine ⟨Iso.permClass (Equiv.swap i j), Iso.permClass (Equiv.swap i k), ?_⟩
  simp [Iso.permClass, Iso.permMat, hkj]

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.remarkPermutationBipartite
#print axioms Brualdi.InterchangeV5.remarkBipartiteNotHC
#print axioms Brualdi.InterchangeV5.remarkTwoMatrices
#print axioms Brualdi.InterchangeV5.brualdiFirstQuestion_of
#print axioms Brualdi.InterchangeV5.remarkK1K2
#print axioms Brualdi.InterchangeV5.remarkMHHasPath
#print axioms Brualdi.InterchangeV5.remarkProductBasics
#print axioms Brualdi.InterchangeV5.remarkProductBipartite
#print axioms Brualdi.InterchangeV5.remarkCT
#print axioms Brualdi.InterchangeV5.remarkHypercube
#print axioms Brualdi.InterchangeV5.fact22ColPerm
#print axioms Brualdi.InterchangeV5.fact22ComplementPermutation
#print axioms Brualdi.InterchangeV5.remarkPermutationInvariantFree
