/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Supplement

/-!
# Section 8: neighborhood families need not be matroid basis families

We prove `Remark8Five` and `Remark8Eleven` using explicit realizations and failures of
basis exchange. Nonrealizability is certified by the necessary Erdős–Gallai inequality,
proved by counting edges. No sufficiency theorem or Klivans theorem is used.

Reuse audit: the permitted v5 modules and Mathlib have no Erdős–Gallai bound. The
counting lemma below is copied from `RealizationGraph/SBPlusOrd.lean`; that module
is not imported. All finite checks concern explicit certificates, not graph enumeration.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5.DegSeq

open scoped BigOperators

/-- The necessary Erdős–Gallai inequality, for any set of vertices.
Copied from `Brualdi.RealizationGraph.SBPlusOrd.sum_degree_le_of_finset` in
`BrualdiLean/RealizationGraph/SBPlusOrd.lean`. -/
theorem sum_degree_le_of_finset {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (T : Finset W) :
    ∑ u ∈ T, G.degree u ≤ T.card * (T.card - 1) + ∑ u ∈ Tᶜ, min (G.degree u) T.card := by
  have hsplit (u : W) :
      G.degree u = (G.neighborFinset u ∩ T).card +
        (G.neighborFinset u ∩ Tᶜ).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hT : (G.neighborFinset u).filter (fun z => z ∈ T) =
        G.neighborFinset u ∩ T := Finset.filter_mem_eq_inter
    have hTc : (G.neighborFinset u).filter (fun z => z ∉ T) =
        G.neighborFinset u ∩ Tᶜ := by
      ext z
      simp
    rw [← hT, ← hTc]
    exact (Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
      (fun z => z ∈ T)).symm
  have hinter (u : W) (S : Finset W) :
      (G.neighborFinset u ∩ S).card =
        ∑ y ∈ S, if G.Adj u y then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext y
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hcross : (∑ u ∈ T, (G.neighborFinset u ∩ Tᶜ).card) =
      ∑ u ∈ Tᶜ, (G.neighborFinset u ∩ T).card := by
    calc
      (∑ u ∈ T, (G.neighborFinset u ∩ Tᶜ).card) =
          ∑ u ∈ T, ∑ y ∈ Tᶜ, if G.Adj u y then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro u hu
            exact hinter u Tᶜ
      _ = ∑ y ∈ Tᶜ, ∑ u ∈ T, if G.Adj u y then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ Tᶜ, ∑ u ∈ T, if G.Adj y u then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro u hu
        simp only [G.adj_comm]
      _ = ∑ y ∈ Tᶜ, (G.neighborFinset y ∩ T).card := by
        apply Finset.sum_congr rfl
        intro y hy
        exact (hinter y T).symm
  have hdecomp : ∑ u ∈ T, G.degree u =
      (∑ u ∈ T, (G.neighborFinset u ∩ T).card) +
        ∑ u ∈ Tᶜ, (G.neighborFinset u ∩ T).card := by
    calc
      (∑ u ∈ T, G.degree u) = ∑ u ∈ T,
          ((G.neighborFinset u ∩ T).card + (G.neighborFinset u ∩ Tᶜ).card) := by
            apply Finset.sum_congr rfl
            intro u hu
            exact hsplit u
      _ = (∑ u ∈ T, (G.neighborFinset u ∩ T).card) +
          ∑ u ∈ T, (G.neighborFinset u ∩ Tᶜ).card := by
            rw [Finset.sum_add_distrib]
      _ = _ := by rw [hcross]
  have hinternal (u : W) (hu : u ∈ T) :
      (G.neighborFinset u ∩ T).card ≤ T.card - 1 := by
    have hsub : G.neighborFinset u ∩ T ⊆ T.erase u := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨?_, (Finset.mem_inter.mp hy).2⟩
      intro hyu
      subst y
      exact G.irrefl (by
        simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_inter.mp hy).1)
    simpa [Finset.card_erase_of_mem hu] using Finset.card_le_card hsub
  have hexternal (u : W) (hu : u ∈ Tᶜ) :
      (G.neighborFinset u ∩ T).card ≤ min (G.degree u) T.card := by
    apply le_min
    · rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    · exact Finset.card_le_card Finset.inter_subset_right
  rw [hdecomp]
  apply Nat.add_le_add
  · simpa using Finset.sum_le_sum hinternal
  · exact Finset.sum_le_sum hexternal


section Residual

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Bridge the supplement's degree definition to Mathlib's degree. -/
lemma deg_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    deg G w = G.degree w := by
  classical
  rw [deg, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp

/-- Delete all edges incident with `v`, retaining `v` as an isolated vertex.
Keeping this zero-degree vertex avoids reindexing the residual sequence. -/
def deleteVertex (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := x ≠ v ∧ y ≠ v ∧ G.Adj x y
  symm := by
    constructor
    intro x y h
    exact ⟨h.2.1, h.1, G.adj_symm h.2.2⟩
  loopless := by
    constructor
    intro x h
    exact G.irrefl h.2.2

lemma deleteVertex_deg (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    deg (deleteVertex G v) w =
      if w = v then 0 else deg G w - (if G.Adj v w then 1 else 0) := by
  classical
  by_cases hw : w = v
  · subst w
    simp [deg, deleteVertex]
  · have hfilter :
        Finset.univ.filter ((deleteVertex G v).Adj w) =
          (Finset.univ.filter (G.Adj w)).erase v := by
      ext x
      simp [deleteVertex, hw]
    rw [if_neg hw]
    unfold deg
    rw [hfilter, Finset.card_erase_eq_ite]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.adj_comm w v]
    split_ifs
    · congr
    · simp only [Nat.sub_zero]
      congr

/-- The residual sequence after prescribing `X` as the neighborhood of `v`.
The deleted vertex is assigned degree zero. -/
def residual (d : V → ℕ) (v : V) (X : Finset V) (w : V) : ℕ :=
  if w = v then 0 else d w - (if w ∈ X then 1 else 0)

/-- Every realizable neighborhood satisfies every residual Erdős–Gallai inequality. -/
lemma nbhd_erdosGallai (d : V → ℕ) (v : V) (X T : Finset V)
    (hX : X ∈ NbhdFamily d v) :
    ∑ w ∈ T, residual d v X w ≤
      T.card * (T.card - 1) + ∑ w ∈ Tᶜ, min (residual d v X w) T.card := by
  classical
  obtain ⟨H, hH⟩ := hX
  have hd (w : V) : (deleteVertex H.val v).degree w = residual d v X w := by
    rw [← deg_eq_degree, deleteVertex_deg, H.property w, ← hH w]
    simp only [residual]
    split_ifs <;> rfl
  simpa only [hd] using sum_degree_le_of_finset (deleteVertex H.val v) T

/-- A strict reverse inequality is a certificate of nonmembership. -/
lemma not_mem_nbhd_of_violation (d : V → ℕ) (v : V) (X T : Finset V)
    (hbad : T.card * (T.card - 1) + ∑ w ∈ Tᶜ, min (residual d v X w) T.card <
      ∑ w ∈ T, residual d v X w) : X ∉ NbhdFamily d v := by
  intro hX
  exact (Nat.not_lt_of_ge (nbhd_erdosGallai d v X T hX)) hbad

end Residual

section Certificates

variable {n : ℕ}

/-- A graph specified by its rows of neighbors; symmetry and absence of loops
are checked on these rows, as are all degrees. -/
def graphOfRows (rows : Fin n → Finset (Fin n))
    (hs : ∀ i j, j ∈ rows i ↔ i ∈ rows j) (hi : ∀ i, i ∉ rows i) :
    SimpleGraph (Fin n) where
  Adj i j := j ∈ rows i
  symm := ⟨fun i j h => (hs i j).mp h⟩
  loopless := ⟨hi⟩

/-- Turn a finite adjacency table into a member of the prescribed neighborhood family. -/
lemma mem_nbhd_of_rows (d : Fin n → ℕ) (v : Fin n) (X : Finset (Fin n))
    (rows : Fin n → Finset (Fin n))
    (hs : ∀ i j, j ∈ rows i ↔ i ∈ rows j) (hi : ∀ i, i ∉ rows i)
    (hd : ∀ i, (rows i).card = d i) (hX : rows v = X) :
    X ∈ NbhdFamily d v := by
  refine ⟨⟨graphOfRows rows hs hi, ?_⟩, ?_⟩
  · intro i
    have heq : deg (graphOfRows rows hs hi) i = (rows i).card := by
      classical
      unfold deg
      congr 1
      ext j
      simp [graphOfRows]
    exact heq.trans (hd i)
  · intro w
    change w ∈ X ↔ w ∈ rows v
    rw [hX]

/-- The basis axiom fails when every candidate replacement has a residual obstruction. -/
lemma not_basis_of_exchange (d : Fin n → ℕ) (v : Fin n)
    (B C : Finset (Fin n)) (e : Fin n)
    (hB : B ∈ NbhdFamily d v) (hC : C ∈ NbhdFamily d v)
    (he : e ∈ B \ C)
    (hbad : ∀ f ∈ C \ B, insert f (B.erase e) ∉ NbhdFamily d v) :
    ¬ IsBasisFamily (NbhdFamily d v) := by
  intro h
  obtain ⟨f, hf, hmem⟩ := h.2 B hB C hC e he
  exact hbad f hf hmem

/-- Combine two explicit realizations with a common Erdős–Gallai test set for
all replacements of the chosen element. -/
lemma not_basis_of_erdosGallai (d : Fin n → ℕ) (v : Fin n)
    (B C : Finset (Fin n)) (e : Fin n) (T : Finset (Fin n))
    (hB : B ∈ NbhdFamily d v) (hC : C ∈ NbhdFamily d v) (he : e ∈ B \ C)
    (hbad : ∀ f ∈ C \ B,
      T.card * (T.card - 1) +
          ∑ w ∈ Tᶜ, min (residual d v (insert f (B.erase e)) w) T.card <
        ∑ w ∈ T, residual d v (insert f (B.erase e)) w) :
    ¬ IsBasisFamily (NbhdFamily d v) := by
  apply not_basis_of_exchange d v B C e hB hC he
  intro f hf
  exact not_mem_nbhd_of_violation d v _ T (hbad f hf)

end Certificates

/-! ## The five-vertex example (companion Section 5.5)

Labels in this file are zero-based: the pivot is `1`, the two neighborhoods are
`{0,4}` and `{2,3}`, and the removed element is `0`. Each replacement fails at
`T = {0}`, with `3 > 2`.
-/

def dFive : Fin 5 → ℕ := ![3, 2, 2, 2, 1]

def fiveRowsB : Fin 5 → Finset (Fin 5) :=
  ![{1, 2, 3},
    {0, 4},
    {0, 3},
    {0, 2},
    {1}]

lemma five_memB : {0, 4} ∈ NbhdFamily dFive 1 := by
  exact mem_nbhd_of_rows dFive 1 _ fiveRowsB
    (by decide) (by decide) (by decide) (by decide)

def fiveRowsC : Fin 5 → Finset (Fin 5) :=
  ![{2, 3, 4},
    {2, 3},
    {0, 1},
    {0, 1},
    {0}]

lemma five_memC : {2, 3} ∈ NbhdFamily dFive 1 := by
  exact mem_nbhd_of_rows dFive 1 _ fiveRowsC
    (by decide) (by decide) (by decide) (by decide)

lemma five_not_basis : ¬ IsBasisFamily (NbhdFamily dFive 1) := by
  exact not_basis_of_erdosGallai dFive 1 {0, 4} {2, 3} 0 {0}
    five_memB five_memC (by decide) (by decide)

/-! ## The eleven-vertex example (companion Section 5.5)

The printed proof uses joins and Klivans's characterization. Here explicit failures
of basis exchange replace that step, as requested. Each pivot is checked directly,
so no relabeling theorem is needed. Positive membership is checked on adjacency
tables rather than inferred from Erdős–Gallai sufficiency.

For pivots of degree 8, 4, and 2, respectively, the residual obstructions have
`15 > 14` at two vertices, `23 > 22` at three, and `24 > 23` at three.
-/

def dEleven : Fin 11 → ℕ := ![8, 8, 8, 4, 4, 4, 4, 2, 2, 2, 2]

def elevenRows0B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 7, 8, 9, 10},
    {0, 2, 3, 4, 5, 6, 7, 8},
    {0, 1, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 5},
    {0, 1, 2, 6},
    {1, 2, 3, 6},
    {1, 2, 4, 5},
    {0, 1},
    {0, 1},
    {0, 2},
    {0, 2}]

lemma eleven0_memB : {1, 2, 3, 4, 7, 8, 9, 10} ∈ NbhdFamily dEleven 0 := by
  exact mem_nbhd_of_rows dEleven 0 _ elevenRows0B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows0C : Fin 11 → Finset (Fin 11) :=
  ![{1, 3, 4, 5, 6, 7, 8, 9},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {1, 3, 4, 5, 6, 7, 8, 10},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 2},
    {0, 2},
    {0, 1},
    {1, 2}]

lemma eleven0_memC : {1, 3, 4, 5, 6, 7, 8, 9} ∈ NbhdFamily dEleven 0 := by
  exact mem_nbhd_of_rows dEleven 0 _ elevenRows0C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven0_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 0) := by
  exact not_basis_of_erdosGallai dEleven 0
    {1, 2, 3, 4, 7, 8, 9, 10} {1, 3, 4, 5, 6, 7, 8, 9} 2 {1, 2}
    eleven0_memB eleven0_memC (by decide) (by decide)

def elevenRows1B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 7, 8, 9, 10},
    {0, 1, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 5},
    {0, 1, 2, 6},
    {0, 2, 3, 6},
    {0, 2, 4, 5},
    {0, 1},
    {0, 1},
    {1, 2},
    {1, 2}]

lemma eleven1_memB : {0, 2, 3, 4, 7, 8, 9, 10} ∈ NbhdFamily dEleven 1 := by
  exact mem_nbhd_of_rows dEleven 1 _ elevenRows1B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows1C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 3, 4, 5, 6, 7, 8, 9},
    {0, 3, 4, 5, 6, 7, 8, 10},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {1, 2},
    {1, 2},
    {0, 1},
    {0, 2}]

lemma eleven1_memC : {0, 3, 4, 5, 6, 7, 8, 9} ∈ NbhdFamily dEleven 1 := by
  exact mem_nbhd_of_rows dEleven 1 _ elevenRows1C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven1_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 1) := by
  exact not_basis_of_erdosGallai dEleven 1
    {0, 2, 3, 4, 7, 8, 9, 10} {0, 3, 4, 5, 6, 7, 8, 9} 2 {0, 2}
    eleven1_memB eleven1_memC (by decide) (by decide)

def elevenRows2B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 3, 4, 7, 8, 9, 10},
    {0, 1, 2, 5},
    {0, 1, 2, 6},
    {0, 1, 3, 6},
    {0, 1, 4, 5},
    {0, 2},
    {0, 2},
    {1, 2},
    {1, 2}]

lemma eleven2_memB : {0, 1, 3, 4, 7, 8, 9, 10} ∈ NbhdFamily dEleven 2 := by
  exact mem_nbhd_of_rows dEleven 2 _ elevenRows2B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows2C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 3, 4, 5, 6, 7, 8, 10},
    {0, 3, 4, 5, 6, 7, 8, 9},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {1, 2},
    {1, 2},
    {0, 2},
    {0, 1}]

lemma eleven2_memC : {0, 3, 4, 5, 6, 7, 8, 9} ∈ NbhdFamily dEleven 2 := by
  exact mem_nbhd_of_rows dEleven 2 _ elevenRows2C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven2_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 2) := by
  exact not_basis_of_erdosGallai dEleven 2
    {0, 1, 3, 4, 7, 8, 9, 10} {0, 3, 4, 5, 6, 7, 8, 9} 1 {0, 1}
    eleven2_memB eleven2_memC (by decide) (by decide)

def elevenRows3B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 4, 5, 6, 8, 9, 10},
    {0, 1, 4, 7},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 3},
    {0, 2},
    {1, 2},
    {1, 2}]

lemma eleven3_memB : {0, 1, 4, 7} ∈ NbhdFamily dEleven 3 := by
  exact mem_nbhd_of_rows dEleven 3 _ elevenRows3B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows3C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 2, 4, 5, 6, 7, 8, 9},
    {0, 1, 4, 5, 6, 7, 8, 10},
    {0, 4, 5, 6},
    {0, 1, 2, 3},
    {0, 1, 2, 3},
    {0, 1, 2, 3},
    {1, 2},
    {1, 2},
    {0, 1},
    {0, 2}]

lemma eleven3_memC : {0, 4, 5, 6} ∈ NbhdFamily dEleven 3 := by
  exact mem_nbhd_of_rows dEleven 3 _ elevenRows3C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven3_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 3) := by
  exact not_basis_of_erdosGallai dEleven 3
    {0, 1, 4, 7} {0, 4, 5, 6} 1 {0, 1, 2}
    eleven3_memB eleven3_memC (by decide) (by decide)

def elevenRows4B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 3, 5, 6, 8, 9, 10},
    {0, 1, 2, 4},
    {0, 1, 3, 7},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 4},
    {0, 2},
    {1, 2},
    {1, 2}]

lemma eleven4_memB : {0, 1, 3, 7} ∈ NbhdFamily dEleven 4 := by
  exact mem_nbhd_of_rows dEleven 4 _ elevenRows4B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows4C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 2, 3, 5, 6, 7, 8, 9},
    {0, 1, 3, 5, 6, 7, 8, 10},
    {0, 1, 2, 4},
    {0, 3, 5, 6},
    {0, 1, 2, 4},
    {0, 1, 2, 4},
    {1, 2},
    {1, 2},
    {0, 1},
    {0, 2}]

lemma eleven4_memC : {0, 3, 5, 6} ∈ NbhdFamily dEleven 4 := by
  exact mem_nbhd_of_rows dEleven 4 _ elevenRows4C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven4_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 4) := by
  exact not_basis_of_erdosGallai dEleven 4
    {0, 1, 3, 7} {0, 3, 5, 6} 1 {0, 1, 2}
    eleven4_memB eleven4_memC (by decide) (by decide)

def elevenRows5B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 3, 4, 6, 8, 9, 10},
    {0, 1, 2, 5},
    {0, 1, 2, 6},
    {0, 1, 3, 7},
    {0, 1, 2, 4},
    {0, 5},
    {0, 2},
    {1, 2},
    {1, 2}]

lemma eleven5_memB : {0, 1, 3, 7} ∈ NbhdFamily dEleven 5 := by
  exact mem_nbhd_of_rows dEleven 5 _ elevenRows5B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows5C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 2, 3, 4, 6, 7, 8, 9},
    {0, 1, 3, 4, 6, 7, 8, 10},
    {0, 1, 2, 5},
    {0, 1, 2, 5},
    {0, 3, 4, 6},
    {0, 1, 2, 5},
    {1, 2},
    {1, 2},
    {0, 1},
    {0, 2}]

lemma eleven5_memC : {0, 3, 4, 6} ∈ NbhdFamily dEleven 5 := by
  exact mem_nbhd_of_rows dEleven 5 _ elevenRows5C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven5_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 5) := by
  exact not_basis_of_erdosGallai dEleven 5
    {0, 1, 3, 7} {0, 3, 4, 6} 1 {0, 1, 2}
    eleven5_memB eleven5_memC (by decide) (by decide)

def elevenRows6B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 3, 4, 5, 8, 9, 10},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 1, 2, 4},
    {0, 1, 3, 7},
    {0, 6},
    {0, 2},
    {1, 2},
    {1, 2}]

lemma eleven6_memB : {0, 1, 3, 7} ∈ NbhdFamily dEleven 6 := by
  exact mem_nbhd_of_rows dEleven 6 _ elevenRows6B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows6C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 2, 3, 4, 5, 7, 8, 9},
    {0, 1, 3, 4, 5, 7, 8, 10},
    {0, 1, 2, 6},
    {0, 1, 2, 6},
    {0, 1, 2, 6},
    {0, 3, 4, 5},
    {1, 2},
    {1, 2},
    {0, 1},
    {0, 2}]

lemma eleven6_memC : {0, 3, 4, 5} ∈ NbhdFamily dEleven 6 := by
  exact mem_nbhd_of_rows dEleven 6 _ elevenRows6C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven6_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 6) := by
  exact not_basis_of_erdosGallai dEleven 6
    {0, 1, 3, 7} {0, 3, 4, 5} 1 {0, 1, 2}
    eleven6_memB eleven6_memC (by decide) (by decide)

def elevenRows7B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 10},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 3, 4, 5, 6, 8, 9},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 8},
    {2, 7},
    {1, 2},
    {0, 1}]

lemma eleven7_memB : {0, 8} ∈ NbhdFamily dEleven 7 := by
  exact mem_nbhd_of_rows dEleven 7 _ elevenRows7B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows7C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 8, 9},
    {0, 2, 3, 4, 5, 6, 8, 10},
    {0, 1, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 7},
    {0, 1, 2, 7},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {3, 4},
    {0, 1},
    {0, 2},
    {1, 2}]

lemma eleven7_memC : {3, 4} ∈ NbhdFamily dEleven 7 := by
  exact mem_nbhd_of_rows dEleven 7 _ elevenRows7C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven7_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 7) := by
  exact not_basis_of_erdosGallai dEleven 7
    {0, 8} {3, 4} 0 {0, 1, 2}
    eleven7_memB eleven7_memC (by decide) (by decide)

def elevenRows8B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 8, 10},
    {0, 2, 3, 4, 5, 6, 9, 10},
    {0, 1, 3, 4, 5, 6, 7, 9},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {2, 8},
    {0, 7},
    {1, 2},
    {0, 1}]

lemma eleven8_memB : {0, 7} ∈ NbhdFamily dEleven 8 := by
  exact mem_nbhd_of_rows dEleven 8 _ elevenRows8B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows8C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 9},
    {0, 2, 3, 4, 5, 6, 7, 10},
    {0, 1, 3, 4, 5, 6, 9, 10},
    {0, 1, 2, 8},
    {0, 1, 2, 8},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 1},
    {3, 4},
    {0, 2},
    {1, 2}]

lemma eleven8_memC : {3, 4} ∈ NbhdFamily dEleven 8 := by
  exact mem_nbhd_of_rows dEleven 8 _ elevenRows8C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven8_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 8) := by
  exact not_basis_of_erdosGallai dEleven 8
    {0, 7} {3, 4} 0 {0, 1, 2}
    eleven8_memB eleven8_memC (by decide) (by decide)

def elevenRows9B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 2, 3, 4, 5, 6, 8, 10},
    {0, 1, 3, 4, 5, 6, 7, 8},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {2, 9},
    {1, 2},
    {0, 7},
    {0, 1}]

lemma eleven9_memB : {0, 7} ∈ NbhdFamily dEleven 9 := by
  exact mem_nbhd_of_rows dEleven 9 _ elevenRows9B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows9C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 7, 10},
    {0, 1, 3, 4, 5, 6, 8, 10},
    {0, 1, 2, 9},
    {0, 1, 2, 9},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 1},
    {0, 2},
    {3, 4},
    {1, 2}]

lemma eleven9_memC : {3, 4} ∈ NbhdFamily dEleven 9 := by
  exact mem_nbhd_of_rows dEleven 9 _ elevenRows9C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven9_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 9) := by
  exact not_basis_of_erdosGallai dEleven 9
    {0, 7} {3, 4} 0 {0, 1, 2}
    eleven9_memB eleven9_memC (by decide) (by decide)

def elevenRows10B : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 9, 10},
    {0, 2, 3, 4, 5, 6, 8, 9},
    {0, 1, 3, 4, 5, 6, 7, 8},
    {0, 1, 2, 4},
    {0, 1, 2, 3},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {2, 10},
    {1, 2},
    {0, 1},
    {0, 7}]

lemma eleven10_memB : {0, 7} ∈ NbhdFamily dEleven 10 := by
  exact mem_nbhd_of_rows dEleven 10 _ elevenRows10B
    (by decide) (by decide) (by decide) (by decide)

def elevenRows10C : Fin 11 → Finset (Fin 11) :=
  ![{1, 2, 3, 4, 5, 6, 7, 8},
    {0, 2, 3, 4, 5, 6, 7, 9},
    {0, 1, 3, 4, 5, 6, 8, 9},
    {0, 1, 2, 10},
    {0, 1, 2, 10},
    {0, 1, 2, 6},
    {0, 1, 2, 5},
    {0, 1},
    {0, 2},
    {1, 2},
    {3, 4}]

lemma eleven10_memC : {3, 4} ∈ NbhdFamily dEleven 10 := by
  exact mem_nbhd_of_rows dEleven 10 _ elevenRows10C
    (by decide) (by decide) (by decide) (by decide)

lemma eleven10_not_basis : ¬ IsBasisFamily (NbhdFamily dEleven 10) := by
  exact not_basis_of_erdosGallai dEleven 10
    {0, 7} {3, 4} 0 {0, 1, 2}
    eleven10_memB eleven10_memC (by decide) (by decide)

end Brualdi.InterchangeV5.DegSeq

namespace Brualdi.InterchangeV5

/-- Section 8, the five-vertex degree sequence: the neighborhood family at
vertex `1` (vertex 2 in the paper) fails basis exchange. -/
theorem remark8Five : Remark8Five := by
  refine ⟨?_, 1, DegSeq.five_not_basis⟩
  obtain ⟨H, _⟩ := DegSeq.five_memB
  exact ⟨H⟩

/-- Section 8, the eleven-vertex degree sequence: every vertex has a
neighborhood family that fails basis exchange. -/
theorem remark8Eleven : Remark8Eleven := by
  refine ⟨DegSeq.dEleven, ?_, ?_⟩
  · obtain ⟨H, _⟩ := DegSeq.eleven0_memB
    exact ⟨H⟩
  · intro v
    fin_cases v
    · exact DegSeq.eleven0_not_basis
    · exact DegSeq.eleven1_not_basis
    · exact DegSeq.eleven2_not_basis
    · exact DegSeq.eleven3_not_basis
    · exact DegSeq.eleven4_not_basis
    · exact DegSeq.eleven5_not_basis
    · exact DegSeq.eleven6_not_basis
    · exact DegSeq.eleven7_not_basis
    · exact DegSeq.eleven8_not_basis
    · exact DegSeq.eleven9_not_basis
    · exact DegSeq.eleven10_not_basis

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.remark8Five

#print axioms Brualdi.InterchangeV5.remark8Eleven
