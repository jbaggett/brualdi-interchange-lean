/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Supplement
import BrualdiLean.InterchangeV5.ClassIsos
import BrualdiLean.InterchangeV5.Fibers

/-!
# Example 6.2 and the triangle remark in Section 1

The twelve matrices and the Hamilton path are exactly those printed in Example 6.2.
In place of the paper's count by `(c|xy)`, row sums first restrict each row to six
or four possibilities; column sums then prune these possibilities. All finite checks
use kernel reduction. Hamiltonicity follows from distinctness and exhaustive coverage
of the printed list, without invoking the general lifting construction.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5
namespace Ex62

/-- The six possible rows of sum two. -/
def twoRows : Fin 6 → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, false, true, false],
    ![true, false, false, true], ![false, true, true, false],
    ![false, true, false, true], ![false, false, true, true]]

/-- The four possible rows of sum one. -/
def oneRows : Fin 4 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![false, false, false, true]]

lemma row_two : ∀ f : Fin 4 → Bool,
    (Finset.univ.filter (fun j => f j = true)).card = 2 → ∃ k, f = twoRows k := by
  decide

lemma row_one : ∀ f : Fin 4 → Bool,
    (Finset.univ.filter (fun j => f j = true)).card = 1 → ∃ k, f = oneRows k := by
  decide

/-- The printed list, indexed in its printed order. -/
def matrix (k : Fin 12) : Mat (Fin 3) (Fin 4) := ex62Path[k.val]

lemma matrix_margins (k : Fin 12) : HasMargins R62 S62 (matrix k) := by
  fin_cases k <;> decide

def vertex (k : Fin 12) : Cls R62 S62 := ⟨matrix k, matrix_margins k⟩

-- The row classification leaves only 6 × 6 × 4 triples, rather than enumerating
-- the function type of all matrices. Column margins discard the other triples.
set_option maxHeartbeats 400000 in
-- Allow the bounded kernel check of the 144 row triples and their column margins.
lemma row_triples : ∀ a b : Fin 6, ∀ c : Fin 4,
    HasMargins R62 S62 ![twoRows a, twoRows b, oneRows c] →
      ∃ k : Fin 12, ![twoRows a, twoRows b, oneRows c] = matrix k := by
  decide

lemma vertex_surjective : Function.Surjective vertex := by
  intro M
  obtain ⟨a, ha⟩ := row_two (M.val 0) (M.property.1 0)
  obtain ⟨b, hb⟩ := row_two (M.val 1) (M.property.1 1)
  obtain ⟨c, hc⟩ := row_one (M.val 2) (M.property.1 2)
  have hM : M.val = ![twoRows a, twoRows b, oneRows c] := by
    funext i
    fin_cases i <;> assumption
  obtain ⟨k, hk⟩ := row_triples a b c (hM ▸ M.property)
  exact ⟨k, Subtype.ext (hk.symm.trans hM.symm)⟩

lemma vertex_injective : Function.Injective vertex := by
  have h : Function.Injective matrix := by decide
  intro i j hij
  exact h (congrArg Subtype.val hij)

noncomputable def classEquiv : Fin 12 ≃ Cls R62 S62 :=
  Equiv.ofBijective vertex ⟨vertex_injective, vertex_surjective⟩

lemma class_card : Fintype.card (Cls R62 S62) = 12 := by
  rw [← Fintype.card_congr classEquiv]
  rfl

lemma invariant_free : IsInvariantFree R62 S62 := by
  refine ⟨⟨vertex 0⟩, ?_⟩
  have h : ∀ i : Fin 3, ∀ j : Fin 4,
      ∃ a b : Fin 12, matrix a i j ≠ matrix b i j := by decide
  intro i j
  obtain ⟨a, b, hab⟩ := h i j
  exact ⟨vertex a, vertex b, hab⟩

instance decidableInterchange {m n : ℕ} (M N : Mat (Fin m) (Fin n)) :
    Decidable (Interchange M N) := by
  unfold Interchange
  infer_instance

lemma triangle : HasTriangle (IG R62 S62) := by
  refine ⟨vertex 6, vertex 7, vertex 10, ?_, ?_, ?_⟩ <;>
    apply Fibers.ig_adj_iff.mpr <;> decide

lemma singleton_realizable (c : Fin 4) : Realizable R62 S62 2 {c} := by
  have h : ∀ c : Fin 4, ∃ k : Fin 12, rowPattern (matrix k) 2 = {c} := by decide
  obtain ⟨k, hk⟩ := h c
  exact ⟨vertex k, hk⟩

lemma realizable_iff (p : Finset (Fin 4)) : Realizable R62 S62 2 p ↔ p.card = 1 := by
  constructor
  · rintro ⟨M, rfl⟩
    exact M.property.1 2
  · intro hp
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hp
    exact singleton_realizable c

set_option maxHeartbeats 400000 in
-- Check witnesses for the twelve ordered pairs of distinct singleton patterns.
lemma quotient_witnesses : ∀ c d : Fin 4, c ≠ d → ∃ a b : Fin 12,
    rowPattern (matrix a) 2 = {c} ∧ rowPattern (matrix b) 2 = {d} ∧
      Interchange (matrix a) (matrix b) := by
  decide

lemma quotient_complete (p q : {p : Finset (Fin 4) // Realizable R62 S62 2 p})
    (hne : p ≠ q) : (QL R62 S62 2).Adj p q := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp ((realizable_iff p.val).mp p.property)
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((realizable_iff q.val).mp q.property)
  have hcd : c ≠ d := by
    intro h
    exact hne (Subtype.ext (hc.trans (h ▸ hd.symm)))
  obtain ⟨a, b, ha, hb, hab⟩ := quotient_witnesses c d hcd
  refine ⟨hne, Or.inl ⟨vertex a, vertex b, ?_, ?_, Fibers.ig_adj_iff.mpr hab⟩⟩
  · exact ha.trans hc.symm
  · exact hb.trans hd.symm

/-- Delete the fixed third row, then use the two-row Johnson isomorphism.
This is the paper's row-pattern map, factored through the general (F1) construction. -/
lemma johnson_fiber : Nonempty (fiberGraph R62 S62 2 {0} ≃g Brualdi.Johnson.Jgraph 4 2) := by
  obtain ⟨e, _⟩ := observationF1 (Fin 3) (Fin 4) R62 S62 2 {0} (singleton_realizable 0)
  let r : {i : Fin 3 // i ≠ 2} → ℕ := fun i => R62 i.val
  let s : Fin 4 → ℕ := fun j => S62 j - if j ∈ ({0} : Finset (Fin 4)) then 1 else 0
  have hs : ∀ j, s j = 1 := by decide
  have hrows : ∀ i : {i : Fin 3 // i ≠ 2},
      i = (⟨0, by decide⟩ : {i : Fin 3 // i ≠ 2}) ∨
        i = (⟨1, by decide⟩ : {i : Fin 3 // i ≠ 2}) := by decide
  obtain ⟨M, hM⟩ := singleton_realizable 0
  have hne : Nonempty (Cls r s) := ⟨e ⟨M, hM⟩⟩
  exact ⟨e.trans (Iso.johnsonIso
    (i₀ := (⟨0, by decide⟩ : {i : Fin 3 // i ≠ 2}))
    (i₁ := (⟨1, by decide⟩ : {i : Fin 3 // i ≠ 2}))
    (by decide) hrows hs hne)⟩

lemma other_fiber_card (c : Fin 4) (hc : c ≠ 0) :
    Fintype.card (Fiber R62 S62 2 {c}) = 2 := by
  let e : {k : Fin 12 // rowPattern (matrix k) 2 = {c}} ≃ Fiber R62 S62 2 {c} :=
    classEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e]
  fin_cases c <;> first | contradiction | decide

def pathVertices : List (Cls R62 S62) := (List.finRange 12).map vertex

lemma path_ne_nil : pathVertices ≠ [] := by decide

lemma path_chain : pathVertices.IsChain (IG R62 S62).Adj := by
  have h : (List.finRange 12).IsChain (fun i j => Interchange (matrix i) (matrix j)) := by
    decide
  exact (List.isChain_map vertex).mpr (h.imp (fun _ _ h => Fibers.ig_adj_iff.mpr h))

def pathWalk : (IG R62 S62).Walk (pathVertices.head path_ne_nil)
    (pathVertices.getLast path_ne_nil) :=
  .ofSupport pathVertices path_ne_nil path_chain

lemma path_support : pathWalk.support = pathVertices :=
  SimpleGraph.Walk.support_ofSupport path_ne_nil path_chain

lemma path_hamiltonian : pathWalk.IsHamiltonian := by
  have hp : pathWalk.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, path_support]
    exact (List.nodup_finRange 12).map vertex_injective
  apply hp.isHamiltonian_iff.mpr
  intro M
  obtain ⟨k, rfl⟩ := vertex_surjective M
  rw [path_support]
  exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

lemma path_matrices : pathWalk.support.map Subtype.val = ex62Path := by
  rw [path_support]
  rfl

/-- Three matrices of the class in the triangle remark of Section 1. -/
def triangleMatrix : Fin 3 → Mat (Fin 3) (Fin 3) :=
  ![![![true, true, false], ![true, false, false], ![false, false, true]],
    ![![true, false, true], ![true, false, false], ![false, true, false]],
    ![![false, true, true], ![true, false, false], ![true, false, false]]]

lemma triangle_margins (k : Fin 3) :
    HasMargins (![2, 1, 1] : Fin 3 → ℕ) (![2, 1, 1] : Fin 3 → ℕ) (triangleMatrix k) := by
  fin_cases k <;> decide

def triangleVertex (k : Fin 3) :
    Cls (![2, 1, 1] : Fin 3 → ℕ) (![2, 1, 1] : Fin 3 → ℕ) :=
  ⟨triangleMatrix k, triangle_margins k⟩

end Ex62

/-- **Example 6.2:** the twelve matrices, variable cells, triangle, quotient and fibers,
and exactly the Hamilton path printed in the paper. -/
theorem example62 : Example62 := by
  exact ⟨Ex62.class_card, Ex62.invariant_free, Ex62.triangle, Ex62.realizable_iff,
    Ex62.quotient_complete, Ex62.johnson_fiber, Ex62.other_fiber_card,
    _, _, Ex62.pathWalk, Ex62.path_hamiltonian, Ex62.path_matrices⟩

/-- **Section 1 triangle remark:** the interchange graph for `R = S = (2,1,1)`
contains three explicit pairwise adjacent matrices. -/
theorem remarkTriangle211 : RemarkTriangle211 := by
  refine ⟨Ex62.triangleVertex 0, Ex62.triangleVertex 1, Ex62.triangleVertex 2,
    ?_, ?_, ?_⟩ <;> apply Fibers.ig_adj_iff.mpr <;> decide

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.example62
#print axioms Brualdi.InterchangeV5.remarkTriangle211
