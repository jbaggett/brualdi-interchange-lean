/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Statements of the remaining claims of the v5 manuscript

`Statements.lean` states the numbered results on the path to Theorem 1.1. This file states the rest of
what the paper asserts, so that every mathematical claim in it has a formal statement:

* Corollary 1.3 and the correspondence behind it (Section 7): realization graphs of split degree
  sequences are interchange graphs, and conversely;
* the claims made in passing in Sections 1, 2.1 and 2.2;
* Example 6.2, including the Hamilton path printed there;
* the two degree-sequence claims of Section 8.

Like `Statements.lean`, it contains only definitions and `Prop`s; nothing here is assumed.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-! ## Realization graphs (Section 1, Corollary 1.3, Section 8) -/

section Realization

variable {V : Type} [Fintype V]

open Classical in
/-- The degree of `v` in a graph on the finite vertex set `V`. -/
noncomputable def deg (H : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => H.Adj v w)).card

/-- The realizations of the degree sequence `d = (d_v)_{v ∈ V}`: graphs on `V` in which each vertex
`v` has degree `d_v`. -/
def Realization (d : V → ℕ) : Type := {H : SimpleGraph V // ∀ v, deg H v = d v}

noncomputable instance (d : V → ℕ) : DecidableEq (Realization d) := Classical.decEq _

/-- A **2-switch** deletes two edges `ab` and `ce` and adds the two absent edges `ac` and `be`. -/
def TwoSwitch (H H' : SimpleGraph V) : Prop :=
  ∃ a b c e : V, a ≠ c ∧ b ≠ e ∧ H.Adj a b ∧ H.Adj c e ∧ ¬ H.Adj a c ∧ ¬ H.Adj b e ∧
    ∀ x y : V, H'.Adj x y ↔
      ((H.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(c, e)) ∨ s(x, y) = s(a, c) ∨ s(x, y) = s(b, e))

/-- The **realization graph** of `d`: realizations, adjacent when they differ by a 2-switch. -/
def RealizationGraph (d : V → ℕ) : SimpleGraph (Realization d) :=
  SimpleGraph.fromRel (fun H H' => TwoSwitch H.val H'.val)

/-- `d` is the degree sequence of a **split graph**: some realization `Sg` of `d` has a clique `K`
whose complement is independent. -/
def IsSplitSequence (d : V → ℕ) : Prop :=
  ∃ (Sg : SimpleGraph V) (K : Finset V), (∀ v, deg Sg v = d v) ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v) ∧ (∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v)

/-- The neighborhoods taken by the vertex `v` across the realizations of `d` (Section 8). -/
def NbhdFamily [DecidableEq V] (d : V → ℕ) (v : V) : Set (Finset V) :=
  {X | ∃ H : Realization d, ∀ w, w ∈ X ↔ H.val.Adj v w}

end Realization

/-- A family of finite sets is the family of **bases of a matroid** (Section 2.1): it is nonempty,
and for all members `B, B'` and `e ∈ B \ B'` some `f ∈ B' \ B` has `B - e + f` in the family. -/
def IsBasisFamily {α : Type} [DecidableEq α] (F : Set (Finset α)) : Prop :=
  F.Nonempty ∧ ∀ B ∈ F, ∀ B' ∈ F, ∀ e ∈ B \ B', ∃ f ∈ B' \ B, insert f (B.erase e) ∈ F

/-- **The correspondence of Section 7** (Arikati–Peled).  If `Sg` realizes `d` with clique `K` and
independent complement, then the realization graph of `d` is isomorphic to the interchange graph of
the class with rows `K`, columns `V \ K`, row sums `d_v - |K| + 1` and column sums `d_w`; the
isomorphism records the edges between `K` and its complement. -/
def Correspondence : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V),
    (∀ v, deg Sg v = d v) → (∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v) →
    (∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v) →
    ∃ e : RealizationGraph d ≃g
        IG (fun v : {v // v ∈ K} => d v.val + 1 - K.card) (fun w : {w // w ∉ K} => d w.val),
      ∀ H v w, (e H).val v w = true ↔ H.val.Adj v.val w.val

/-- **Corollary 1.3.**  The realization graph of the degree sequence of a split graph is maximally
Hamiltonian. -/
def Corollary13 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d : V → ℕ), IsSplitSequence d →
    IsMH (RealizationGraph d)

/-- **The converse in Section 7.**  The interchange graph of a nonempty class is the realization
graph of the degree sequence of a split graph: rows form a clique, row `i` has degree
`r_i + m - 1`, and column `j` has degree `s_j`. -/
def CorrespondenceConverse : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Nonempty (Cls r s) →
    let d : ι ⊕ κ → ℕ := fun x => Sum.elim (fun i => r i + Fintype.card ι - 1) s x
    IsSplitSequence d ∧ Nonempty (IG r s ≃g RealizationGraph d)

/-! ## Claims made in passing in Section 1 -/

/-- "A bipartite graph with at least three vertices is never Hamilton-connected." -/
def RemarkBipartiteNotHC : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    IsBipartite G → 3 ≤ Fintype.card W → ¬ IsHamConnected G

/-- "A class with two matrices has interchange graph `K₂`." -/
def RemarkTwoMatrices : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Fintype.card (Cls r s) = 2 →
    Nonempty (IG r s ≃g (⊤ : SimpleGraph (Fin 2)))

/-- Corollary 1.2 "settles the first part of Brualdi's question": a class with at least three
matrices has a Hamilton cycle.  The converse, that one or two matrices give none, is
`BrualdiFirstQuestionConverse`. -/
def BrualdiFirstQuestion : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), 3 ≤ Fintype.card (Cls r s) →
    ∃ X : Cls r s, ∃ c : (IG r s).Walk X X, c.IsHamiltonianCycle

/-- "The interchange graph of the `a × a` permutation matrices is bipartite." -/
def RemarkPermutationBipartite : Prop :=
  ∀ a : ℕ, IsBipartite (IG (fun _ : Fin a => 1) (fun _ : Fin a => 1))

/-- "The interchange graph of the class with `R = S = (2,1,1)` contains a triangle." -/
def RemarkTriangle211 : Prop :=
  HasTriangle (IG (![2, 1, 1] : Fin 3 → ℕ) (![2, 1, 1] : Fin 3 → ℕ))

/-! ## Claims made in passing in Section 2.1 -/

/-- "`K₁` and `K₂` are bipartite and Hamilton-laceable." -/
def RemarkK1K2 : Prop :=
  IsBipartite (⊤ : SimpleGraph (Fin 1)) ∧ IsHL (⊤ : SimpleGraph (Fin 1)) ∧
    IsBipartite (⊤ : SimpleGraph (Fin 2)) ∧ IsHL (⊤ : SimpleGraph (Fin 2))

/-- "Every maximally Hamiltonian graph has a Hamilton path" (on a nonempty vertex set). -/
def RemarkMHHasPath : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), Nonempty W → IsMH G →
    HasHamiltonPath G

/-- The Cartesian product is commutative and associative up to isomorphism, and it is connected if
both factors are. -/
def RemarkProductBasics : Prop :=
  ∀ (U W X : Type) (A : SimpleGraph U) (B : SimpleGraph W) (C : SimpleGraph X),
    Nonempty ((A □ B) ≃g (B □ A)) ∧ Nonempty (((A □ B) □ C) ≃g (A □ (B □ C))) ∧
      (A.Connected → B.Connected → (A □ B).Connected)

/-- "A product of graphs that each have at least one vertex is bipartite if and only if every factor
is bipartite." -/
def RemarkProductBipartite : Prop :=
  ∀ (U W : Type) (A : SimpleGraph U) (B : SimpleGraph W), Nonempty U → Nonempty W →
    (IsBipartite (A □ B) ↔ IsBipartite A ∧ IsBipartite B)

/-- The complete transposition graph: right and left multiplication by transpositions give the same
graph; it is bipartite with the even and the odd permutations as color classes; `CT₁ = K₁` and
`CT₂ = K₂`. -/
def RemarkCT : Prop :=
  (∀ a : ℕ, SimpleGraph.fromRel (fun σ τ : Equiv.Perm (Fin a) => Equiv.Perm.IsSwap (τ * σ⁻¹)) =
      CompleteTranspositionGraph a) ∧
    (∀ a : ℕ, IsProper2Coloring (CompleteTranspositionGraph a) (CompleteTranspositionColor a)) ∧
    Nonempty (CompleteTranspositionGraph 1 ≃g (⊤ : SimpleGraph (Fin 1))) ∧
    Nonempty (CompleteTranspositionGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)))

/-- "The hypercube `Q_t` is the product of `t` copies of `K₂`." -/
def RemarkHypercube : Prop :=
  ∀ t : ℕ, Nonempty (hypercube t ≃g piBox (fun _ : Fin t => (⊤ : SimpleGraph Bool)))

/-! ## Claims made in passing in Section 2.2 -/

/-- "Permuting the columns, together with the entries of `S`, maps `𝒜(R,S)` isomorphically onto
another class." -/
def Fact22ColPerm : Prop :=
  ∀ (ι κ κ' : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (r : ι → ℕ) (s : κ → ℕ) (σ : κ ≃ κ'),
    ∃ e : IG r s ≃g IG r (fun j' => s (σ.symm j')),
      ∀ M, (e M).val = fun i j' => M.val i (σ.symm j')

/-- "By complementation the class with `R = S = (a-1,…,a-1)` also has interchange graph `CT_a`." -/
def Fact22ComplementPermutation : Prop :=
  ∀ a : ℕ, Nonempty (IG (fun _ : Fin a => a - 1) (fun _ : Fin a => a - 1) ≃g
    CompleteTranspositionGraph a)

/-- "The classes of permutation matrices with `a ≥ 2` are invariant-free." -/
def RemarkPermutationInvariantFree : Prop :=
  ∀ a : ℕ, 2 ≤ a → IsInvariantFree (fun _ : Fin a => 1) (fun _ : Fin a => 1)

/-! ## Example 6.2 -/

/-- The row sums `R = (2,2,1)` of Example 6.2. -/
def R62 : Fin 3 → ℕ := ![2, 2, 1]
/-- The column sums `S = (2,1,1,1)` of Example 6.2. -/
def S62 : Fin 4 → ℕ := ![2, 1, 1, 1]

/-- The Hamilton path printed in Example 6.2, from `M = (4|12)` to `N = (1|12)`, as matrices. In the
paper's notation it is `(4|12) (4|13) (3|14) (3|12) (2|13) (2|14) (1|24) (1|34) (1|14) (1|13)
(1|23) (1|12)`, where `(c|xy)` has its row-3 one in column `c` and row-1 pattern `{x,y}`. -/
def ex62Path : List (Mat (Fin 3) (Fin 4)) :=
  [![![true, true, false, false], ![true, false, true, false], ![false, false, false, true]],
   ![![true, false, true, false], ![true, true, false, false], ![false, false, false, true]],
   ![![true, false, false, true], ![true, true, false, false], ![false, false, true, false]],
   ![![true, true, false, false], ![true, false, false, true], ![false, false, true, false]],
   ![![true, false, true, false], ![true, false, false, true], ![false, true, false, false]],
   ![![true, false, false, true], ![true, false, true, false], ![false, true, false, false]],
   ![![false, true, false, true], ![true, false, true, false], ![true, false, false, false]],
   ![![false, false, true, true], ![true, true, false, false], ![true, false, false, false]],
   ![![true, false, false, true], ![false, true, true, false], ![true, false, false, false]],
   ![![true, false, true, false], ![false, true, false, true], ![true, false, false, false]],
   ![![false, true, true, false], ![true, false, false, true], ![true, false, false, false]],
   ![![true, true, false, false], ![false, false, true, true], ![true, false, false, false]]]

/-- **Example 6.2.**  For `R = (2,2,1)`, `S = (2,1,1,1)` and `L` = row 3 (index `2`):
the class has twelve matrices and is invariant-free; `G(R,S)` has a triangle; the realizable
patterns of `L` are the four singletons, and any two are adjacent in `Q_L` (so `Q_L = K₄`); the fiber
`F_{1}` (pattern `{0}` with columns indexed from `0`) is `J(4,2)`, and the other three fibers have two
matrices each; and the sequence printed in the paper is a Hamilton path of `G(R,S)`. -/
def Example62 : Prop :=
  Fintype.card (Cls R62 S62) = 12 ∧ IsInvariantFree R62 S62 ∧ HasTriangle (IG R62 S62) ∧
    (∀ p : Finset (Fin 4), Realizable R62 S62 2 p ↔ p.card = 1) ∧
    (∀ p q : {p : Finset (Fin 4) // Realizable R62 S62 2 p}, p ≠ q → (QL R62 S62 2).Adj p q) ∧
    Nonempty (fiberGraph R62 S62 2 {0} ≃g Brualdi.Johnson.Jgraph 4 2) ∧
    (∀ c : Fin 4, c ≠ 0 → Fintype.card (Fiber R62 S62 2 {c}) = 2) ∧
    ∃ (M N : Cls R62 S62) (w : (IG R62 S62).Walk M N),
      w.IsHamiltonian ∧ w.support.map Subtype.val = ex62Path

/-! ## Section 8 -/

/-- "It already fails for the degree sequence `(3,2,2,2,1)` at a suitable vertex": `d` has a
realization, and at some vertex the neighborhood family is not the basis family of a matroid. -/
def Remark8Five : Prop :=
  Nonempty (Realization (![3, 2, 2, 2, 1] : Fin 5 → ℕ)) ∧
    ∃ v : Fin 5, ¬ IsBasisFamily (NbhdFamily (![3, 2, 2, 2, 1] : Fin 5 → ℕ) v)

/-- "There are degree sequences on eleven vertices for which it fails at every vertex." -/
def Remark8Eleven : Prop :=
  ∃ d : Fin 11 → ℕ, Nonempty (Realization d) ∧ ∀ v, ¬ IsBasisFamily (NbhdFamily d v)

/-! ## Added after the statement audit of this file (2026-12-21)

An independent read of this file against the paper (by an AI reviewer, Claude) found no statement
false or vacuous.  These statements answer its minor points and its list of claims that had no formal
statement. -/

/-- The converse half of `BrualdiFirstQuestion`: a Hamilton cycle needs at least three vertices. -/
def BrualdiFirstQuestionConverse : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ),
    (∃ X : Cls r s, ∃ c : (IG r s).Walk X X, c.IsHamiltonianCycle) → 3 ≤ Fintype.card (Cls r s)

/-- "A product of bipartite graphs is bipartite", for any number of factors, each with at least
one vertex (the form used in Section 7 and Corollary 2.8). -/
def RemarkPiBoxBipartite : Prop :=
  ∀ (t : ℕ) (W : Fin t → Type) (G : ∀ k, SimpleGraph (W k)), (∀ k, Nonempty (W k)) →
    (IsBipartite (piBox G) ↔ ∀ k, IsBipartite (G k))

/-- The two encodings of "the bases of a matroid" agree: the paper's definition of Section 2.1
(`IsBasisFamily`, used for Section 8) and the structure `BaseFamily` (used by Lemma 4.3 and
Theorem 2.3). -/
def IsBasisFamilyIff : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Set (Finset α)),
    IsBasisFamily F ↔ ∃ B : BaseFamily α, ∀ X, B.Base X ↔ X ∈ F

/-- Section 2.2: "Two matrices of a class are adjacent in `G(R,S)` exactly when they differ in four
cells of this form", the four cells of a `2 × 2` submatrix. -/
def Fact22Adjacency : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (M N : Cls r s),
    (IG r s).Adj M N ↔ ∃ (i i' : ι) (j j' : κ), i ≠ i' ∧ j ≠ j' ∧
      ∀ a b, M.val a b ≠ N.val a b ↔ ((a = i ∨ a = i') ∧ (b = j ∨ b = j'))

/-- Section 2.4: a directed cycle of `Γ(M)` "alternates between rows and columns, and has length at
least 4". -/
def RemarkDirCycleLength : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Mat ι κ) (C : DirCycle M), 4 ≤ C.verts.length

/-- Proof of Proposition 2.7: the blocks "do not depend on the choice of `M`".  Any two families of
nonempty blocks on disjoint rows and disjoint columns whose union is the set of variable cells
consist of the same sets of cells. -/
def RemarkBlocksUnique : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (t t' : ℕ) (I : Fin t → Finset ι) (J : Fin t → Finset κ)
    (I' : Fin t' → Finset ι) (J' : Fin t' → Finset κ),
    Pairwise (fun k l => Disjoint (I k) (I l)) → Pairwise (fun k l => Disjoint (J k) (J l)) →
    Pairwise (fun k l => Disjoint (I' k) (I' l)) → Pairwise (fun k l => Disjoint (J' k) (J' l)) →
    (∀ k, (I k).Nonempty ∧ (J k).Nonempty) → (∀ k, (I' k).Nonempty ∧ (J' k).Nonempty) →
    (∀ i j, IsVariable r s i j ↔ ∃ k, i ∈ I k ∧ j ∈ J k) →
    (∀ i j, IsVariable r s i j ↔ ∃ k, i ∈ I' k ∧ j ∈ J' k) →
    Finset.univ.image (fun k => I k ×ˢ J k) = Finset.univ.image (fun k => I' k ×ˢ J' k)

/-- Section 3: "For `a = 2, 3` the graph `CT_a` is `K₂` or `K_{3,3}`" (the `K₂` half is in
`RemarkCT`). -/
def RemarkCT3 : Prop :=
  Nonempty (CompleteTranspositionGraph 3 ≃g completeBipartiteGraph (Fin 3) (Fin 3))

/-- Section 4: "two realizable patterns are adjacent in `Q_L` exactly when they differ in one
element", so `Q_L` is the basis graph on the patterns themselves. -/
def RemarkQLAdj : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p q : {p : Finset κ // Realizable r s L p}),
    (QL r s L).Adj p q ↔ (p.val \ q.val).card = 1

/-- Section 4: being an admissible partner "is symmetric". -/
def RemarkAdmissibleSymm : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W) (x y : W),
    IsAdmissiblePartner F x y → IsAdmissiblePartner F y x

/-- Example 6.2, continued.  The fibers `F_{2}, F_{3}, F_{4}` are "two matrices joined by an
interchange, a copy of `K₂`"; `G(R,S)` has 33 edges (Figure 3); and "the forced exit `(2|14)` has
two neighbors in `F_{1}`", namely `(1|24)` and `(1|14)` (entries 6 and 9 of `ex62Path`, 1-based). -/
def Example62More : Prop :=
  (∀ c : Fin 4, c ≠ 0 → Nonempty (fiberGraph R62 S62 2 {c} ≃g (⊤ : SimpleGraph (Fin 2)))) ∧
    Nat.card (IG R62 S62).edgeSet = 33 ∧
    ∀ X Y : Cls R62 S62, X.val = ex62Path[5]! → rowPattern Y.val 2 = {0} →
      ((IG R62 S62).Adj X Y ↔ Y.val = ex62Path[6]! ∨ Y.val = ex62Path[8]!)

/-! ## Added with the review of the revised manuscript (2026-12-21) -/

/-- Section 8: the matroid of Lemma 4.3 has a single component.  In an invariant-free class no
proper nonempty set `T` of columns meets every realizable pattern of a row in the same number of
elements.  Every basis of a matroid meets each component in the same number of elements
(Bondy–Ingleton, proof of Lemma 1), so the matroid is connected; with `n ≥ 3` columns it is not a
digon, and Bondy–Ingleton's theorem makes `Q_L` edge-pancyclic.  Those last two steps are
citations; this statement is the part the paper proves. -/
def RemarkPatternConnected : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι), IsInvariantFree r s →
    ∀ T : Finset κ, T.Nonempty → T ≠ Finset.univ →
      ∃ p q : Finset κ, Realizable r s L p ∧ Realizable r s L q ∧ (p ∩ T).card ≠ (q ∩ T).card

end Brualdi.InterchangeV5
