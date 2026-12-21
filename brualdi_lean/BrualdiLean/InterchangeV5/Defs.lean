/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.ColemanDefs
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Interchange graphs, v5 route: definitions

This directory formalizes the proofs of the paper *Interchange graphs of (0,1)-matrices are maximally
Hamiltonian* (J. S. Baggett and H. Yan) in its version of December 2026, which follows arXiv v4
(arXiv:2607.13165).  An earlier formalization, of the arguments of arXiv v1-v4, is in the companion
repository at the tag `arxiv-v3`.

**Index types.**  A class of (0,1)-matrices is indexed here by arbitrary finite types of rows `ι` and
columns `κ`, not by `Fin m` and `Fin n`.  Fibers (delete one row) and blocks (restrict to a set of
rows and a set of columns) are then classes of the same kind, with no reindexing.  The paper's
`m × n` matrices are the case `ι = Fin m`, `κ = Fin n`, and `Main.lean` proves the main theorem for
`Brualdi.flipGraph`, the definition of `Basic.lean`.

**Hamiltonicity.**  `HasHamPath`, `IsHamConnected`, `IsHamLaceable`, `IsMH` and `IsProper2Coloring`
are those of `ColemanDefs.lean` (namespace `Brualdi.Ledger`), so the main theorem has literally the
statement of the v4 development's `Brualdi.Ledger.brualdi_MH`.  `ColemanDefs.lean` is a definitions
file with no axioms; nothing from Coleman et al. is used.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-! ## Graphs (Section 2.1) -/

section Graphs

variable {V : Type*}

/-- `G` is bipartite: it has a proper 2-coloring. -/
def IsBipartite (G : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, IsProper2Coloring G col

/-- `G` has a Hamilton path (between some two vertices, possibly equal when `G` has one vertex). -/
def HasHamiltonPath [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ u v : V, HasHamPath G u v

/-- Section 1: a *connected* bipartite graph is Hamilton-laceable if every two vertices in different
color classes are joined by a Hamilton path. -/
def IsHL [DecidableEq V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ col : V → Bool, IsProper2Coloring G col ∧ IsHamLaceable G col

/-- `G` contains a triangle (a cycle of length 3). -/
def HasTriangle (G : SimpleGraph V) : Prop :=
  ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

/-- The Cartesian product of a family of graphs `G k`, `k : T`: two tuples are adjacent when they
differ in exactly one coordinate and are adjacent there.  For `T = Fin 0` it is `K₁`. -/
def piBox {T : Type} {W : T → Type} (G : ∀ k, SimpleGraph (W k)) : SimpleGraph (∀ k, W k) :=
  SimpleGraph.fromRel (fun f g => ∃ k, (G k).Adj (f k) (g k) ∧ ∀ l, l ≠ k → f l = g l)

/-- The hypercube `Q_t`: `t`-bit words, adjacent when they differ in exactly one bit. -/
def hypercube (t : ℕ) : SimpleGraph (Fin t → Bool) :=
  SimpleGraph.fromRel (fun x y => (Finset.univ.filter (fun i => x i ≠ y i)).card = 1)

end Graphs

/-! ## Matroids, through their bases (Section 2.1) -/

/-- A nonempty family of subsets of a finite set satisfying the basis-exchange axiom: for bases
`A`, `B` and `e ∈ A \ B` there is `f ∈ B \ A` with `A - e + f` a basis. -/
structure BaseFamily (α : Type) [Fintype α] [DecidableEq α] where
  Base : Finset α → Prop
  exists_base : ∃ B, Base B
  exchange : ∀ {A B : Finset α} {e : α}, Base A → Base B → e ∈ A → e ∉ B →
      ∃ f ∈ B, f ∉ A ∧ Base (insert f (A.erase e))

/-- The basis graph: two bases are adjacent when `|B \ B'| = 1`. -/
def basisGraph {α : Type} [Fintype α] [DecidableEq α] (B : BaseFamily α) :
    SimpleGraph {X : Finset α // B.Base X} :=
  SimpleGraph.fromRel (fun X Y => (X.val \ Y.val).card = 1)

/-! ## Classes of matrices (Section 2.2) -/

section Matrices

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A (0,1)-matrix with rows indexed by `ι` and columns by `κ`. -/
abbrev Mat (ι κ : Type) := ι → κ → Bool

/-- The pattern of row `i`: the columns in which it has a `1`. -/
def rowPattern (M : Mat ι κ) (i : ι) : Finset κ :=
  Finset.univ.filter (fun j => M i j = true)

/-- The pattern of column `j`: the rows in which it has a `1`. -/
def colPattern (M : Mat ι κ) (j : κ) : Finset ι :=
  Finset.univ.filter (fun i => M i j = true)

/-- `M` has row sums `r` and column sums `s`. -/
def HasMargins (r : ι → ℕ) (s : κ → ℕ) (M : Mat ι κ) : Prop :=
  (∀ i, (rowPattern M i).card = r i) ∧ (∀ j, (colPattern M j).card = s j)

instance instDecidableHasMargins (r : ι → ℕ) (s : κ → ℕ) : DecidablePred (HasMargins r s) :=
  fun M => by unfold HasMargins; infer_instance

/-- The class `𝒜(R,S)`. -/
abbrev Cls (r : ι → ℕ) (s : κ → ℕ) : Type := {M : Mat ι κ // HasMargins r s M}

/-- One oriented interchange sends `M` to `M'`: in rows `i ≠ i'` and columns `j ≠ j'` the submatrix
`[[1,0],[0,1]]` becomes `[[0,1],[1,0]]`, and every other entry is unchanged.  This is
`Brualdi.Interchange` of `Basic.lean` with `Fin m`, `Fin n` replaced by `ι`, `κ`. -/
def Interchange (M M' : Mat ι κ) : Prop :=
  ∃ (i i' : ι) (j j' : κ), i ≠ i' ∧ j ≠ j' ∧
    M i j = true ∧ M i' j' = true ∧ M i j' = false ∧ M i' j = false ∧
    M' i j = false ∧ M' i' j' = false ∧ M' i j' = true ∧ M' i' j = true ∧
    (∀ a b, ¬ ((a = i ∨ a = i') ∧ (b = j ∨ b = j')) → M' a b = M a b)

/-- The interchange graph `G(R,S)`. -/
def IG (r : ι → ℕ) (s : κ → ℕ) : SimpleGraph (Cls r s) :=
  SimpleGraph.fromRel (fun M M' => Interchange M.val M'.val)

/-- The cell `(i,j)` is variable: two matrices of the class differ there. -/
def IsVariable (r : ι → ℕ) (s : κ → ℕ) (i : ι) (j : κ) : Prop :=
  ∃ M N : Cls r s, M.val i j ≠ N.val i j

/-- The class is invariant-free: nonempty, with no invariant cells. -/
def IsInvariantFree (r : ι → ℕ) (s : κ → ℕ) : Prop :=
  Nonempty (Cls r s) ∧ ∀ i j, IsVariable r s i j

/-- The transpose of a matrix. -/
def transposeMat (M : Mat ι κ) : Mat κ ι := fun j i => M i j

/-- The complement of a matrix. -/
def complMat (M : Mat ι κ) : Mat ι κ := fun i j => !M i j

/-! ## The alternating digraph `Γ(M)` (Section 2.4) -/

/-- The arcs of `Γ(M)`, on the rows and columns: row `i → ` column `j` when `M i j = 1`, and
column `j →` row `i` when `M i j = 0`. -/
def GammaArc (M : Mat ι κ) : ι ⊕ κ → ι ⊕ κ → Prop
  | .inl i, .inr j => M i j = true
  | .inr j, .inl i => M i j = false
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

/-- The cell of the arc between a row and a column, in either direction. -/
def arcCell : ι ⊕ κ → ι ⊕ κ → Option (ι × κ)
  | .inl i, .inr j => some (i, j)
  | .inr j, .inl i => some (i, j)
  | .inl _, .inl _ => none
  | .inr _, .inr _ => none

/-- A directed cycle of `Γ(M)`: a list of distinct vertices `v₀, …, v_{k-1}`, `k ≥ 2`, with an arc
from each `vₜ` to `v_{t+1}` and from `v_{k-1}` to `v₀`.  (A directed cycle visits no vertex twice.) -/
structure DirCycle (M : Mat ι κ) where
  verts : List (ι ⊕ κ)
  nodup : verts.Nodup
  two_le : 2 ≤ verts.length
  arcs : ∀ p ∈ verts.zip (verts.rotate 1), GammaArc M p.1 p.2

/-- The cells of a directed cycle: the cells of its arcs. -/
def DirCycle.cells {M : Mat ι κ} (C : DirCycle M) : Finset (ι × κ) :=
  ((C.verts.zip (C.verts.rotate 1)).filterMap (fun p => arcCell p.1 p.2)).toFinset

/-- Change the entries of `M` in the cells of `S`. -/
def flipOn (M : Mat ι κ) (S : Finset (ι × κ)) : Mat ι κ :=
  fun i j => if (i, j) ∈ S then !M i j else M i j

/-- `x` and `y` lie in the same strong component of `Γ(M)` (for distinct `x`, `y`). -/
def SameStrongComponent (M : Mat ι κ) (x y : ι ⊕ κ) : Prop :=
  Relation.TransGen (GammaArc M) x y ∧ Relation.TransGen (GammaArc M) y x

/-! ## Fibers and the line quotient (Section 4), for a row `L` -/

/-- `p` is a realizable pattern of row `L`. -/
def Realizable (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p : Finset κ) : Prop :=
  ∃ M : Cls r s, rowPattern M.val L = p

/-- The fiber `F_p` of row `L`: the matrices whose row `L` has pattern `p`. -/
abbrev Fiber (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p : Finset κ) : Type :=
  {M : Cls r s // rowPattern M.val L = p}

/-- The fiber as an induced subgraph of `G(R,S)`. -/
def fiberGraph (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p : Finset κ) : SimpleGraph (Fiber r s L p) :=
  (IG r s).comap Subtype.val

/-- The quotient `Q_L`: realizable patterns, adjacent when distinct and joined by an edge of
`G(R,S)` between their fibers. -/
def QL (r : ι → ℕ) (s : κ → ℕ) (L : ι) : SimpleGraph {p : Finset κ // Realizable r s L p} :=
  SimpleGraph.fromRel (fun p q => ∃ X Y : Cls r s,
    rowPattern X.val L = p.val ∧ rowPattern Y.val L = q.val ∧ (IG r s).Adj X Y)

/-- `n₀₁(X)`: rows other than `L` with entries `0, 1` in columns `c, d`. -/
def n01 (L : ι) (c d : κ) (X : Mat ι κ) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ L ∧ X w c = false ∧ X w d = true)).card

/-- `n₁₀(X)`: rows other than `L` with entries `1, 0` in columns `c, d`. -/
def n10 (L : ι) (c d : κ) (X : Mat ι κ) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ L ∧ X w c = true ∧ X w d = false)).card

/-- Section 4: `y` is an admissible partner of `x` in a graph `F` (a fiber). -/
def IsAdmissiblePartner {W : Type} [Fintype W] (F : SimpleGraph W) (x y : W) : Prop :=
  (Fintype.card W = 1 ∧ y = x) ∨
  (IsBipartite F ∧ 2 ≤ Fintype.card W ∧ ∀ col : W → Bool, IsProper2Coloring F col → col x ≠ col y) ∨
  (¬ IsBipartite F ∧ y ≠ x)

/-! ## Triangles and wide pairs (Section 5) -/

/-- The support of three matrices: the cells in which they do not all agree. -/
def triSupport (X₀ X₁ X₂ : Mat ι κ) : Finset (ι × κ) :=
  Finset.univ.filter (fun c => ¬ (X₀ c.1 c.2 = X₁ c.1 c.2 ∧ X₁ c.1 c.2 = X₂ c.1 c.2))

/-- Rows `u`, `v` of `M` form a wide pair: each has a `1` where the other has a `0`, and they differ
in at least three columns. -/
def WideRows (M : Mat ι κ) (u v : ι) : Prop :=
  (∃ j, M u j = true ∧ M v j = false) ∧ (∃ j, M v j = true ∧ M u j = false) ∧
    3 ≤ (Finset.univ.filter (fun j => M u j ≠ M v j)).card

/-- Columns `c`, `c'` of `M` form a wide pair. -/
def WideCols (M : Mat ι κ) (c c' : κ) : Prop :=
  (∃ i, M i c = true ∧ M i c' = false) ∧ (∃ i, M i c' = true ∧ M i c = false) ∧
    3 ≤ (Finset.univ.filter (fun i => M i c ≠ M i c')).card

end Matrices

/-- The induction hypothesis of Theorem 6.1 and Section 7: the interchange graph of every nonempty
class with fewer than `N` matrices is maximally Hamiltonian. -/
def MHBelow (N : ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Nonempty (Cls r s) → Fintype.card (Cls r s) < N → IsMH (IG r s)

end Brualdi.InterchangeV5
