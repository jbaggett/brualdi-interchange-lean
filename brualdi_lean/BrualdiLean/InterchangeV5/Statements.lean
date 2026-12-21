/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Cited

/-!
# The numbered results of the v5 manuscript, stated

Statements first: every numbered result of the paper is a `Prop` here, and the proof
modules prove exactly these.  Nothing in this file is proved or assumed; it only names statements.
Rows are stated; the column versions follow by transposition (`Fact22Transpose`).

Not stated here (yet): Corollary 1.3 (split graphs), which needs degree sequences and 2-switches, and
Example 6.2, a worked instance.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-! ## Section 1 -/

/-- **Theorem 1.1.**  If `𝒜(R,S)` is nonempty, `G(R,S)` is maximally Hamiltonian. -/
def Theorem11 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Nonempty (Cls r s) → IsMH (IG r s)

/-- **Theorem 1.1** for `Brualdi.flipGraph` of `Basic.lean`: the statement of the v4 development's
`Brualdi.Ledger.brualdi_MH`.  The empty class needs no hypothesis (its graph is vacuously
Hamilton-connected). -/
def Theorem11Fin : Prop :=
  ∀ {m n : ℕ} (r : Fin m → ℕ) (s : Fin n → ℕ), IsMH (Brualdi.flipGraph r s)

/-- **Corollary 1.2.**  If `𝒜(R,S)` has at least three matrices, every edge of `G(R,S)` lies on a
Hamilton cycle. -/
def Corollary12 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), 3 ≤ Fintype.card (Cls r s) →
    ∀ X Y : Cls r s, (IG r s).Adj X Y →
      ∃ c : (IG r s).Walk X X, c.IsHamiltonianCycle ∧ s(X, Y) ∈ c.edges

/-! ## Section 2.2: facts about classes -/

/-- Transposition is an isomorphism `G(R,S) ≅ G(S,R)`. -/
def Fact22Transpose : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ),
    ∃ e : IG r s ≃g IG s r, ∀ M, (e M).val = transposeMat M.val

/-- Complementation is an isomorphism onto the class with row sums `n - rᵢ` and column sums
`m - sⱼ`.  (Nonemptiness keeps the truncated subtraction honest.) -/
def Fact22Complement : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Nonempty (Cls r s) →
    ∃ e : IG r s ≃g IG (fun i => Fintype.card κ - r i) (fun j => Fintype.card ι - s j),
      ∀ M, (e M).val = complMat M.val

/-- If `s_c = s_d`, exchanging columns `c` and `d` is an automorphism of `G(R,S)`. -/
def Fact22ColSwap : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (c d : κ), s c = s d →
    ∃ e : IG r s ≃g IG r s, ∀ M, (e M).val = fun i j => M.val i (Equiv.swap c d j)

/-- The `a × a` permutation matrices: `G(R,S) ≅ CT_a` when `R = S = (1,…,1)`. -/
def Fact22Permutation : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : ℕ),
    Fintype.card ι = a → Fintype.card κ = a →
    Nonempty (IG (fun _ : ι => 1) (fun _ : κ => 1) ≃g CompleteTranspositionGraph a)

/-- Two rows and all column sums `1`: `G(R,S) ≅ J(n, r₁)`. -/
def Fact22Johnson : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Fintype.card ι = 2 → (∀ j, s j = 1) → Nonempty (Cls r s) →
    ∀ i₀ : ι, Nonempty (IG r s ≃g Brualdi.Johnson.Jgraph (Fintype.card κ) (r i₀))

/-! ## Section 2.4: invariant cells and the block decomposition -/

/-- **Lemma 2.5.**  (a) Changing the entries of `M` on the cells of a directed cycle of `Γ(M)` stays
in the class.  (b) The cells where two matrices of the class differ are the cells of a family of
arc-disjoint directed cycles of `Γ(M)`. -/
def Lemma25 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (M : Mat ι κ), HasMargins r s M →
    (∀ C : DirCycle M, HasMargins r s (flipOn M C.cells)) ∧
    (∀ N : Mat ι κ, HasMargins r s N →
      ∃ Cs : List (DirCycle M), (Cs.map DirCycle.cells).Pairwise Disjoint ∧
        ∀ i j, (M i j ≠ N i j ↔ ∃ C ∈ Cs, (i, j) ∈ C.cells))

/-- **Lemma 2.6.**  For `M` in the class, the cell `(i,j)` is variable iff row `i` and column `j`
lie in the same strong component of `Γ(M)`. -/
def Lemma26 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (M : Cls r s) (i : ι) (j : κ),
    IsVariable r s i j ↔ SameStrongComponent M.val (.inl i) (.inr j)

/-- **Proposition 2.7** (block decomposition).  A class with at least two matrices has blocks
`I₁ × J₁, …, I_t × J_t`, `t ≥ 1`, with pairwise disjoint row sets and column sets, such that
(a) the variable cells are exactly the cells of the blocks, and every `I_k`, `J_k` has at least two
elements; (b) the restrictions `M[I_k,J_k]` all have the same margins `R_k`, `S_k`; (c) restriction
is an isomorphism `G(R,S) ≅ G(R₁,S₁) □ ⋯ □ G(R_t,S_t)`; (d) every block class is invariant-free. -/
def Proposition27 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), 2 ≤ Fintype.card (Cls r s) →
    ∃ (t : ℕ) (I : Fin t → Finset ι) (J : Fin t → Finset κ),
      1 ≤ t ∧
      (∀ k l, k ≠ l → Disjoint (I k) (I l) ∧ Disjoint (J k) (J l)) ∧
      (∀ i j, IsVariable r s i j ↔ ∃ k, i ∈ I k ∧ j ∈ J k) ∧
      (∀ k, 2 ≤ (I k).card ∧ 2 ≤ (J k).card) ∧
      ∃ (R : ∀ k, I k → ℕ) (S : ∀ k, J k → ℕ),
        (∀ (M : Cls r s) (k : Fin t), HasMargins (R k) (S k) (fun i j => M.val i.1 j.1)) ∧
        (∃ e : IG r s ≃g piBox (fun k => IG (R k) (S k)),
          ∀ (M : Cls r s) (k : Fin t), ((e M) k).val = fun i j => M.val i.1 j.1) ∧
        (∀ k, IsInvariantFree (R k) (S k))

/-- **Corollary 2.8.**  A nonempty class with bipartite interchange graph has
`G(R,S) ≅ CT_{a₁} □ ⋯ □ CT_{a_t}`, `t ≥ 0`, every `a_k ≥ 2`, and `t ≥ 1` if the class has at least
two matrices. -/
def Corollary28 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), Nonempty (Cls r s) → IsBipartite (IG r s) →
    ∃ (t : ℕ) (a : Fin t → ℕ), (∀ k, 2 ≤ a k) ∧ (2 ≤ Fintype.card (Cls r s) → 1 ≤ t) ∧
      Nonempty (IG r s ≃g piBox (fun k => CompleteTranspositionGraph (a k)))

/-! ## Section 3: Cartesian products and bipartite interchange graphs -/

/-- **Lemma 3.1.**  If `A` has a Hamilton path and `H` is Hamilton-connected with at least three
vertices, then `A □ H` is Hamilton-connected. -/
def Lemma31 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : SimpleGraph V) (H : SimpleGraph W),
    HasHamiltonPath A → IsHamConnected H → 3 ≤ Fintype.card W → IsHamConnected (A □ H)

/-- **Lemma 3.2.**  The product of two Hamilton-laceable graphs, each with at least two vertices,
is Hamilton-laceable. -/
def Lemma32 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : SimpleGraph V) (H : SimpleGraph W),
    IsHL A → IsHL H → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W → IsHL (A □ H)

/-- **Proposition 3.3.**  For `a ≥ 2`, `CT_a` is Hamilton-laceable. -/
def Proposition33 : Prop :=
  ∀ a : ℕ, 2 ≤ a → IsHL (CompleteTranspositionGraph a)

/-- **Corollary 3.4.**  Every bipartite interchange graph with at least two vertices is
Hamilton-laceable. -/
def Corollary34 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), IsBipartite (IG r s) → 2 ≤ Fintype.card (Cls r s) → IsHL (IG r s)

/-! ## Section 4: fibers and the line quotient (row `L`) -/

/-- **(F1).**  For a realizable pattern `p` of row `L`, deleting row `L` is an isomorphism from the
fiber `F_p` onto `G(R', S - 𝟏_p)`. -/
def ObservationF1 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p : Finset κ), Realizable r s L p →
    ∃ e : fiberGraph r s L p ≃g
        IG (fun i : {i : ι // i ≠ L} => r i.1) (fun j => s j - if j ∈ p then 1 else 0),
      ∀ X, (e X).val = fun i j => X.val.val i.1 j

/-- **(F2).**  If an edge joins `F_p` and `F_q` with `p ≠ q`, its interchange involves row `L` and
two columns `c ∈ p \ q` and `d ∈ q \ p`, so `q = p - c + d`. -/
def ObservationF2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (X Y : Cls r s), (IG r s).Adj X Y →
    rowPattern X.val L ≠ rowPattern Y.val L →
    ∃ (c d : κ) (w : ι), w ≠ L ∧ c ∈ rowPattern X.val L ∧ c ∉ rowPattern Y.val L ∧
      d ∈ rowPattern Y.val L ∧ d ∉ rowPattern X.val L ∧
      rowPattern Y.val L = insert d ((rowPattern X.val L).erase c) ∧
      Y.val = flipOn X.val {(L, c), (L, d), (w, c), (w, d)}

/-- **Lemma 4.1.**  Let `p` be a realizable pattern of `L`, `c ∈ p`, `d ∉ p`, `q = p - c + d`,
`δ = s_d - s_c + 1`, and `X ∈ F_p`.  (a) `n₀₁(X) - n₁₀(X) = δ`.  (b) The neighbors of `X` in `F_q`
are the matrices obtained from `X` by an interchange on rows `L`, `w` and columns `c`, `d`, where
`w ≠ L` has `X_wc = 0` and `X_wd = 1`; there are `n₀₁(X)` of them, and any two are adjacent. -/
def Lemma41 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (c d : κ) (X : Cls r s),
    c ∈ rowPattern X.val L → d ∉ rowPattern X.val L →
    ((n01 L c d X.val : ℤ) - n10 L c d X.val = (s d : ℤ) - s c + 1) ∧
    (∀ Y : Cls r s, ((IG r s).Adj X Y ∧
        rowPattern Y.val L = insert d ((rowPattern X.val L).erase c)) ↔
      ∃ w : ι, w ≠ L ∧ X.val w c = false ∧ X.val w d = true ∧
        Y.val = flipOn X.val {(L, c), (L, d), (w, c), (w, d)}) ∧
    Nat.card {Y : Cls r s // (IG r s).Adj X Y ∧
        rowPattern Y.val L = insert d ((rowPattern X.val L).erase c)} = n01 L c d X.val ∧
    (∀ Y Y' : Cls r s,
        (IG r s).Adj X Y → rowPattern Y.val L = insert d ((rowPattern X.val L).erase c) →
        (IG r s).Adj X Y' → rowPattern Y'.val L = insert d ((rowPattern X.val L).erase c) →
        Y ≠ Y' → (IG r s).Adj Y Y')

/-- **Corollary 4.2.**  Let `p` be realizable, `c ∈ p`, `d ∉ p`, `q = p - c + d`.  (a) If
`s_d ≥ s_c`, every matrix of `F_p` has a neighbor in `F_q` (so `q` is realizable).  (b) If `q` is
realizable, `p` and `q` are adjacent in `Q_L`. -/
def Corollary42 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p : Finset κ) (c d : κ),
    Realizable r s L p → c ∈ p → d ∉ p →
    (s c ≤ s d → ∀ X : Cls r s, rowPattern X.val L = p →
      ∃ Y : Cls r s, (IG r s).Adj X Y ∧ rowPattern Y.val L = insert d (p.erase c)) ∧
    (∀ (hp : Realizable r s L p) (hq : Realizable r s L (insert d (p.erase c))),
      (QL r s L).Adj ⟨p, hp⟩ ⟨insert d (p.erase c), hq⟩)

/-- **Lemma 4.3.**  The realizable patterns of `L` are the bases of a matroid. -/
def Lemma43 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι), Nonempty (Cls r s) →
    ∃ B : BaseFamily κ, ∀ p, B.Base p ↔ Realizable r s L p

/-- **Corollary 4.4.**  `Q_L` is the basis graph of a matroid; if it is not bipartite, it is
Hamilton-connected. -/
def Corollary44 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι), Nonempty (Cls r s) →
    (∃ B : BaseFamily κ, Nonempty (QL r s L ≃g basisGraph B)) ∧
    (¬ IsBipartite (QL r s L) → IsHamConnected (QL r s L))

/-- **Lemma 4.5.**  If `𝒜(R,S)` is invariant-free with `n ≥ 3`, `Q_L` contains a triangle. -/
def Lemma45 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι), IsInvariantFree r s → 3 ≤ Fintype.card κ →
    HasTriangle (QL r s L)

/-- Section 4, after the definition of admissible partners: a maximally Hamiltonian fiber has a
Hamilton path from `x` to each admissible partner of `x` (the one-vertex path when `|F| = 1`). -/
def AdmissiblePath : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) (x y : W),
    IsMH F → IsAdmissiblePartner F x y → HasHamPath F x y

/-- **Lemma 4.6.**  Let `p`, `q` be adjacent in `Q_L` and `x ∈ F_p`.  (a) Some admissible partner
`y` of `x` in `F_p` has a neighbor in `F_q`.  (b) If `F_q` is not bipartite, then for every
`z ∈ F_q` some admissible partner `y` of `x` in `F_p` has a neighbor in `F_q` other than `z`. -/
def Lemma46 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (p q : {p : Finset κ // Realizable r s L p}),
    (QL r s L).Adj p q → ∀ x : Fiber r s L p.val,
    (∃ y : Fiber r s L p.val, IsAdmissiblePartner (fiberGraph r s L p.val) x y ∧
        ∃ Y : Cls r s, rowPattern Y.val L = q.val ∧ (IG r s).Adj y.val Y) ∧
    (¬ IsBipartite (fiberGraph r s L q.val) → ∀ z : Cls r s, rowPattern z.val L = q.val →
      ∃ y : Fiber r s L p.val, IsAdmissiblePartner (fiberGraph r s L p.val) x y ∧
        ∃ Y : Cls r s, rowPattern Y.val L = q.val ∧ Y ≠ z ∧ (IG r s).Adj y.val Y)

/-! ## Section 5: triangles and the choice of the line -/

/-- **Lemma 5.1.**  (a) The support of a triangle is the six cells of two rows and three columns,
or of three rows and two columns.  (b) In the first case the two rows form a wide pair in each
matrix of the triangle; in the second case the two columns do.  (c) Conversely, if two rows (two
columns) of `M` form a wide pair, `M` lies in a triangle whose support lies in those two rows
(columns). -/
def Lemma51 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ),
    (∀ X₀ X₁ X₂ : Cls r s, (IG r s).Adj X₀ X₁ → (IG r s).Adj X₁ X₂ → (IG r s).Adj X₀ X₂ →
      ∃ (U : Finset ι) (C : Finset κ),
        ((U.card = 2 ∧ C.card = 3) ∨ (U.card = 3 ∧ C.card = 2)) ∧
        triSupport X₀.val X₁.val X₂.val = U ×ˢ C ∧
        (U.card = 2 → ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
          WideRows X₀.val u v ∧ WideRows X₁.val u v ∧ WideRows X₂.val u v) ∧
        (C.card = 2 → ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
          WideCols X₀.val c c' ∧ WideCols X₁.val c c' ∧ WideCols X₂.val c c')) ∧
    (∀ (M : Cls r s) (u v : ι), WideRows M.val u v →
      ∃ X₁ X₂ : Cls r s, (IG r s).Adj M X₁ ∧ (IG r s).Adj X₁ X₂ ∧ (IG r s).Adj M X₂ ∧
        ∀ c ∈ triSupport M.val X₁.val X₂.val, c.1 = u ∨ c.1 = v) ∧
    (∀ (M : Cls r s) (c c' : κ), WideCols M.val c c' →
      ∃ X₁ X₂ : Cls r s, (IG r s).Adj M X₁ ∧ (IG r s).Adj X₁ X₂ ∧ (IG r s).Adj M X₂ ∧
        ∀ e ∈ triSupport M.val X₁.val X₂.val, e.2 = c ∨ e.2 = c')

/-- **Lemma 5.2.**  Let `𝒜(R,S)` be invariant-free with `m, n ≥ 3` and `G(R,S)` not bipartite.  For
distinct `M`, `N` there is a line `L` on which `M` and `N` have different patterns and a triangle
that does not meet `L`; in particular the fiber of `L` containing that triangle is not bipartite. -/
def Lemma52 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), IsInvariantFree r s → 3 ≤ Fintype.card ι → 3 ≤ Fintype.card κ →
    ¬ IsBipartite (IG r s) → ∀ M N : Cls r s, M ≠ N →
    (∃ L : ι, rowPattern M.val L ≠ rowPattern N.val L ∧
      ∃ X₀ X₁ X₂ : Cls r s, (IG r s).Adj X₀ X₁ ∧ (IG r s).Adj X₁ X₂ ∧ (IG r s).Adj X₀ X₂ ∧
        (∀ e ∈ triSupport X₀.val X₁.val X₂.val, e.1 ≠ L) ∧
        ¬ IsBipartite (fiberGraph r s L (rowPattern X₀.val L))) ∨
    (∃ L : κ, colPattern M.val L ≠ colPattern N.val L ∧
      ∃ X₀ X₁ X₂ : Cls r s, (IG r s).Adj X₀ X₁ ∧ (IG r s).Adj X₁ X₂ ∧ (IG r s).Adj X₀ X₂ ∧
        (∀ e ∈ triSupport X₀.val X₁.val X₂.val, e.2 ≠ L) ∧
        ¬ IsBipartite (fiberGraph s r L (rowPattern (transposeMat X₀.val) L)))

/-! ## Section 6 -/

/-- **Theorem 6.1.**  Let `𝒜(R,S)` be invariant-free with `G(R,S)` not bipartite, and suppose the
interchange graph of every nonempty class with fewer matrices is maximally Hamiltonian.  Then
`G(R,S)` is Hamilton-connected. -/
def Theorem61 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ), IsInvariantFree r s → ¬ IsBipartite (IG r s) →
    MHBelow (Fintype.card (Cls r s)) → IsHamConnected (IG r s)

end Brualdi.InterchangeV5
