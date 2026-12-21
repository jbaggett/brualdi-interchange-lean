/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Defs
import BrualdiLean.InterchangeV5.Literature.Ryser
import BrualdiLean.InterchangeV5.Literature.Brualdi634
import BrualdiLean.InterchangeV5.Literature.Alspach
import BrualdiLean.InterchangeV5.Literature.NaddefPulleyblank

/-!
# The four cited theorems (Section 2.3 of the v5 manuscript)

The paper cites four published theorems.  Each is stated here as the manuscript states it in
Section 2.3, with the standing conventions of its source made explicit.  These statements were
first AXIOMS, audited against the sources.  Proofs from Lean's foundations have since replaced all
four, under the same names and with the same statements, so no module downstream changed.  This
file declares no axiom.

| name | manuscript | source | status |
|---|---|---|---|
| `ryser_connected` | Theorem 2.1 | Ryser 1957, Theorem 3.1 | PROVED, `Literature/Ryser.lean` |
| `brualdi_6_3_4` | Theorem 2.2 | Brualdi, *Combinatorial Matrix Classes* (2006), Theorem 6.3.4 | PROVED, `Literature/Brualdi634.lean` |
| `naddef_pulleyblank` | Theorem 2.3 | Naddef–Pulleyblank 1981, Corollary 3.3.2 | PROVED, `Literature/NaddefPulleyblank.lean` |
| `alspach_johnson` | Theorem 2.4 | Alspach 2012, Theorem 1.1 | PROVED, `Literature/Alspach.lean` |

The older development (`Ledger.lean`) carries seven cited axioms.  Two of them, Brualdi–Manber's
Theorem 9 and the dimension bound of Brualdi §9.13, are not used by the v5 proof, and the two halves
of Brualdi's Theorem 6.3.4 that it split across two axioms are one axiom here.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-- **Theorem 2.1** (Ryser 1957, Theorem 3.1).  Any two matrices of a class are joined by a sequence
of interchanges: `G(R,S)` is connected.  Ryser states it for `m × n` matrices; the row and column
index sets here are arbitrary finite types, which changes nothing. -/
theorem ryser_connected (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (hne : Nonempty (Cls r s)) : (IG r s).Connected :=
  ryser_connected_proof ι κ r s hne

/-- **Theorem 2.2** (Brualdi 2006, Theorem 6.3.4).  Verbatim: "Let R and S be nonnegative integral
vectors such that A(R,S) is nonempty and does not have any invariant positions.  The following are
equivalent: (i) G(R,S) is bipartite; (ii) G(R,S) does not have any cycles of length 3; (iii) m = n,
and either R = S = (1,1,…,1) or R = S = (n−1,n−1,…,n−1)."

**Guard.**  `Nonempty ι` and `Nonempty κ` (that is, `m, n ≥ 1`) are the book's standing convention
made explicit.  Without them the literal statement is false: for `m = 0 < n` the class consists of
the empty matrix, has no positions at all, and its one-vertex graph is bipartite, while `m ≠ n`.
For `m, n ≥ 1` a nonempty class with no invariant position has at least two matrices.

Checked by brute force, 2026-12-21, on every class with at most 20 cells: 17,990 invariant-free
classes, no exception to either equivalence. -/
theorem brualdi_6_3_4 (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (hι : Nonempty ι) (hκ : Nonempty κ)
    (hIF : IsInvariantFree r s) :
    (IsBipartite (IG r s) ↔ ¬ HasTriangle (IG r s)) ∧
    (IsBipartite (IG r s) ↔
      Fintype.card ι = Fintype.card κ ∧
        (((∀ i, r i = 1) ∧ (∀ j, s j = 1)) ∨
          ((∀ i, r i = Fintype.card κ - 1) ∧ (∀ j, s j = Fintype.card κ - 1)))) :=
  brualdi_6_3_4_of_ryser ryser_connected_proof ι κ r s hι hκ hIF

/-- **Theorem 2.3** (Naddef–Pulleyblank 1981, Corollary 3.3.2).  The basis graph of a matroid is
either a hypercube or Hamilton-connected.  They state it for the graph of the polytope spanned by
the incidence vectors of the bases, and note (p. 309) that two bases are adjacent on it exactly when
they differ in one element; that graph is `basisGraph`. -/
theorem naddef_pulleyblank (α : Type) [Fintype α] [DecidableEq α] (B : BaseFamily α) :
    (∃ t : ℕ, Nonempty (basisGraph B ≃g hypercube t)) ∨ IsHamConnected (basisGraph B) :=
  naddef_pulleyblank_proof α B

/-- **Theorem 2.4** (Alspach 2012, Theorem 1.1).  Every Johnson graph `J(n,k)`, `0 ≤ k ≤ n`, is
Hamilton-connected.  (`Jgraph n k` has one vertex when `k = 0` or `k = n`.) -/
theorem alspach_johnson (n k : ℕ) (hk : k ≤ n) : IsHamConnected (Brualdi.Johnson.Jgraph n k) :=
  alspach_johnson_proof n k hk

end Brualdi.InterchangeV5
