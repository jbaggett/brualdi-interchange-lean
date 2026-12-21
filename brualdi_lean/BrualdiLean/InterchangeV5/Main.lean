/-
Copyright (c) 2026 Jeff Baggett. All rights reserved.
-/
import BrualdiLean.InterchangeV5.Gamma
import BrualdiLean.InterchangeV5.Blocks
import BrualdiLean.InterchangeV5.ClassIsos
import BrualdiLean.InterchangeV5.Products
import BrualdiLean.InterchangeV5.CTLaceable
import BrualdiLean.InterchangeV5.Fibers
import BrualdiLean.InterchangeV5.Matroid
import BrualdiLean.InterchangeV5.StepLemma
import BrualdiLean.InterchangeV5.Triangles
import BrualdiLean.InterchangeV5.Gluing
import BrualdiLean.InterchangeV5.Assembly
import BrualdiLean.InterchangeV5.Realization
import BrualdiLean.InterchangeV5.Example62
import BrualdiLean.InterchangeV5.Remarks
import BrualdiLean.InterchangeV5.DegreeSequences
import BrualdiLean.InterchangeV5.Coverage
import BrualdiLean.InterchangeV5.Connectivity

/-!
# The main theorem of the v5 paper

Each section of the paper is proved in its own module, against the fixed statements in
`Statements.lean`. The modules prove some results outright and others conditionally on the
statements they use (the `_of` theorems). This file discharges every hypothesis and states the
paper's results unconditionally, in the order the paper proves them.

The only axioms in the trace of `theorem11` are Lean's three foundations (`propext`,
`Classical.choice`, `Quot.sound`) and the four published theorems in `Cited.lean`: Ryser,
Brualdi's Theorem 6.3.4, Naddef–Pulleyblank and Alspach. `CheckAxioms.lean` pins that trace.

`theorem11Fin` has the same statement as the companion of the submitted v4 paper,
`Brualdi.Ledger.brualdi_MH`: every interchange graph `flipGraph r s` over `Fin m × Fin n` is
maximally Hamiltonian, with `IsMH` from `ColemanDefs`. This development imports none of the v4
proof modules.
-/

namespace Brualdi.InterchangeV5

/-! ## Section 2 -/

/-- **Proposition 2.7** (block decomposition). -/
theorem proposition27 : Proposition27 := proposition27_of lemma25 lemma26

/-- **Corollary 2.8** (a bipartite class is a product of permutation classes). -/
theorem corollary28 : Corollary28 :=
  corollary28_of proposition27 fact22Permutation fact22Complement

/-! ## Section 3 -/

/-- **Corollary 3.4** (bipartite classes with at least two matrices are Hamilton-laceable). -/
theorem corollary34 : Corollary34 := corollary34_of corollary28 proposition33 lemma32

/-! ## Section 4 -/

/-- **Lemma 4.3** (the realizable patterns of a row are the bases of a matroid). -/
theorem lemma43 : Lemma43 := lemma43_of lemma25

/-- **Corollary 4.4** (the quotient is a hypercube or Hamilton-connected). -/
theorem corollary44 : Corollary44 := corollary44_of lemma43 observationF2 corollary42

/-- **Lemma 4.6** (the step lemma). -/
theorem lemma46 : Lemma46 :=
  lemma46_of observationF1 observationF2 lemma41 corollary42 fact22ColSwap

/-! ## Section 6 -/

/-- **Theorem 6.1** (gluing): an invariant-free, non-bipartite class is Hamilton-connected once
every smaller class is maximally Hamiltonian. -/
theorem theorem61 : Theorem61 :=
  theorem61_of proposition27 observationF1 corollary44 lemma45 admissiblePath lemma46 lemma52
    fact22Johnson fact22Transpose

/-! ## Section 7 and Section 1 -/

/-- **Theorem 1.1.** Every interchange graph is maximally Hamiltonian. -/
theorem theorem11 : Theorem11 := theorem11_of proposition27 lemma31 corollary34 theorem61

/-- **Theorem 1.1** over `Fin m × Fin n`, in the form of the v4 companion's `brualdi_MH`. -/
theorem theorem11Fin : Theorem11Fin := theorem11Fin_of theorem11

/-- **Corollary 1.2.** With at least three matrices, every edge lies on a Hamilton cycle. -/
theorem corollary12 : Corollary12 := corollary12_of theorem11

/-- `theorem11Fin` with its statement written out: it is the statement of `Brualdi.Ledger.brualdi_MH`. -/
theorem brualdi_MH {m n : ℕ} (r : Fin m → ℕ) (s : Fin n → ℕ) :
    Brualdi.Ledger.IsMH (Brualdi.flipGraph r s) :=
  theorem11Fin r s

/-! ## Corollary 1.3 and the first part of Brualdi's question -/

/-- **Corollary 1.3.**  The realization graph of the degree sequence of a split graph is maximally
Hamiltonian. -/
theorem corollary13 : Corollary13 := corollary13_of theorem11

/-- Corollary 1.2 settles the first part of Brualdi's question. -/
theorem brualdiFirstQuestion : BrualdiFirstQuestion := brualdiFirstQuestion_of corollary12

/-! ## Every claim of the paper

`Statements.lean` and `Supplement.lean` state every mathematical claim the v5 manuscript makes, apart
from citations of other people's work and reports of computation.  `paper_v5` is their conjunction,
so `#print axioms paper_v5` (in `CheckAxioms.lean`) is the trust surface of the whole paper. -/

/-- The conjunction of all 59 statements of `Statements.lean` and `Supplement.lean`. -/
theorem paper_v5 :
    Theorem11 ∧
    Theorem11Fin ∧
    Corollary12 ∧
    Fact22Transpose ∧
    Fact22Complement ∧
    Fact22ColSwap ∧
    Fact22Permutation ∧
    Fact22Johnson ∧
    Lemma25 ∧
    Lemma26 ∧
    Proposition27 ∧
    Corollary28 ∧
    Lemma31 ∧
    Lemma32 ∧
    Proposition33 ∧
    Corollary34 ∧
    ObservationF1 ∧
    ObservationF2 ∧
    Lemma41 ∧
    Corollary42 ∧
    Lemma43 ∧
    Corollary44 ∧
    Lemma45 ∧
    AdmissiblePath ∧
    Lemma46 ∧
    Lemma51 ∧
    Lemma52 ∧
    Theorem61 ∧
    Correspondence ∧
    Corollary13 ∧
    CorrespondenceConverse ∧
    RemarkBipartiteNotHC ∧
    RemarkTwoMatrices ∧
    BrualdiFirstQuestion ∧
    BrualdiFirstQuestionConverse ∧
    RemarkPermutationBipartite ∧
    RemarkTriangle211 ∧
    RemarkK1K2 ∧
    RemarkMHHasPath ∧
    RemarkProductBasics ∧
    RemarkProductBipartite ∧
    RemarkPiBoxBipartite ∧
    RemarkCT ∧
    RemarkCT3 ∧
    RemarkHypercube ∧
    IsBasisFamilyIff ∧
    Fact22Adjacency ∧
    Fact22ColPerm ∧
    Fact22ComplementPermutation ∧
    RemarkPermutationInvariantFree ∧
    RemarkDirCycleLength ∧
    RemarkBlocksUnique ∧
    RemarkQLAdj ∧
    RemarkAdmissibleSymm ∧
    Example62 ∧
    Example62More ∧
    Remark8Five ∧
    Remark8Eleven ∧
    RemarkPatternConnected :=
  ⟨theorem11,
    theorem11Fin,
    corollary12,
    fact22Transpose,
    fact22Complement,
    fact22ColSwap,
    fact22Permutation,
    fact22Johnson,
    lemma25,
    lemma26,
    proposition27,
    corollary28,
    lemma31,
    lemma32,
    proposition33,
    corollary34,
    observationF1,
    observationF2,
    lemma41,
    corollary42,
    lemma43,
    corollary44,
    lemma45,
    admissiblePath,
    lemma46,
    lemma51,
    lemma52,
    theorem61,
    correspondence,
    corollary13,
    correspondenceConverse,
    remarkBipartiteNotHC,
    remarkTwoMatrices,
    brualdiFirstQuestion,
    brualdiFirstQuestionConverse,
    remarkPermutationBipartite,
    remarkTriangle211,
    remarkK1K2,
    remarkMHHasPath,
    remarkProductBasics,
    remarkProductBipartite,
    remarkPiBoxBipartite,
    remarkCT,
    remarkCT3,
    remarkHypercube,
    isBasisFamilyIff,
    fact22Adjacency,
    fact22ColPerm,
    fact22ComplementPermutation,
    remarkPermutationInvariantFree,
    remarkDirCycleLength,
    remarkBlocksUnique,
    remarkQLAdj,
    remarkAdmissibleSymm,
    example62,
    example62More,
    remark8Five,
    remark8Eleven,
    remarkPatternConnected⟩

end Brualdi.InterchangeV5
