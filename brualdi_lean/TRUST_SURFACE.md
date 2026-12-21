# Trust surface

This file is for a reader who wants to decide whether the Lean theorems here are the theorems of the
paper *Interchange graphs of (0,1)-matrices are maximally Hamiltonian* (J. S. Baggett and H. Yan),
in its revised version of December 2026.

## 1. What the kernel certifies

`bash check_axioms.sh` builds the library and prints the axioms each of ten declarations depends on.
For every one of them the answer is Lean's three foundational axioms, `propext`, `Classical.choice`
and `Quot.sound`, **and nothing else**. There is no cited axiom, no `sorry`, and no `native_decide`.
The ten declarations are:

| declaration | what it is |
|---|---|
| `theorem11`, `theorem11Fin`, `brualdi_MH` | Theorem 1.1 (the last two for `Fin`-indexed margins) |
| `corollary12`, `corollary13` | Corollaries 1.2 and 1.3 |
| `paper_v5` | every formal statement of the paper, as one conjunction (Section 3 below) |
| `ryser_connected`, `brualdi_6_3_4`, `naddef_pulleyblank`, `alspach_johnson` | Theorems 2.1–2.4, the published results the paper uses (Section 4 below) |

## 2. What the kernel cannot certify, and where to look

The kernel checks deductions. It cannot check that a formal statement says what the English says.
That is the reader's part, and it is confined to three files:

- **`BrualdiLean/InterchangeV5/Defs.lean`**: the definitions. A class `Cls r s` is the set of
  `ι × κ` (0,1)-matrices with row sums `r` and column sums `s`; `IG r s` is its interchange graph,
  two matrices being adjacent when one arises from the other by a single `2 × 2` interchange. Here
  also are invariant cells, the alternating digraph `Γ(M)`, fibers `F_p`, the line quotient `Q_L`,
  matroid basis families and their basis graphs, hypercubes and Cartesian products.
- **`BrualdiLean/InterchangeV5/Statements.lean`**: one `Prop` for every numbered result of the
  paper, named after its number (`Lemma46` is Lemma 4.6).
- **`BrualdiLean/InterchangeV5/Supplement.lean`**: one `Prop` for every other claim: Corollary 1.3
  and the correspondence of Section 7, the facts asserted in passing in Sections 1–4, Example 6.2,
  and the two counterexamples of Section 8. Each docstring quotes the sentence it formalizes.

Maximal Hamiltonicity is `Brualdi.Ledger.IsMH` in `BrualdiLean/ColemanDefs.lean`. A graph is
maximally Hamiltonian if it is Hamilton-connected, or if it has a proper 2-coloring using both
colors such that any two vertices of different colors are joined by a Hamilton path. Both guards on
the coloring matter: without them an edgeless graph would qualify. `brualdi_MH` is stated for
`Brualdi.flipGraph` of `BrualdiLean/Basic.lean`, the interchange graph on `Fin m × Fin n` matrices.
It is the same statement as the main theorem of the earlier formalization (tag `arxiv-v3`).

The statements were written before their proofs. They were read against the paper by an
independent reviewer (an AI reviewer, Claude), which found none false or vacuous. A statement that
cannot be satisfied would prove nothing, so this check matters. The claims it found missing were
then added, in a later section of `Supplement.lean`, and are proved in `Coverage.lean`. One statement
came after that audit: `RemarkPatternConnected`, added with the review of the revised manuscript, in
the last section of `Supplement.lean`, and proved in `Connectivity.lean`.

## 3. Map from the paper to the formalization

`paper_v5` (in `Main.lean`) is the conjunction of the 59 statements below, so its axiom trace covers
all of them. A module marked "Main (from X)" proves the result in `X` from named hypotheses (a theorem
ending in `_of`); `Main.lean` discharges the hypotheses.

| in the paper | statement | proof | module |
|---|---|---|---|
| Theorem 1.1 | `Theorem11` | `theorem11` | Main |
| Theorem 1.1, for `Brualdi.flipGraph` (also `brualdi_MH`) | `Theorem11Fin` | `theorem11Fin` | Main |
| Corollary 1.2 | `Corollary12` | `corollary12` | Main |
| §2.2: transposition | `Fact22Transpose` | `fact22Transpose` | ClassIsos |
| §2.2: complementation | `Fact22Complement` | `fact22Complement` | ClassIsos |
| §2.2: equal columns may be exchanged | `Fact22ColSwap` | `fact22ColSwap` | ClassIsos |
| §2.2: permutation matrices give `CT_a` | `Fact22Permutation` | `fact22Permutation` | ClassIsos |
| §2.2: two rows give a Johnson graph | `Fact22Johnson` | `fact22Johnson` | ClassIsos |
| Lemma 2.5 | `Lemma25` | `lemma25` | Gamma |
| Lemma 2.6 | `Lemma26` | `lemma26` | Gamma |
| Proposition 2.7 | `Proposition27` | `proposition27` | Main (from Blocks) |
| Corollary 2.8 | `Corollary28` | `corollary28` | Main (from Assembly) |
| Lemma 3.1 | `Lemma31` | `lemma31` | Products |
| Lemma 3.2 | `Lemma32` | `lemma32` | Products |
| Proposition 3.3 | `Proposition33` | `proposition33` | CTLaceable |
| Corollary 3.4 | `Corollary34` | `corollary34` | Main (from Assembly) |
| §4, (F1) | `ObservationF1` | `observationF1` | Fibers |
| §4, (F2) | `ObservationF2` | `observationF2` | Fibers |
| Lemma 4.1 | `Lemma41` | `lemma41` | Fibers |
| Corollary 4.2 | `Corollary42` | `corollary42` | Fibers |
| Lemma 4.3 | `Lemma43` | `lemma43` | Main (from Matroid) |
| Corollary 4.4 | `Corollary44` | `corollary44` | Main (from Matroid) |
| Lemma 4.5 | `Lemma45` | `lemma45` | Fibers |
| §4: admissible partners exist in a maximally Hamiltonian fiber | `AdmissiblePath` | `admissiblePath` | Fibers |
| Lemma 4.6 | `Lemma46` | `lemma46` | Main (from StepLemma) |
| Lemma 5.1 | `Lemma51` | `lemma51` | Triangles |
| Lemma 5.2 | `Lemma52` | `lemma52` | Triangles |
| Theorem 6.1 | `Theorem61` | `theorem61` | Main (from Gluing) |
| §7: the correspondence with split degree sequences | `Correspondence` | `correspondence` | Realization |
| Corollary 1.3 | `Corollary13` | `corollary13` | Main (from Realization) |
| §7: every interchange graph is a realization graph | `CorrespondenceConverse` | `correspondenceConverse` | Realization |
| §1: a bipartite graph on ≥ 3 vertices is not Hamilton-connected | `RemarkBipartiteNotHC` | `remarkBipartiteNotHC` | Remarks |
| §1: a class with two matrices has interchange graph `K₂` | `RemarkTwoMatrices` | `remarkTwoMatrices` | Remarks |
| §1: Corollary 1.2 answers the first part of Brualdi's question | `BrualdiFirstQuestion` | `brualdiFirstQuestion` | Main (from Remarks) |
| §1: … and fewer than three matrices give no Hamilton cycle | `BrualdiFirstQuestionConverse` | `brualdiFirstQuestionConverse` | Coverage |
| §1: the permutation-matrix graph is bipartite | `RemarkPermutationBipartite` | `remarkPermutationBipartite` | Remarks |
| §1: the class `R = S = (2,1,1)` has a triangle | `RemarkTriangle211` | `remarkTriangle211` | Example62 |
| §2.1: `K₁` and `K₂` are bipartite and Hamilton-laceable | `RemarkK1K2` | `remarkK1K2` | Remarks |
| §2.1: a maximally Hamiltonian graph has a Hamilton path | `RemarkMHHasPath` | `remarkMHHasPath` | Remarks |
| §2.1: the Cartesian product is commutative, associative, connected | `RemarkProductBasics` | `remarkProductBasics` | Remarks |
| §2.1: a product of two graphs is bipartite iff both factors are | `RemarkProductBipartite` | `remarkProductBipartite` | Remarks |
| §2.1, §6: the same for any number of factors | `RemarkPiBoxBipartite` | `remarkPiBoxBipartite` | Coverage |
| §2.1: the complete transposition graph | `RemarkCT` | `remarkCT` | Remarks |
| §3: `CT_3 ≅ K_{3,3}` | `RemarkCT3` | `remarkCT3` | Coverage |
| §2.1: `Q_t` is the product of `t` copies of `K₂` | `RemarkHypercube` | `remarkHypercube` | Remarks |
| §2.1 and §4: the two encodings of matroid bases agree | `IsBasisFamilyIff` | `isBasisFamilyIff` | Coverage |
| §2.2: adjacency is a change in the four cells of a `2 × 2` submatrix | `Fact22Adjacency` | `fact22Adjacency` | Coverage |
| §2.2: permuting columns | `Fact22ColPerm` | `fact22ColPerm` | Remarks |
| §2.2: the complements of permutation matrices | `Fact22ComplementPermutation` | `fact22ComplementPermutation` | Remarks |
| §2.2: permutation classes are invariant-free | `RemarkPermutationInvariantFree` | `remarkPermutationInvariantFree` | Remarks |
| §2.4: a directed cycle of `Γ(M)` has length ≥ 4 | `RemarkDirCycleLength` | `remarkDirCycleLength` | Coverage |
| §2.4: the blocks do not depend on `M` | `RemarkBlocksUnique` | `remarkBlocksUnique` | Coverage |
| §4: `Q_L` is the basis graph on the patterns themselves | `RemarkQLAdj` | `remarkQLAdj` | Coverage |
| §4: being an admissible partner is symmetric | `RemarkAdmissibleSymm` | `remarkAdmissibleSymm` | Coverage |
| Example 6.2: the class, its fibers, and the printed Hamilton path | `Example62` | `example62` | Example62 |
| Example 6.2: the `K₂` fibers, the 33 edges, the forced exit | `Example62More` | `example62More` | Coverage |
| §8: the degree sequence `(3,2,2,2,1)` | `Remark8Five` | `remark8Five` | DegreeSequences |
| §8: an eleven-vertex sequence failing at every vertex | `Remark8Eleven` | `remark8Eleven` | DegreeSequences |
| §8: in an invariant-free class, no proper nonempty set of columns meets every realizable pattern of a row in the same number of elements (so the matroid of Lemma 4.3 is connected) | `RemarkPatternConnected` | `remarkPatternConnected` | Connectivity |

The two counterexamples of Section 8 are proved with explicit realizations and explicit failures of
basis exchange. Each failure is certified by the Erdős–Gallai inequality, which is proved in the
module by counting edges. Example 6.2 is proved by kernel `decide` on explicit finite data: the row
sums leave six or four possible rows, the column sums prune these, and the printed path is checked
for distinctness and exhaustive coverage of the class. No result uses `native_decide`.

The pancyclicity remark of Section 8 combines `RemarkPatternConnected` with two facts it cites rather
than proves: every basis of a matroid meets each component in the same number of elements, and the
theorem of Bondy and Ingleton (1976) on edge-pancyclic basis graphs. Those two are not formalized.

## 4. The four published theorems

Section 2.3 of the paper uses four published theorems. `BrualdiLean/InterchangeV5/Cited.lean`
states each as the paper states it, with the standing conventions of the source made explicit. Each
is proved in `BrualdiLean/InterchangeV5/Literature/`, from Lean's foundations alone. The Lean proofs
follow their own routes rather than the sources', and each module's header records the difference.

| paper | source | module | lines | route |
|---|---|---|---|---|
| Theorem 2.1 | Ryser (1957), Theorem 3.1: a nonempty class is connected under interchanges | `Ryser.lean` | 385 | Induction on the number of columns: a canonical column, chosen by row priorities, is reached from every matrix, then deleted. |
| Theorem 2.2 | Brualdi, *Combinatorial Matrix Classes* (2006), Theorem 6.3.4: when an invariant-free interchange graph is bipartite | `Brualdi634.lean` | 850 | Triangle-free classes exchange whole rows; transporting row patterns along Ryser paths and a local rectangle argument force the margins. Uses Theorem 2.1. |
| Theorem 2.3 | Naddef and Pulleyblank (1981), Corollary 3.3.2: a matroid basis graph is a hypercube or Hamilton-connected | `NaddefPulleyblank.lean` | 1,711 | Induction on the number of bases, splitting on one element. Crossing neighbors and a "square" property from symmetric exchange replace the source's separators and 2-valued components. |
| Theorem 2.4 | Alspach (2012), Theorem 1.1: Johnson graphs are Hamilton-connected | `Alspach.lean` | 329 | Induction on the ground set, splitting on an element that separates the two endpoints. |

## 5. How the development is organized

`Statements.lean` and `Supplement.lean` fix the statements. Each section of the paper is proved in its
own module, in the paper's order: `Gamma` and `Blocks` (§2.4), `ClassIsos` (§2.2), `Products` and
`CTLaceable` (§3), `Fibers`, `Matroid` and `StepLemma` (§4), `Triangles` (§5), `Gluing` (§6), and
`Assembly` and `Realization` (§7). Then come `Example62`, `Remarks`, `DegreeSequences`,
`Coverage` and `Connectivity`, which prove the remaining statements. `Main.lean` assembles everything. The product
constructions of `Products.lean` are copied from the authors' formalization of realization graphs.

The Lean code was developed with AI-assisted tools (Anthropic Claude; OpenAI GPT/Codex) under the
authors' direction.
