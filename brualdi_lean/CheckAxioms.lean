/-
The axiom trace of the formalization.  Run from this directory:

    lake env lean CheckAxioms.lean

or `bash check_axioms.sh`, which builds the library first and compares the parsed trace with
`EXPECTED_AXIOMS.txt`.  The expected trace is Lean's three foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) and nothing else, for every declaration below.

This file deliberately contains no `open`: whether `#print axioms` prints a name qualified depends
on the `open` context, and the gate compares names exactly.
-/
import BrualdiLean.InterchangeV5.Main

-- Theorem 1.1, its `Fin`-indexed form, Corollary 1.2 and the composed statement.
#print axioms Brualdi.InterchangeV5.theorem11
#print axioms Brualdi.InterchangeV5.theorem11Fin
#print axioms Brualdi.InterchangeV5.corollary12
#print axioms Brualdi.InterchangeV5.brualdi_MH
-- Corollary 1.3 (realization graphs of split degree sequences).
#print axioms Brualdi.InterchangeV5.corollary13
-- Every formal statement of the paper, as one conjunction.
#print axioms Brualdi.InterchangeV5.paper_v5
-- The four published theorems of Section 2.3, proved here.
#print axioms Brualdi.InterchangeV5.ryser_connected
#print axioms Brualdi.InterchangeV5.brualdi_6_3_4
#print axioms Brualdi.InterchangeV5.naddef_pulleyblank
#print axioms Brualdi.InterchangeV5.alspach_johnson
