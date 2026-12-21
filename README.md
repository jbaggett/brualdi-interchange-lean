# Interchange graphs of (0,1)-matrices are maximally Hamiltonian — Lean 4 companion

The machine-checked companion to the paper *Interchange graphs of (0,1)-matrices are maximally
Hamiltonian*, by Jeffrey S. Baggett and Huiya Yan.

**Paper: [arXiv:2607.13165](https://arxiv.org/abs/2607.13165)**

For integer vectors `R, S`, the interchange graph `G(R,S)` has as vertices the (0,1)-matrices with row
sum vector `R` and column sum vector `S`, two being adjacent when they differ by a single 2x2
interchange. Brualdi conjectured that `G(R,S)` is always Hamiltonian. The paper proves the stronger
statement that `G(R,S)` is **maximally Hamiltonian**: Hamilton-laceable when bipartite,
Hamilton-connected when not.

**This repository formalizes the whole paper, in its revised version of December 2026, following
its proofs.** Every result and every claim of the paper is proved from Lean's three foundational
axioms and nothing else. That includes the main theorem, Corollaries 1.2 and 1.3, the worked example
and the counterexamples of the last section. It also covers the four published theorems the paper
uses (Ryser; Brualdi, Theorem 6.3.4; Naddef and Pulleyblank; Alspach), which are proved here too.
There are no cited axioms. Results of other authors that the paper mentions without using in a
proof, such as the pancyclicity theorem of Bondy and Ingleton recalled in its last section, are not
formalized. The paper's own step in that remark is formalized, as `RemarkPatternConnected`.

## Verify it yourself

```sh
cd brualdi_lean
lake exe cache get          # fetch the mathlib build cache
bash check_axioms.sh        # build, then compare the axiom trace with EXPECTED_AXIOMS.txt
lake env leanchecker BrualdiLean   # optional: re-check every compiled module in the kernel
```

`check_axioms.sh` builds the library and checks that the root module was really compiled. It then
prints the axioms on which the main theorem, the corollaries, `paper_v5` (the conjunction of every
formal statement of the paper) and the four published theorems depend. The script fails unless each
list is exactly `propext`, `Classical.choice`, `Quot.sound`.

`.github/workflows/verify.yml` runs all of this on GitHub's runners on every push.

## What to read

- **`brualdi_lean/TRUST_SURFACE.md`**: start here. The kernel certifies the deductions; it cannot
  certify that the formal statements say what the paper says. This file says which three files hold
  the definitions and statements, maps each of the paper's 59 claims to its formal statement and
  proof, and describes how the four published theorems are proved.
- The paper itself is the English proof. The Lean development follows it section by section.

## Versions

- **`v5`**: this formalization, of the revised paper (December 2026). Tagged; immutable.
- **`arxiv-v3`**: the earlier formalization, of the arguments in arXiv versions 1–4 of the paper.
  That version assumed seven results from the literature as axioms. Its record of an independent
  kernel check (`nanoda`) is `VERIFICATION_2026-07-29.md` at that tag. `arxiv-v1` is its first
  release.
- **`realization-dep-v1`**: a fixed state of the earlier development on which the authors'
  formalization of realization graphs depends.

`main` may move ahead of the tags. To reproduce what a paper version claims, check out its tag.

- Toolchain: `lean-toolchain` (`leanprover/lean4:v4.31.0`); mathlib pinned in `lakefile.toml`.

## License

Apache 2.0 (see `LICENSE`). The paper itself is distributed separately under CC BY 4.0.
