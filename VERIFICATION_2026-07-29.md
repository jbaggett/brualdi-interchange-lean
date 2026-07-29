# Independent-kernel verification — 2026-07-29

*An addendum to this repository. Nothing in the tagged release changed; this file records an
additional check performed after the tag `arxiv-v3` was cut.*

## Result

The main theorem `Brualdi.Ledger.brualdi_MH` is accepted by a **second, independently written
implementation of the Lean 4 kernel**.

| | |
|---|---|
| checker | `nanoda` — an implementation of the Lean 4 kernel in Rust (`ammkrn/nanoda_lib`, at the revision pinned by `leanprover/lean-kernel-arena`) |
| input | the transitive closure of `Brualdi.Ledger.brualdi_MH`, exported by `leanprover/lean4export` at tag `v4.31.0` — the exact toolchain this development pins |
| export | 170 MB NDJSON, clean exit, empty stderr |
| verdict | **accepted** — 7.2 s wall, 542 MB peak resident |

### Control

An acceptance is only informative if the checker also rejects. The same binary, with the same
configuration, was run against every prebuilt adversarial export published by the kernel arena. It
**rejected all six soundness cases** — `constlevels`, `large-elim-param`, `level-imax-leq`,
`level-imax-normalization`, `nat-rec-k-lie`, `nat-rec-rules`. Two further arena tests whose expected
outcome is *accept* were instead *declined*, on export-encoding edge cases; that is a limitation of the
checker's parser, not a missed unsoundness. The main theorem's export returned *accepted*, not
*declined*, so the whole 170 MB was checked rather than skipped.

## How this differs from gate 3 in `.github/workflows/verify.yml`

Gate 3 runs `lake env leanchecker BrualdiLean`. That re-checks the compiled environment with Lean's
**own** kernel, which is valuable — it removes the elaborator, the tactic framework and the incremental
build from the trust boundary — but it shares the kernel implementation with `lake build`. A defect in
that kernel would be invisible to both.

`nanoda` shares no code with it. It is a different implementation, in a different language, with a
different runtime.

This distinction stopped being academic on 2026-07-28, when a Lean proof of a well-known open
conjecture was found to verify only by exploiting a kernel soundness defect
([`leanprover/lean4` issue #14576](https://github.com/leanprover/lean4/issues/14576), unsound
projections on mismatched structure types). That exploit reported `does not depend on any axioms` and
was accepted under `lean --trust=0`, so **neither an axiom trace nor a trust-level flag detects this
class of failure.** Agreement between independently written kernels does.

The exploit also required a metaprogram that constructs raw expressions. This development contains no
metaprogramming of any kind: no `Lean.Expr` manipulation, no `Lean.Elab` or custom elaborators, no
`macro_rules`, and no `unsafe`, `implemented_by`, or `@[extern]` declarations.

## Reproducing it

```sh
# 1. export the closure of the main theorem (toolchain must match: v4.31.0)
git clone https://github.com/leanprover/lean4export && cd lean4export
git checkout v4.31.0 && lake build && cd ..
cd brualdi_lean
lake env ../lean4export/.lake/build/bin/lean4export BrualdiLean.Ledger \
  -- Brualdi.Ledger.brualdi_MH > brualdi_MH.ndjson

# 2. check it with an independent kernel
git clone https://github.com/ammkrn/nanoda_lib && cd nanoda_lib && cargo build --release
#    config.json as pinned in lean-kernel-arena/checkers/nanoda.yaml
./target/release/nanoda_bin config.json < ../brualdi_lean/brualdi_MH.ndjson   # exit 0 = accepted
```

Exit-code convention is the kernel arena's: `0` accepted, `1` rejected, `2` declined.

## What this does not establish

**It is not an axiom audit.** `nanoda` was run with all axioms permitted, so it verified that the
derivation is well-typed **given** the seven cited axioms; it did not police which axioms appear. That
remains gate 2 (`lake env lean CheckAxioms.lean`) and the trace documented in `brualdi_lean/TRUST_SURFACE.md`.

**It is not a statement check, and no kernel can be one.** Whether the formal statement means what the
English statement means, and whether the cited theorems say what we claim they say, are human
obligations. `brualdi_lean/TRUST_SURFACE.md` exists to let a reader judge them independently, and:

> **Both authors have read and certified that the statements of the seven cited axioms, and the
> statement of the main theorem, faithfully render the corresponding claims of the paper and of the
> cited sources.**

The formalization was carried out with AI assistance, which is why that certification is stated
explicitly rather than left implicit. The kernels certify the deduction; the authors certify the
statements.

**It is one independent implementation, not a soundness proof.** `nanoda` could share a defect with the
C++ kernel, or have one of its own. Two implementations agreeing is a bound on risk, not its
elimination.

Taken together — two kernel implementations on the deduction, and both authors on the statements —
this is the extent of the assurance we are able to offer for this result, and it is what this
repository claims.
