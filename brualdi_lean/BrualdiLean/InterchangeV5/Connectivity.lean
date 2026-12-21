/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Supplement
import BrualdiLean.InterchangeV5.Fibers
import BrualdiLean.InterchangeV5.Matroid
import BrualdiLean.InterchangeV5.Gamma

/-!
# Connectedness of the row-pattern matroid (Section 8)

This module proves `RemarkPatternConnected`: in an invariant-free class, no proper nonempty
set of columns meets every realizable row pattern in the same number of elements.
The proof follows the paper: basis exchange gives a pattern containing one chosen column and
avoiding another; Corollary 4.2(a) then exchanges those columns. Complementing the set of columns
handles the opposite order of their sums, since all patterns have the prescribed row sum.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

namespace Conn

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Every realizable pattern has the prescribed row sum. -/
theorem realizable_card {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ}
    (hp : Realizable r s L p) : p.card = r L := by
  obtain ⟨M, rfl⟩ := hp
  exact M.property.1 L

/-- Basis exchange combines a pattern containing `c` with a pattern avoiding `d`. -/
theorem exists_pattern_contains_avoids {r : ι → ℕ} {s : κ → ℕ} {L : ι}
    (hIF : IsInvariantFree r s) {c d : κ} (hcd : c ≠ d) :
    ∃ p : Finset κ, Realizable r s L p ∧ c ∈ p ∧ d ∉ p := by
  obtain ⟨B, hB⟩ := lemma43_of lemma25 ι κ r s L hIF.1
  obtain ⟨M, hMc⟩ := (Fibers.variable_values (hIF.2 L c)).1
  obtain ⟨N, hNd⟩ := (Fibers.variable_values (hIF.2 L d)).2
  have hc : c ∈ rowPattern M.val L := (Fibers.mem_rowPattern _ _ _).mpr hMc
  have hd : d ∉ rowPattern N.val L := (Fibers.not_mem_rowPattern _ _ _).mpr hNd
  have hM : B.Base (rowPattern M.val L) := (hB _).mpr ⟨M, rfl⟩
  have hN : B.Base (rowPattern N.val L) := (hB _).mpr ⟨N, rfl⟩
  by_cases hdM : d ∈ rowPattern M.val L
  · obtain ⟨e, he, _, hbase⟩ := B.exchange hM hN hdM hd
    have hed : e ≠ d := fun heq => hd (heq ▸ he)
    refine ⟨insert e ((rowPattern M.val L).erase d), (hB _).mp hbase, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcd, hc⟩)
    · simp [hed.symm]
  · exact ⟨rowPattern M.val L, ⟨M, rfl⟩, hc, hdM⟩

omit [Fintype κ] in
/-- Moving one element out of `T` decreases the intersection size by exactly one. -/
theorem exchange_inter_card {p T : Finset κ} {c d : κ}
    (hc : c ∈ p) (hcT : c ∈ T) (hdT : d ∉ T) :
    (insert d (p.erase c) ∩ T).card + 1 = (p ∩ T).card := by
  have hinter : insert d (p.erase c) ∩ T = (p ∩ T).erase c := by
    ext a
    by_cases had : a = d
    · subst a
      simp [hdT]
    · simp [had, and_assoc]
  rw [hinter]
  exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hc, hcT⟩)

/-- Corollary 4.2(a) gives unequal intersection sizes when the column sums are ordered. -/
theorem monotone_crossing {r : ι → ℕ} {s : κ → ℕ} {L : ι}
    (hIF : IsInvariantFree r s) {T : Finset κ} {c d : κ}
    (hcT : c ∈ T) (hdT : d ∉ T) (hs : s c ≤ s d) :
    ∃ p q : Finset κ, Realizable r s L p ∧ Realizable r s L q ∧
      (p ∩ T).card ≠ (q ∩ T).card := by
  have hcd : c ≠ d := fun heq => hdT (heq ▸ hcT)
  obtain ⟨p, hp, hc, hd⟩ := exists_pattern_contains_avoids (L := L) hIF hcd
  obtain ⟨M, hM⟩ := hp
  obtain ⟨N, _, hN⟩ := (corollary42 ι κ r s L p c d ⟨M, hM⟩ hc hd).1 hs M hM
  refine ⟨p, insert d (p.erase c), ⟨M, hM⟩, ⟨N, hN⟩, ?_⟩
  have hcard := exchange_inter_card hc hcT hdT
  omega

/-- For equal-sized patterns, unequal intersection sizes with the complement also separate `T`. -/
theorem inter_card_ne_of_compl {p q T : Finset κ} (hcard : p.card = q.card)
    (hcompl : (p ∩ Tᶜ).card ≠ (q ∩ Tᶜ).card) : (p ∩ T).card ≠ (q ∩ T).card := by
  intro heq
  apply hcompl
  have hp := Finset.card_sdiff_add_card_inter p T
  have hq := Finset.card_sdiff_add_card_inter q T
  rw [Finset.sdiff_eq_inter_compl] at hp hq
  omega

end Conn

/-- **Section 8, connectedness remark.** No proper nonempty set of columns meets every
realizable row pattern of an invariant-free class in the same number of elements. -/
theorem remarkPatternConnected : RemarkPatternConnected := by
  intro ι κ _ _ _ _ r s L hIF T hnonempty hproper
  classical
  obtain ⟨c, hc⟩ := hnonempty
  obtain ⟨d, hd⟩ : ∃ d, d ∉ T := by
    simpa only [ne_eq, Finset.eq_univ_iff_forall, not_forall] using hproper
  -- We construct the two witnesses directly, rather than assuming a constant intersection size.
  by_cases hs : s c ≤ s d
  · exact Conn.monotone_crossing (L := L) hIF hc hd hs
  · have hdcompl : d ∈ Tᶜ := Finset.mem_compl.mpr hd
    have hccompl : c ∉ Tᶜ := by simpa using hc
    obtain ⟨p, q, hp, hq, hne⟩ :=
      Conn.monotone_crossing (L := L) hIF hdcompl hccompl (show s d ≤ s c by omega)
    refine ⟨p, q, hp, hq, Conn.inter_card_ne_of_compl ?_ hne⟩
    exact (Conn.realizable_card hp).trans (Conn.realizable_card hq).symm

end Brualdi.InterchangeV5
