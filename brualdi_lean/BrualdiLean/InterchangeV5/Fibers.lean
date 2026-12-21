/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Section 4: fibers and the line quotient

Observations (F1) and (F2), Lemma 4.1, Corollary 4.2, Lemma 4.5, and the
admissible-path fact from Section 4 of the v5 manuscript.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Brualdi.InterchangeV5

namespace Fibers

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[simp] theorem mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∈ rowPattern M i ↔ M i j = true := by simp [rowPattern]

@[simp] theorem not_mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∉ rowPattern M i ↔ M i j = false := by simp [rowPattern]

theorem interchange_symm {M N : Mat ι κ} (h : Interchange M N) : Interchange N M := by
  obtain ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨i, w, d, c, hi, hc.symm, h7, h8, h5, h6, h3, h4, h1, h2, ?_⟩
  intro a b hab
  exact (h a b (by tauto)).symm

theorem interchange_ne {M N : Mat ι κ} (h : Interchange M N) : M ≠ N := by
  obtain ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, h5, rest⟩ := h
  intro he
  rw [← he, h1] at h5
  contradiction

theorem ig_adj_iff {r : ι → ℕ} {s : κ → ℕ} {X Y : Cls r s} :
    (IG r s).Adj X Y ↔ Interchange X.val Y.val := by
  change (X ≠ Y ∧ (Interchange X.val Y.val ∨ Interchange Y.val X.val)) ↔ _
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact interchange_symm h
  · intro h
    exact ⟨fun e => interchange_ne h (congrArg Subtype.val e), Or.inl h⟩

/-- The four changed cells, expressed as a rectangle for pointwise reasoning. -/
theorem flip_rectangle (M : Mat ι κ) (i w : ι) (c d : κ) (a : ι) (b : κ) :
    flipOn M {(i, c), (i, d), (w, c), (w, d)} a b =
      if (a = i ∨ a = w) ∧ (b = c ∨ b = d) then !M a b else M a b := by
  unfold flipOn
  congr 1
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  apply propext
  tauto

theorem interchange_flip {M N : Mat ι κ} {i w : ι} {c d : κ}
    (hi : i ≠ w) (_hc : c ≠ d)
    (h1 : M i c = true) (h2 : M w d = true) (h3 : M i d = false) (h4 : M w c = false)
    (h5 : N i c = false) (h6 : N w d = false) (h7 : N i d = true) (h8 : N w c = true)
    (hout : ∀ a b, ¬ ((a = i ∨ a = w) ∧ (b = c ∨ b = d)) → N a b = M a b) :
    N = flipOn M {(i, c), (i, d), (w, c), (w, d)} := by
  funext a b
  rw [flip_rectangle]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = c
    · subst b; simp [h1, h5]
    · by_cases hd : b = d
      · subst b; simp [h3, h7]
      · simp [hb, hd, hout i b (by tauto)]
  · by_cases hw : a = w
    · subst a
      by_cases hb : b = c
      · subst b; simp [h4, h8]
      · by_cases hd : b = d
        · subst b; simp [h2, h6]
        · simp [hb, hd, hout w b (by tauto)]
    · simp [ha, hw, hout a b (by tauto)]

theorem flip_interchange {M : Mat ι κ} {i w : ι} {c d : κ}
    (hi : i ≠ w) (hc : c ≠ d)
    (h1 : M i c = true) (h2 : M w d = true) (h3 : M i d = false) (h4 : M w c = false) :
    Interchange M (flipOn M {(i, c), (i, d), (w, c), (w, d)}) := by
  refine ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · simp [flip_rectangle, h1]
  · simp [flip_rectangle, h2]
  · simp [flip_rectangle, h3]
  · simp [flip_rectangle, h4]
  · intro a b hab
    simp [flip_rectangle, hab]

theorem flip_pattern {M : Mat ι κ} {i w : ι} {c d : κ}
    (hc : c ≠ d) (h1 : M i c = true) (h3 : M i d = false) :
    rowPattern (flipOn M {(i, c), (i, d), (w, c), (w, d)}) i =
      insert d ((rowPattern M i).erase c) := by
  ext b
  by_cases hb : b = c
  · subst b; simp [flip_rectangle, h1, hc]
  · by_cases hd : b = d
    · subst b; simp [flip_rectangle, h3]
    · simp [flip_rectangle, hb, hd]

theorem flip_margins {r : ι → ℕ} {s : κ → ℕ} {M : Mat ι κ} {i w : ι} {c d : κ}
    (hm : HasMargins r s M) (hi : i ≠ w) (hc : c ≠ d)
    (h1 : M i c = true) (h2 : M w d = true) (h3 : M i d = false) (h4 : M w c = false) :
    HasMargins r s (flipOn M {(i, c), (i, d), (w, c), (w, d)}) := by
  constructor
  · intro a
    rw [← hm.1 a]
    by_cases ha : a = i ∨ a = w
    · apply Finset.card_equiv (Equiv.swap c d)
      intro b
      rcases ha with rfl | rfl <;>
        by_cases hb : b = c <;> by_cases hd : b = d <;>
        simp_all [flip_rectangle, Equiv.swap_apply_def]
    · apply congrArg Finset.card
      ext b
      simp [flip_rectangle, ha]
  · intro b
    rw [← hm.2 b]
    by_cases hb : b = c ∨ b = d
    · apply Finset.card_equiv (Equiv.swap i w)
      intro a
      rcases hb with rfl | rfl <;>
        by_cases ha : a = i <;> by_cases hw : a = w <;>
        simp_all [colPattern, flip_rectangle, Equiv.swap_apply_def]
    · apply congrArg Finset.card
      ext a
      simp [colPattern, flip_rectangle, hb]

/-- Orient an interchange meeting `L` so that its first row is `L`. -/
theorem interchange_at_row {M N : Mat ι κ} {L : ι}
    (h : Interchange M N) (hp : rowPattern M L ≠ rowPattern N L) :
    ∃ c d w, w ≠ L ∧ c ≠ d ∧ M L c = true ∧ M L d = false ∧
      M w c = false ∧ M w d = true ∧
      N = flipOn M {(L, c), (L, d), (w, c), (w, d)} := by
  obtain ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩ := h
  have he := interchange_flip hi hc h1 h2 h3 h4 h5 h6 h7 h8 hout
  by_cases hL : L = i
  · subst L
    exact ⟨c, d, w, hi.symm, hc, h1, h3, h4, h2, he⟩
  · by_cases hLw : L = w
    · subst L
      refine ⟨d, c, i, hi, hc.symm, h2, h4, h3, h1, ?_⟩
      rw [he]
      funext a b
      simp only [flip_rectangle]
      congr 1
      apply propext
      tauto
    · exact (hp (by
        ext b
        simp only [mem_rowPattern]
        rw [hout L b (by tauto)])).elim

/-- The column counts in Lemma 4.1(a), with the contribution of `L` separated.
The pointwise indicator identity cancels the `11` rows directly instead of naming `n₁₁`. -/
theorem count_balance {r : ι → ℕ} {s : κ → ℕ} (X : Cls r s) {L : ι} {c d : κ}
    (h1 : X.val L c = true) (h3 : X.val L d = false) :
    (n01 L c d X.val : ℤ) - n10 L c d X.val = (s d : ℤ) - s c + 1 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun w (_ : w ∈ (Finset.univ : Finset ι)) => show
      (if w ≠ L ∧ X.val w c = false ∧ X.val w d = true then 1 else 0) +
          (if X.val w c = true then 1 else 0) =
      (if w ≠ L ∧ X.val w c = true ∧ X.val w d = false then 1 else 0) +
          (if X.val w d = true then 1 else 0) + (if w = L then 1 else 0 : ℕ) from by
      by_cases hw : w = L
      · subst w; simp [h1, h3]
      · cases X.val w c <;> cases X.val w d <;> simp [hw])
  have he : n01 L c d X.val + (colPattern X.val c).card =
      n10 L c d X.val + (colPattern X.val d).card + 1 := by
    simp only [n01, n10, colPattern, Finset.card_filter]
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h
  rw [X.property.2 c, X.property.2 d] at he
  omega

theorem neighbors_iff {r : ι → ℕ} {s : κ → ℕ} (X Y : Cls r s) {L : ι} {c d : κ}
    (h1 : X.val L c = true) (h3 : X.val L d = false) :
    ((IG r s).Adj X Y ∧ rowPattern Y.val L = insert d ((rowPattern X.val L).erase c)) ↔
      ∃ w : ι, w ≠ L ∧ X.val w c = false ∧ X.val w d = true ∧
        Y.val = flipOn X.val {(L, c), (L, d), (w, c), (w, d)} := by
  have hc : c ≠ d := by intro h; rw [h, h3] at h1; contradiction
  constructor
  · rintro ⟨hadj, hp⟩
    have hn : rowPattern X.val L ≠ rowPattern Y.val L := by
      intro he
      have : c ∈ rowPattern Y.val L := he ▸ (mem_rowPattern _ _ _).mpr h1
      simp [hp, hc] at this
    obtain ⟨c', d', w, hw, hc', ha, hb, hd, he, hf⟩ :=
      interchange_at_row (ig_adj_iff.mp hadj) hn
    have hp' := flip_pattern (w := w) hc' ha hb
    rw [← hf, hp] at hp'
    have hcc : c' = c := by
      have hh : c' ∉ insert d' ((rowPattern X.val L).erase c') := by simp [hc']
      rw [← hp'] at hh
      have : c' ∈ rowPattern X.val L := (mem_rowPattern _ _ _).mpr ha
      simp only [Finset.mem_insert, Finset.mem_erase] at hh
      tauto
    have hdd : d' = d := by
      have hh : d' ∈ insert d' ((rowPattern X.val L).erase c') := Finset.mem_insert_self ..
      rw [← hp'] at hh
      have : d' ∉ rowPattern X.val L := (not_mem_rowPattern _ _ _).mpr hb
      simp only [Finset.mem_insert, Finset.mem_erase] at hh
      tauto
    subst c'; subst d'
    exact ⟨w, hw, hd, he, hf⟩
  · rintro ⟨w, hw, h4, h2, he⟩
    constructor
    · apply ig_adj_iff.mpr
      rw [he]
      exact flip_interchange hw.symm hc h1 h2 h3 h4
    · rw [he]
      exact flip_pattern hc h1 h3

theorem flips_injective {M : Mat ι κ} {L : ι} {c d : κ}
    {w w' : ι} (hw : w ≠ L) (_hw' : w' ≠ L) (h4 : M w c = false)
    (he : flipOn M {(L, c), (L, d), (w, c), (w, d)} =
      flipOn M {(L, c), (L, d), (w', c), (w', d)}) : w = w' := by
  by_contra hn
  have := congrFun (congrFun he w) c
  simp [flip_rectangle, hw, hn, h4] at this

theorem neighbors_card {r : ι → ℕ} {s : κ → ℕ} (X : Cls r s) {L : ι} {c d : κ}
    (h1 : X.val L c = true) (h3 : X.val L d = false) :
    Nat.card {Y : Cls r s // (IG r s).Adj X Y ∧
      rowPattern Y.val L = insert d ((rowPattern X.val L).erase c)} = n01 L c d X.val := by
  classical
  have hc : c ≠ d := by intro h; rw [h, h3] at h1; contradiction
  let f : {w : ι // w ≠ L ∧ X.val w c = false ∧ X.val w d = true} →
      {Y : Cls r s // (IG r s).Adj X Y ∧
        rowPattern Y.val L = insert d ((rowPattern X.val L).erase c)} := fun w =>
    ⟨⟨flipOn X.val {(L, c), (L, d), (w.val, c), (w.val, d)},
        flip_margins X.property w.property.1.symm hc h1 w.property.2.2 h3 w.property.2.1⟩,
      (neighbors_iff _ _ h1 h3).mpr ⟨w.val, w.property.1, w.property.2.1, w.property.2.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w w' he
      apply Subtype.ext
      exact flips_injective w.property.1 w'.property.1 w.property.2.1
        (congrArg (fun Y => Y.val.val) he)
    · intro Y
      obtain ⟨w, hw, h4, h2, he⟩ := (neighbors_iff _ _ h1 h3).mp Y.property
      refine ⟨⟨w, hw, h4, h2⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact he.symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, n01]

theorem neighbors_clique {r : ι → ℕ} {s : κ → ℕ} (X Y Y' : Cls r s) {L : ι} {c d : κ}
    (h1 : X.val L c = true) (h3 : X.val L d = false)
    (hY : (IG r s).Adj X Y ∧ rowPattern Y.val L = insert d ((rowPattern X.val L).erase c))
    (hY' : (IG r s).Adj X Y' ∧ rowPattern Y'.val L = insert d ((rowPattern X.val L).erase c))
    (hne : Y ≠ Y') : (IG r s).Adj Y Y' := by
  obtain ⟨w, hw, h4, h2, he⟩ := (neighbors_iff X Y h1 h3).mp hY
  obtain ⟨w', hw', h4', h2', he'⟩ := (neighbors_iff X Y' h1 h3).mp hY'
  have hww : w ≠ w' := by
    intro hh
    subst w'
    exact hne (Subtype.ext (he.trans he'.symm))
  have hc : c ≠ d := by intro h; rw [h, h3] at h1; contradiction
  apply ig_adj_iff.mpr
  refine ⟨w, w', c, d, hww, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp [he, he', flip_rectangle, hw, hw', hww, hww.symm, h4, h2, h4', h2']
  intro a b hab
  by_cases ha : a = L
  · simp [ha]
  · have h : ¬ ((a = L ∨ a = w) ∧ (b = c ∨ b = d)) := by tauto
    have h' : ¬ ((a = L ∨ a = w') ∧ (b = c ∨ b = d)) := by tauto
    simp [h, h']

theorem exchange_ne (p : Finset κ) {c d : κ} (_hc : c ∈ p) (hd : d ∉ p) :
    p ≠ insert d (p.erase c) := by
  intro he
  have : d ∈ p := he ▸ Finset.mem_insert_self d (p.erase c)
  exact hd this

theorem exchange_back (p : Finset κ) {c d : κ} (hc : c ∈ p) (hd : d ∉ p) :
    insert c ((insert d (p.erase c)).erase d) = p := by
  have hcd : c ≠ d := by aesop
  ext b
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hb : b = c <;> by_cases hb' : b = d <;> simp_all

theorem neighbor_exists {r : ι → ℕ} {s : κ → ℕ} (X : Cls r s) {L : ι} {c d : κ}
    (hc : c ∈ rowPattern X.val L) (hd : d ∉ rowPattern X.val L) (hs : s c ≤ s d) :
    ∃ Y : Cls r s, (IG r s).Adj X Y ∧
      rowPattern Y.val L = insert d ((rowPattern X.val L).erase c) := by
  have h1 := (mem_rowPattern _ _ _).mp hc
  have h3 := (not_mem_rowPattern _ _ _).mp hd
  have hb := count_balance X h1 h3
  have hn : 0 < n01 L c d X.val := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hcd : c ≠ d := by aesop
  refine ⟨⟨flipOn X.val {(L, c), (L, d), (w, c), (w, d)},
    flip_margins X.property hw.1.symm hcd h1 hw.2.2 h3 hw.2.1⟩, ?_⟩
  exact (neighbors_iff _ _ h1 h3).mpr ⟨w, hw.1, hw.2.1, hw.2.2, rfl⟩

theorem exchange_realizable {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ} {c d : κ}
    (hp : Realizable r s L p) (hc : c ∈ p) (hd : d ∉ p) (hs : s c ≤ s d) :
    Realizable r s L (insert d (p.erase c)) := by
  obtain ⟨X, rfl⟩ := hp
  obtain ⟨Y, _, he⟩ := neighbor_exists X hc hd hs
  exact ⟨Y, he⟩

theorem quotient_adj_exchange {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ} {c d : κ}
    (hp : Realizable r s L p) (hc : c ∈ p) (hd : d ∉ p)
    (hq : Realizable r s L (insert d (p.erase c))) :
    (QL r s L).Adj ⟨p, hp⟩ ⟨insert d (p.erase c), hq⟩ := by
  refine ⟨fun he => exchange_ne p hc hd (congrArg Subtype.val he), ?_⟩
  by_cases hs : s c ≤ s d
  · obtain ⟨X, hX⟩ := hp
    obtain ⟨Y, ha, he⟩ := neighbor_exists X (hX ▸ hc) (hX ▸ hd) hs
    exact Or.inl ⟨X, Y, hX, by simpa [hX] using he, ha⟩
  · obtain ⟨Y, hY⟩ := hq
    have hcd : c ≠ d := by aesop
    have hd' : d ∈ rowPattern Y.val L := by simp [hY]
    have hc' : c ∉ rowPattern Y.val L := by simp [hY, hcd]
    obtain ⟨X, ha, he⟩ := neighbor_exists Y hd' hc' (by omega)
    rw [hY, exchange_back p hc hd] at he
    exact Or.inr ⟨Y, X, hY, he, ha⟩

/-- Equality of patterns is equality of the corresponding Boolean rows. -/
theorem pattern_entries {M N : Mat ι κ} {L : ι}
    (hp : rowPattern M L = rowPattern N L) (j : κ) : M L j = N L j := by
  have h := Finset.ext_iff.mp hp j
  simp only [mem_rowPattern] at h
  cases hM : M L j <;> cases hN : N L j <;> simp_all

/-- Split a column count into the deleted row and the remaining rows. -/
theorem delete_col_count (M : Mat ι κ) (L : ι) (j : κ) :
    (colPattern M j).card = (if M L j = true then 1 else 0) +
      (colPattern (fun i : {i : ι // i ≠ L} => M i.val) j).card := by
  simp only [colPattern, Finset.card_filter]
  exact Fintype.sum_eq_add_sum_subtype_ne (fun i => if M i j = true then 1 else 0) L

def restoreRow (L : ι) (p : Finset κ) (M : Mat {i : ι // i ≠ L} κ) : Mat ι κ :=
  fun i j => if h : i = L then decide (j ∈ p) else M ⟨i, h⟩ j

@[simp] theorem restore_row (L : ι) (p : Finset κ) (M : Mat {i : ι // i ≠ L} κ) :
    rowPattern (restoreRow L p M) L = p := by
  ext j
  simp [restoreRow]

theorem delete_restore (L : ι) (p : Finset κ) (M : Mat {i : ι // i ≠ L} κ) :
    (fun i : {i : ι // i ≠ L} => restoreRow L p M i.val) = M := by
  funext i j
  simp [restoreRow, i.property]

theorem restore_delete (L : ι) (p : Finset κ) (M : Mat ι κ) (hp : rowPattern M L = p) :
    restoreRow L p (fun i : {i : ι // i ≠ L} => M i.val) = M := by
  funext i j
  by_cases hi : i = L
  · subst i
    have hj : (j ∈ p) ↔ M L j = true := by rw [← hp]; exact mem_rowPattern _ _ _
    simp [restoreRow, hj]
  · simp [restoreRow, hi]

theorem delete_margins {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ}
    (X : Fiber r s L p) :
    HasMargins (fun i : {i : ι // i ≠ L} => r i.val)
      (fun j => s j - if j ∈ p then 1 else 0) (fun i => X.val.val i.val) := by
  constructor
  · intro i
    exact X.val.property.1 i.val
  · intro j
    have he := delete_col_count X.val.val L j
    rw [X.val.property.2 j] at he
    have hj : (X.val.val L j = true) ↔ j ∈ p := by
      simpa only [X.property] using (mem_rowPattern X.val.val L j).symm
    simp only [hj] at he
    dsimp only
    omega

theorem restore_margins {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ}
    (hp : Realizable r s L p)
    (X : Cls (fun i : {i : ι // i ≠ L} => r i.val)
      (fun j => s j - if j ∈ p then 1 else 0)) :
    HasMargins r s (restoreRow L p X.val) := by
  obtain ⟨Y, hY⟩ := hp
  constructor
  · intro i
    by_cases hi : i = L
    · subst i
      rw [restore_row, ← hY]
      exact Y.property.1 L
    · have he : rowPattern (restoreRow L p X.val) i = rowPattern X.val ⟨i, hi⟩ := by
        ext j
        simp [restoreRow, hi]
      rw [he]
      exact X.property.1 ⟨i, hi⟩
  · intro j
    rw [delete_col_count _ L j, delete_restore, X.property.2 j]
    have he := delete_col_count Y.val L j
    rw [Y.property.2 j] at he
    have hj : (Y.val L j = true) ↔ j ∈ p := by
      rw [← hY]; exact (mem_rowPattern _ _ _).symm
    simp only [hj] at he
    have hr : restoreRow L p X.val L j = decide (j ∈ p) := dif_pos rfl
    rw [hr]
    simp only [decide_eq_true_eq]
    omega

theorem interchange_delete_iff {M N : Mat ι κ} {L : ι}
    (hp : rowPattern M L = rowPattern N L) :
    Interchange M N ↔
      Interchange (fun i : {i : ι // i ≠ L} => M i.val) (fun i => N i.val) := by
  constructor
  · rintro ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
    have hiL : i ≠ L := by
      intro he; subst i
      have := pattern_entries hp c
      simp [h1, h5] at this
    have hwL : w ≠ L := by
      intro he; subst w
      have := pattern_entries hp d
      simp [h2, h6] at this
    refine ⟨⟨i, hiL⟩, ⟨w, hwL⟩, c, d, ?_, hc, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    · intro he; exact hi (congrArg Subtype.val he)
    · intro a b hab
      apply hout
      simpa only [Subtype.ext_iff] using hab
  · rintro ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
    refine ⟨i.val, w.val, c, d, ?_, hc, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    · intro he; exact hi (Subtype.ext he)
    · intro a b hab
      by_cases ha : a = L
      · subst a
        exact (pattern_entries hp b).symm
      · exact hout ⟨a, ha⟩ b (by simpa only [Subtype.ext_iff] using hab)

theorem quotient_adj_of_exchange {r : ι → ℕ} {s : κ → ℕ} {L : ι}
    (P Q : {p : Finset κ // Realizable r s L p}) {c d : κ}
    (hc : c ∈ P.val) (hd : d ∉ P.val) (he : Q.val = insert d (P.val.erase c)) :
    (QL r s L).Adj P Q := by
  rcases P with ⟨p, hp⟩
  rcases Q with ⟨q, hq⟩
  dsimp at hc hd he
  subst q
  exact quotient_adj_exchange hp hc hd hq

/-- Two allowed additions to the same deleted column give a quotient triangle. -/
theorem triangle_add_two {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ} {c d e : κ}
    (hp : Realizable r s L p) (hc : c ∈ p) (hd : d ∉ p) (he : e ∉ p)
    (hde : d ≠ e) (hsd : s c ≤ s d) (hse : s c ≤ s e) : HasTriangle (QL r s L) := by
  have hq := exchange_realizable hp hc hd hsd
  have ht := exchange_realizable hp hc he hse
  refine ⟨⟨p, hp⟩, ⟨insert d (p.erase c), hq⟩, ⟨insert e (p.erase c), ht⟩,
    quotient_adj_exchange hp hc hd hq, ?_, quotient_adj_exchange hp hc he ht⟩
  apply quotient_adj_of_exchange (c := d) (d := e)
  · simp
  · simp [hde.symm, he]
  · dsimp
    ext j
    simp only [Finset.mem_insert, Finset.mem_erase]
    have hdc : d ≠ c := by aesop
    by_cases hj : j = d <;> simp_all

/-- Two allowed deletions for the same added column give a quotient triangle. -/
theorem triangle_remove_two {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ} {c d e : κ}
    (hp : Realizable r s L p) (hc : c ∈ p) (he : e ∈ p) (hd : d ∉ p)
    (hce : c ≠ e) (hsc : s c ≤ s d) (hse : s e ≤ s d) : HasTriangle (QL r s L) := by
  have hq := exchange_realizable hp hc hd hsc
  have ht := exchange_realizable hp he hd hse
  refine ⟨⟨p, hp⟩, ⟨insert d (p.erase c), hq⟩, ⟨insert d (p.erase e), ht⟩,
    quotient_adj_exchange hp hc hd hq, ?_, quotient_adj_exchange hp he hd ht⟩
  have hcd : c ≠ d := by aesop
  have hed : e ≠ d := by aesop
  apply quotient_adj_of_exchange (c := e) (d := c)
  · simp [hce.symm, he]
  · simp [hcd]
  · dsimp
    ext j
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hjc : j = c <;> by_cases hje : j = e <;> by_cases hjd : j = d <;> simp_all

/-- A variable Boolean cell takes both values. -/
theorem variable_values {r : ι → ℕ} {s : κ → ℕ} {L : ι} {c : κ}
    (h : IsVariable r s L c) :
    (∃ X : Cls r s, X.val L c = true) ∧ (∃ Y : Cls r s, Y.val L c = false) := by
  obtain ⟨X, Y, h⟩ := h
  cases hx : X.val L c <;> cases hy : Y.val L c
  · exact (h (hx.trans hy.symm)).elim
  · exact ⟨⟨Y, hy⟩, ⟨X, hx⟩⟩
  · exact ⟨⟨X, hx⟩, ⟨Y, hy⟩⟩
  · exact (h (hx.trans hy.symm)).elim

end Fibers

/-- Observation (F1): deleting the fixed row is an isomorphism with the residual class. -/
theorem observationF1 : ObservationF1 := by
  intro ι κ _ _ _ _ r s L p hp
  let e : Fiber r s L p ≃
      Cls (fun i : {i : ι // i ≠ L} => r i.val) (fun j => s j - if j ∈ p then 1 else 0) :=
    { toFun := fun X => ⟨fun i => X.val.val i.val, Fibers.delete_margins X⟩
      invFun := fun X => ⟨⟨Fibers.restoreRow L p X.val, Fibers.restore_margins hp X⟩,
        Fibers.restore_row L p X.val⟩
      left_inv := by
        intro X
        apply Subtype.ext
        apply Subtype.ext
        exact Fibers.restore_delete L p X.val.val X.property
      right_inv := by
        intro X
        apply Subtype.ext
        exact Fibers.delete_restore L p X.val }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩
  · intro X Y
    change (IG _ _).Adj (e X) (e Y) ↔ (IG r s).Adj X.val Y.val
    rw [Fibers.ig_adj_iff, Fibers.ig_adj_iff]
    exact (Fibers.interchange_delete_iff (X.property.trans Y.property.symm)).symm
  · intro X
    rfl

/-- Observation (F2): an edge between distinct fibers changes one column of the pattern. -/
theorem observationF2 : ObservationF2 := by
  intro ι κ _ _ _ _ r s L X Y h hne
  obtain ⟨c, d, w, hw, hc, h1, h3, h4, h2, he⟩ :=
    Fibers.interchange_at_row (Fibers.ig_adj_iff.mp h) hne
  refine ⟨c, d, w, hw, ?_, ?_, ?_, ?_, ?_, he⟩
  · simpa using h1
  · simp [he, Fibers.flip_rectangle, h1]
  · simp [he, Fibers.flip_rectangle, h3]
  · simpa using h3
  · rw [he]
    exact Fibers.flip_pattern hc h1 h3

/-- Lemma 4.1: column counts and the complete set of neighbors across an exchange. -/
theorem lemma41 : Lemma41 := by
  intro ι κ _ _ _ _ r s L c d X hc hd
  have h1 := (Fibers.mem_rowPattern _ _ _).mp hc
  have h3 := (Fibers.not_mem_rowPattern _ _ _).mp hd
  refine ⟨Fibers.count_balance X h1 h3, ?_, Fibers.neighbors_card X h1 h3, ?_⟩
  · intro Y
    exact Fibers.neighbors_iff X Y h1 h3
  · intro Y Y' hY hp hY' hp' hne
    exact Fibers.neighbors_clique X Y Y' h1 h3 ⟨hY, hp⟩ ⟨hY', hp'⟩ hne

/-- Corollary 4.2: monotone exchanges have neighbors, and realizable exchanges are quotient edges. -/
theorem corollary42 : Corollary42 := by
  intro ι κ _ _ _ _ r s L p c d hp hc hd
  constructor
  · intro hs X hX
    obtain ⟨Y, ha, he⟩ := Fibers.neighbor_exists X (hX ▸ hc) (hX ▸ hd) hs
    exact ⟨Y, ha, by simpa [hX] using he⟩
  · intro hp' hq
    exact Fibers.quotient_adj_exchange hp' hc hd hq

/-- Lemma 4.5: every row quotient of an invariant-free class with at least three columns
contains a triangle. -/
theorem lemma45 : Lemma45 := by
  intro ι κ _ _ _ _ r s L hIF hn
  classical
  have hκ : (Finset.univ : Finset κ).Nonempty := by
    apply Finset.card_pos.mp
    simpa using (show 0 < Fintype.card κ by omega)
  /- Deviation from the printed shifting induction: choose a minimum-sum column `c`
  and a pattern containing it. If two columns are outside, exchange `c` for each.
  Otherwise every pattern has at least `n - 1` elements. A pattern missing a
  maximum-sum column has two elements, each of which can be exchanged for it.
  These constructions use exactly Corollary 4.2's monotone exchanges. -/
  obtain ⟨c, _, hmin⟩ := Finset.exists_min_image Finset.univ s hκ
  obtain ⟨X, hc⟩ := (Fibers.variable_values (hIF.2 L c)).1
  let p := rowPattern X.val L
  have hp : Realizable r s L p := ⟨X, rfl⟩
  have hcp : c ∈ p := (Fibers.mem_rowPattern _ _ _).mpr hc
  by_cases hout : 1 < pᶜ.card
  · obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp hout
    exact Fibers.triangle_add_two hp hcp (Finset.mem_compl.mp hd) (Finset.mem_compl.mp he)
      hde (hmin d (Finset.mem_univ d)) (hmin e (Finset.mem_univ e))
  · obtain ⟨d, _, hmax⟩ := Finset.exists_max_image Finset.univ s hκ
    obtain ⟨Y, hd⟩ := (Fibers.variable_values (hIF.2 L d)).2
    let q := rowPattern Y.val L
    have hq : Realizable r s L q := ⟨Y, rfl⟩
    have hdq : d ∉ q := (Fibers.not_mem_rowPattern _ _ _).mpr hd
    have hcard : q.card = p.card := (Y.property.1 L).trans (X.property.1 L).symm
    have hccompl := Finset.card_add_card_compl p
    have hqcard : 1 < q.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hqcard
    exact Fibers.triangle_remove_two hq ha hb hdq hab
      (hmax a (Finset.mem_univ a)) (hmax b (Finset.mem_univ b))

/-- Section 4: maximal Hamiltonicity supplies a path to each admissible partner. -/
theorem admissiblePath : AdmissiblePath := by
  intro W _ _ F x y hMH ha
  rcases ha with ⟨hcard, rfl⟩ | ⟨⟨col, hcol⟩, _, hopp⟩ | ⟨hnb, hne⟩
  · haveI : Subsingleton W := ⟨(Fintype.card_le_one_iff (α := W)).mp (by omega)⟩
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsHamiltonian.of_subsingleton⟩
  · rcases hMH with hHC | ⟨c, hc, _, hHL⟩
    · exact hHC x y (fun h => hopp col hcol (congrArg col h))
    · exact hHL x y (hopp c hc)
  · rcases hMH with hHC | ⟨c, hc, _, _⟩
    · exact hHC x y hne.symm
    · exact (hnb ⟨c, hc⟩).elim

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.observationF1
#print axioms Brualdi.InterchangeV5.observationF2
#print axioms Brualdi.InterchangeV5.lemma41
#print axioms Brualdi.InterchangeV5.corollary42
#print axioms Brualdi.InterchangeV5.lemma45
#print axioms Brualdi.InterchangeV5.admissiblePath
