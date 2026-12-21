import BrualdiLean.InterchangeV5.Statements

/-!
# Section 5: triangles and the choice of the line

This module proves Lemmas 5.1 and 5.2 of the v5 manuscript. All local
matrix and finite-set arguments live in `Brualdi.InterchangeV5.Tri`.

Lemma 5.1 follows the difference-set argument and the explicit three-column
construction. Lemma 5.2 follows the wide-pair contradiction, with two local
simplifications: Step 1 derives uniqueness directly from two separating rows
and columns, and Step 3 needs a changing edge on a Ryser path without choosing
the first such edge. Both changes are explained at the corresponding helpers.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Brualdi.InterchangeV5.Tri

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {r : ι → ℕ} {s : κ → ℕ}

/-- Cells changed between two matrices. -/
def diff (M N : Mat ι κ) : Finset (ι × κ) :=
  univ.filter (fun p => M p.1 p.2 ≠ N p.1 p.2)

@[simp] theorem mem_diff {M N : Mat ι κ} {i : ι} {j : κ} :
    (i, j) ∈ diff M N ↔ M i j ≠ N i j := by simp [diff]

-- Adapted from `Sec5.lean`, `interchange_symm` and `adj_interchange`;
-- the index types here are arbitrary finite types.
theorem interchange_symm {M N : Mat ι κ} (h : Interchange M N) : Interchange N M := by
  rcases h with ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
  refine ⟨a, b, d, c, hab, hcd.symm, h7, h8, h5, h6, h3, h4, h1, h2, ?_⟩
  intro i j hij
  exact (hout i j (by tauto)).symm

theorem adj_interchange {M N : Cls r s} (h : (IG r s).Adj M N) :
    Interchange M.val N.val := by
  rcases h with ⟨_, h | h⟩
  · exact h
  · exact interchange_symm h

theorem interchange_adj {M N : Cls r s} (h : Interchange M.val N.val) :
    (IG r s).Adj M N := by
  refine ⟨?_, Or.inl h⟩
  rcases h with ⟨a, b, c, d, _, _, h1, _, _, _, h5, _⟩
  intro heq
  have := congrArg (fun X : Cls r s => X.val a c) heq
  simp_all

theorem transpose_interchange {M N : Mat ι κ} (h : Interchange M N) :
    Interchange (transposeMat M) (transposeMat N) := by
  rcases h with ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
  exact ⟨c, d, a, b, hcd, hab, h1, h2, h4, h3, h5, h6, h8, h7,
    fun i j hij => hout j i (by tauto)⟩

def transpose (M : Cls r s) : Cls s r :=
  ⟨transposeMat M.val, M.property.2, M.property.1⟩

@[simp] theorem transpose_twice (M : Cls r s) : transpose (transpose M) = M := rfl

theorem transpose_adj {M N : Cls r s} (h : (IG r s).Adj M N) :
    (IG s r).Adj (transpose M) (transpose N) :=
  interchange_adj (transpose_interchange (adj_interchange h))

-- Adapted from the local `diffCells` lemmas in `Sec5.lean`.
theorem interchange_diff {M N : Mat ι κ} (h : Interchange M N) :
    ∃ a b : ι, ∃ c d : κ, a ≠ b ∧ c ≠ d ∧
      diff M N = ({a, b} : Finset ι) ×ˢ ({c, d} : Finset κ) ∧
      M a c = true ∧ M b d = true ∧ M a d = false ∧ M b c = false := by
  rcases h with ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
  refine ⟨a, b, c, d, hab, hcd, ?_, h1, h2, h3, h4⟩
  ext ⟨i, j⟩
  simp only [mem_diff, mem_product, mem_insert, mem_singleton]
  constructor
  · intro hne
    by_contra hn
    exact hne (hout i j hn).symm
  · rintro ⟨(rfl | rfl), (rfl | rfl)⟩ <;> simp_all

theorem diff_card {M N : Mat ι κ} (h : Interchange M N) : (diff M N).card = 4 := by
  rcases interchange_diff h with ⟨a, b, c, d, hab, hcd, heq, _⟩
  simp [heq, card_product, hab, hcd]

theorem diff_triangle (X Y Z : Mat ι κ) : diff X Z = symmDiff (diff X Y) (diff Y Z) := by
  ext ⟨i, j⟩
  simp only [mem_diff, mem_symmDiff]
  cases X i j <;> cases Y i j <;> cases Z i j <;> decide

theorem card_symmDiff_add_twice_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hc : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    change (A \ B ∪ B \ A).card = _
    exact card_union_of_disjoint hd
  have hA := card_inter_add_card_sdiff A B
  have hB := card_inter_add_card_sdiff B A
  rw [inter_comm B A] at hB
  omega

theorem diff_inter_card {X Y Z : Mat ι κ}
    (hXY : Interchange X Y) (hYZ : Interchange Y Z) (hXZ : Interchange X Z) :
    (diff X Y ∩ diff Y Z).card = 2 := by
  have h1 := diff_card hXY
  have h2 := diff_card hYZ
  have h3 := diff_card hXZ
  rw [diff_triangle X Y Z] at h3
  have := card_symmDiff_add_twice_inter (diff X Y) (diff Y Z)
  omega

theorem support_union (X Y Z : Mat ι κ) : triSupport X Y Z = diff X Y ∪ diff Y Z := by
  ext ⟨i, j⟩
  simp only [triSupport, mem_filter, mem_univ, true_and, mem_union, mem_diff]
  tauto

theorem support_union_start (X Y Z : Mat ι κ) : triSupport X Y Z = diff X Y ∪ diff X Z := by
  ext ⟨i, j⟩
  simp only [triSupport, mem_filter, mem_univ, true_and, mem_union, mem_diff]
  grind

theorem support_rotate (X Y Z : Mat ι κ) : triSupport Y Z X = triSupport X Y Z := by
  ext ⟨i, j⟩
  simp only [triSupport, mem_filter, mem_univ, true_and]
  grind

theorem pair_eq_of_inter {α : Type*} [DecidableEq α]
    {A B : Finset α} (ha : A.card = 2) (hb : B.card = 2) (hi : (A ∩ B).card = 2) :
    A = B := by
  have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h1.symm.trans h2

/-- Lemma 5.1(a): the intersection has two cells, so its rectangular
dimensions are 2 by 1 or 1 by 2. -/
theorem support_rectangle {X Y Z : Mat ι κ}
    (hXY : Interchange X Y) (hYZ : Interchange Y Z) (hXZ : Interchange X Z) :
    ∃ U : Finset ι, ∃ C : Finset κ,
      ((U.card = 2 ∧ C.card = 3) ∨ (U.card = 3 ∧ C.card = 2)) ∧
      triSupport X Y Z = U ×ˢ C := by
  rcases interchange_diff hXY with ⟨a, b, c, d, hab, hcd, h1, _⟩
  rcases interchange_diff hYZ with ⟨a', b', c', d', hab', hcd', h2, _⟩
  let A : Finset ι := {a, b}
  let B : Finset ι := {a', b'}
  let C : Finset κ := {c, d}
  let D : Finset κ := {c', d'}
  have hA : A.card = 2 := card_pair hab
  have hB : B.card = 2 := card_pair hab'
  have hC : C.card = 2 := card_pair hcd
  have hD : D.card = 2 := card_pair hcd'
  have hi : (A ∩ B).card * (C ∩ D).card = 2 := by
    have := diff_inter_card hXY hYZ hXZ
    rwa [h1, h2, product_inter_product, card_product] at this
  have hAB : (A ∩ B).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hA
  have hCD : (C ∩ D).card ≤ 2 := (card_le_card inter_subset_left).trans_eq hC
  have hc : ((A ∩ B).card = 2 ∧ (C ∩ D).card = 1) ∨
      ((A ∩ B).card = 1 ∧ (C ∩ D).card = 2) := by
    interval_cases h : (A ∩ B).card <;> interval_cases h' : (C ∩ D).card <;>
      simp_all
  have hs : triSupport X Y Z = A ×ˢ C ∪ B ×ˢ D := by
    rw [support_union, h1, h2]
  rcases hc with ⟨hAB, hCD⟩ | ⟨hAB, hCD⟩
  · have heq := pair_eq_of_inter hA hB hAB
    refine ⟨A, C ∪ D, Or.inl ⟨hA, ?_⟩, ?_⟩
    · have := card_union_add_card_inter C D
      omega
    · rw [hs, ← heq, product_union]
  · have heq := pair_eq_of_inter hC hD hCD
    refine ⟨A ∪ B, C, Or.inr ⟨?_, hC⟩, ?_⟩
    · have := card_union_add_card_inter A B
      omega
    · rw [hs, ← heq, union_product]

theorem interchange_in_rows {X Y : Mat ι κ} {u v : ι}
    (h : Interchange X Y) (huv : u ≠ v)
    (hs : ∀ i j, X i j ≠ Y i j → i = u ∨ i = v) :
    (∃ c, X u c = true ∧ X v c = false) ∧
    (∃ c, X v c = true ∧ X u c = false) ∧
    ∀ c, X u c ≠ Y u c → X u c ≠ X v c := by
  rcases interchange_diff h with ⟨a, b, c, d, hab, hcd, heq, h1, h2, h3, h4⟩
  have ha : a = u ∨ a = v := hs a c (mem_diff.mp (by simp [heq]))
  have hb : b = u ∨ b = v := hs b c (mem_diff.mp (by simp [heq]))
  have hc : ∀ j, X u j ≠ Y u j → j = c ∨ j = d := by
    intro j hj
    have hj' : (u, j) ∈ ({a, b} : Finset ι) ×ˢ ({c, d} : Finset κ) := by
      rw [← heq]
      exact mem_diff.mpr hj
    simpa only [mem_insert, mem_singleton] using (mem_product.mp hj').2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · refine ⟨⟨c, h1, h4⟩, ⟨d, h2, h3⟩, ?_⟩
    intro j hj
    rcases hc j hj with rfl | rfl <;> simp_all
  · refine ⟨⟨d, h2, h3⟩, ⟨c, h1, h4⟩, ?_⟩
    intro j hj
    rcases hc j hj with rfl | rfl <;> simp_all
  · exact (hab rfl).elim

/-- Lemma 5.1(b), for the vertex at the start of two edges.
Every column of the support changes on one of these edges. -/
theorem wide_of_support {X Y Z : Mat ι κ} {U : Finset ι} {C : Finset κ}
    (hXY : Interchange X Y) (hXZ : Interchange X Z)
    (hU : U.card = 2) (hC : C.card = 3) (hs : triSupport X Y Z = U ×ˢ C)
    {u v : ι} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) : WideRows X u v := by
  have heq : ({u, v} : Finset ι) = U :=
    eq_of_subset_of_card_le (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hu, hv⟩)
      (by simp [hU, huv])
  have hrows : ∀ i j, (i, j) ∈ triSupport X Y Z → i = u ∨ i = v := by
    intro i j hij
    have := (mem_product.mp (hs ▸ hij)).1
    simpa [← heq] using this
  have h1 := interchange_in_rows hXY huv (fun i j hij =>
    hrows i j (by rw [support_union_start]; exact mem_union_left _ (mem_diff.mpr hij)))
  have h2 := interchange_in_rows hXZ huv (fun i j hij =>
    hrows i j (by rw [support_union_start]; exact mem_union_right _ (mem_diff.mpr hij)))
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [← hC]
  apply card_le_card
  intro j hj
  have hh : (u, j) ∈ triSupport X Y Z := by rw [hs]; exact mem_product.mpr ⟨hu, hj⟩
  rw [support_union_start, mem_union, mem_diff, mem_diff] at hh
  exact mem_filter.mpr ⟨mem_univ _, hh.elim (h1.2.2 j) (h2.2.2 j)⟩

theorem support_transpose {X Y Z : Mat ι κ} {U : Finset ι} {C : Finset κ}
    (h : triSupport X Y Z = U ×ˢ C) :
    triSupport (transposeMat X) (transposeMat Y) (transposeMat Z) = C ×ˢ U := by
  ext ⟨j, i⟩
  have hh := congrArg (fun T : Finset (ι × κ) => (i, j) ∈ T) h
  simpa [triSupport, transposeMat, and_comm] using hh

theorem triangle_wide {X Y Z : Mat ι κ} {U : Finset ι} {C : Finset κ}
    (hXY : Interchange X Y) (hYZ : Interchange Y Z) (hXZ : Interchange X Z)
    (hU : U.card = 2) (hC : C.card = 3) (hs : triSupport X Y Z = U ×ˢ C)
    {u v : ι} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) :
    WideRows X u v ∧ WideRows Y u v ∧ WideRows Z u v := by
  refine ⟨wide_of_support hXY hXZ hU hC hs hu hv huv, ?_, ?_⟩
  · exact wide_of_support hYZ (interchange_symm hXY) hU hC
      ((support_rotate X Y Z).trans hs) hu hv huv
  · exact wide_of_support (interchange_symm hXZ) (interchange_symm hYZ) hU hC
      ((support_rotate Y Z X).trans ((support_rotate X Y Z).trans hs)) hu hv huv

theorem card_filter_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → Bool) (e : α ≃ α) (h : ∀ i, f i = g (e i)) :
    (univ.filter (fun i => f i = true)).card = (univ.filter (fun i => g i = true)).card := by
  apply card_bij (fun i _ => e i)
  · intro i hi
    simpa [← h i] using hi
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simpa [h] using hj

theorem row_card_interchange {X Y : Mat ι κ} (h : Interchange X Y) (i : ι) :
    (rowPattern Y i).card = (rowPattern X i).card := by
  rcases h with ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
  by_cases hia : i = a
  · subst i
    apply card_filter_equiv _ _ (Equiv.swap c d)
    intro j
    by_cases hjc : j = c
    · subst j; simp_all
    by_cases hjd : j = d
    · subst j; simp_all
    simpa [Equiv.swap_apply_of_ne_of_ne hjc hjd] using hout a j (by tauto)
  by_cases hib : i = b
  · subst i
    apply card_filter_equiv _ _ (Equiv.swap c d)
    intro j
    by_cases hjc : j = c
    · subst j; simp_all
    by_cases hjd : j = d
    · subst j; simp_all
    simpa [Equiv.swap_apply_of_ne_of_ne hjc hjd] using hout b j (by tauto)
  have heq : rowPattern Y i = rowPattern X i := by
    unfold rowPattern
    congr 1
    funext j
    rw [hout i j (by tauto)]
  rw [heq]

theorem margins_interchange {X Y : Mat ι κ} (h : Interchange X Y)
    (hX : HasMargins r s X) : HasMargins r s Y := by
  refine ⟨fun i => (row_card_interchange h i).trans (hX.1 i), fun j => ?_⟩
  exact (row_card_interchange (transpose_interchange h) j).trans (hX.2 j)

-- The explicit switch is copied from `Ryser.lean`, with generalized indices.
def switch (M : Mat ι κ) (u v : ι) (c d : κ) : Mat ι κ :=
  fun i j => if i = u ∧ j = c then false
    else if i = v ∧ j = d then false
    else if i = u ∧ j = d then true
    else if i = v ∧ j = c then true
    else M i j

theorem switch_interchange {M : Mat ι κ} {u v : ι} {c d : κ}
    (huv : u ≠ v) (hcd : c ≠ d)
    (h1 : M u c = true) (h2 : M v d = true) (h3 : M u d = false) (h4 : M v c = false) :
    Interchange M (switch M u v c d) := by
  refine ⟨u, v, c, d, huv, hcd, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · simp [switch]
  · simp [switch, huv.symm]
  · simp [switch, hcd.symm, huv]
  · simp [switch, hcd, huv.symm]
  · intro i j hij
    simp only [switch]
    split_ifs <;> tauto

theorem switch_outside {M : Mat ι κ} {u v i : ι} {c d j : κ}
    (hiu : i ≠ u) (hiv : i ≠ v) : switch M u v c d i j = M i j := by
  simp [switch, hiu, hiv]

/-- The three explicit matrices in Lemma 5.1(c). -/
theorem three_column_triangle (M : Cls r s) {u v : ι} {a b c : κ}
    (huv : u ≠ v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : M.val u a = true) (h2 : M.val u b = true) (h3 : M.val u c = false)
    (h4 : M.val v a = false) (h5 : M.val v b = false) (h6 : M.val v c = true) :
    ∃ X Y : Cls r s, (IG r s).Adj M X ∧ (IG r s).Adj X Y ∧ (IG r s).Adj M Y ∧
      ∀ e ∈ triSupport M.val X.val Y.val, e.1 = u ∨ e.1 = v := by
  have hx := switch_interchange huv hac h1 h6 h3 h4
  have hy := switch_interchange huv hbc h2 h6 h3 h5
  let X : Cls r s := ⟨switch M.val u v a c, margins_interchange hx M.property⟩
  let Y : Cls r s := ⟨switch M.val u v b c, margins_interchange hy M.property⟩
  refine ⟨X, Y, interchange_adj hx, ?_, interchange_adj hy, ?_⟩
  · apply interchange_adj
    have hh : Interchange X.val (switch X.val u v b a) := by
      apply switch_interchange huv hab.symm <;> simp [X, switch, huv.symm, hab.symm, hac, hbc, h2, h5]
    have heq : switch X.val u v b a = Y.val := by
      funext i j
      simp only [X, Y, switch]
      split_ifs <;> simp_all
    rwa [heq] at hh
  · intro e he
    by_contra hn
    have hiu : e.1 ≠ u := by tauto
    have hiv : e.1 ≠ v := by tauto
    simp [triSupport, X, Y, switch_outside hiu hiv] at he

theorem wide_ne {M : Mat ι κ} {u v : ι} (h : WideRows M u v) : u ≠ v := by
  rcases h.1 with ⟨c, h1, h2⟩
  intro heq
  simp_all

theorem wide_symm {M : Mat ι κ} {u v : ι} (h : WideRows M u v) : WideRows M v u := by
  exact ⟨h.2.1, h.1, by simpa only [ne_comm] using h.2.2⟩

/-- Choose two columns of one orientation and one of the opposite orientation. -/
theorem wide_triangle (M : Cls r s) {u v : ι} (hw : WideRows M.val u v) :
    ∃ X Y : Cls r s, (IG r s).Adj M X ∧ (IG r s).Adj X Y ∧ (IG r s).Adj M Y ∧
      ∀ e ∈ triSupport M.val X.val Y.val, e.1 = u ∨ e.1 = v := by
  let A := univ.filter (fun j => M.val u j = true ∧ M.val v j = false)
  let B := univ.filter (fun j => M.val v j = true ∧ M.val u j = false)
  have hD : univ.filter (fun j => M.val u j ≠ M.val v j) = A ∪ B := by
    ext j
    simp only [A, B, mem_filter, mem_univ, true_and, mem_union]
    cases M.val u j <;> cases M.val v j <;> decide
  have hc : 1 < A.card ∨ 1 < B.card := by
    have := hw.2.2
    rw [hD] at this
    have := card_union_le A B
    omega
  rcases hc with ha | hb
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp ha
    obtain ⟨c, hvc, huc⟩ := hw.2.1
    have ha' : M.val u a = true ∧ M.val v a = false := (mem_filter.mp ha).2
    have hb' : M.val u b = true ∧ M.val v b = false := (mem_filter.mp hb).2
    have hac : a ≠ c := by intro h; subst c; simp_all
    have hbc : b ≠ c := by intro h; subst c; simp_all
    exact three_column_triangle M (wide_ne hw) hab hac hbc ha'.1 hb'.1 huc ha'.2 hb'.2 hvc
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hb
    obtain ⟨c, huc, hvc⟩ := hw.1
    have ha' : M.val v a = true ∧ M.val u a = false := (mem_filter.mp ha).2
    have hb' : M.val v b = true ∧ M.val u b = false := (mem_filter.mp hb).2
    have hac : a ≠ c := by intro h; subst c; simp_all
    have hbc : b ≠ c := by intro h; subst c; simp_all
    obtain ⟨X, Y, h1, h2, h3, hs⟩ :=
      three_column_triangle M (wide_ne hw).symm hab hac hbc ha'.1 hb'.1 hvc ha'.2 hb'.2 huc
    exact ⟨X, Y, h1, h2, h3, fun e he => (hs e he).symm⟩

/-! ## Lemma 5.2: preliminary facts -/

theorem patterns_eq_iff {X Y : Mat ι κ} {i : ι} :
    rowPattern X i = rowPattern Y i ↔ ∀ j, X i j = Y i j := by
  constructor
  · intro h j
    have hh := congrArg (fun p : Finset κ => j ∈ p) h
    simp only [rowPattern, mem_filter, mem_univ, true_and] at hh
    cases hx : X i j <;> cases hy : Y i j <;> simp_all
  · intro h
    ext j
    simp [rowPattern, h]

theorem triangle_fiber_nonbip {X Y Z : Cls r s} {L : ι}
    (h1 : (IG r s).Adj X Y) (h2 : (IG r s).Adj Y Z) (h3 : (IG r s).Adj X Z)
    (ha : ∀ e ∈ triSupport X.val Y.val Z.val, e.1 ≠ L) :
    ¬ IsBipartite (fiberGraph r s L (rowPattern X.val L)) := by
  have heq : ∀ j, X.val L j = Y.val L j ∧ Y.val L j = Z.val L j := by
    intro j
    by_contra hn
    exact ha (L, j) (by simpa [triSupport] using hn) rfl
  let A : Fiber r s L (rowPattern X.val L) := ⟨X, rfl⟩
  let B : Fiber r s L (rowPattern X.val L) :=
    ⟨Y, patterns_eq_iff.mpr (fun j => (heq j).1.symm)⟩
  let C : Fiber r s L (rowPattern X.val L) :=
    ⟨Z, patterns_eq_iff.mpr (fun j => ((heq j).1.trans (heq j).2).symm)⟩
  rintro ⟨col, hp⟩
  have hAB := hp A B h1
  have hBC := hp B C h2
  have hAC := hp A C h3
  cases hA : col A <;> cases hB : col B <;> cases hC : col C <;> simp_all

theorem exists_other_diff_tf {α : Type*} [Fintype α] [DecidableEq α]
    {f g : α → Bool} {i : α}
    (hc : (univ.filter (fun j => f j = true)).card = (univ.filter (fun j => g j = true)).card)
    (hf : f i = true) (hg : g i = false) : ∃ j, j ≠ i ∧ f j ≠ g j := by
  by_contra hn
  push Not at hn
  have hs : univ.filter (fun j => g j = true) ⊆ univ.filter (fun j => f j = true) := by
    intro j hj
    by_cases hji : j = i
    · subst j; simp_all
    · simpa [hn j hji] using hj
  have heq := eq_of_subset_of_card_le hs hc.le
  have hi : i ∈ univ.filter (fun j => g j = true) := by rw [heq]; simp [hf]
  simp [hg] at hi

theorem exists_other_diff {α : Type*} [Fintype α] [DecidableEq α]
    {f g : α → Bool} {i : α}
    (hc : (univ.filter (fun j => f j = true)).card = (univ.filter (fun j => g j = true)).card)
    (hne : f i ≠ g i) : ∃ j, j ≠ i ∧ f j ≠ g j := by
  cases hf : f i <;> cases hg : g i
  · simp_all
  · obtain ⟨j, hji, hj⟩ := exists_other_diff_tf hc.symm hg hf
    exact ⟨j, hji, hj.symm⟩
  · exact exists_other_diff_tf hc hf hg
  · simp_all

/-- Two distinct equal-margin matrices differ on at least two rows and two columns. -/
theorem separated_lines (M N : Cls r s) (hne : M ≠ N) :
    (∃ u v : ι, u ≠ v ∧ rowPattern M.val u ≠ rowPattern N.val u ∧
      rowPattern M.val v ≠ rowPattern N.val v) ∧
    (∃ c d : κ, c ≠ d ∧ colPattern M.val c ≠ colPattern N.val c ∧
      colPattern M.val d ≠ colPattern N.val d) := by
  have hd : ∃ u c, M.val u c ≠ N.val u c := by
    by_contra hh
    push Not at hh
    exact hne (Subtype.ext (funext (fun i => funext (hh i))))
  obtain ⟨u, c, huc⟩ := hd
  obtain ⟨v, hvu, hvc⟩ := exists_other_diff ((M.property.2 c).trans (N.property.2 c).symm) huc
  obtain ⟨d, hdc, hud⟩ := exists_other_diff ((M.property.1 u).trans (N.property.1 u).symm) huc
  refine ⟨⟨u, v, hvu.symm, ?_, ?_⟩, ⟨c, d, hdc.symm, ?_, ?_⟩⟩
  · exact fun h => huc (patterns_eq_iff.mp h c)
  · exact fun h => hvc (patterns_eq_iff.mp h c)
  · exact fun h => huc ((patterns_eq_iff (X := transposeMat M.val) (Y := transposeMat N.val)).mp h u)
  · exact fun h => hud ((patterns_eq_iff (X := transposeMat M.val) (Y := transposeMat N.val)).mp h u)

/-- All wide row pairs are confined to the fixed pair. -/
def OnlyRows (r : ι → ℕ) (s : κ → ℕ) (u v : ι) : Prop :=
  ∀ (M : Cls r s) a b, WideRows M.val a b → (a = u ∨ a = v) ∧ (b = u ∨ b = v)

/-- The corresponding confinement for columns. -/
def OnlyCols (r : ι → ℕ) (s : κ → ℕ) (c d : κ) : Prop :=
  ∀ (M : Cls r s) a b, WideCols M.val a b → (a = c ∨ a = d) ∧ (b = c ∨ b = d)

/-! ## Local interchange arguments for Steps 2 and 3 -/

/-- A switch with the orientation suppressed; this avoids repeating the argument
when the two participating rows are presented in the opposite order. -/
structure Move (X Y : Mat ι κ) (a b : ι) (c d : κ) : Prop where
  rows : a ≠ b
  cols : c ≠ d
  opposite : X a c ≠ X a d
  cross_c : X b c = X a d
  cross_d : X b d = X a c
  ac : Y a c = X b c
  ad : Y a d = X b d
  bc : Y b c = X a c
  bd : Y b d = X a d
  outside : ∀ i j, ¬ ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) → Y i j = X i j

theorem move_of_interchange {X Y : Mat ι κ} (h : Interchange X Y) :
    ∃ a b c d, Move X Y a b c d := by
  rcases h with ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
  refine ⟨a, b, c, d, hab, hcd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout⟩ <;> simp_all

theorem Move.swap_rows {X Y : Mat ι κ} {a b : ι} {c d : κ} (h : Move X Y a b c d) :
    Move X Y b a c d := by
  refine ⟨h.rows.symm, h.cols, ?_, h.cross_d.symm, h.cross_c.symm,
    h.bc, h.bd, h.ac, h.ad, fun i j hij => h.outside i j (by tauto)⟩
  simpa [h.cross_c, h.cross_d] using h.opposite.symm

theorem Move.incomparable {X Y : Mat ι κ} {a b : ι} {c d : κ} (h : Move X Y a b c d) :
    (∃ j, X a j = true ∧ X b j = false) ∧ (∃ j, X b j = true ∧ X a j = false) := by
  have hc := h.cross_c
  have hd := h.cross_d
  have hn := h.opposite
  cases h1 : X a c <;> cases h2 : X a d
  · simp_all
  · exact ⟨⟨d, h2, hd.trans h1⟩, ⟨c, hc.trans h2, h1⟩⟩
  · exact ⟨⟨c, h1, hc.trans h2⟩, ⟨d, hd.trans h1, h2⟩⟩
  · simp_all

theorem Move.unchanged_row {X Y : Mat ι κ} {a b i : ι} {c d : κ}
    (h : Move X Y a b c d) (hia : i ≠ a) (hib : i ≠ b) : Y i = X i := by
  funext j
  exact h.outside i j (by tauto)

theorem Move.unchanged_col {X Y : Mat ι κ} {a b : ι} {c d j : κ}
    (h : Move X Y a b c d) (hjc : j ≠ c) (hjd : j ≠ d) (i : ι) : Y i j = X i j :=
  h.outside i j (by tauto)

theorem three_le_filter {α : Type*} [Fintype α] [DecidableEq α] {p : α → Prop}
    [DecidablePred p] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : p a) (hb : p b) (hc : p c) : 3 ≤ (univ.filter p).card := by
  have hs : ({a, b, c} : Finset α) ⊆ univ.filter p := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp_all
  have hh := card_le_card hs
  simpa [hab, hac, hbc] using hh

/-- Two oppositely oriented differences exhaust a pair that is not wide. -/
theorem not_wide_outside {X : Mat ι κ} {u v : ι} {c d : κ}
    (hinc : (∃ j, X u j = true ∧ X v j = false) ∧
      (∃ j, X v j = true ∧ X u j = false))
    (hc : X u c ≠ X v c) (hd : X u d ≠ X v d) (hcd : c ≠ d)
    (hn : ¬ WideRows X u v) {j : κ} (hjc : j ≠ c) (hjd : j ≠ d) : X u j = X v j := by
  by_contra hj
  exact hn ⟨hinc.1, hinc.2, three_le_filter hcd hjc.symm hjd.symm hc hd hj⟩

/-- Step 2's forbidden mixed interchange: the outside row would become a copy
of one member of the wide pair, producing another wide pair. -/
theorem mixed_impossible {X Y : Cls r s} {u v w : ι} {c d : κ}
    (honly : OnlyRows r s u v) (hw : WideRows X.val u v)
    (hwu : w ≠ u) (hwv : w ≠ v) (h : Move X.val Y.val u w c d) : False := by
  have hnot : ¬ WideRows X.val u w := by
    intro hh
    exact (honly X u w hh).2.elim hwu hwv
  have hcopy : Y.val w = X.val u := by
    funext j
    by_cases hjc : j = c
    · subst j; exact h.bc
    by_cases hjd : j = d
    · subst j; exact h.bd
    rw [h.unchanged_col hjc hjd w]
    symm
    apply not_wide_outside h.incomparable ?_ ?_ h.cols hnot hjc hjd
    · simpa [h.cross_c] using h.opposite
    · simpa [h.cross_d] using h.opposite.symm
  have hv : Y.val v = X.val v := h.unchanged_row (wide_ne hw).symm hwv.symm
  have hnew : WideRows Y.val w v := by
    simpa only [WideRows, hcopy, hv] using hw
  exact (honly Y w v hnew).1.elim hwu hwv

theorem onlyRows_symm {u v : ι} (h : OnlyRows r s u v) : OnlyRows r s v u := by
  intro M a b hw
  exact ⟨(h M a b hw).1.symm, (h M a b hw).2.symm⟩

theorem no_mixed {X Y : Cls r s} {u v a b : ι} {c d : κ}
    (honly : OnlyRows r s u v) (hw : WideRows X.val u v)
    (h : Move X.val Y.val a b c d) :
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v)) ∨
      ((a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v)) := by
  by_cases ha : a = u ∨ a = v
  · by_cases hb : b = u ∨ b = v
    · exact Or.inl ⟨ha, hb⟩
    · have hbu : b ≠ u := by tauto
      have hbv : b ≠ v := by tauto
      rcases ha with rfl | rfl
      · exact (mixed_impossible honly hw hbu hbv h).elim
      · exact (mixed_impossible (onlyRows_symm honly) (wide_symm hw) hbv hbu h).elim
  · by_cases hb : b = u ∨ b = v
    · have hau : a ≠ u := by tauto
      have hav : a ≠ v := by tauto
      rcases hb with rfl | rfl
      · exact (mixed_impossible honly hw hau hav h.swap_rows).elim
      · exact (mixed_impossible (onlyRows_symm honly) (wide_symm hw) hav hau h.swap_rows).elim
    · exact Or.inr ⟨by tauto, by tauto⟩

/-- Columns in which two rows differ. -/
def rowDiff (X : Mat ι κ) (u v : ι) : Finset κ := univ.filter (fun j => X u j ≠ X v j)

theorem Move.reverse {X Y : Mat ι κ} {a b : ι} {c d : κ} (h : Move X Y a b c d) :
    Move Y X a b c d := by
  refine ⟨h.rows, h.cols, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i j hij => (h.outside i j hij).symm⟩
  · simpa [h.ac, h.ad, h.cross_c, h.cross_d] using h.opposite.symm
  · simp [h.bc, h.ad, h.cross_d]
  · simp [h.bd, h.ac, h.cross_c]
  · exact h.bc.symm
  · exact h.bd.symm
  · exact h.ac.symm
  · exact h.ad.symm

theorem Move.preserves_pair {X Y : Mat ι κ} {u v : ι} {c d : κ}
    (h : Move X Y u v c d) (hw : WideRows X u v) :
    WideRows Y u v ∧ rowDiff Y u v = rowDiff X u v := by
  have heq : rowDiff Y u v = rowDiff X u v := by
    ext j
    simp only [rowDiff, mem_filter, mem_univ, true_and]
    by_cases hjc : j = c
    · subst j
      simp [h.ac, h.bc, ne_comm]
    by_cases hjd : j = d
    · subst j
      simp [h.ad, h.bd, ne_comm]
    rw [h.unchanged_col hjc hjd u, h.unchanged_col hjc hjd v]
  refine ⟨⟨h.reverse.incomparable.1, h.reverse.incomparable.2, ?_⟩, heq⟩
  change 3 ≤ (rowDiff Y u v).card
  rw [heq]
  exact hw.2.2

/-- Step 2, one edge: the wide pair and its difference set are preserved. -/
theorem step_preserves {X Y : Cls r s} {u v : ι}
    (honly : OnlyRows r s u v) (hw : WideRows X.val u v) (hXY : (IG r s).Adj X Y) :
    WideRows Y.val u v ∧ rowDiff Y.val u v = rowDiff X.val u v := by
  obtain ⟨a, b, c, d, h⟩ := move_of_interchange (adj_interchange hXY)
  rcases no_mixed honly hw h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (h.rows rfl).elim
    · exact h.preserves_pair hw
    · exact h.swap_rows.preserves_pair hw
    · exact (h.rows rfl).elim
  · have hu := h.unchanged_row ha.1.symm hb.1.symm
    have hv := h.unchanged_row ha.2.symm hb.2.symm
    exact ⟨by simpa only [WideRows, hu, hv] using hw, by simp only [rowDiff, hu, hv]⟩

/-- Step 2 along Ryser's path, expressed as induction on reachability. -/
theorem all_preserve {u v : ι} (honly : OnlyRows r s u v)
    (M : Cls r s) (hw : WideRows M.val u v) (X : Cls r s) :
    WideRows X.val u v ∧ rowDiff X.val u v = rowDiff M.val u v := by
  have hr := (ryser_connected ι κ r s ⟨M⟩).preconnected M X
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨hw, rfl⟩
  | @tail Y Z _ hYZ ih =>
    have hh := step_preserves honly ih.1 hYZ
    exact ⟨hh.1, hh.2.trans ih.2⟩

theorem Move.changed_loc {X Y : Mat ι κ} {a b i : ι} {c d j : κ}
    (h : Move X Y a b c d) (hne : X i j ≠ Y i j) :
    (i = a ∨ i = b) ∧ (j = c ∨ j = d) := by
  by_contra hn
  exact hne (h.outside i j hn).symm

theorem Move.row_opposite {X Y : Mat ι κ} {a b i : ι} {c d : κ}
    (h : Move X Y a b c d) (hi : i = a ∨ i = b) : X i c ≠ X i d := by
  rcases hi with rfl | rfl
  · exact h.opposite
  · simpa [h.cross_c, h.cross_d] using h.opposite.symm

/-- An interchange cannot change two equal entries in one row. -/
theorem Move.equal_entry_unchanged {X Y : Mat ι κ} {a b i : ι} {c d j k : κ}
    (h : Move X Y a b c d) (hne : X i j ≠ Y i j) (hjk : j ≠ k)
    (heq : X i j = X i k) : Y i k = X i k := by
  obtain ⟨hi, hj⟩ := h.changed_loc hne
  have ho := h.row_opposite hi
  apply h.outside
  rintro ⟨_, hk⟩
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact hjk rfl
  · exact ho heq
  · exact ho heq.symm
  · exact hjk rfl

theorem opposite_column {X : Mat ι κ} {u v : ι} {d : κ}
    (hw : WideRows X u v) (hd : X u d ≠ X v d) :
    ∃ e : κ, d ≠ e ∧ X u d ≠ X u e ∧ X v d ≠ X v e ∧
      (∃ i, X i d = true ∧ X i e = false) ∧
      (∃ i, X i e = true ∧ X i d = false) := by
  cases hu : X u d <;> cases hv : X v d
  · simp_all
  · obtain ⟨e, hue, hve⟩ := hw.1
    have hde : d ≠ e := by intro h; subst e; simp_all
    exact ⟨e, hde, by simp [hue], by simp [hve], ⟨v, hv, hve⟩, ⟨u, hue, hu⟩⟩
  · obtain ⟨e, hve, hue⟩ := hw.2.1
    have hde : d ≠ e := by intro h; subst e; simp_all
    exact ⟨e, hde, by simp [hue], by simp [hve], ⟨u, hu, hue⟩, ⟨v, hve, hv⟩⟩
  · simp_all

/-- The path to a matrix with a different entry contains a switch changing that entry.
Step 3 only needs such a switch; the earlier unchanged prefix of the paper's
first such switch is immaterial after Step 2 has been propagated to every matrix. -/
theorem changing_edge (M N : Cls r s) (i : ι) (j : κ) (hne : M.val i j ≠ N.val i j) :
    ∃ X Y : Cls r s, (IG r s).Adj X Y ∧ X.val i j ≠ Y.val i j := by
  by_contra hn
  push Not at hn
  have hr := (ryser_connected ι κ r s ⟨M⟩).preconnected M N
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have heq : M.val i j = N.val i j := by
    clear hne
    induction hr with
    | refl => rfl
    | @tail X Y _ hXY ih => exact ih.trans (hn X Y hXY)
  exact hne heq

/-- Steps 2--3: in an invariant-free class with at least three rows, a wide
row pair and unique possible wide row and column pairs are impossible. -/
theorem unique_pair_contradiction (hIF : IsInvariantFree r s) (hm : 3 ≤ Fintype.card ι)
    {u v : ι} {c d : κ} (hcd : c ≠ d)
    (hrows : OnlyRows r s u v) (hcols : OnlyCols r s c d)
    (M : Cls r s) (hw : WideRows M.val u v) : False := by
  have huv := wide_ne hw
  obtain ⟨w, _, hwout⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({u, v} : Finset ι)) (t := univ) (by simp [huv]; omega)
  have hwu : w ≠ u := fun h => hwout (by simp [h])
  have hwv : w ≠ v := fun h => hwout (by simp [h])
  obtain ⟨f, hf, hfout⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({c, d} : Finset κ)) (t := rowDiff M.val u v)
      (by simp only [card_pair hcd, rowDiff]; have := hw.2.2; omega)
  have hfc : f ≠ c := fun h => hfout (by simp [h])
  have hfd : f ≠ d := fun h => hfout (by simp [h])
  obtain ⟨P, Q, hPQ⟩ := hIF.2 w f
  have hN : ∃ N : Cls r s, M.val w f ≠ N.val w f := by
    by_cases hp : M.val w f = P.val w f
    · exact ⟨Q, by rwa [hp]⟩
    · exact ⟨P, hp⟩
  obtain ⟨N, hMN⟩ := hN
  obtain ⟨X, Y, hXY, hchange⟩ := changing_edge M N w f hMN
  have hX := all_preserve hrows M hw X
  have hdiff : X.val u f ≠ X.val v f := by
    have : f ∈ rowDiff X.val u v := by rwa [hX.2]
    exact (mem_filter.mp this).2
  obtain ⟨a, b, k, l, hmove⟩ := move_of_interchange (adj_interchange hXY)
  have hnone : (a ≠ u ∧ a ≠ v) ∧ (b ≠ u ∧ b ≠ v) := by
    rcases no_mixed hrows hX.1 hmove with hh | hh
    · have hwa : w ≠ a := by rcases hh.1 with rfl | rfl <;> assumption
      have hwb : w ≠ b := by rcases hh.2 with rfl | rfl <;> assumption
      exact (hchange (congrFun (hmove.unchanged_row hwa hwb) f).symm).elim
    · exact hh
  have hu : Y.val u = X.val u := hmove.unchanged_row hnone.1.1.symm hnone.2.1.symm
  have hv : Y.val v = X.val v := hmove.unchanged_row hnone.1.2.symm hnone.2.2.symm
  obtain ⟨e, hfe, huf, hvf, hinc1, hinc2⟩ := opposite_column hX.1 hdiff
  have hnwide : ¬ WideCols X.val f e := by
    intro hh
    exact (hcols X f e hh).1.elim hfc hfd
  have hwe : X.val w f = X.val w e :=
    not_wide_outside (X := transposeMat X.val) ⟨hinc1, hinc2⟩ huf hvf huv hnwide hwu hwv
  have hYe : Y.val w e = X.val w e := hmove.equal_entry_unchanged hchange hfe hwe
  have hYdiff : Y.val w f ≠ Y.val w e := by
    intro hh
    apply hchange
    exact hwe.trans (hYe.symm.trans hh.symm)
  have hincY : (∃ i, Y.val i f = true ∧ Y.val i e = false) ∧
      (∃ i, Y.val i e = true ∧ Y.val i f = false) := by
    -- The opposite orientations are already witnessed on the untouched rows.
    cases huf' : X.val u f <;> cases hvf' : X.val v f
    · simp_all
    · refine ⟨⟨v, ?_, ?_⟩, ⟨u, ?_, ?_⟩⟩ <;> simp_all
    · refine ⟨⟨u, ?_, ?_⟩, ⟨v, ?_, ?_⟩⟩ <;> simp_all
    · simp_all
  have hnew : WideCols Y.val f e :=
    ⟨hincY.1, hincY.2, three_le_filter huv hwu.symm hwv.symm
      (by simpa only [hu] using huf) (by simpa only [hv] using hvf) hYdiff⟩
  exact (hcols Y f e hnew).1.elim hfc hfd

theorem transpose_invariantFree (h : IsInvariantFree r s) : IsInvariantFree s r := by
  refine ⟨h.1.map transpose, ?_⟩
  intro j i
  obtain ⟨M, N, hMN⟩ := h.2 i j
  exact ⟨transpose M, transpose N, hMN⟩

theorem transpose_onlyRows {c d : κ} (h : OnlyCols r s c d) : OnlyRows s r c d :=
  fun M a b hw => h (transpose M) a b hw

theorem transpose_onlyCols {u v : ι} (h : OnlyRows r s u v) : OnlyCols s r u v :=
  fun M a b hw => h (transpose M) a b hw

theorem pair_of_two {α : Type*} {u v a b : α} (huv : u ≠ v)
    (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) :
    (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by
  grind

/-- The part of Step 1 needed below: every wide pair is confined to the two
chosen separating lines. Unlike the printed proof, we do not first show that
the two given matrices are adjacent. Their equal margins already supply two
separating rows and columns, which suffice for this uniqueness conclusion. -/
theorem onlyRows_of_meets (h51 : Lemma51) (M N : Cls r s) {u v : ι}
    (huv : u ≠ v) (hu : rowPattern M.val u ≠ rowPattern N.val u)
    (hv : rowPattern M.val v ≠ rowPattern N.val v)
    (hmeet : ∀ L, rowPattern M.val L ≠ rowPattern N.val L →
      ∀ X Y Z : Cls r s, (IG r s).Adj X Y → (IG r s).Adj Y Z → (IG r s).Adj X Z →
        ∃ e ∈ triSupport X.val Y.val Z.val, e.1 = L) : OnlyRows r s u v := by
  intro A a b hw
  obtain ⟨X, Y, h1, h2, h3, hs⟩ := (h51 ι κ r s).2.1 A a b hw
  obtain ⟨e, he, heu⟩ := hmeet u hu A X Y h1 h2 h3
  obtain ⟨f, hf, hfv⟩ := hmeet v hv A X Y h1 h2 h3
  exact pair_of_two huv (by simpa [heu] using hs e he) (by simpa [hfv] using hs f hf)

theorem onlyCols_of_meets (h51 : Lemma51) (M N : Cls r s) {c d : κ}
    (hcd : c ≠ d) (hc : colPattern M.val c ≠ colPattern N.val c)
    (hd : colPattern M.val d ≠ colPattern N.val d)
    (hmeet : ∀ L, colPattern M.val L ≠ colPattern N.val L →
      ∀ X Y Z : Cls r s, (IG r s).Adj X Y → (IG r s).Adj Y Z → (IG r s).Adj X Z →
        ∃ e ∈ triSupport X.val Y.val Z.val, e.2 = L) : OnlyCols r s c d := by
  intro A a b hw
  obtain ⟨X, Y, h1, h2, h3, hs⟩ := (h51 ι κ r s).2.2 A a b hw
  obtain ⟨e, he, hec⟩ := hmeet c hc A X Y h1 h2 h3
  obtain ⟨f, hf, hfd⟩ := hmeet d hd A X Y h1 h2 h3
  exact pair_of_two hcd (by simpa [hec] using hs e he) (by simpa [hfd] using hs f hf)

theorem wide_confined {X : Mat ι κ} {u v a b : ι}
    (hw : WideRows X a b) (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) : WideRows X u v := by
  have hab := wide_ne hw
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact hw
  · exact wide_symm hw
  · exact (hab rfl).elim

/-- Lemma 5.1(a,b) supplies the initial wide pair for Step 2. -/
theorem triangle_has_wide (h51 : Lemma51) {X Y Z : Cls r s}
    (h1 : (IG r s).Adj X Y) (h2 : (IG r s).Adj Y Z) (h3 : (IG r s).Adj X Z) :
    (∃ a b : ι, WideRows X.val a b) ∨ (∃ c d : κ, WideCols X.val c d) := by
  obtain ⟨U, C, hc, _, hrows, hcols⟩ := (h51 ι κ r s).1 X Y Z h1 h2 h3
  rcases hc with ⟨hU, _⟩ | ⟨_, hC⟩
  · obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hU
    exact Or.inl ⟨a, b, (hrows hU a (by simp [heq]) b (by simp [heq]) hab).1⟩
  · obtain ⟨c, d, hcd, heq⟩ := card_eq_two.mp hC
    exact Or.inr ⟨c, d, (hcols hC c (by simp [heq]) d (by simp [heq]) hcd).1⟩

end Brualdi.InterchangeV5.Tri

namespace Brualdi.InterchangeV5

/-- **Lemma 5.1.** Triangle supports, their wide pairs, and the converse construction. -/
theorem lemma51 : Lemma51 := by
  intro ι κ _ _ _ _ r s
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z hXY hYZ hXZ
    have h1 := Tri.adj_interchange hXY
    have h2 := Tri.adj_interchange hYZ
    have h3 := Tri.adj_interchange hXZ
    obtain ⟨U, C, hc, hs⟩ := Tri.support_rectangle h1 h2 h3
    refine ⟨U, C, hc, hs, ?_, ?_⟩
    · intro hU u hu v hv huv
      have hC : C.card = 3 := by rcases hc with hc | hc <;> omega
      exact Tri.triangle_wide h1 h2 h3 hU hC hs hu hv huv
    · intro hC c hc' d hd hcd
      have hU : U.card = 3 := by rcases hc with hc | hc <;> omega
      exact Tri.triangle_wide (Tri.transpose_interchange h1) (Tri.transpose_interchange h2)
        (Tri.transpose_interchange h3) hC hU (Tri.support_transpose hs) hc' hd hcd
  · intro M u v hw
    exact Tri.wide_triangle M hw
  · intro M c d hw
    obtain ⟨X, Y, h1, h2, h3, hs⟩ := Tri.wide_triangle (Tri.transpose M) hw
    refine ⟨Tri.transpose X, Tri.transpose Y, Tri.transpose_adj h1, Tri.transpose_adj h2,
      Tri.transpose_adj h3, ?_⟩
    intro e he
    apply hs (e.2, e.1)
    simpa only [triSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Tri.transpose, transposeMat] using he

/-- **Lemma 5.2**, conditional on Lemma 5.1: a separating line with a
triangle in a fiber. The contradiction follows Steps 1--3 of Section 5. -/
theorem lemma52_of (h51 : Lemma51) : Lemma52 := by
  intro ι κ _ _ _ _ r s hIF hm hn hnb M N hMN
  classical
  by_contra hnone
  have hmeetRows : ∀ L, rowPattern M.val L ≠ rowPattern N.val L →
      ∀ X Y Z : Cls r s, (IG r s).Adj X Y → (IG r s).Adj Y Z → (IG r s).Adj X Z →
        ∃ e ∈ triSupport X.val Y.val Z.val, e.1 = L := by
    intro L hL X Y Z h1 h2 h3
    by_contra hmiss
    push Not at hmiss
    exact hnone (Or.inl ⟨L, hL, X, Y, Z, h1, h2, h3, hmiss,
      Tri.triangle_fiber_nonbip h1 h2 h3 hmiss⟩)
  have hmeetCols : ∀ L, colPattern M.val L ≠ colPattern N.val L →
      ∀ X Y Z : Cls r s, (IG r s).Adj X Y → (IG r s).Adj Y Z → (IG r s).Adj X Z →
        ∃ e ∈ triSupport X.val Y.val Z.val, e.2 = L := by
    intro L hL X Y Z h1 h2 h3
    by_contra hmiss
    push Not at hmiss
    have ht : ∀ e ∈ triSupport (Tri.transpose X).val (Tri.transpose Y).val
        (Tri.transpose Z).val, e.1 ≠ L := by
      intro e he
      exact hmiss (e.2, e.1) (by
        simpa only [triSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Tri.transpose, transposeMat] using he)
    exact hnone (Or.inr ⟨L, hL, X, Y, Z, h1, h2, h3, hmiss,
      Tri.triangle_fiber_nonbip (Tri.transpose_adj h1) (Tri.transpose_adj h2)
        (Tri.transpose_adj h3) ht⟩)
  obtain ⟨⟨u, v, huv, hu, hv⟩, ⟨c, d, hcd, hc, hd⟩⟩ := Tri.separated_lines M N hMN
  have hrows := Tri.onlyRows_of_meets h51 M N huv hu hv hmeetRows
  have hcols := Tri.onlyCols_of_meets h51 M N hcd hc hd hmeetCols
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hk : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have htri : HasTriangle (IG r s) := by
    by_contra ht
    exact hnb ((brualdi_6_3_4 ι κ r s hi hk hIF).1.mpr ht)
  obtain ⟨X, Y, Z, h1, h2, h3⟩ := htri
  rcases Tri.triangle_has_wide h51 h1 h2 h3 with ⟨a, b, hw⟩ | ⟨a, b, hw⟩
  · have hab := hrows X a b hw
    exact Tri.unique_pair_contradiction hIF hm hcd hrows hcols X
      (Tri.wide_confined hw hab.1 hab.2)
  · have hab := hcols X a b hw
    exact Tri.unique_pair_contradiction (Tri.transpose_invariantFree hIF) hn huv
      (Tri.transpose_onlyRows hcols) (Tri.transpose_onlyCols hrows) (Tri.transpose X)
      (Tri.wide_confined hw hab.1 hab.2)

/-- **Lemma 5.2.** The choice of the line, using the proved Lemma 5.1. -/
theorem lemma52 : Lemma52 := lemma52_of lemma51

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.lemma51
#print axioms Brualdi.InterchangeV5.lemma52_of
#print axioms Brualdi.InterchangeV5.lemma52
