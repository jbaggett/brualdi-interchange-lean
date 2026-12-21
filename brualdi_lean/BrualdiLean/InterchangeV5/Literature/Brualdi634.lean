/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Defs

/-!
# Brualdi's Theorem 6.3.4 (Theorem 2.2 of the paper)

The proof uses the three-column triangle construction of Lemma 5.1.
In a triangle-free class each interchange exchanges two entire rows.
Connectivity transports row patterns; invariant-freeness then forces equal
row sums, and transposition gives equal column sums. A local argument with
an alternating rectangle forces each margin to be one or its complementary
size. Permutation parity supplies the converse.

This replaces the book's appeal to Corollary 6.3.3 and its circulant-matrix
construction with pattern transport and local rectangles. Ryser connectivity
is an explicit hypothesis, not a cited axiom.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Brualdi.InterchangeV5.Lit.B634

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {r : ι → ℕ} {s : κ → ℕ}

-- The following local constructions are copied from `InterchangeV5/Triangles.lean`.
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

@[scoped simp] theorem transpose_twice (M : Cls r s) : transpose (transpose M) = M := rfl

theorem transpose_adj {M N : Cls r s} (h : (IG r s).Adj M N) :
    (IG s r).Adj (transpose M) (transpose N) :=
  interchange_adj (transpose_interchange (adj_interchange h))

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



/-! ## Triangle-free classes and row-pattern transport -/

theorem bipartite_no_triangle {V : Type} {G : SimpleGraph V}
    (hb : IsBipartite G) : ¬ HasTriangle G := by
  rintro ⟨x, y, z, hxy, hyz, hxz⟩
  obtain ⟨col, hc⟩ := hb
  have h1 := hc x y hxy
  have h2 := hc y z hyz
  have h3 := hc x z hxz
  cases hx : col x <;> cases hy : col y <;> cases hz : col z <;> simp_all

theorem transpose_no_triangle (hn : ¬ HasTriangle (IG r s)) :
    ¬ HasTriangle (IG s r) := by
  rintro ⟨X, Y, Z, h1, h2, h3⟩
  exact hn ⟨transpose X, transpose Y, transpose Z,
    transpose_adj h1, transpose_adj h2, transpose_adj h3⟩

theorem no_wide_rows (hn : ¬ HasTriangle (IG r s)) (M : Cls r s) (a b : ι) :
    ¬ WideRows M.val a b := by
  intro hw
  obtain ⟨X, Y, h1, h2, h3, _⟩ := wide_triangle M hw
  exact hn ⟨M, X, Y, h1, h2, h3⟩

theorem no_wide_cols (hn : ¬ HasTriangle (IG r s)) (M : Cls r s) (c d : κ) :
    ¬ WideCols M.val c d :=
  no_wide_rows (transpose_no_triangle hn) (transpose M) c d

/-- Equal or increasing cardinality forces an opposite difference. -/
theorem opposite_of_card_le {α : Type} [Fintype α] [DecidableEq α]
    {f g : α → Bool} {c : α}
    (hc : (univ.filter (fun j => f j = true)).card ≤
      (univ.filter (fun j => g j = true)).card)
    (hf : f c = true) (hg : g c = false) : ∃ d, g d = true ∧ f d = false := by
  by_contra hn
  have hsub : univ.filter (fun j => g j = true) ⊆
      univ.filter (fun j => f j = true) := by
    intro j hj
    have hgj : g j = true := (mem_filter.mp hj).2
    have hfj : f j = true := by
      cases h : f j
      · exact (hn ⟨j, hgj, h⟩).elim
      · rfl
    simp [hfj]
  have heq := eq_of_subset_of_card_le hsub hc
  have : c ∈ univ.filter (fun j => g j = true) := by rw [heq]; simp [hf]
  simp [hg] at this

/-- Non-wide incomparable rows have the same number of ones. -/
theorem row_card_eq_of_opposite {M : Mat ι κ} {a b : ι} {c d : κ}
    (hn : ¬ WideRows M a b) (h1 : M a c = true) (h2 : M b c = false)
    (h3 : M b d = true) (h4 : M a d = false) :
    (rowPattern M a).card = (rowPattern M b).card := by
  have hcd : c ≠ d := by intro h; subst d; simp_all
  apply card_filter_equiv _ _ (Equiv.swap c d)
  intro j
  by_cases hjc : j = c
  · subst j; simp [h1, h3]
  by_cases hjd : j = d
  · subst j; simp [h2, h4]
  rw [Equiv.swap_apply_of_ne_of_ne hjc hjd]
  exact not_wide_outside ⟨⟨c, h1, h2⟩, ⟨d, h3, h4⟩⟩
    (by simp [h1, h2]) (by simp [h3, h4]) hcd hn hjc hjd

/-- Without a triangle, a switch exchanges two entire row patterns. -/
theorem interchange_rows (hn : ¬ HasTriangle (IG r s)) {M N : Cls r s}
    (h : (IG r s).Adj M N) :
    ∃ a b : ι, ∀ i, N.val i = M.val (Equiv.swap a b i) := by
  obtain ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩ :=
    adj_interchange h
  have he (j : κ) (hjc : j ≠ c) (hjd : j ≠ d) : M.val a j = M.val b j :=
    not_wide_outside ⟨⟨c, h1, h4⟩, ⟨d, h2, h3⟩⟩
      (by simp [h1, h4]) (by simp [h2, h3]) hcd (no_wide_rows hn M a b) hjc hjd
  refine ⟨a, b, ?_⟩
  intro i
  funext j
  by_cases hia : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases hjc : j = c
    · subst j; exact h5.trans h4.symm
    by_cases hjd : j = d
    · subst j; exact h7.trans h2.symm
    exact (ho a j (by tauto)).trans (he j hjc hjd)
  by_cases hib : i = b
  · subst i
    rw [Equiv.swap_apply_right]
    by_cases hjc : j = c
    · subst j; exact h8.trans h1.symm
    by_cases hjd : j = d
    · subst j; exact h6.trans h3.symm
    exact (ho b j (by tauto)).trans (he j hjc hjd).symm
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  exact ho i j (by tauto)

/-- Connectivity makes every row pattern occur already in any chosen matrix. -/
theorem row_transport (hn : ¬ HasTriangle (IG r s)) (hc : (IG r s).Connected)
    (M N : Cls r s) (i : ι) : ∃ k, N.val i = M.val k := by
  have hp := hc.preconnected M N
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  suffices ∀ i, ∃ k, N.val i = M.val k from this i
  induction hp with
  | refl => exact fun i => ⟨i, rfl⟩
  | @tail X Y _ hXY ih =>
    obtain ⟨a, b, he⟩ := interchange_rows hn hXY
    intro i
    obtain ⟨k, hk⟩ := ih (Equiv.swap a b i)
    exact ⟨k, (he i).trans hk⟩

theorem variable_values (hIF : IsInvariantFree r s) (i : ι) (j : κ) :
    (∃ M : Cls r s, M.val i j = true) ∧ (∃ M : Cls r s, M.val i j = false) := by
  obtain ⟨M, N, h⟩ := hIF.2 i j
  cases hM : M.val i j <;> cases hN : N.val i j
  · simp_all
  · exact ⟨⟨N, hN⟩, ⟨M, hM⟩⟩
  · exact ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
  · simp_all

theorem row_bounds (hIF : IsInvariantFree r s) (i : ι) (j : κ) :
    0 < r i ∧ r i < Fintype.card κ := by
  obtain ⟨⟨M, hM⟩, ⟨N, hN⟩⟩ := variable_values hIF i j
  constructor
  · rw [← M.property.1 i]
    exact card_pos.mpr ⟨j, by simp [rowPattern, hM]⟩
  · rw [← N.property.1 i, ← card_univ]
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun he => by
      have : j ∈ rowPattern N.val i := he.symm ▸ mem_univ j
      simp [rowPattern, hN] at this⟩

theorem transpose_invariantFree (h : IsInvariantFree r s) : IsInvariantFree s r := by
  refine ⟨h.1.map transpose, ?_⟩
  intro j i
  obtain ⟨M, N, hMN⟩ := h.2 i j
  exact ⟨transpose M, transpose N, hMN⟩

/-- The role of Corollary 6.3.3 in Brualdi's proof, derived from connectivity. -/
theorem row_sums_eq (hn : ¬ HasTriangle (IG r s)) (hc : (IG r s).Connected)
    (hIF : IsInvariantFree r s) (hκ : Nonempty κ) (a b : ι) : r a = r b := by
  suffices ∀ a b : ι, ¬ r a < r b by
    have hab := this a b
    have hba := this b a
    omega
  intro a b hab
  obtain ⟨M⟩ := hIF.1
  obtain ⟨j₀⟩ := hκ
  have hlt := (row_bounds hIF b j₀).2
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := rowPattern M.val b) (t := univ) (by simpa [M.property.1 b] using hlt)
  have hMj : M.val b j = false := by simpa [rowPattern] using hj
  obtain ⟨N, hN⟩ := (variable_values hIF a j).1
  obtain ⟨k, hk⟩ := row_transport hn hc M N a
  have hkj : M.val k j = true := by rw [← hk]; exact hN
  have hcard : (rowPattern M.val k).card = r a := by
    rw [rowPattern, ← hk]
    exact N.property.1 a
  obtain ⟨d, hd1, hd2⟩ := opposite_of_card_le
    (f := M.val k) (g := M.val b) (by
      change (rowPattern M.val k).card ≤ (rowPattern M.val b).card
      rw [hcard, M.property.1 b]
      omega) hkj hMj
  have he := row_card_eq_of_opposite (no_wide_rows hn M k b) hkj hMj hd1 hd2
  rw [hcard, M.property.1 b] at he
  omega


/-! ## The local rectangle argument for uniform margins -/

/-- A non-wide equal-cardinality pair has at most one difference of either orientation. -/
theorem unique_forward {M : Mat ι κ} {a b : ι} {c e : κ}
    (hn : ¬ WideRows M a b)
    (hc : (rowPattern M a).card = (rowPattern M b).card)
    (h1 : M a c = true) (h2 : M b c = false)
    (h3 : M a e = true) (h4 : M b e = false) : c = e := by
  by_contra hce
  obtain ⟨d, hd1, hd2⟩ := opposite_of_card_le hc.le h1 h2
  have hcd : c ≠ d := by intro h; subst d; simp_all
  have hed : e ≠ d := by intro h; subst d; simp_all
  exact hn ⟨⟨c, h1, h2⟩, ⟨d, hd1, hd2⟩,
    three_le_filter hce hcd hed (by simp [h1, h2])
      (by simp [h3, h4]) (by simp [hd1, hd2])⟩

/-- An alternating rectangle cannot have both a common one and a common zero
outside its columns when both margins are uniform and the class is triangle-free. -/
theorem row_extreme (hn : ¬ HasTriangle (IG r s)) (hIF : IsInvariantFree r s)
    (hr : ∀ a b, r a = r b) (hs : ∀ c d, s c = s d) (a : ι) (j₀ : κ) :
    r a = 1 ∨ r a = Fintype.card κ - 1 := by
  by_contra h
  push Not at h
  have hb := row_bounds hIF a j₀
  obtain ⟨M⟩ := hIF.1
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (rowPattern M.val a).card by
    rw [M.property.1 a]; exact hb.1)
  have hac : M.val a c = true := by simpa [rowPattern] using hc
  have hcol := (row_bounds (transpose_invariantFree hIF) c a).2
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := colPattern M.val c) (t := univ) (by simpa [M.property.2 c] using hcol)
  have hbc : M.val b c = false := by simpa [colPattern] using hb
  have hrows : (rowPattern M.val a).card = (rowPattern M.val b).card := by
    rw [M.property.1 a, M.property.1 b, hr a b]
  obtain ⟨d, hbd, had⟩ := opposite_of_card_le hrows.le hac hbc
  have hab : a ≠ b := by intro he; subst b; simp_all
  have hcd : c ≠ d := by intro he; subst d; simp_all
  obtain ⟨e, he, hec⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c}) (t := rowPattern M.val a) (by
      simp only [card_singleton, M.property.1 a]
      omega)
  have hae : M.val a e = true := by simpa [rowPattern] using he
  have hec : e ≠ c := by simpa using hec
  have hed : e ≠ d := by intro he; subst d; simp_all
  obtain ⟨f, hf, hfd⟩ := exists_mem_notMem_of_card_lt_card
    (s := {d}) (t := (rowPattern M.val a)ᶜ) (by
      simp only [card_singleton, card_compl, M.property.1 a]
      have := (row_bounds hIF a j₀).2
      omega)
  have haf : M.val a f = false := by simpa [rowPattern] using hf
  have hfd : f ≠ d := by simpa using hfd
  have hfc : f ≠ c := by intro he; subst c; simp_all
  have hfe : f ≠ e := by intro he; subst e; simp_all
  have hout (j : κ) (hjc : j ≠ c) (hjd : j ≠ d) : M.val a j = M.val b j :=
    not_wide_outside ⟨⟨c, hac, hbc⟩, ⟨d, hbd, had⟩⟩
      (by simp [hac, hbc]) (by simp [had, hbd]) hcd
      (no_wide_rows hn M a b) hjc hjd
  have hbe : M.val b e = true := (hout e hec hed).symm.trans hae
  have hcols : (colPattern M.val e).card = (colPattern M.val c).card := by
    rw [M.property.2 e, M.property.2 c, hs e c]
  obtain ⟨x, hxc, hxe⟩ := opposite_of_card_le hcols.le hbe hbc
  have hxa : x ≠ a := by intro he; subst x; simp_all
  have hxb : x ≠ b := by intro he; subst x; simp_all
  have hxd : M.val x d = true := by
    have hh := not_wide_outside (X := transposeMat M.val)
      ⟨⟨a, hac, had⟩, ⟨b, hbd, hbc⟩⟩
      (by simp [transposeMat, hac, had]) (by simp [transposeMat, hbc, hbd])
      hab (no_wide_cols hn M c d) hxa hxb
    exact hh.symm.trans hxc
  have hxf : M.val x f = false := by
    have hh := not_wide_outside
      ⟨⟨d, hxd, had⟩, ⟨e, hae, hxe⟩⟩
      (by simp [hxd, had]) (by simp [hae, hxe]) hed.symm
      (no_wide_rows hn M x a) hfd hfe
    exact hh.trans haf
  have hcf : (colPattern M.val c).card = (colPattern M.val f).card := by
    rw [M.property.2 c, M.property.2 f, hs c f]
  have hax := unique_forward (M := transposeMat M.val)
    (no_wide_cols hn M c f) hcf hac haf hxc hxf
  exact hxa hax.symm

/-- Counting ones by rows or by columns gives the same total. -/
theorem sum_margins (M : Cls r s) : ∑ i, r i = ∑ j, s j := by
  simp only [← M.property.1, ← M.property.2, rowPattern, colPattern, card_filter]
  exact sum_comm


/-- The four possibilities for uniform extreme margins reduce to the two square cases. -/
theorem extreme_arithmetic {m n c d : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ht : m * c = n * d) (hc : c = 1 ∨ c = n - 1) (hd : d = 1 ∨ d = m - 1) :
    m = n ∧ ((c = 1 ∧ d = 1) ∨ (c = n - 1 ∧ d = n - 1)) := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · simp only [Nat.mul_one] at ht
    exact ⟨ht, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [Nat.mul_one] at ht
    have hmul := Nat.mul_le_mul_right (m - 1) hn
    have hm2 : m = 2 := by omega
    have hn2 : n = 2 := by simp [hm2] at ht; omega
    exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
  · simp only [Nat.mul_one] at ht
    have hmul := Nat.mul_le_mul_right (n - 1) hm
    have hn2 : n = 2 := by omega
    have hm2 : m = 2 := by simp [hn2] at ht; omega
    exact ⟨by omega, Or.inl ⟨by omega, rfl⟩⟩
  · have h1 := congrArg (fun k => m * k) hn1
    have h2 := congrArg (fun k => n * k) hm1
    have he : m = n := by nlinarith only [ht, h1, h2]
    exact ⟨he, Or.inr ⟨rfl, by rw [he]⟩⟩

/-- The difficult implication of Theorem 6.3.4, assuming Ryser connectivity
for the class and its transpose. -/
theorem no_triangle_classification (hn : ¬ HasTriangle (IG r s))
    (hc : (IG r s).Connected) (hcT : (IG s r).Connected)
    (hι : Nonempty ι) (hκ : Nonempty κ) (hIF : IsInvariantFree r s) :
    Fintype.card ι = Fintype.card κ ∧
      (((∀ i, r i = 1) ∧ (∀ j, s j = 1)) ∨
        ((∀ i, r i = Fintype.card κ - 1) ∧ (∀ j, s j = Fintype.card κ - 1))) := by
  have hIFT := transpose_invariantFree hIF
  have hnT := transpose_no_triangle hn
  have hr := row_sums_eq hn hc hIF hκ
  have hs := row_sums_eq hnT hcT hIFT hι
  obtain ⟨i₀⟩ := hι
  obtain ⟨j₀⟩ := hκ
  obtain ⟨M⟩ := hIF.1
  have htotal : Fintype.card ι * r i₀ = Fintype.card κ * s j₀ := by
    calc
      _ = ∑ _ : ι, r i₀ := by simp
      _ = ∑ i, r i := sum_congr rfl (fun i _ => (hr i i₀).symm)
      _ = ∑ j, s j := sum_margins M
      _ = ∑ _ : κ, s j₀ := sum_congr rfl (fun j _ => hs j j₀)
      _ = _ := by simp
  have hm : 2 ≤ Fintype.card ι := by
    have := row_bounds hIFT j₀ i₀
    omega
  have hncard : 2 ≤ Fintype.card κ := by
    have := row_bounds hIF i₀ j₀
    omega
  obtain ⟨he, hcases⟩ := extreme_arithmetic hm hncard htotal
    (row_extreme hn hIF hr hs i₀ j₀) (row_extreme hnT hIFT hs hr j₀ i₀)
  refine ⟨he, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨fun i => (hr i i₀).trans h1, fun j => (hs j j₀).trans h2⟩
  · exact Or.inr ⟨fun i => (hr i i₀).trans h1, fun j => (hs j j₀).trans h2⟩


/-! ## Permutation classes and their complements

The following isomorphism constructions are copied from
`InterchangeV5/ClassIsos.lean`; that module is not imported. -/

@[scoped simp] lemma mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∈ rowPattern M i ↔ M i j = true := by simp [rowPattern]

@[scoped simp] lemma mem_colPattern (M : Mat ι κ) (i : ι) (j : κ) :
    i ∈ colPattern M j ↔ M i j = true := by simp [colPattern]

lemma interchange_ne {M N : Mat ι κ} (h : Interchange M N) : M ≠ N := by
  rcases h with ⟨i, i', j, j', _, _, hM, _, _, _, hN, _⟩
  intro he
  rw [he, hN] at hM
  contradiction

lemma ig_adj_iff (M N : Cls r s) :
    (IG r s).Adj M N ↔ Interchange M.val N.val :=
  ⟨adj_interchange, interchange_adj⟩

variable {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

lemma reindex_filter_card {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun a => p (e a))).card = (Finset.univ.filter p).card := by
  apply Finset.card_bij (fun a _ => e a)
  · simp
  · intro a _ b _ hab
    exact e.injective hab
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩

def reindexMat (e : ι' ≃ ι) (f : κ' ≃ κ) (M : Mat ι κ) : Mat ι' κ' :=
  fun i j => M (e i) (f j)

lemma reindex_margins (e : ι' ≃ ι) (f : κ' ≃ κ)
    {r : ι → ℕ} {s : κ → ℕ} {M : Mat ι κ} (h : HasMargins r s M) :
    HasMargins (fun i => r (e i)) (fun j => s (f j)) (reindexMat e f M) := by
  constructor
  · intro i
    exact (reindex_filter_card f (fun j => M (e i) j = true)).trans (h.1 (e i))
  · intro j
    exact (reindex_filter_card e (fun i => M i (f j) = true)).trans (h.2 (f j))

lemma reindex_interchange (e : ι' ≃ ι) (f : κ' ≃ κ)
    {M N : Mat ι κ} (h : Interchange M N) :
    Interchange (reindexMat e f M) (reindexMat e f N) := by
  rcases h with ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩
  refine ⟨e.symm i, e.symm i', f.symm j, f.symm j',
    e.symm.injective.ne hi, f.symm.injective.ne hj, ?_⟩
  simp only [reindexMat, Equiv.apply_symm_apply]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro a b hab
  apply ho
  simpa only [Equiv.eq_symm_apply] using hab

def reindexEquiv (e : ι' ≃ ι) (f : κ' ≃ κ) (r : ι → ℕ) (s : κ → ℕ) :
    Cls r s ≃ Cls (fun i => r (e i)) (fun j => s (f j)) where
  toFun M := ⟨reindexMat e f M.val, reindex_margins e f M.property⟩
  invFun N := ⟨reindexMat e.symm f.symm N.val, by
    simpa using reindex_margins e.symm f.symm N.property⟩
  left_inv M := by ext i j; simp [reindexMat]
  right_inv N := by ext i j; simp [reindexMat]

def reindexIso (e : ι' ≃ ι) (f : κ' ≃ κ) (r : ι → ℕ) (s : κ → ℕ) :
    IG r s ≃g IG (fun i => r (e i)) (fun j => s (f j)) where
  toEquiv := reindexEquiv e f r s
  map_rel_iff' := by
    intro M N
    rw [ig_adj_iff, ig_adj_iff]
    constructor
    · intro h
      change Interchange (reindexMat e f M.val) (reindexMat e f N.val) at h
      have hM (P : Mat ι κ) : reindexMat e.symm f.symm (reindexMat e f P) = P := by
        funext i j
        simp [reindexMat]
      have hh := reindex_interchange e.symm f.symm h
      rw [hM, hM] at hh
      exact hh
    · exact reindex_interchange e f

lemma compl_margins {r : ι → ℕ} {s : κ → ℕ} {M : Mat ι κ}
    (h : HasMargins r s M) :
    HasMargins (fun i => Fintype.card κ - r i) (fun j => Fintype.card ι - s j)
      (complMat M) := by
  have hr (i : ι) : rowPattern (complMat M) i = (rowPattern M i)ᶜ := by
    ext j
    simp [complMat]
  have hc (j : κ) : colPattern (complMat M) j = (colPattern M j)ᶜ := by
    ext i
    simp [complMat]
  constructor
  · intro i
    rw [hr, Finset.card_compl, h.1]
  · intro j
    rw [hc, Finset.card_compl, h.2]

lemma compl_interchange {M N : Mat ι κ} (h : Interchange M N) :
    Interchange (complMat M) (complMat N) := by
  rcases h with ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩
  refine ⟨i, i', j', j, hi, hj.symm, ?_⟩
  simp only [complMat, h1, h2, h3, h4, h5, h6, h7, h8, Bool.not_false,
    Bool.not_true, true_and]
  intro a b hab
  rw [ho a b (by tauto)]

def complEquiv (r : ι → ℕ) (s : κ → ℕ) (hne : Nonempty (Cls r s)) :
    Cls r s ≃ Cls (fun i => Fintype.card κ - r i) (fun j => Fintype.card ι - s j) where
  toFun M := ⟨complMat M.val, compl_margins M.property⟩
  invFun N := ⟨complMat N.val, by
    obtain ⟨M⟩ := hne
    have hr (i : ι) : r i ≤ Fintype.card κ := M.property.1 i ▸ Finset.card_le_univ _
    have hs (j : κ) : s j ≤ Fintype.card ι := M.property.2 j ▸ Finset.card_le_univ _
    simpa only [Nat.sub_sub_self (hr _), Nat.sub_sub_self (hs _)]
      using compl_margins N.property⟩
  left_inv M := by ext i j; simp [complMat]
  right_inv N := by ext i j; simp [complMat]

def complIso (r : ι → ℕ) (s : κ → ℕ) (hne : Nonempty (Cls r s)) :
    IG r s ≃g IG (fun i => Fintype.card κ - r i) (fun j => Fintype.card ι - s j) where
  toEquiv := complEquiv r s hne
  map_rel_iff' := by
    intro M N
    rw [ig_adj_iff, ig_adj_iff]
    constructor
    · intro h
      change Interchange (complMat M.val) (complMat N.val) at h
      have hM (P : Mat ι κ) : complMat (complMat P) = P := by
        funext i j
        simp [complMat]
      have hh := compl_interchange h
      rw [hM, hM] at hh
      exact hh
    · exact compl_interchange

/-! The permutation matrix associated with a permutation sends row `i` to column `σ i`.
Consequently, exchanging two rows multiplies `σ` on the right by their transposition. -/

variable {α : Type} [Fintype α] [DecidableEq α]

def permMat (σ : Equiv.Perm α) : Mat α α := fun i j => decide (σ i = j)

lemma permMat_margins (σ : Equiv.Perm α) :
    HasMargins (fun _ => 1) (fun _ => 1) (permMat σ) := by
  have hr (i : α) : rowPattern (permMat σ) i = {σ i} := by
    ext j
    simp [permMat, eq_comm]
  have hc (j : α) : colPattern (permMat σ) j = {σ.symm j} := by
    ext i
    simp [permMat, Equiv.apply_eq_iff_eq_symm_apply]
  constructor
  · intro i; simp [hr]
  · intro j; simp [hc]

def permClass (σ : Equiv.Perm α) : Cls (fun _ : α => 1) (fun _ : α => 1) :=
  ⟨permMat σ, permMat_margins σ⟩

lemma permClass_injective : Function.Injective (permClass (α := α)) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  have h := congrArg (fun M : Cls (fun _ : α => 1) (fun _ : α => 1) => M.val i (τ i)) he
  simpa [permClass, permMat] using h

lemma permClass_surjective : Function.Surjective (permClass (α := α)) := by
  classical
  intro M
  choose f hf using fun i => Finset.card_eq_one.mp (M.property.1 i)
  have hm (i j : α) : M.val i j = true ↔ j = f i := by
    rw [← mem_rowPattern, hf i, Finset.mem_singleton]
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (colPattern M.val j).card by
      exact (M.property.2 j).symm ▸ Nat.zero_lt_one)
    exact ⟨i, ((hm i j).mp ((mem_colPattern _ _ _).mp hi)).symm⟩
  -- On a finite square index set, surjectivity supplies injectivity. This packages
  -- the paper's assertion that the unique one in each row defines a bijection.
  let σ : Equiv.Perm α := Equiv.ofBijective f hsurj.bijective_of_finite
  refine ⟨σ, ?_⟩
  apply Subtype.ext
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [permClass, permMat, σ, hm, eq_comm]

noncomputable def permEquiv (α : Type) [Fintype α] [DecidableEq α] :
    Equiv.Perm α ≃ Cls (fun _ : α => 1) (fun _ : α => 1) :=
  Equiv.ofBijective permClass ⟨permClass_injective, permClass_surjective⟩

lemma permMat_swap_interchange (σ : Equiv.Perm α) {i i' : α} (hi : i ≠ i') :
    Interchange (permMat σ) (permMat (σ * Equiv.swap i i')) := by
  refine ⟨i, i', σ i, σ i', hi, σ.injective.ne hi, ?_⟩
  simp only [permMat, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.apply_eq_iff_eq, hi, hi.symm,
    decide_true, decide_false, true_and]
  intro a b hab
  by_cases hai : a = i
  · subst a
    have hb : b ≠ σ i ∧ b ≠ σ i' := by tauto
    simp [Equiv.swap_apply_left, Ne.symm hb.1, Ne.symm hb.2]
  by_cases hai' : a = i'
  · subst a
    have hb : b ≠ σ i ∧ b ≠ σ i' := by tauto
    simp [Equiv.swap_apply_right, Ne.symm hb.1, Ne.symm hb.2]
  simp [Equiv.swap_apply_of_ne_of_ne hai hai']

lemma permMat_interchange_iff (σ τ : Equiv.Perm α) :
    Interchange (permMat σ) (permMat τ) ↔ (σ⁻¹ * τ).IsSwap := by
  constructor
  · rintro ⟨i, i', j, j', hi, _, h1, h2, _, _, _, _, h7, h8, ho⟩
    have hσi : σ i = j := by simpa [permMat] using h1
    have hσi' : σ i' = j' := by simpa [permMat] using h2
    have hτi : τ i = j' := by simpa [permMat] using h7
    have hτi' : τ i' = j := by simpa [permMat] using h8
    refine ⟨i, i', hi, ?_⟩
    apply Equiv.ext
    intro a
    by_cases hai : a = i
    · subst a
      simp [Equiv.Perm.mul_apply, hτi, ← hσi']
    by_cases hai' : a = i'
    · subst a
      simp [Equiv.Perm.mul_apply, hτi', ← hσi]
    have hτa : τ a = σ a := by
      have hh := ho a (σ a) (by tauto)
      simpa [permMat] using hh
    simp [Equiv.Perm.mul_apply, hτa, Equiv.swap_apply_of_ne_of_ne hai hai']
  · rintro ⟨i, i', hi, he⟩
    rw [inv_mul_eq_iff_eq_mul] at he
    rw [he]
    exact permMat_swap_interchange σ hi

noncomputable def permutationIso (a : ℕ) :
    Brualdi.Ledger.CompleteTranspositionGraph a ≃g
      IG (fun _ : Fin a => 1) (fun _ : Fin a => 1) where
  toEquiv := permEquiv (Fin a)
  map_rel_iff' := by
    intro σ τ
    change (IG _ _).Adj (permClass σ) (permClass τ) ↔ _
    simp only [IG, Brualdi.Ledger.CompleteTranspositionGraph, SimpleGraph.fromRel_adj,
      permClass, permMat_interchange_iff]
    exact and_congr (not_congr permClass_injective.eq_iff) Iff.rfl


theorem bipartite_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsBipartite H) : IsBipartite G := by
  obtain ⟨col, hc⟩ := h
  exact ⟨fun x => col (e x), fun x y hxy => hc _ _ (e.map_rel_iff.mpr hxy)⟩

theorem ones_bipartite (he : Fintype.card ι = Fintype.card κ) :
    IsBipartite (IG (fun _ : ι => 1) (fun _ : κ => 1)) := by
  let e := Fintype.equivFinOfCardEq he
  let f := Fintype.equivFin κ
  let iso := (reindexIso e.symm f.symm (fun _ => 1) (fun _ => 1)).trans
    (permutationIso (Fintype.card κ)).symm
  exact bipartite_of_iso iso
    ⟨Brualdi.Ledger.CompleteTranspositionColor _, Brualdi.Ledger.completeTransposition_balanced _⟩

theorem classified_bipartite (hκ : Nonempty κ) (hne : Nonempty (Cls r s))
    (h : Fintype.card ι = Fintype.card κ ∧
      (((∀ i, r i = 1) ∧ (∀ j, s j = 1)) ∨
        ((∀ i, r i = Fintype.card κ - 1) ∧ (∀ j, s j = Fintype.card κ - 1)))) :
    IsBipartite (IG r s) := by
  obtain ⟨he, hcases⟩ := h
  rcases hcases with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · have er : r = fun _ => 1 := funext hr
    have es : s = fun _ => 1 := funext hs
    rw [er, es]
    exact ones_bipartite he
  · have hn : 1 ≤ Fintype.card κ := by
      letI := hκ
      exact Fintype.card_pos
    have er : (fun i => Fintype.card κ - r i) = fun _ => 1 := by
      funext i
      rw [hr i, Nat.sub_sub_self hn]
    have es : (fun j => Fintype.card ι - s j) = fun _ => 1 := by
      funext j
      rw [hs j, he, Nat.sub_sub_self hn]
    apply bipartite_of_iso (complIso r s hne)
    rw [er, es]
    exact ones_bipartite he

end Brualdi.InterchangeV5.Lit.B634

namespace Brualdi.InterchangeV5

/-- **Theorem 2.2** (Brualdi 2006, Theorem 6.3.4), with Ryser's connectivity
theorem as an explicit leading hypothesis. For a nonempty invariant-free class
with positive dimensions, bipartiteness, triangle-freeness, and the two square
permutation-margin cases are equivalent. -/
theorem brualdi_6_3_4_of_ryser
    (hR : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (r : ι → ℕ) (s : κ → ℕ), Nonempty (Cls r s) → (IG r s).Connected)
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (hι : Nonempty ι) (hκ : Nonempty κ)
    (hIF : IsInvariantFree r s) :
    (IsBipartite (IG r s) ↔ ¬ HasTriangle (IG r s)) ∧
    (IsBipartite (IG r s) ↔
      Fintype.card ι = Fintype.card κ ∧
        (((∀ i, r i = 1) ∧ (∀ j, s j = 1)) ∨
          ((∀ i, r i = Fintype.card κ - 1) ∧ (∀ j, s j = Fintype.card κ - 1)))) := by
  have hclass := Lit.B634.no_triangle_classification
    (hc := hR ι κ r s hIF.1)
    (hcT := hR κ ι s r (Lit.B634.transpose_invariantFree hIF).1)
    (hι := hι) (hκ := hκ) (hIF := hIF)
  have hback := Lit.B634.classified_bipartite hκ hIF.1
  exact ⟨⟨Lit.B634.bipartite_no_triangle, fun hn => hback (hclass hn)⟩,
    ⟨fun hb => hclass (Lit.B634.bipartite_no_triangle hb), hback⟩⟩

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.brualdi_6_3_4_of_ryser
