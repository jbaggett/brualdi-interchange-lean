/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Proposition 2.7: the block decomposition

The proof is conditional on Lemmas 2.5 and 2.6. Nontrivial strong components are
represented by their column sets, using Lemma 2.6. Restriction to their rectangular
blocks gives a bijection and a graph isomorphism onto the Cartesian product.

The representation avoids a quotient of the vertex type: the nonempty sets of
variable columns of individual rows are exactly the column sets of the nontrivial
strong components. Equality of these sets identifies their rows. The count and
adjacency arguments below avoid explicit cycle manipulation, so the proof uses
only Lemma 2.6; Lemma 2.5 remains a parameter of the requested interface.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5.Blocks

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {r : ι → ℕ} {s : κ → ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma strong_symm {M : Mat ι κ} {x y : ι ⊕ κ}
    (h : SameStrongComponent M x y) : SameStrongComponent M y x :=
  ⟨h.2, h.1⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma strong_trans {M : Mat ι κ} {x y z : ι ⊕ κ}
    (h : SameStrongComponent M x y) (h' : SameStrongComponent M y z) :
    SameStrongComponent M x z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- Three variable corners force the fourth: they belong to one strong component. -/
lemma variable_rectangle (h26 : Lemma26) (M : Cls r s) {i i' : ι} {j j' : κ}
    (hij : IsVariable r s i j) (hi'j : IsVariable r s i' j)
    (hi'j' : IsVariable r s i' j') : IsVariable r s i j' := by
  apply (h26 ι κ r s M i j').mpr
  exact strong_trans (strong_trans ((h26 ι κ r s M i j).mp hij)
    (strong_symm ((h26 ι κ r s M i' j).mp hi'j)))
    ((h26 ι κ r s M i' j').mp hi'j')

/-- The columns of the strong component of a row; empty for a singleton component. -/
noncomputable def columns (r : ι → ℕ) (s : κ → ℕ) (i : ι) : Finset κ := by
  classical
  exact Finset.univ.filter (IsVariable r s i)

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma mem_columns (i : ι) (j : κ) :
    j ∈ columns r s i ↔ IsVariable r s i j := by
  classical
  simp [columns]

lemma columns_eq (h26 : Lemma26) (M : Cls r s) {i i' : ι} {j : κ}
    (hi : IsVariable r s i j) (hi' : IsVariable r s i' j) :
    columns r s i = columns r s i' := by
  ext j'
  simp only [mem_columns]
  exact ⟨variable_rectangle h26 M hi' hi, variable_rectangle h26 M hi hi'⟩

/-- Distinct nonempty column sets enumerate the nontrivial strong components. -/
noncomputable def components (r : ι → ℕ) (s : κ → ℕ) : Finset (Finset κ) := by
  classical
  exact (Finset.univ.image (columns r s)).filter Finset.Nonempty

omit [DecidableEq ι] in
lemma mem_components {J : Finset κ} :
    J ∈ components r s ↔ (∃ i, columns r s i = J) ∧ J.Nonempty := by
  classical
  simp [components]

/-- Rows in a component represented by its nonempty column set. -/
noncomputable def rows (r : ι → ℕ) (s : κ → ℕ) (J : Finset κ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => columns r s i = J)

omit [DecidableEq ι] in
@[simp] lemma mem_rows (i : ι) (J : Finset κ) :
    i ∈ rows r s J ↔ columns r s i = J := by
  classical
  simp [rows]

lemma component_disjoint (h26 : Lemma26) (M : Cls r s) {J J' : Finset κ}
    (hJ : J ∈ components r s) (hJ' : J' ∈ components r s) (hne : J ≠ J') :
    Disjoint (rows r s J) (rows r s J') ∧ Disjoint J J' := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact hne ((mem_rows i J).mp hi |>.symm.trans ((mem_rows i J').mp hi'))
  · obtain ⟨⟨i, rfl⟩, _⟩ := mem_components.mp hJ
    obtain ⟨⟨i', rfl⟩, _⟩ := mem_components.mp hJ'
    apply Finset.disjoint_left.mpr
    intro j hi hi'
    exact hne (columns_eq h26 M (mem_columns i j |>.mp hi)
      (mem_columns i' j |>.mp hi'))

omit [DecidableEq ι] in
lemma variable_iff_component (i : ι) (j : κ) :
    IsVariable r s i j ↔
      ∃ J ∈ components r s, i ∈ rows r s J ∧ j ∈ J := by
  constructor
  · intro h
    have hj := (mem_columns i j).mpr h
    exact ⟨columns r s i, mem_components.mpr ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩,
      (mem_rows _ _).mpr rfl, hj⟩
  · rintro ⟨J, _, hi, hj⟩
    exact (mem_columns i j).mp (((mem_rows i J).mp hi).symm ▸ hj)

omit [DecidableEq ι] [DecidableEq κ] in
lemma fixed_cell {i : ι} {j : κ} (h : ¬ IsVariable r s i j) (M N : Cls r s) :
    M.val i j = N.val i j := by
  by_contra hne
  exact h ⟨M, N, hne⟩

/-- Equal line sums force a second changed entry. This replaces the printed
cycle argument for the lower bounds on block dimensions. -/
lemma second_difference {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → Bool) (a : α)
    (hc : (Finset.univ.filter (fun x => f x = true)).card =
      (Finset.univ.filter (fun x => g x = true)).card)
    (hne : f a ≠ g a) : ∃ b, b ≠ a ∧ f b ≠ g b := by
  classical
  by_contra h
  have he : ∀ b, b ≠ a → f b = g b := by simpa using h
  simp only [Finset.card_filter] at hc
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a,
    Fintype.sum_eq_add_sum_subtype_ne (fun x => if g x = true then 1 else 0) a] at hc
  have hs : (∑ b : {b : α // b ≠ a}, if f b.val = true then 1 else 0) =
      ∑ b : {b : α // b ≠ a}, if g b.val = true then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    rw [he b.val b.property]
  rw [hs] at hc
  cases hf : f a <;> cases hg : g a <;> simp_all

omit [DecidableEq ι] in
lemma variable_second_column {i : ι} {j : κ} (h : IsVariable r s i j) :
    ∃ j', j' ≠ j ∧ IsVariable r s i j' := by
  obtain ⟨X, Y, hxy⟩ := h
  obtain ⟨j', hj', hdiff⟩ := second_difference (X.val i) (Y.val i) j
    ((X.property.1 i).trans (Y.property.1 i).symm) hxy
  exact ⟨j', hj', X, Y, hdiff⟩

omit [DecidableEq κ] in
lemma variable_second_row {i : ι} {j : κ} (h : IsVariable r s i j) :
    ∃ i', i' ≠ i ∧ IsVariable r s i' j := by
  obtain ⟨X, Y, hxy⟩ := h
  obtain ⟨i', hi', hdiff⟩ := second_difference (fun i => X.val i j)
    (fun i => Y.val i j) i ((X.property.2 j).trans (Y.property.2 j).symm) hxy
  exact ⟨i', hi', X, Y, hdiff⟩

lemma component_card (h26 : Lemma26) (M : Cls r s) {J : Finset κ}
    (hJ : J ∈ components r s) : 2 ≤ (rows r s J).card ∧ 2 ≤ J.card := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := mem_components.mp hJ
  have hv : IsVariable r s i j := (mem_columns i j).mp (hi.symm ▸ hj)
  obtain ⟨i', hne, hv'⟩ := variable_second_row hv
  obtain ⟨j', hne', hv''⟩ := variable_second_column hv
  constructor
  · apply Finset.one_lt_card.mpr
    exact ⟨i, (mem_rows _ _).mpr hi, i',
      (mem_rows _ _).mpr ((columns_eq h26 M hv' hv).trans hi), hne.symm⟩
  · apply Finset.one_lt_card.mpr
    exact ⟨j, hj, j', hi ▸ (mem_columns _ _).mpr hv'', hne'.symm⟩

lemma exists_variable (hcard : 2 ≤ Fintype.card (Cls r s)) :
    ∃ i j, IsVariable r s i j := by
  classical
  obtain ⟨X, Y, hXY⟩ := Fintype.one_lt_card_iff.mp hcard
  have hv : X.val ≠ Y.val := fun he => hXY (Subtype.ext he)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  exact ⟨i, j, X, Y, hj⟩

/-- Enumerate the nontrivial strong components by `Fin t`. -/
lemma partition (h26 : Lemma26) (hcard : 2 ≤ Fintype.card (Cls r s)) :
    ∃ (t : ℕ) (I : Fin t → Finset ι) (J : Fin t → Finset κ),
      1 ≤ t ∧
      (∀ k l, k ≠ l → Disjoint (I k) (I l) ∧ Disjoint (J k) (J l)) ∧
      (∀ i j, IsVariable r s i j ↔ ∃ k, i ∈ I k ∧ j ∈ J k) ∧
      (∀ k, 2 ≤ (I k).card ∧ 2 ≤ (J k).card) := by
  classical
  obtain ⟨i, j, hv⟩ := exists_variable hcard
  have hvCopy := hv
  obtain ⟨M, _, _⟩ := hvCopy
  let T := ↥(components r s)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let I := fun k => rows r s (e k).val
  let J := fun k => (e k).val
  have hT : Nonempty T := by
    obtain ⟨J, hJ, _⟩ := (variable_iff_component i j).mp hv
    exact ⟨⟨J, hJ⟩⟩
  refine ⟨Fintype.card T, I, J, Fintype.card_pos_iff.mpr hT, ?_, ?_, ?_⟩
  · intro k l hkl
    exact component_disjoint h26 M (e k).property (e l).property
      (fun h => hkl (e.injective (Subtype.ext h)))
  · intro a b
    rw [variable_iff_component]
    constructor
    · rintro ⟨K, hK, ha, hb⟩
      obtain ⟨k, hk⟩ := e.surjective (⟨K, hK⟩ : T)
      exact ⟨k, by simpa [I, hk] using ha, by simpa [J, hk] using hb⟩
    · rintro ⟨k, ha, hb⟩
      exact ⟨J k, (e k).property, ha, hb⟩
  · intro k
    exact component_card h26 M (e k).property

/-! ## Counts on a line and on its restriction -/

def ones {α : Type} [Fintype α] (f : α → Bool) : ℕ :=
  (Finset.univ.filter (fun a => f a = true)).card

lemma ones_split {α : Type} [Fintype α] [DecidableEq α]
    (f : α → Bool) (A : Finset α) :
    ones f = ones (fun a : A => f a.val) +
      ones (fun a : {a : α // a ∉ A} => f a.val) := by
  simp only [ones, Finset.card_filter]
  convert (Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ A)
    (fun a => if f a = true then 1 else 0)).symm using 1
  congr 2
  ext a
  simp

lemma ones_restrict_eq {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → Bool) (A : Finset α) (heq : ones f = ones g)
    (hout : ∀ a, a ∉ A → f a = g a) :
    ones (fun a : A => f a.val) = ones (fun a : A => g a.val) := by
  have ho : (fun a : {a : α // a ∉ A} => f a.val) =
      (fun a : {a : α // a ∉ A} => g a.val) := funext fun a => hout a.val a.property
  rw [ones_split f A, ones_split g A, ho] at heq
  exact Nat.add_right_cancel heq

lemma ones_eq_of_parts {α : Type} [Fintype α] [DecidableEq α]
    (f g : α → Bool) (A : Finset α)
    (hin : ones (fun a : A => f a.val) = ones (fun a : A => g a.val))
    (hout : ∀ a, a ∉ A → f a = g a) : ones f = ones g := by
  have ho : (fun a : {a : α // a ∉ A} => f a.val) =
      (fun a : {a : α // a ∉ A} => g a.val) := funext fun a => hout a.val a.property
  rw [ones_split f A, ones_split g A, hin, ho]

/-! ## Elementary adjacency conversions -/

-- Copied from `InterchangeV5/Fibers.lean`, with helpers local to this part.
omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma interchange_symm {M N : Mat ι κ} (h : Interchange M N) : Interchange N M := by
  obtain ⟨i, w, c, d, hi, hc, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨i, w, d, c, hi, hc.symm, h7, h8, h5, h6, h3, h4, h1, h2, ?_⟩
  intro a b hab
  exact (h a b (by tauto)).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma interchange_ne {M N : Mat ι κ} (h : Interchange M N) : M ≠ N := by
  obtain ⟨i, w, c, d, _, _, h1, _, _, _, h5, _⟩ := h
  intro he
  rw [← he, h1] at h5
  contradiction

omit [DecidableEq ι] in
lemma ig_adj_iff {X Y : Cls r s} :
    (IG r s).Adj X Y ↔ Interchange X.val Y.val := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact interchange_symm h
  · intro h
    exact ⟨fun he => interchange_ne h (congrArg Subtype.val he), Or.inl h⟩

-- Copied from `InterchangeV5/Assembly.lean`; no dependency on that proof module.
lemma piBox_adj {T : Type} {W : T → Type} (G : ∀ k, SimpleGraph (W k))
    (x y : ∀ k, W k) :
    (piBox G).Adj x y ↔ ∃ k, (G k).Adj (x k) (y k) ∧ ∀ l, l ≠ k → x l = y l := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · obtain ⟨k, hk, he⟩ := h
      exact ⟨k, hk.symm, fun l hl => (he l hl).symm⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨fun h => hk.ne (congrFun h k), Or.inl ⟨k, hk, he⟩⟩

/-! ## Restriction to an arbitrary rectangular partition of the variable cells -/

section Rectangles

variable {T : Type} [Fintype T] [DecidableEq T]
variable (I : T → Finset ι) (J : T → Finset κ)
variable (hd : ∀ k l, k ≠ l → Disjoint (I k) (I l) ∧ Disjoint (J k) (J l))
variable (hv : ∀ i j, IsVariable r s i j ↔ ∃ k, i ∈ I k ∧ j ∈ J k)

include hd in
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype T] in
lemma row_unique {k l : T} {i : ι} (hi : i ∈ I k) (hi' : i ∈ I l) : k = l := by
  by_contra h
  exact Finset.disjoint_left.mp (hd k l h).1 hi hi'

include hd in
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype T] in
lemma col_unique {k l : T} {j : κ} (hj : j ∈ J k) (hj' : j ∈ J l) : k = l := by
  by_contra h
  exact Finset.disjoint_left.mp (hd k l h).2 hj hj'

include hd in
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype T] in
lemma no_block_row {k : T} {i : ι} {j : κ} (hi : i ∈ I k) (hj : j ∉ J k) :
    ¬ ∃ l, i ∈ I l ∧ j ∈ J l := by
  rintro ⟨l, hil, hjl⟩
  have he := row_unique I J hd hi hil
  exact hj (he.symm ▸ hjl)

include hd in
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype T] in
lemma no_block_col {k : T} {i : ι} {j : κ} (hi : i ∉ I k) (hj : j ∈ J k) :
    ¬ ∃ l, i ∈ I l ∧ j ∈ J l := by
  rintro ⟨l, hil, hjl⟩
  have he := col_unique I J hd hj hjl
  exact hi (he.symm ▸ hil)

include hd hv in
omit [DecidableEq ι] [DecidableEq κ] [Fintype T] in
lemma outside_row_fixed (X Y : Cls r s) {k : T} {i : ι} {j : κ}
    (hi : i ∈ I k) (hj : j ∉ J k) : X.val i j = Y.val i j := by
  apply fixed_cell _ X Y
  rw [hv]
  exact no_block_row I J hd hi hj

include hd hv in
omit [DecidableEq ι] [DecidableEq κ] [Fintype T] in
lemma outside_col_fixed (X Y : Cls r s) {k : T} {i : ι} {j : κ}
    (hi : i ∉ I k) (hj : j ∈ J k) : X.val i j = Y.val i j := by
  apply fixed_cell _ X Y
  rw [hv]
  exact no_block_col I J hd hi hj

def restrict (M : Mat ι κ) (k : T) : Mat (I k) (J k) :=
  fun i j => M i.val j.val

def blockR (M : Mat ι κ) (k : T) (i : I k) : ℕ :=
  (rowPattern (restrict I J M k) i).card

def blockS (M : Mat ι κ) (k : T) (j : J k) : ℕ :=
  (colPattern (restrict I J M k) j).card

include hd hv in
omit [Fintype T] in
/-- Part (b): the contribution outside a block is invariant. -/
lemma restriction_margins (M X : Cls r s) (k : T) :
    HasMargins (blockR I J M.val k) (blockS I J M.val k) (restrict I J X.val k) := by
  constructor
  · intro i
    exact ones_restrict_eq (X.val i.val) (M.val i.val) (J k)
      ((X.property.1 i.val).trans (M.property.1 i.val).symm)
      (fun j hj => outside_row_fixed I J hd hv X M i.property hj)
  · intro j
    exact ones_restrict_eq (fun i => X.val i j.val) (fun i => M.val i j.val) (I k)
      ((X.property.2 j.val).trans (M.property.2 j.val).symm)
      (fun i hi => outside_col_fixed I J hd hv X M hi j.property)

def restriction (M X : Cls r s) (k : T) :
    Cls (blockR I J M.val k) (blockS I J M.val k) :=
  ⟨restrict I J X.val k, restriction_margins I J hd hv M X k⟩

omit [Fintype T] in
lemma restriction_injective (M : Cls r s) :
    Function.Injective (restriction I J hd hv M) := by
  intro X Y he
  apply Subtype.ext
  funext i j
  by_cases h : ∃ k, i ∈ I k ∧ j ∈ J k
  · obtain ⟨k, hi, hj⟩ := h
    exact congrArg (fun A : Cls (blockR I J M.val k) (blockS I J M.val k) =>
      A.val ⟨i, hi⟩ ⟨j, hj⟩) (congrFun he k)
  · exact fixed_cell (fun h' => h ((hv i j).mp h')) X Y

/-- Assemble arbitrary block matrices and keep the fixed entries of `M`. -/
noncomputable def paste (M : Mat ι κ) (A : ∀ k, Mat (I k) (J k)) : Mat ι κ := by
  classical
  exact fun i j => if h : ∃ k, i ∈ I k ∧ j ∈ J k then
    A h.choose ⟨i, h.choose_spec.1⟩ ⟨j, h.choose_spec.2⟩ else M i j

include hd in
omit [Fintype ι] [Fintype κ] in
lemma paste_inside (M : Mat ι κ) (A : ∀ k, Mat (I k) (J k))
    (k : T) (i : I k) (j : J k) : paste I J M A i.val j.val = A k i j := by
  classical
  have h : ∃ l, i.val ∈ I l ∧ j.val ∈ J l := ⟨k, i.property, j.property⟩
  simp only [paste, dif_pos h]
  have aux : ∀ (l : T) (hi : i.val ∈ I l) (hj : j.val ∈ J l), l = k →
      A l ⟨i.val, hi⟩ ⟨j.val, hj⟩ = A k i j := by
    intro l hi hj he
    subst l
    rfl
  exact aux h.choose h.choose_spec.1 h.choose_spec.2
    (row_unique I J hd h.choose_spec.1 i.property)

omit [Fintype ι] [Fintype κ] [DecidableEq T] in
lemma paste_outside (M : Mat ι κ) (A : ∀ k, Mat (I k) (J k))
    (i : ι) (j : κ) (h : ¬ ∃ k, i ∈ I k ∧ j ∈ J k) :
    paste I J M A i j = M i j := by
  classical
  simp only [paste, dif_neg h]

include hd in
/-- Part (c), surjectivity: pasting block matrices preserves all margins. -/
lemma paste_margins (M : Cls r s) (A : ∀ k, Mat (I k) (J k))
    (hA : ∀ k, HasMargins (blockR I J M.val k) (blockS I J M.val k) (A k)) :
    HasMargins r s (paste I J M.val A) := by
  classical
  constructor
  · intro i
    change ones (paste I J M.val A i) = r i
    rw [← M.property.1 i]
    change ones (paste I J M.val A i) = ones (M.val i)
    by_cases hi : ∃ k, i ∈ I k
    · obtain ⟨k, hik⟩ := hi
      apply ones_eq_of_parts _ _ (J k)
      · have he : (fun j : J k => paste I J M.val A i j.val) = A k ⟨i, hik⟩ := by
          funext j
          exact paste_inside I J hd M.val A k ⟨i, hik⟩ j
        rw [he]
        exact (hA k).1 ⟨i, hik⟩
      · intro j hj
        exact paste_outside I J M.val A i j (no_block_row I J hd hik hj)
    · apply congrArg ones
      funext j
      exact paste_outside I J M.val A i j (fun ⟨k, hik, _⟩ => hi ⟨k, hik⟩)
  · intro j
    change ones (fun i => paste I J M.val A i j) = s j
    rw [← M.property.2 j]
    change ones (fun i => paste I J M.val A i j) = ones (fun i => M.val i j)
    by_cases hj : ∃ k, j ∈ J k
    · obtain ⟨k, hjk⟩ := hj
      apply ones_eq_of_parts _ _ (I k)
      · have he : (fun i : I k => paste I J M.val A i.val j) =
            (fun i : I k => A k i ⟨j, hjk⟩) := by
          funext i
          exact paste_inside I J hd M.val A k i ⟨j, hjk⟩
        rw [he]
        exact (hA k).2 ⟨j, hjk⟩
      · intro i hi
        exact paste_outside I J M.val A i j (no_block_col I J hd hi hjk)
    · apply congrArg ones
      funext i
      exact paste_outside I J M.val A i j (fun ⟨k, _, hjk⟩ => hj ⟨k, hjk⟩)

lemma restriction_surjective (M : Cls r s) :
    Function.Surjective (restriction I J hd hv M) := by
  intro A
  let X : Cls r s := ⟨paste I J M.val (fun k => (A k).val),
    paste_margins I J hd M (fun k => (A k).val) (fun k => (A k).property)⟩
  refine ⟨X, ?_⟩
  funext k
  apply Subtype.ext
  funext i j
  exact paste_inside I J hd M.val (fun k => (A k).val) k i j

/-- The restriction bijection, before checking edges. -/
noncomputable def restrictionEquiv (M : Cls r s) :
    Cls r s ≃ (∀ k, Cls (blockR I J M.val k) (blockS I J M.val k)) :=
  Equiv.ofBijective (restriction I J hd hv M)
    ⟨restriction_injective I J hd hv M, restriction_surjective I J hd hv M⟩

include hd hv in
omit [Fintype T] in
/-- Part (d): restrict the two global witnesses at each variable cell. This
directly proves variability in the block class, without using surjectivity. -/
lemma block_invariantFree (M : Cls r s) (k : T) :
    IsInvariantFree (blockR I J M.val k) (blockS I J M.val k) := by
  refine ⟨⟨restriction I J hd hv M M k⟩, ?_⟩
  intro i j
  obtain ⟨X, Y, hXY⟩ := (hv i.val j.val).mpr ⟨k, i.property, j.property⟩
  exact ⟨restriction I J hd hv M X k, restriction I J hd hv M Y k, hXY⟩

include hd hv in
omit [Fintype T] in
/-- An interchange lies in one block. Instead of rebuilding its directed cycle,
use its variable corners and disjointness of the component row and column sets. -/
lemma restriction_adj (M X Y : Cls r s) (h : (IG r s).Adj X Y) :
    (piBox (fun k => IG (blockR I J M.val k) (blockS I J M.val k))).Adj
      (restriction I J hd hv M X) (restriction I J hd hv M Y) := by
  obtain ⟨i, w, c, d, hiw, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩ :=
    ig_adj_iff.mp h
  have vic : IsVariable r s i c := ⟨X, Y, by simp [h1, h5]⟩
  have vid : IsVariable r s i d := ⟨X, Y, by simp [h3, h7]⟩
  have vwc : IsVariable r s w c := ⟨X, Y, by simp [h4, h8]⟩
  obtain ⟨k, hik, hck⟩ := (hv i c).mp vic
  obtain ⟨l, hil, hdl⟩ := (hv i d).mp vid
  have hlk := row_unique I J hd hil hik
  subst l
  obtain ⟨l, hwl, hcl⟩ := (hv w c).mp vwc
  have hlk := col_unique I J hd hcl hck
  subst l
  apply (piBox_adj _ _ _).mpr
  refine ⟨k, ig_adj_iff.mpr ?_, ?_⟩
  · refine ⟨⟨i, hik⟩, ⟨w, hwl⟩, ⟨c, hck⟩, ⟨d, hdl⟩,
      (fun he => hiw (congrArg Subtype.val he)),
      (fun he => hcd (congrArg Subtype.val he)),
      h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    intro a b hab
    exact hout a.val b.val (by simpa only [Subtype.ext_iff] using hab)
  · intro l hlk
    apply Subtype.ext
    funext a b
    change X.val a.val b.val = Y.val a.val b.val
    apply (hout a.val b.val _).symm
    rintro ⟨hai | haw, _⟩
    · exact hlk (row_unique I J hd a.property (hai.symm ▸ hik))
    · exact hlk (row_unique I J hd a.property (haw.symm ▸ hwl))

include hd hv in
omit [Fintype T] in
/-- Conversely, an interchange in one coordinate extends to the entire matrix. -/
lemma adj_of_restriction_adj (M X Y : Cls r s)
    (h : (piBox (fun k => IG (blockR I J M.val k) (blockS I J M.val k))).Adj
      (restriction I J hd hv M X) (restriction I J hd hv M Y)) :
    (IG r s).Adj X Y := by
  obtain ⟨k, hk, he⟩ := (piBox_adj _ _ _).mp h
  obtain ⟨i, w, c, d, hiw, hcd, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩ :=
    ig_adj_iff.mp hk
  apply ig_adj_iff.mpr
  refine ⟨i.val, w.val, c.val, d.val,
    (fun h => hiw (Subtype.ext h)), (fun h => hcd (Subtype.ext h)),
    h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro a b hab
  by_cases hin : a ∈ I k ∧ b ∈ J k
  · exact hout ⟨a, hin.1⟩ ⟨b, hin.2⟩
      (by simpa only [Subtype.ext_iff] using hab)
  · by_cases hvab : IsVariable r s a b
    · obtain ⟨l, hal, hbl⟩ := (hv a b).mp hvab
      have hlk : l ≠ k := by
        intro hl
        subst l
        exact hin ⟨hal, hbl⟩
      exact (congrArg (fun A : Cls (blockR I J M.val l) (blockS I J M.val l) =>
        A.val ⟨a, hal⟩ ⟨b, hbl⟩) (he l hlk)).symm
    · exact fixed_cell hvab Y X

/-- Part (c): restriction is an isomorphism onto the product of block graphs. -/
noncomputable def restrictionIso (M : Cls r s) :
    IG r s ≃g piBox (fun k => IG (blockR I J M.val k) (blockS I J M.val k)) where
  toEquiv := restrictionEquiv I J hd hv M
  map_rel_iff' := by
    intro X Y
    exact ⟨adj_of_restriction_adj I J hd hv M X Y, restriction_adj I J hd hv M X Y⟩

end Rectangles

end Brualdi.InterchangeV5.Blocks

namespace Brualdi.InterchangeV5

-- The exact requested interface intentionally retains the unused `h25` parameter.
set_option linter.unusedVariables false in
/-- **Proposition 2.7** (block decomposition), conditional on Lemmas 2.5 and 2.6.

The column sets of nontrivial strong components enumerate the blocks. The
dimension bounds use preservation of line sums instead of directed cycles, and
the adjacency check uses variable corners and disjointness instead of rebuilding
the interchange cycle. With these substitutions, Lemma 2.6 alone suffices;
`h25` is retained to give the stipulated conditional interface. -/
theorem proposition27_of (h25 : Lemma25) (h26 : Lemma26) : Proposition27 := by
  clear h25
  intro ι κ _ _ _ _ r s hcard
  classical
  obtain ⟨t, I, J, ht, hd, hv, hc⟩ := Blocks.partition h26 hcard
  obtain ⟨_, _, M, _, _⟩ := Blocks.exists_variable hcard
  refine ⟨t, I, J, ht, hd, hv, hc, Blocks.blockR I J M.val, Blocks.blockS I J M.val,
    ?_, ?_, ?_⟩
  · intro X k
    exact Blocks.restriction_margins I J hd hv M X k
  · refine ⟨Blocks.restrictionIso I J hd hv M, ?_⟩
    intro X k
    rfl
  · exact Blocks.block_invariantFree I J hd hv M

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.proposition27_of
