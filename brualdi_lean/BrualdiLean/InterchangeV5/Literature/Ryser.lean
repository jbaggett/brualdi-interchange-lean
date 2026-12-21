import BrualdiLean.InterchangeV5.Defs
import Mathlib.Data.Finset.Max

/-!
# Ryser's interchange theorem (Theorem 2.1)

We prove connectivity by induction on the number of columns. Order the rows by
row sum, breaking ties by a fixed enumeration. In each connected component,
maximize the sum of row priorities in a chosen column. A switch shows that its
ones occupy an upper segment of this order, so all such maxima have the same
column. Delete that column, apply induction, and lift the resulting path.

This is a canonical-column proof, rather than the minimum-disagreement argument
in Ryser (1957), Theorem 3.1. The manuscript cites that theorem without a proof.
No alternating-cycle decomposition or cited axiom is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Brualdi.InterchangeV5.Lit.Ryser

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

-- The following switch lemmas are copied from InterchangeV5/Fibers.lean.
@[scoped simp] theorem mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∈ rowPattern M i ↔ M i j = true := by simp [rowPattern]

@[scoped simp] theorem not_mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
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

/-- A row with at least as many ones supplies the opposite corner of a switch. -/
theorem exists_switch_column {M : Mat ι κ} {i w : ι} {c : κ}
    (h1 : M i c = true) (h4 : M w c = false)
    (hcard : (rowPattern M i).card ≤ (rowPattern M w).card) :
    ∃ d, M i d = false ∧ M w d = true := by
  by_contra hn
  have hsub : rowPattern M w ⊆ rowPattern M i := by
    intro d hd
    have hw : M w d = true := (mem_rowPattern _ _ _).mp hd
    have hi : M i d = true := by
      cases he : M i d
      · exact False.elim (hn ⟨d, he, hw⟩)
      · rfl
    exact (mem_rowPattern _ _ _).mpr hi
  have hlt : (rowPattern M w).card < (rowPattern M i).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro he
    have : c ∈ rowPattern M w := he.symm ▸ (mem_rowPattern _ _ _).mpr h1
    simp [h4] at this
  omega

/-- Row sums take precedence; the enumeration breaks all ties. -/
noncomputable def priority (r : ι → ℕ) (i : ι) : ℕ :=
  r i * Fintype.card ι + (Fintype.equivFin ι i).val

theorem row_le_of_priority_le {r : ι → ℕ} {i w : ι}
    (h : priority r i ≤ priority r w) : r i ≤ r w := by
  have hw := (Fintype.equivFin ι w).isLt
  dsimp [priority] at h
  by_contra hn
  have hh : r w + 1 ≤ r i := by omega
  have hm := Nat.mul_le_mul_right (Fintype.card ι) hh
  nlinarith

theorem priority_injective (r : ι → ℕ) : Function.Injective (priority r) := by
  intro i w h
  have hr : r i = r w := le_antisymm (row_le_of_priority_le h.le)
    (row_le_of_priority_le h.ge)
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  dsimp [priority] at h
  rw [hr] at h
  omega

/-- A normalized column contains the highest-priority rows. -/
def NormalColumn (r : ι → ℕ) (M : Mat ι κ) (c : κ) : Prop :=
  ∀ i ∈ colPattern M c, ∀ w ∉ colPattern M c, priority r w ≤ priority r i

theorem flip_col_pattern {M : Mat ι κ} {i w : ι} {c d : κ}
    (hi : i ≠ w) (h1 : M i c = true) (h4 : M w c = false) :
    colPattern (flipOn M {(i, c), (i, d), (w, c), (w, d)}) c =
      insert w ((colPattern M c).erase i) := by
  ext a
  by_cases ha : a = i
  · subst a; simp [colPattern, flip_rectangle, h1, hi]
  · by_cases hw : a = w
    · subst a; simp [colPattern, flip_rectangle, h4]
    · simp [colPattern, flip_rectangle, ha, hw]

/-- Every component contains a matrix whose chosen column is normalized. -/
theorem reachable_normal {r : ι → ℕ} {s : κ → ℕ} (X : Cls r s) (c : κ) :
    ∃ Y : Cls r s, (IG r s).Reachable X Y ∧ NormalColumn r Y.val c := by
  classical
  let S : Finset (Cls r s) := univ.filter (fun Y => (IG r s).Reachable X Y)
  let score : Cls r s → ℕ := fun Y => ∑ i ∈ colPattern Y.val c, priority r i
  have hS : S.Nonempty := ⟨X, by simp [S]⟩
  obtain ⟨Y, hY, hmax⟩ := S.exists_max_image score hS
  have hXY : (IG r s).Reachable X Y := (mem_filter.mp hY).2
  refine ⟨Y, hXY, ?_⟩
  intro i hi w hw
  by_contra hn
  have hlt : priority r i < priority r w := by omega
  have h1 : Y.val i c = true := by simpa [colPattern] using hi
  have h4 : Y.val w c = false := by simpa [colPattern] using hw
  have hiw : i ≠ w := by intro he; subst w; omega
  have hcard : (rowPattern Y.val i).card ≤ (rowPattern Y.val w).card := by
    rw [Y.property.1 i, Y.property.1 w]
    exact row_le_of_priority_le hlt.le
  obtain ⟨d, h3, h2⟩ := exists_switch_column h1 h4 hcard
  have hcd : c ≠ d := by intro he; subst d; simp [h1] at h3
  let Z : Cls r s := ⟨flipOn Y.val {(i, c), (i, d), (w, c), (w, d)},
    flip_margins Y.property hiw hcd h1 h2 h3 h4⟩
  have hadj : (IG r s).Adj Y Z :=
    ig_adj_iff.mpr (flip_interchange hiw hcd h1 h2 h3 h4)
  have hZ : Z ∈ S := mem_filter.mpr ⟨mem_univ _, hXY.trans hadj.reachable⟩
  have hbound := hmax Z hZ
  have hpat : colPattern Z.val c = insert w ((colPattern Y.val c).erase i) :=
    flip_col_pattern hiw h1 h4
  have hw' : w ∉ (colPattern Y.val c).erase i := fun h => hw (mem_of_mem_erase h)
  have hsum := Finset.sum_erase_add (colPattern Y.val c) (priority r) hi
  dsimp [score] at hbound
  rw [hpat, Finset.sum_insert hw'] at hbound
  omega

/-- Equal-size upper segments of a strict row order agree. -/
theorem normal_column_unique {r : ι → ℕ} {s : κ → ℕ} {M N : Cls r s} {c : κ}
    (hM : NormalColumn r M.val c) (hN : NormalColumn r N.val c) :
    colPattern M.val c = colPattern N.val c := by
  have hcard : (colPattern M.val c).card = (colPattern N.val c).card :=
    (M.property.2 c).trans (N.property.2 c).symm
  by_contra hne
  have hnotMN : ¬ colPattern M.val c ⊆ colPattern N.val c :=
    fun h => hne (eq_of_subset_of_card_le h hcard.ge)
  have hnotNM : ¬ colPattern N.val c ⊆ colPattern M.val c :=
    fun h => hne (eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hnotMN
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp hnotNM
  have he := priority_injective r (le_antisymm (hN w hw i hi') (hM i hi w hw'))
  exact hi' (he.symm ▸ hw)

/-! ## Deleting and restoring a fixed column

These count and restoration arguments are the column versions of the row
arguments in `InterchangeV5/Fibers.lean` (`delete_col_count`, `restoreRow`,
`delete_margins`, and `restore_margins`).
-/

/-- Delete column `c`, retaining the other column names as a subtype. -/
def deleteCol (M : Mat ι κ) (c : κ) : Mat ι {j : κ // j ≠ c} :=
  fun i j => M i j.val

theorem delete_row_count (M : Mat ι κ) (c : κ) (i : ι) :
    (rowPattern M i).card = (if M i c = true then 1 else 0) +
      (rowPattern (deleteCol M c) i).card := by
  simp only [rowPattern, deleteCol, Finset.card_filter]
  exact Fintype.sum_eq_add_sum_subtype_ne (fun j => if M i j = true then 1 else 0) c

/-- Restore column `c` with entries prescribed by `p`. -/
def restoreCol (c : κ) (p : ι → Bool) (M : Mat ι {j : κ // j ≠ c}) : Mat ι κ :=
  fun i j => if h : j = c then p i else M i ⟨j, h⟩

theorem delete_restore (c : κ) (p : ι → Bool) (M : Mat ι {j : κ // j ≠ c}) :
    deleteCol (restoreCol c p M) c = M := by
  funext i j
  simp [deleteCol, restoreCol, j.property]

theorem restore_delete (M N : Mat ι κ) (c : κ) (hp : ∀ i, M i c = N i c) :
    restoreCol c (fun i => M i c) (deleteCol N c) = N := by
  funext i j
  by_cases hj : j = c
  · subst j; simp [restoreCol, hp]
  · simp [restoreCol, deleteCol, hj]

theorem delete_margins {r : ι → ℕ} {s : κ → ℕ} (M : Cls r s) (c : κ) :
    HasMargins (fun i => r i - if M.val i c = true then 1 else 0)
      (fun j : {j : κ // j ≠ c} => s j.val) (deleteCol M.val c) := by
  constructor
  · intro i
    have he := delete_row_count M.val c i
    rw [M.property.1 i] at he
    dsimp only
    omega
  · intro j
    exact M.property.2 j.val

theorem restore_margins {r : ι → ℕ} {s : κ → ℕ} (M : Cls r s) (c : κ)
    (X : Cls (fun i => r i - if M.val i c = true then 1 else 0)
      (fun j : {j : κ // j ≠ c} => s j.val)) :
    HasMargins r s (restoreCol c (fun i => M.val i c) X.val) := by
  constructor
  · intro i
    rw [delete_row_count _ c i, delete_restore, X.property.1 i]
    have he := delete_row_count M.val c i
    rw [M.property.1 i] at he
    have hr : restoreCol c (fun i => M.val i c) X.val i c = M.val i c := dif_pos rfl
    rw [hr]
    dsimp only
    omega
  · intro j
    by_cases hj : j = c
    · subst j
      have he : colPattern (restoreCol c (fun i => M.val i c) X.val) c =
          colPattern M.val c := by
        ext i
        simp [colPattern, restoreCol]
      rw [he]
      exact M.property.2 c
    · have he : colPattern (restoreCol c (fun i => M.val i c) X.val) j =
          colPattern X.val ⟨j, hj⟩ := by
        ext i
        simp [colPattern, restoreCol, hj]
      rw [he]
      exact X.property.2 ⟨j, hj⟩

/-- Restoring a common column carries every smaller interchange to an interchange. -/
theorem restore_interchange (c : κ) (p : ι → Bool)
    {M N : Mat ι {j : κ // j ≠ c}} (h : Interchange M N) :
    Interchange (restoreCol c p M) (restoreCol c p N) := by
  obtain ⟨i, w, a, b, hi, hab, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩ := h
  refine ⟨i, w, a.val, b.val, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun he => hab (Subtype.ext he)
  · simpa [restoreCol, a.property] using h1
  · simpa [restoreCol, b.property] using h2
  · simpa [restoreCol, b.property] using h3
  · simpa [restoreCol, a.property] using h4
  · simpa [restoreCol, a.property] using h5
  · simpa [restoreCol, b.property] using h6
  · simpa [restoreCol, b.property] using h7
  · simpa [restoreCol, a.property] using h8
  · intro u v huv
    by_cases hv : v = c
    · subst v; simp [restoreCol]
    · simp only [restoreCol, dif_neg hv]
      apply hout
      simpa only [Subtype.ext_iff] using huv

/-- Connectivity of the smaller class connects matrices sharing the deleted column. -/
theorem reachable_same_column {r : ι → ℕ} {s : κ → ℕ} (M N : Cls r s) (c : κ)
    (hp : ∀ i, M.val i c = N.val i c)
    (hsmall : (IG (fun i => r i - if M.val i c = true then 1 else 0)
      (fun j : {j : κ // j ≠ c} => s j.val)).Preconnected) :
    (IG r s).Reachable M N := by
  let r' := fun i => r i - if M.val i c = true then 1 else 0
  let s' := fun j : {j : κ // j ≠ c} => s j.val
  let X : Cls r' s' := ⟨deleteCol M.val c, delete_margins M c⟩
  let Y : Cls r' s' := ⟨deleteCol N.val c, by
    constructor
    · intro i
      have hh := (delete_margins N c).1 i
      simpa only [← hp i] using hh
    · exact (delete_margins N c).2⟩
  let f : IG r' s' →g IG r s :=
    { toFun := fun Z => ⟨restoreCol c (fun i => M.val i c) Z.val, restore_margins M c Z⟩
      map_rel' := fun h => ig_adj_iff.mpr (restore_interchange c _ (ig_adj_iff.mp h)) }
  have hX : f X = M := Subtype.ext (restore_delete M.val M.val c (fun _ => rfl))
  have hY : f Y = N := Subtype.ext (restore_delete M.val N.val c hp)
  have h := (hsmall X Y).map f
  rwa [hX, hY] at h

/-! ## Induction on the number of columns -/

/-- All matrices of given margins are mutually reachable, including empty classes. -/
theorem preconnected_card (n : ℕ) :
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ], Fintype.card τ = n →
      ∀ (r : ι → ℕ) (s : τ → ℕ), (IG r s).Preconnected := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro τ _ _ hn r s M N
    by_cases hτ : Nonempty τ
    · obtain ⟨c⟩ := hτ
      obtain ⟨M', hM, hnormalM⟩ := reachable_normal M c
      obtain ⟨N', hN, hnormalN⟩ := reachable_normal N c
      have hpat := normal_column_unique hnormalM hnormalN
      have hp : ∀ i, M'.val i c = N'.val i c := by
        intro i
        have he : (M'.val i c = true) ↔ (N'.val i c = true) := by
          simpa [colPattern] using (show i ∈ colPattern M'.val c ↔
            i ∈ colPattern N'.val c from hpat ▸ Iff.rfl)
        cases h1 : M'.val i c <;> cases h2 : N'.val i c <;> simp_all
      have hlt : Fintype.card {j : τ // j ≠ c} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := c) (by simp)
      have hsmall := ih (Fintype.card {j : τ // j ≠ c}) hlt {j : τ // j ≠ c} rfl
        (fun i => r i - if M'.val i c = true then 1 else 0)
        (fun j => s j.val)
      exact hM.trans ((reachable_same_column M' N' c hp hsmall).trans hN.symm)
    · haveI : IsEmpty τ := not_nonempty_iff.mp hτ
      have he : M = N := Subtype.ext (funext fun _ => funext fun j => isEmptyElim j)
      subst N
      exact .rfl

/-- The preconnected part of Theorem 2.1, without an inhabitation assumption. -/
theorem preconnected (r : ι → ℕ) (s : κ → ℕ) : (IG r s).Preconnected :=
  preconnected_card (Fintype.card κ) κ rfl r s

end Brualdi.InterchangeV5.Lit.Ryser

namespace Brualdi.InterchangeV5

/-- **Theorem 2.1** (Ryser 1957, Theorem 3.1): any two matrices of a nonempty
class are joined by a sequence of interchanges. -/
theorem ryser_connected_proof (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (hne : Nonempty (Cls r s)) : (IG r s).Connected := by
  letI := hne
  exact ⟨Lit.Ryser.preconnected r s⟩

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.ryser_connected_proof
