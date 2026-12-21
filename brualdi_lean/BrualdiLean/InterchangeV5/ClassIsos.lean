/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Section 2.2: isomorphisms of classes of matrices

The five facts of Section 2.2: transposition, swapping equal-sum columns,
complementation, permutation matrices, and the two-row Johnson graph class.
The constructions follow the matrix maps in the paper and use no cited theorems.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Brualdi.InterchangeV5

namespace Iso

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

@[simp] lemma mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∈ rowPattern M i ↔ M i j = true := by simp [rowPattern]

@[simp] lemma mem_colPattern (M : Mat ι κ) (i : ι) (j : κ) :
    i ∈ colPattern M j ↔ M i j = true := by simp [colPattern]

lemma interchange_ne {M N : Mat ι κ} (h : Interchange M N) : M ≠ N := by
  rcases h with ⟨i, i', j, j', _, _, hM, _, _, _, hN, _⟩
  intro he
  rw [he, hN] at hM
  contradiction

lemma interchange_symm {M N : Mat ι κ} (h : Interchange M N) : Interchange N M := by
  rcases h with ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩
  refine ⟨i, i', j', j, hi, hj.symm, h7, h8, h5, h6, h3, h4, h1, h2, ?_⟩
  intro a b hab
  exact (ho a b (by tauto)).symm

lemma ig_adj_iff {r : ι → ℕ} {s : κ → ℕ} (M N : Cls r s) :
    (IG r s).Adj M N ↔ Interchange M.val N.val := by
  simp only [IG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact interchange_symm h
  · intro h
    exact ⟨fun he => interchange_ne h (congrArg Subtype.val he), Or.inl h⟩

lemma transpose_interchange {M N : Mat ι κ} (h : Interchange M N) :
    Interchange (transposeMat M) (transposeMat N) := by
  rcases h with ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩
  refine ⟨j, j', i, i', hj, hi, h1, h2, h4, h3, h5, h6, h8, h7, ?_⟩
  intro b a hab
  exact ho a b (by tauto)

def transposeEquiv (r : ι → ℕ) (s : κ → ℕ) : Cls r s ≃ Cls s r where
  toFun M := ⟨transposeMat M.val, M.property.2, M.property.1⟩
  invFun M := ⟨transposeMat M.val, M.property.2, M.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def transposeIso (r : ι → ℕ) (s : κ → ℕ) : IG r s ≃g IG s r where
  toEquiv := transposeEquiv r s
  map_rel_iff' := by
    intro M N
    rw [ig_adj_iff, ig_adj_iff]
    exact ⟨fun h => transpose_interchange h, transpose_interchange⟩

variable {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

lemma card_filter_equiv {α β : Type} [Fintype α] [Fintype β]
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
    exact (card_filter_equiv f (fun j => M (e i) j = true)).trans (h.1 (e i))
  · intro j
    exact (card_filter_equiv e (fun i => M i (f j) = true)).trans (h.2 (f j))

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

/-! For two rows, a column of sum one has complementary entries. Thus the pattern
of either row determines the whole matrix, including at the ranks zero and `n`.

The complementary-entry and singleton-difference arguments below adapt the small
lemmas `twoRowBottom_eq_not_top` and `twoRow_interchange_of_inter_card` in
`BrualdiLean/Sec6.lean` to arbitrary finite row and column types. That module is
not imported. -/

lemma two_elements (hcard : Fintype.card ι = 2) (i₀ : ι) :
    ∃ i₁ : ι, i₀ ≠ i₁ ∧ ∀ i : ι, i = i₀ ∨ i = i₁ := by
  obtain ⟨i₁, hi⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
  have hu : ({i₀, i₁} : Finset ι) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hi.symm, hcard])
  refine ⟨i₁, hi.symm, ?_⟩
  intro i
  have hm : i ∈ ({i₀, i₁} : Finset ι) := hu ▸ Finset.mem_univ i
  simpa using hm

lemma two_univ {i₀ i₁ : ι} (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) :
    (Finset.univ : Finset ι) = {i₀, i₁} := by
  ext i
  simp [hrows i]

lemma other_entry {r : ι → ℕ} {s : κ → ℕ} {i₀ i₁ : ι}
    (hi : i₀ ≠ i₁) (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (hs : ∀ j, s j = 1)
    (M : Cls r s) (j : κ) : M.val i₁ j = !M.val i₀ j := by
  have hc : (colPattern M.val j).card = 1 := (M.property.2 j).trans (hs j)
  rw [colPattern, two_univ hrows] at hc
  cases h₀ : M.val i₀ j <;> cases h₁ : M.val i₁ j <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h₀, h₁, hi] at hc ⊢

lemma other_pattern {r : ι → ℕ} {s : κ → ℕ} {i₀ i₁ : ι}
    (hi : i₀ ≠ i₁) (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (hs : ∀ j, s j = 1)
    (M : Cls r s) : rowPattern M.val i₁ = (rowPattern M.val i₀)ᶜ := by
  ext j
  simp [other_entry hi hrows hs M j]

def twoRowMat (i₀ : ι) (S : Finset κ) : Mat ι κ :=
  fun i j => if i = i₀ then decide (j ∈ S) else decide (j ∉ S)

@[simp] lemma twoRowMat_top (i₀ : ι) (S : Finset κ) :
    rowPattern (twoRowMat i₀ S) i₀ = S := by
  ext j
  simp [twoRowMat]

lemma twoRowMat_other {i₀ i₁ : ι} (hi : i₀ ≠ i₁) (S : Finset κ) :
    rowPattern (twoRowMat i₀ S) i₁ = Sᶜ := by
  ext j
  simp [twoRowMat, hi.symm]

lemma twoRowMat_margins {r : ι → ℕ} {s : κ → ℕ} {i₀ i₁ : ι}
    (hi : i₀ ≠ i₁) (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (hs : ∀ j, s j = 1)
    (hne : Nonempty (Cls r s)) (S : Finset κ) (hS : S.card = r i₀) :
    HasMargins r s (twoRowMat i₀ S) := by
  constructor
  · intro i
    rcases hrows i with h₀ | h₁
    · rw [h₀, twoRowMat_top]
      exact hS
    · rw [h₁]
      obtain ⟨M⟩ := hne
      have hm := M.property.1 i₁
      rw [other_pattern hi hrows hs M, Finset.card_compl, M.property.1 i₀] at hm
      rw [twoRowMat_other hi, Finset.card_compl, hS, hm]
  · intro j
    rw [hs j, colPattern, two_univ hrows]
    by_cases hj : j ∈ S <;>
      simp [Finset.filter_insert, Finset.filter_singleton, twoRowMat, hi.symm, hj]

def twoRowEquiv {r : ι → ℕ} {s : κ → ℕ} {i₀ i₁ : ι}
    (hi : i₀ ≠ i₁) (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (hs : ∀ j, s j = 1)
    (hne : Nonempty (Cls r s)) : Cls r s ≃ {S : Finset κ // S.card = r i₀} where
  toFun M := ⟨rowPattern M.val i₀, M.property.1 i₀⟩
  invFun S := ⟨twoRowMat i₀ S.val, twoRowMat_margins hi hrows hs hne S.val S.property⟩
  left_inv M := by
    apply Subtype.ext
    funext i j
    rcases hrows i with rfl | rfl
    · simp [twoRowMat]
    · simp [twoRowMat, hi.symm, other_entry hi hrows hs M j]
  right_inv S := Subtype.ext (twoRowMat_top _ _)

lemma twoRow_interchange_diff {r : ι → ℕ} {s : κ → ℕ} {i₀ i₁ : ι}
    (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (M N : Cls r s)
    (h : Interchange M.val N.val) :
    (rowPattern M.val i₀ \ rowPattern N.val i₀).card = 1 := by
  rcases h with ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩
  have htop : i₀ = i ∨ i₀ = i' := by
    rcases hrows i with h | h
    · exact Or.inl h.symm
    · rcases hrows i' with h' | h'
      · exact Or.inr h'.symm
      · exact False.elim (hi (h.trans h'.symm))
  rcases htop with htop | htop
  · rw [htop]
    have hd : rowPattern M.val i \ rowPattern N.val i = {j} := by
      ext b
      by_cases hb : b = j
      · subst b; simp [h1, h5]
      by_cases hb' : b = j'
      · subst b; simp [h3, hj.symm]
      have he := ho i b (by tauto)
      simp [he, hb]
    rw [hd, Finset.card_singleton]
  · rw [htop]
    have hd : rowPattern M.val i' \ rowPattern N.val i' = {j'} := by
      ext b
      by_cases hb : b = j'
      · subst b; simp [h2, h6]
      by_cases hb' : b = j
      · subst b; simp [h4, hj]
      have he := ho i' b (by tauto)
      simp [he, hb]
    rw [hd, Finset.card_singleton]

lemma twoRow_interchange_of_diff {r : ι → ℕ} {s : κ → ℕ} {i₀ i₁ : ι}
    (hi : i₀ ≠ i₁) (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (hs : ∀ j, s j = 1)
    (M N : Cls r s) (h : (rowPattern M.val i₀ \ rowPattern N.val i₀).card = 1) :
    Interchange M.val N.val := by
  have hrev : (rowPattern N.val i₀ \ rowPattern M.val i₀).card = 1 := by
    have hM := Finset.card_sdiff_add_card_inter (rowPattern M.val i₀) (rowPattern N.val i₀)
    have hN := Finset.card_sdiff_add_card_inter (rowPattern N.val i₀) (rowPattern M.val i₀)
    rw [M.property.1 i₀, h] at hM
    rw [N.property.1 i₀, Finset.inter_comm] at hN
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hrev
  have hmc : M.val i₀ c = true ∧ N.val i₀ c = false := by
    have hm : c ∈ rowPattern M.val i₀ \ rowPattern N.val i₀ := by rw [hc]; simp
    simpa using hm
  have hmd : N.val i₀ d = true ∧ M.val i₀ d = false := by
    have hm : d ∈ rowPattern N.val i₀ \ rowPattern M.val i₀ := by rw [hd]; simp
    simpa using hm
  have hcd : c ≠ d := by
    intro he
    have hh := hmc.1
    rw [he, hmd.2] at hh
    contradiction
  refine ⟨i₀, i₁, c, d, hi, hcd, hmc.1, ?_, hmd.2, ?_, hmc.2, ?_, hmd.1, ?_, ?_⟩
  · simp [other_entry hi hrows hs M d, hmd.2]
  · simp [other_entry hi hrows hs M c, hmc.1]
  · simp [other_entry hi hrows hs N d, hmd.1]
  · simp [other_entry hi hrows hs N c, hmc.2]
  · intro a b hab
    have hb : b ≠ c ∧ b ≠ d := by
      have ha := hrows a
      tauto
    have he : N.val i₀ b = M.val i₀ b := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hn
        by_contra hm
        have hh : b ∈ rowPattern N.val i₀ \ rowPattern M.val i₀ := by simp [hn, hm]
        rw [hd, Finset.mem_singleton] at hh
        exact hb.2 hh
      · intro hm
        by_contra hn
        have hh : b ∈ rowPattern M.val i₀ \ rowPattern N.val i₀ := by simp [hm, hn]
        rw [hc, Finset.mem_singleton] at hh
        exact hb.1 hh
    rcases hrows a with rfl | rfl
    · exact he
    · simp [other_entry hi hrows hs N b, other_entry hi hrows hs M b, he]

/-- The Lean proof passes through a singleton set difference before converting
to the paper's intersection-cardinality criterion. Distinctness handles rank zero. -/
lemma diff_one_iff_inter {S T : Finset κ} (hcard : S.card = T.card) :
    (S \ T).card = 1 ↔ S ≠ T ∧ (S ∩ T).card = S.card - 1 := by
  have hsum := Finset.card_sdiff_add_card_inter S T
  constructor
  · intro h
    constructor
    · intro he
      simp [he] at h
    · omega
  · rintro ⟨hne, hinter⟩
    have hpos : 0 < S.card := by
      by_contra hh
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hne (hS.trans hT.symm)
    omega

def johnsonIso {n : ℕ} {r : ι → ℕ} {s : Fin n → ℕ} {i₀ i₁ : ι}
    (hi : i₀ ≠ i₁) (hrows : ∀ i : ι, i = i₀ ∨ i = i₁) (hs : ∀ j, s j = 1)
    (hne : Nonempty (Cls r s)) : IG r s ≃g Brualdi.Johnson.Jgraph n (r i₀) where
  toEquiv := twoRowEquiv hi hrows hs hne
  map_rel_iff' := by
    intro M N
    rw [ig_adj_iff]
    change (Brualdi.Johnson.Jgraph n (r i₀)).Adj
      ⟨rowPattern M.val i₀, M.property.1 i₀⟩
      ⟨rowPattern N.val i₀, N.property.1 i₀⟩ ↔ _
    rw [Brualdi.Johnson.Jgraph, SimpleGraph.fromRel_adj]
    simp only [Finset.inter_comm (rowPattern N.val i₀), or_self]
    have hd := diff_one_iff_inter ((M.property.1 i₀).trans (N.property.1 i₀).symm)
    rw [M.property.1 i₀] at hd
    constructor
    · rintro ⟨hne, hc⟩
      apply twoRow_interchange_of_diff hi hrows hs M N
      exact hd.mpr ⟨fun he => hne (Subtype.ext he), hc⟩
    · intro h
      obtain ⟨hne, hc⟩ := hd.mp (twoRow_interchange_diff hrows M N h)
      exact ⟨fun he => hne (congrArg Subtype.val he), hc⟩

end Iso

/-- Section 2.2: transposition exchanges the row and column margins. -/
theorem fact22Transpose : Fact22Transpose := by
  intro ι κ _ _ _ _ r s
  exact ⟨Iso.transposeIso r s, fun _ => rfl⟩

/-- Section 2.2: exchanging columns with equal sums is an automorphism. -/
theorem fact22ColSwap : Fact22ColSwap := by
  intro ι κ _ _ _ _ r s c d hcd
  have hs : (fun j => s (Equiv.swap c d j)) = s := by
    funext j
    by_cases hc : j = c
    · subst j; simpa using hcd.symm
    by_cases hd : j = d
    · subst j; simpa using hcd
    simp [Equiv.swap_apply_of_ne_of_ne hc hd]
  have he : ∃ e : IG r s ≃g IG r (fun j => s (Equiv.swap c d j)),
      ∀ M, (e M).val = fun i j => M.val i (Equiv.swap c d j) :=
    ⟨Iso.reindexIso (Equiv.refl ι) (Equiv.swap c d) r s, fun _ => rfl⟩
  rw [hs] at he
  exact he

/-- Section 2.2: complementation replaces each margin by its complementary size. -/
theorem fact22Complement : Fact22Complement := by
  intro ι κ _ _ _ _ r s hne
  exact ⟨Iso.complIso r s hne, fun _ => rfl⟩

/-- Section 2.2: the permutation-matrix class has complete transposition graph `CT_a`. -/
theorem fact22Permutation : Fact22Permutation := by
  intro ι κ _ _ _ _ a hι hκ
  let e := Fintype.equivFinOfCardEq hι
  let f := Fintype.equivFinOfCardEq hκ
  exact ⟨(Iso.reindexIso e.symm f.symm (fun _ => 1) (fun _ => 1)).trans
    (Iso.permutationIso a).symm⟩

/-- Section 2.2: two rows with all column sums one give the Johnson graph. -/
theorem fact22Johnson : Fact22Johnson := by
  intro ι κ _ _ _ _ r s hcard hs hne i₀
  obtain ⟨i₁, hi, hrows⟩ := Iso.two_elements hcard i₀
  let f := Fintype.equivFin κ
  let e := Iso.reindexIso (Equiv.refl ι) f.symm r s
  have hne' : Nonempty (Cls r (fun j => s (f.symm j))) := hne.map e
  exact ⟨e.trans (Iso.johnsonIso hi hrows (fun j => hs (f.symm j)) hne')⟩

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.fact22Transpose
#print axioms Brualdi.InterchangeV5.fact22ColSwap
#print axioms Brualdi.InterchangeV5.fact22Complement
#print axioms Brualdi.InterchangeV5.fact22Permutation
#print axioms Brualdi.InterchangeV5.fact22Johnson
