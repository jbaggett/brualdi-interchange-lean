import BrualdiLean.InterchangeV5.Statements
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate

/-!
# The alternating digraph: Lemmas 2.5 and 2.6

This module formalizes Section 2.4 of the paper: flipping a directed
cycle preserves margins, differences decompose into disjoint directed cycles,
and variable cells are characterized by strong connectivity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Brualdi.InterchangeV5
namespace Gamma

section Paths

variable {V : Type} {R : V → V → Prop}

/-- Erase loops from a directed walk, preserving its endpoints.
This replaces the equivalent shortest-walk choice in the cycle-extraction step. -/
theorem simple_path {a b : V} (h : Relation.ReflTransGen R a b) :
    ∃ l : List V, (a :: l).Nodup ∧ (a :: l).IsChain R ∧
      (a :: l).getLast (by simp) = b := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, rfl⟩
  | @head a c hac h ih =>
    obtain ⟨l, hn, hc, he⟩ := ih
    by_cases ha : a ∈ c :: l
    · obtain ⟨pre, post, hp⟩ := List.mem_iff_append.mp ha
      refine ⟨post, ?_, ?_, ?_⟩
      · rw [hp] at hn
        exact (List.nodup_append.mp hn).2.1
      · rw [hp] at hc
        exact hc.right_of_append
      · have he' : (c :: l).getLast? = some b := by
          simp [List.getLast?_eq_some_getLast, he]
        simpa [hp, List.getLast?_append, List.getLast?_eq_some_getLast] using he'
    · exact ⟨c :: l, List.nodup_cons.mpr ⟨ha, hn⟩,
        List.IsChain.cons_cons hac hc, by simpa using he⟩

theorem cyclic_chain {a : V} {l : List V}
    (h : (a :: l ++ [a]).IsChain R) :
    ∀ p ∈ (a :: l).zip ((a :: l).rotate 1), R p.1 p.2 := by
  have hf := List.isChain_cons_append_singleton_iff_forall₂.mp h
  simpa only [List.rotate_cons_succ, List.rotate_zero] using
    (fun p hp => List.forall₂_zip hf hp)

theorem closed_chain {a : V} {l : List V}
    (h : ∀ p ∈ (a :: l).zip ((a :: l).rotate 1), R p.1 p.2) :
    (a :: l ++ [a]).IsChain R := by
  apply List.isChain_cons_append_singleton_iff_forall₂.mpr
  apply List.forall₂_iff_zip.mpr
  refine ⟨by simp, ?_⟩
  intro x y hxy
  exact h (x, y) (by simpa using hxy)

theorem closing_mem_zip (a b : V) (l : List V) :
    ((a :: l).getLast (by simp), b) ∈ (a :: l).zip (l ++ [b]) := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    simpa only [List.getLast_cons_cons, List.cons_append, List.zip_cons_cons,
      List.mem_cons] using Or.inr (ih c)

end Paths

section FiniteDigraphs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edge set of a cyclic vertex list. -/
def cycleEdges (l : List V) : Finset (V × V) := (l.zip (l.rotate 1)).toFinset

/-- The balance condition used in the paper's cycle decomposition. -/
def Balanced (E : Finset (V × V)) : Prop :=
  ∀ x, (E.filter (fun e => e.1 = x)).card = (E.filter (fun e => e.2 = x)).card

theorem map_filter_card {A B : Type} [DecidableEq A] [DecidableEq B]
    (l : List A) (f : A → B) (hf : (l.map f).Nodup) (b : B) :
    (l.toFinset.filter (fun a => f a = b)).card =
      ((l.map f).toFinset.filter (fun a => a = b)).card := by
  apply Finset.card_bij (fun a _ => f a)
  · intro a ha
    simp only [Finset.mem_filter, List.mem_toFinset] at ha ⊢
    exact ⟨List.mem_map.mpr ⟨a, ha.1, rfl⟩, ha.2⟩
  · intro a ha a' ha' he
    exact List.inj_on_of_nodup_map hf (by simpa using (Finset.mem_filter.mp ha).1)
      (by simpa using (Finset.mem_filter.mp ha').1) he
  · intro a ha
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact ⟨c, by simp [hc, he], rfl⟩

theorem cycle_balanced (l : List V) (hn : l.Nodup) : Balanced (cycleEdges l) := by
  intro x
  have hfst : (l.zip (l.rotate 1)).map Prod.fst = l :=
    List.map_fst_zip (by simp)
  have hsnd : (l.zip (l.rotate 1)).map Prod.snd = l.rotate 1 :=
    List.map_snd_zip (by simp)
  have hf := map_filter_card (l.zip (l.rotate 1)) Prod.fst (hfst.symm ▸ hn) x
  have hs := map_filter_card (l.zip (l.rotate 1)) Prod.snd
    (hsnd.symm ▸ (List.nodup_rotate.mpr hn)) x
  rw [hfst] at hf
  rw [hsnd] at hs
  rw [cycleEdges, hf, hs]
  congr 2
  ext y
  simp

/-- Summing balance over a set counts arcs crossing its boundary. -/
theorem balanced_cut {E : Finset (V × V)} (h : Balanced E) (S : Finset V) :
    (E.filter (fun e => e.1 ∈ S)).card = (E.filter (fun e => e.2 ∈ S)).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter E S Prod.fst,
    ← Finset.sum_card_fiberwise_eq_card_filter E S Prod.snd]
  exact Finset.sum_congr rfl (fun x _ => h x)

/-- A balanced finite digraph supplies a return path for every arc. -/
theorem balanced_return {E : Finset (V × V)} (h : Balanced E) {u v : V}
    (he : (u, v) ∈ E) : Relation.ReflTransGen (fun x y => (x, y) ∈ E) v u := by
  classical
  let S := Finset.univ.filter (fun x => Relation.ReflTransGen (fun a b => (a, b) ∈ E) v x)
  have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hclosed : ∀ e ∈ E, e.1 ∈ S → e.2 ∈ S := by
    intro e he hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.tail he⟩
  have hsub : E.filter (fun e => e.1 ∈ S) ⊆ E.filter (fun e => e.2 ∈ S) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
      hclosed e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (balanced_cut h S).ge
  have huv : (u, v) ∈ E.filter (fun e => e.1 ∈ S) :=
    heq.symm ▸ Finset.mem_filter.mpr ⟨he, hv⟩
  have hu : u ∈ S := (Finset.mem_filter.mp huv).2
  exact (Finset.mem_filter.mp hu).2

theorem balanced_sdiff {E D : Finset (V × V)} (hE : Balanced E) (hD : Balanced D)
    (hsub : D ⊆ E) : Balanced (E \ D) := by
  intro x
  have hf (f : V × V → V) :
      ((E \ D).filter (fun e => f e = x)).card =
        (E.filter (fun e => f e = x)).card - (D.filter (fun e => f e = x)).card := by
    have heq : (E \ D).filter (fun e => f e = x) =
        E.filter (fun e => f e = x) \ D.filter (fun e => f e = x) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset]
    exact Finset.filter_subset_filter _ hsub
  rw [hf Prod.fst, hf Prod.snd, hE x, hD x]

end FiniteDigraphs

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem arc_irrefl (M : Mat ι κ) (x : ι ⊕ κ) : ¬ GammaArc M x x := by
  cases x <;> simp [GammaArc]

theorem arc_asymm {M : Mat ι κ} {x y : ι ⊕ κ}
    (h : GammaArc M x y) : ¬ GammaArc M y x := by
  cases x <;> cases y <;> simp_all [GammaArc]

theorem mem_cells {M : Mat ι κ} (C : DirCycle M) (i : ι) (j : κ) :
    (i, j) ∈ C.cells ↔
      (Sum.inl i, Sum.inr j) ∈ C.verts.zip (C.verts.rotate 1) ∨
      (Sum.inr j, Sum.inl i) ∈ C.verts.zip (C.verts.rotate 1) := by
  simp only [DirCycle.cells, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, h, hc⟩
    cases x <;> cases y <;> simp_all [arcCell]
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩

theorem cycle_of_return {M : Mat ι κ} {R : (ι ⊕ κ) → (ι ⊕ κ) → Prop}
    (hR : ∀ x y, R x y → GammaArc M x y) {u v : ι ⊕ κ}
    (he : R u v) (hr : Relation.ReflTransGen R v u) :
    ∃ C : DirCycle M, (u, v) ∈ cycleEdges C.verts ∧
      ∀ p ∈ cycleEdges C.verts, R p.1 p.2 := by
  obtain ⟨l, hn, hc, hl⟩ := simple_path hr
  have hne : u ≠ v := by
    intro huv
    exact arc_irrefl M v (huv ▸ hR u v he)
  have htwo : 2 ≤ (v :: l).length := by
    cases l with
    | nil => simp at hl; exact (hne hl.symm).elim
    | cons a t => simp
  have hclosed : (v :: l ++ [v]).IsChain R := by
    apply hc.append (List.IsChain.singleton v)
    intro x hx y hy
    have hx' : x = u := by
      simpa [List.getLast?_eq_some_getLast, hl, eq_comm] using hx
    have hy' : y = v := by simpa [eq_comm] using hy
    subst x; subst y
    exact he
  let C : DirCycle M := ⟨v :: l, hn, htwo,
    fun p hp => hR p.1 p.2 (cyclic_chain hclosed p hp)⟩
  refine ⟨C, ?_, ?_⟩
  · change (u, v) ∈ ((v :: l).zip ((v :: l).rotate 1)).toFinset
    simpa [hl] using closing_mem_zip v v l
  · intro p hp
    exact cyclic_chain hclosed p (List.mem_toFinset.mp hp)

/-- Difference arcs, always oriented as in the first matrix. -/
noncomputable def differenceEdges (M N : Mat ι κ) : Finset ((ι ⊕ κ) × (ι ⊕ κ)) := by
  classical
  exact Finset.univ.filter (fun p => GammaArc M p.1 p.2 ∧ ¬ GammaArc N p.1 p.2)

@[simp] theorem mem_differenceEdges (M N : Mat ι κ) (x y : ι ⊕ κ) :
    (x, y) ∈ differenceEdges M N ↔ GammaArc M x y ∧ ¬ GammaArc N x y := by
  classical
  simp [differenceEdges]

theorem difference_out_row (M N : Mat ι κ) (i : ι) :
    ((differenceEdges M N).filter (fun e => e.1 = Sum.inl i)).card =
      (rowPattern M i \ rowPattern N i).card := by
  classical
  symm
  apply Finset.card_bij (fun j _ => (Sum.inl i, Sum.inr j))
  · intro j hj
    simpa [rowPattern, GammaArc] using hj
  · intro j hj k hk he
    simpa using he
  · rintro ⟨x, y⟩ he
    cases x <;> cases y <;> simp_all [GammaArc, rowPattern]
    all_goals grind

theorem difference_in_row (M N : Mat ι κ) (i : ι) :
    ((differenceEdges M N).filter (fun e => e.2 = Sum.inl i)).card =
      (rowPattern N i \ rowPattern M i).card := by
  classical
  symm
  apply Finset.card_bij (fun j _ => (Sum.inr j, Sum.inl i))
  · intro j hj
    simp only [Finset.mem_sdiff, rowPattern, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    simp [GammaArc, hj.1, Bool.eq_false_iff.mpr hj.2]
  · intro j hj k hk he
    simpa using he
  · rintro ⟨x, y⟩ he
    cases x <;> cases y <;> simp_all [GammaArc, rowPattern]
    all_goals grind

theorem difference_out_col (M N : Mat ι κ) (j : κ) :
    ((differenceEdges M N).filter (fun e => e.1 = Sum.inr j)).card =
      (colPattern N j \ colPattern M j).card := by
  classical
  symm
  apply Finset.card_bij (fun i _ => (Sum.inr j, Sum.inl i))
  · intro i hi
    simp only [Finset.mem_sdiff, colPattern, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    simp [GammaArc, hi.1, Bool.eq_false_iff.mpr hi.2]
  · intro i hi k hk he
    simpa using he
  · rintro ⟨x, y⟩ he
    cases x <;> cases y <;> simp_all [GammaArc, colPattern]
    all_goals grind

theorem difference_in_col (M N : Mat ι κ) (j : κ) :
    ((differenceEdges M N).filter (fun e => e.2 = Sum.inr j)).card =
      (colPattern M j \ colPattern N j).card := by
  classical
  symm
  apply Finset.card_bij (fun i _ => (Sum.inl i, Sum.inr j))
  · intro i hi
    simpa [colPattern, GammaArc] using hi
  · intro i hi k hk he
    simpa using he
  · rintro ⟨x, y⟩ he
    cases x <;> cases y <;> simp_all [GammaArc, colPattern]
    all_goals grind

theorem margins_iff_balanced {r : ι → ℕ} {s : κ → ℕ} {M N : Mat ι κ}
    (hM : HasMargins r s M) : HasMargins r s N ↔ Balanced (differenceEdges M N) := by
  constructor
  · intro hN x
    cases x with
    | inl i =>
      rw [difference_out_row, difference_in_row]
      exact Finset.card_sdiff_comm ((hM.1 i).trans (hN.1 i).symm)
    | inr j =>
      rw [difference_out_col, difference_in_col]
      exact Finset.card_sdiff_comm ((hN.2 j).trans (hM.2 j).symm)
  · intro h
    constructor
    · intro i
      have hi := h (Sum.inl i)
      rw [difference_out_row, difference_in_row, Finset.card_sdiff_eq_card_sdiff_iff] at hi
      exact hi.symm.trans (hM.1 i)
    · intro j
      have hj := h (Sum.inr j)
      rw [difference_out_col, difference_in_col, Finset.card_sdiff_eq_card_sdiff_iff] at hj
      exact hj.trans (hM.2 j)

theorem difference_flip_cycle {M : Mat ι κ} (C : DirCycle M) :
    differenceEdges M (flipOn M C.cells) = cycleEdges C.verts := by
  classical
  ext ⟨x, y⟩
  have ha : ∀ p ∈ cycleEdges C.verts, GammaArc M p.1 p.2 :=
    fun p hp => C.arcs p (List.mem_toFinset.mp hp)
  have hm := fun i j => mem_cells C i j
  cases x with
  | inl i =>
    cases y with
    | inl i' =>
      simp only [mem_differenceEdges, GammaArc, false_and, false_iff]
      exact fun h => ha _ h
    | inr j =>
      have h₁ := ha (Sum.inl i, Sum.inr j)
      have h₂ := ha (Sum.inr j, Sum.inl i)
      simp only [GammaArc] at h₁ h₂
      simp only [mem_differenceEdges, GammaArc, flipOn]
      change (M i j = true ∧ ¬ (if (i, j) ∈ C.cells then !M i j else M i j) = true) ↔ _
      simp only [hm i j]
      simp only [cycleEdges, List.mem_toFinset] at h₁ h₂ ⊢
      by_cases h : (Sum.inl i, Sum.inr j) ∈ C.verts.zip (C.verts.rotate 1)
      · simp [h, h₁ h]
      · by_cases h' : (Sum.inr j, Sum.inl i) ∈ C.verts.zip (C.verts.rotate 1)
        · simp [h, h', h₂ h']
        · simp [h, h']
  | inr j =>
    cases y with
    | inr j' =>
      simp only [mem_differenceEdges, GammaArc, false_and, false_iff]
      exact fun h => ha _ h
    | inl i =>
      have h₁ := ha (Sum.inl i, Sum.inr j)
      have h₂ := ha (Sum.inr j, Sum.inl i)
      simp only [GammaArc] at h₁ h₂
      simp only [mem_differenceEdges, GammaArc, flipOn]
      change (M i j = false ∧ ¬ (if (i, j) ∈ C.cells then !M i j else M i j) = false) ↔ _
      simp only [hm i j]
      simp only [cycleEdges, List.mem_toFinset] at h₁ h₂ ⊢
      by_cases h : (Sum.inr j, Sum.inl i) ∈ C.verts.zip (C.verts.rotate 1)
      · simp [h, h₂ h]
      · by_cases h' : (Sum.inl i, Sum.inr j) ∈ C.verts.zip (C.verts.rotate 1)
        · simp [h, h', h₁ h']
        · simp [h, h']

/-- Lemma 2.5(a): one incoming and one outgoing arc at each visited vertex. -/
theorem flip_cycle_margins {r : ι → ℕ} {s : κ → ℕ} {M : Mat ι κ}
    (hM : HasMargins r s M) (C : DirCycle M) : HasMargins r s (flipOn M C.cells) := by
  apply (margins_iff_balanced hM).mpr
  rw [difference_flip_cycle]
  exact cycle_balanced C.verts C.nodup

/-- Remove one simple cycle and induct on the number of remaining arcs. -/
theorem decompose_edges (M : Mat ι κ) (E : Finset ((ι ⊕ κ) × (ι ⊕ κ)))
    (hE : Balanced E) (hA : ∀ p ∈ E, GammaArc M p.1 p.2) :
    ∃ Cs : List (DirCycle M), (Cs.map (fun C => cycleEdges C.verts)).Pairwise Disjoint ∧
      ∀ p, p ∈ E ↔ ∃ C ∈ Cs, p ∈ cycleEdges C.verts := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases he : E = ∅
    · subst E
      exact ⟨[], by simp, by simp⟩
    · obtain ⟨⟨u, v⟩, huv⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨C, hCuv, hCE⟩ := cycle_of_return
        (fun x y hxy => hA (x, y) hxy) huv (balanced_return hE huv)
      have hsub : cycleEdges C.verts ⊆ E := hCE
      have hlt : (E \ cycleEdges C.verts).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hsub ⟨(u, v), hCuv⟩)
      obtain ⟨Cs, hdis, hcover⟩ := ih _ hlt (E \ cycleEdges C.verts)
        (balanced_sdiff hE (cycle_balanced C.verts C.nodup) hsub)
        (fun p hp => hA p (Finset.mem_sdiff.mp hp).1) rfl
      refine ⟨C :: Cs, ?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hdis⟩
        intro D hD
        obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hD
        apply Finset.disjoint_left.mpr
        intro p hp hp'
        exact (Finset.mem_sdiff.mp ((hcover p).mpr ⟨C', hC', hp'⟩)).2 hp
      · intro p
        constructor
        · intro hp
          by_cases hpc : p ∈ cycleEdges C.verts
          · exact ⟨C, by simp, hpc⟩
          · obtain ⟨D, hD, hpD⟩ := (hcover p).mp (Finset.mem_sdiff.mpr ⟨hp, hpc⟩)
            exact ⟨D, by simp [hD], hpD⟩
        · rintro ⟨D, hD, hpD⟩
          rcases List.mem_cons.mp hD with rfl | hD
          · exact hsub hpD
          · exact (Finset.mem_sdiff.mp ((hcover p).mpr ⟨D, hD, hpD⟩)).1

/-- On arcs of a fixed matrix, forgetting the direction loses no information. -/
theorem cell_arc {M : Mat ι κ} (C : DirCycle M) (i : ι) (j : κ) :
    (i, j) ∈ C.cells ↔
      (if M i j then (Sum.inl i, Sum.inr j) else (Sum.inr j, Sum.inl i)) ∈
        cycleEdges C.verts := by
  rw [mem_cells]
  have h₁ := C.arcs (Sum.inl i, Sum.inr j)
  have h₂ := C.arcs (Sum.inr j, Sum.inl i)
  simp only [GammaArc] at h₁ h₂
  cases h : M i j <;> simp_all [cycleEdges]

theorem difference_cell (M N : Mat ι κ) (i : ι) (j : κ) :
    M i j ≠ N i j ↔
      (if M i j then (Sum.inl i, Sum.inr j) else (Sum.inr j, Sum.inl i)) ∈
        differenceEdges M N := by
  cases hm : M i j <;> cases hn : N i j <;> simp [hm, hn, GammaArc]

theorem decompose_difference {r : ι → ℕ} {s : κ → ℕ} {M N : Mat ι κ}
    (hM : HasMargins r s M) (hN : HasMargins r s N) :
    ∃ Cs : List (DirCycle M), (Cs.map DirCycle.cells).Pairwise Disjoint ∧
      ∀ i j, M i j ≠ N i j ↔ ∃ C ∈ Cs, (i, j) ∈ C.cells := by
  obtain ⟨Cs, hdis, hcover⟩ := decompose_edges M (differenceEdges M N)
    ((margins_iff_balanced hM).mp hN)
    (fun p hp => (mem_differenceEdges M N p.1 p.2 |>.mp hp).1)
  refine ⟨Cs, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hdis).imp
    intro C D hCD
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ hi hj
    exact Finset.disjoint_left.mp hCD ((cell_arc C i j).mp hi) ((cell_arc D i j).mp hj)
  · intro i j
    rw [difference_cell, hcover]
    exact exists_congr (fun C => and_congr_right (fun _ => (cell_arc C i j).symm))

/-- For Lean, obtain the return path from the cycle's balance rather than
indexing the walk around its cyclic vertex list. -/
theorem cycle_arc_strong {M : Mat ι κ} (C : DirCycle M) {x y : ι ⊕ κ}
    (hxy : (x, y) ∈ cycleEdges C.verts) : SameStrongComponent M x y := by
  have ha := C.arcs (x, y) (List.mem_toFinset.mp hxy)
  have hr := balanced_return (cycle_balanced C.verts C.nodup) hxy
  have hr' : Relation.ReflTransGen (GammaArc M) y x :=
    hr.mono (fun a b hab => C.arcs (a, b) (List.mem_toFinset.mp hab))
  refine ⟨Relation.TransGen.single ha, ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr' with he | ht
  · subst x
    exact (arc_irrefl M y ha).elim
  · exact ht

/-- An arc lies on a simple directed cycle exactly when it has a return path. -/
theorem cell_strong_iff_cycle (M : Mat ι κ) (i : ι) (j : κ) :
    SameStrongComponent M (Sum.inl i) (Sum.inr j) ↔
      ∃ C : DirCycle M, (i, j) ∈ C.cells := by
  constructor
  · intro h
    cases hm : M i j with
    | false =>
      obtain ⟨C, hC, _⟩ := cycle_of_return (M := M) (R := GammaArc M)
        (fun _ _ => id) (show GammaArc M (Sum.inr j) (Sum.inl i) from hm)
        h.1.to_reflTransGen
      exact ⟨C, (cell_arc C i j).mpr (by simpa [hm] using hC)⟩
    | true =>
      obtain ⟨C, hC, _⟩ := cycle_of_return (M := M) (R := GammaArc M)
        (fun _ _ => id) (show GammaArc M (Sum.inl i) (Sum.inr j) from hm)
        h.2.to_reflTransGen
      exact ⟨C, (cell_arc C i j).mpr (by simpa [hm] using hC)⟩
  · rintro ⟨C, hC⟩
    have he := (cell_arc C i j).mp hC
    cases hm : M i j with
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at he
      exact (cycle_arc_strong C he).symm
    | true =>
      simp only [hm, ↓reduceIte] at he
      exact cycle_arc_strong C he

end Gamma

/-- **Lemma 2.5.** Directed-cycle flips preserve margins, and the difference
of two matrices with the same margins decomposes into disjoint directed cycles. -/
theorem lemma25 : Lemma25 := by
  intro ι κ _ _ _ _ r s M hM
  exact ⟨Gamma.flip_cycle_margins hM, fun N hN => Gamma.decompose_difference hM hN⟩

/-- **Lemma 2.6.** A cell is variable exactly when its row and column lie in
the same strong component of the alternating digraph of any matrix in the class. -/
theorem lemma26 : Lemma26 := by
  intro ι κ _ _ _ _ r s M i j
  rw [Gamma.cell_strong_iff_cycle]
  constructor
  · rintro ⟨A, B, hAB⟩
    have hw : ∃ N : Cls r s, M.val i j ≠ N.val i j := by
      by_cases hMA : M.val i j = A.val i j
      · exact ⟨B, by simpa [hMA] using hAB⟩
      · exact ⟨A, hMA⟩
    obtain ⟨N, hN⟩ := hw
    obtain ⟨Cs, _, hcover⟩ := Gamma.decompose_difference M.property N.property
    obtain ⟨C, _, hC⟩ := (hcover i j).mp hN
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    refine ⟨M, ⟨flipOn M.val C.cells, Gamma.flip_cycle_margins M.property C⟩, ?_⟩
    simp [flipOn, hC]

#print axioms Brualdi.InterchangeV5.lemma25
#print axioms Brualdi.InterchangeV5.lemma26

end Brualdi.InterchangeV5
