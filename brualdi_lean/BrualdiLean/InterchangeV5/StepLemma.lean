/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Lemma 4.6: the step lemma

This module proves the step lemma of Section 4 of the paper, conditionally on
(F1), (F2), Lemma 4.1, Corollary 4.2, and the column-swap fact of Section 2.2.
The three cases in the printed proof are separated from the matrix bookkeeping.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5.Step

open Brualdi.Ledger

section FiniteGraphs

variable {A B : Type} [Fintype A] [Fintype B]

/-- Neighbors across a relation between two finite vertex sets. -/
noncomputable def neighbors (E : A → B → Prop) (x : A) : Finset B := by
  classical
  exact Finset.univ.filter (E x)

omit [Fintype A] in
@[simp] theorem mem_neighbors (E : A → B → Prop) (x : A) (y : B) :
    y ∈ neighbors E x ↔ E x y := by
  classical
  simp [neighbors]

omit [Fintype A] in
theorem neighbor_exists {E : A → B → Prop} {x : A}
    (h : 1 ≤ (neighbors E x).card) : ∃ y, E x y := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (neighbors E x).card)
  exact ⟨y, (mem_neighbors E x y).mp hy⟩

omit [Fintype A] in
theorem neighbor_avoiding {E : A → B → Prop} {x : A}
    (h : 2 ≤ (neighbors E x).card) (z : B) : ∃ y, E x y ∧ y ≠ z := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (neighbors E x).card)
  by_cases huz : u = z
  · exact ⟨v, (mem_neighbors E x v).mp hv, fun hvz => huv (huz.trans hvz.symm)⟩
  · exact ⟨u, (mem_neighbors E x u).mp hu, huz⟩

omit [Fintype A] in
theorem two_neighbors {E : A → B → Prop} {x : A} {u v : B}
    (hu : E x u) (hv : E x v) (huv : u ≠ v) : 2 ≤ (neighbors E x).card := by
  exact Nat.succ_le_of_lt (Finset.one_lt_card.mpr
    ⟨u, (mem_neighbors E x u).mpr hu, v, (mem_neighbors E x v).mpr hv, huv⟩)

omit [Fintype A] in
/-- If there are not two vertices other than `x`, the graph is 2-colorable. -/
theorem bipartite_of_outside_subsingleton (G : SimpleGraph A) (x : A)
    (h : ∀ u v : A, u ≠ x → v ≠ x → u = v) : IsBipartite G := by
  classical
  refine ⟨fun v => decide (v = x), ?_⟩
  intro u v huv
  by_cases hu : u = x <;> by_cases hv : v = x
  · exact False.elim (huv.ne (hu.trans hv.symm))
  · simp [hu, hv]
  · simp [hu, hv]
  · exact False.elim (huv.ne (h u v hu hv))

omit [Fintype A] in
theorem nonbipartite_two_others {G : SimpleGraph A} (h : ¬ IsBipartite G) (x : A) :
    ∃ u v : A, u ≠ x ∧ v ≠ x ∧ u ≠ v := by
  classical
  by_contra hn
  push Not at hn
  exact h (bipartite_of_outside_subsingleton G x hn)

theorem nonbipartite_card {G : SimpleGraph A} (h : ¬ IsBipartite G) (x : A) :
    3 ≤ Fintype.card A := by
  obtain ⟨u, v, hux, hvx, huv⟩ := nonbipartite_two_others h x
  exact Nat.succ_le_of_lt (Fintype.two_lt_card_iff.mpr ⟨x, u, v, hux.symm, hvx.symm, huv⟩)

theorem admissible_of_color {G : SimpleGraph A} (hconn : G.Connected)
    {col : A → Bool} (hc : IsProper2Coloring G col) (hcard : 2 ≤ Fintype.card A)
    {x y : A} (hxy : col x ≠ col y) : IsAdmissiblePartner G x y := by
  refine Or.inr (Or.inl ⟨⟨col, hc⟩, hcard, ?_⟩)
  intro col' hc'
  rcases proper2Coloring_eq_or_flip hconn hc hc' with he | he
  · simpa only [he x, he y] using hxy
  · intro h
    apply hxy
    rw [he x, he y, h]

theorem exists_opposite {G : SimpleGraph A} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card A) {col : A → Bool} (hc : IsProper2Coloring G col)
    (x : A) : ∃ y : A, col x ≠ col y := by
  classical
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨z, hz⟩ := (hconn.preconnected x y).nonempty_neighborSet_left hy.symm
  exact ⟨z, hc x z hz⟩

omit [Fintype A] in
theorem opposite_in_clique {G : SimpleGraph A} {col : A → Bool}
    (hc : IsProper2Coloring G col) (x : A) {u v : A} (huv : G.Adj u v) :
    col x ≠ col u ∨ col x ≠ col v := by
  have h := hc u v huv
  by_cases hxu : col x = col u
  · exact Or.inr (fun hxv => h (hxu.symm.trans hxv))
  · exact Or.inl hxu

omit [Fintype A] in
/-- Lean bounds a clique by injecting it into the two colors; the paper phrases this
same bound as the impossibility of a triangle in a bipartite graph. -/
theorem clique_card_le_two {G : SimpleGraph A} {col : A → Bool}
    (hc : IsProper2Coloring G col) (s : Finset A)
    (hs : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) : s.card ≤ 2 := by
  classical
  have hinj : Function.Injective (fun u : s => col u.val) := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    exact hc u.val v.val (hs u.val u.property v.val v.property hne) huv
  simpa using Fintype.card_le_of_injective _ hinj

/-- The three cases in the printed proof, expressed using the two sets of neighbors.
The last hypothesis is the count identity for the `δ = 1` interchange in Case 3. -/
theorem step_of_counts (G : SimpleGraph A) (H : SimpleGraph B) (E : A → B → Prop)
    (δ : ℤ) (hconn : G.Connected) (hedge : ∃ u v, E u v)
    (hf1 : 1 ≤ δ → ∀ u, ∃ v, E u v)
    (hf : ∀ u, δ ≤ ((neighbors E u).card : ℤ))
    (hr : ∀ v, 2 - δ ≤ ((neighbors (fun v u => E u v) v).card : ℤ))
    (hclique : ∀ v u u', E u v → E u' v → u ≠ u' → G.Adj u u')
    (hswap : δ = 1 → IsBipartite G → IsBipartite H)
    (htransfer : δ = 1 → ∀ u v, E u v →
      (neighbors E u).card = (neighbors (fun v u => E u v) v).card)
    (x : A) :
    (∃ y, IsAdmissiblePartner G x y ∧ ∃ Y, E y Y) ∧
    (¬ IsBipartite H → ∀ z, ∃ y, IsAdmissiblePartner G x y ∧
      ∃ Y, Y ≠ z ∧ E y Y) := by
  classical
  have hf2 (hδ : 2 ≤ δ) (u : A) (z : B) : ∃ v, E u v ∧ v ≠ z :=
    neighbor_avoiding (by have := hf u; omega) z
  have hr1 (hδ : δ ≤ 1) (v : B) : ∃ u, E u v :=
    neighbor_exists (E := fun v u => E u v) (x := v) (by have := hr v; omega)
  have hr2 (hδ : δ ≤ 0) (v : B) (u : A) : ∃ u', E u' v ∧ u' ≠ u :=
    neighbor_avoiding (E := fun v u => E u v) (x := v) (by have := hr v; omega) u
  -- Case 1: a singleton source fiber.
  by_cases hsingle : Fintype.card A = 1
  · haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hx : IsAdmissiblePartner G x x := Or.inl ⟨hsingle, rfl⟩
    constructor
    · obtain ⟨u, v, huv⟩ := hedge
      exact ⟨x, hx, v, Subsingleton.elim u x ▸ huv⟩
    · intro hnb z
      by_cases hδ : 2 ≤ δ
      · obtain ⟨Y, hY, hYz⟩ := hf2 hδ x z
        exact ⟨x, hx, Y, hYz, hY⟩
      · obtain ⟨Y, _, hYz, _, _⟩ := nonbipartite_two_others hnb z
        obtain ⟨u, hu⟩ := hr1 (by omega) Y
        exact ⟨x, hx, Y, hYz, Subsingleton.elim u x ▸ hu⟩
  -- Case 2: a bipartite source fiber with at least two vertices.
  by_cases hb : IsBipartite G
  · obtain ⟨col, hc⟩ := hb
    have hcard : 2 ≤ Fintype.card A := by
      haveI : Nonempty A := ⟨x⟩
      have := Fintype.card_pos (α := A)
      omega
    have hδnonneg : 0 ≤ δ := by
      obtain ⟨u, v, _⟩ := hedge
      have hle := clique_card_le_two hc (neighbors (fun v u => E u v) v) (by
        intro a ha b hb hab
        exact hclique v a b (by simpa using ha) (by simpa using hb) hab)
      have := hr v
      omega
    have both (hδ : δ = 0) (Y : B) :
        ∃ y, IsAdmissiblePartner G x y ∧ E y Y := by
      have htwo : 1 < (neighbors (fun v u => E u v) Y).card := by
        have := hr Y
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp htwo
      have hu' : E u Y := by simpa using hu
      have hv' : E v Y := by simpa using hv
      rcases opposite_in_clique hc x (hclique Y u v hu' hv' huv) with hxu | hxv
      · exact ⟨u, admissible_of_color hconn hc hcard hxu, hu'⟩
      · exact ⟨v, admissible_of_color hconn hc hcard hxv, hv'⟩
    obtain ⟨y, hycol⟩ := exists_opposite hconn hcard hc x
    have hy : IsAdmissiblePartner G x y := admissible_of_color hconn hc hcard hycol
    constructor
    · by_cases hδ : 1 ≤ δ
      · exact ⟨y, hy, hf1 hδ y⟩
      · obtain ⟨_, Y, _⟩ := hedge
        obtain ⟨y', hy', hY⟩ := both (by omega) Y
        exact ⟨y', hy', Y, hY⟩
    · intro hnb z
      by_cases hδ : 2 ≤ δ
      · obtain ⟨Y, hY, hYz⟩ := hf2 hδ y z
        exact ⟨y, hy, Y, hYz, hY⟩
      · have hne : δ ≠ 1 := fun heq => hnb (hswap heq ⟨col, hc⟩)
        obtain ⟨Y, _, hYz, _, _⟩ := nonbipartite_two_others hnb z
        obtain ⟨y', hy', hY⟩ := both (by omega) Y
        exact ⟨y', hy', Y, hYz, hY⟩
  -- Case 3: a non-bipartite source fiber.
  · obtain ⟨u, v, hux, hvx, huv⟩ := nonbipartite_two_others hb x
    have partner (y : A) (hy : y ≠ x) : IsAdmissiblePartner G x y :=
      Or.inr (Or.inr ⟨hb, hy⟩)
    constructor
    · by_cases hδ : 1 ≤ δ
      · exact ⟨u, partner u hux, hf1 hδ u⟩
      · obtain ⟨_, Y, _⟩ := hedge
        obtain ⟨y, hy, hyx⟩ := hr2 (by omega) Y x
        exact ⟨y, partner y hyx, Y, hy⟩
    · intro hnb z
      by_cases hδ : 2 ≤ δ
      · obtain ⟨Y, hY, hYz⟩ := hf2 hδ u z
        exact ⟨u, partner u hux, Y, hYz, hY⟩
      by_cases hδ0 : δ ≤ 0
      · obtain ⟨Y, _, hYz, _, _⟩ := nonbipartite_two_others hnb z
        obtain ⟨y, hy, hyx⟩ := hr2 hδ0 Y x
        exact ⟨y, partner y hyx, Y, hYz, hy⟩
      have hδ1 : δ = 1 := by omega
      -- If all remaining edges end at z, z has two source neighbors.
      by_contra hnone
      have only_z (y : A) (hy : y ≠ x) (Y : B) (hY : E y Y) : Y = z := by
        by_contra hYz
        exact hnone ⟨y, partner y hy, Y, hYz, hY⟩
      have huz : E u z := by
        obtain ⟨Y, hY⟩ := hf1 (by omega) u
        exact only_z u hux Y hY ▸ hY
      have hvz : E v z := by
        obtain ⟨Y, hY⟩ := hf1 (by omega) v
        exact only_z v hvx Y hY ▸ hY
      have htwo := two_neighbors (E := fun v u => E u v) huz hvz huv
      have hforward : 2 ≤ (neighbors E u).card := by
        rw [htransfer hδ1 u z huz]
        exact htwo
      obtain ⟨Y, hY, hYz⟩ := neighbor_avoiding hforward z
      exact hYz (only_z u hux Y hY)

end FiniteGraphs

section Matrices

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p q : Finset κ}

omit [Fintype κ] in
theorem reverse_pattern {c d : κ} (hc : c ∈ p) (hd : d ∉ p)
    (hq : q = insert d (p.erase c)) : p = insert c (q.erase d) := by
  subst q
  ext j
  by_cases hjc : j = c <;> by_cases hjd : j = d <;> simp_all

omit [Fintype κ] [DecidableEq κ] in
theorem swap_counts (M : Mat ι κ) (L : ι) (c d : κ) :
    n01 L d c M = n10 L c d M ∧ n10 L d c M = n01 L c d M := by
  simp [n01, n10, and_assoc, and_comm]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Deleting the fixed row transfers Ryser's connectedness to each realizable fiber. -/
theorem fiber_connected (hF1 : ObservationF1) (hp : Realizable r s L p) :
    (fiberGraph r s L p).Connected := by
  classical
  obtain ⟨e, _⟩ := hF1 ι κ r s L p hp
  obtain ⟨X, hX⟩ := hp
  have hne : Nonempty (Cls (fun i : {i : ι // i ≠ L} => r i.val)
      (fun j => s j - if j ∈ p then 1 else 0)) := ⟨e ⟨X, hX⟩⟩
  exact e.connected_iff.mpr (ryser_connected _ _ _ _ hne)

/-- The cardinality in Lemma 4.1 is unchanged by packaging its target as a fiber. -/
theorem fiber_neighbor_count (h41 : Lemma41) (c d : κ) (hc : c ∈ p) (hd : d ∉ p)
    (hq : q = insert d (p.erase c)) (X : Fiber r s L p) :
    (neighbors (fun (X : Fiber r s L p) (Y : Fiber r s L q) =>
      (IG r s).Adj X.val Y.val) X).card = n01 L c d X.val.val := by
  classical
  let e : {Y : Fiber r s L q // (IG r s).Adj X.val Y.val} ≃
      {Y : Cls r s // (IG r s).Adj X.val Y ∧ rowPattern Y.val L = q} :=
    { toFun := fun Y => ⟨Y.val.val, Y.property, Y.val.property⟩
      invFun := fun Y => ⟨⟨Y.val, Y.property.2⟩, Y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcount := (h41 ι κ r s L c d X.val
    (by simpa only [X.property] using hc) (by simpa only [X.property] using hd)).2.2.1
  calc
    _ = Nat.card {Y : Fiber r s L q // (IG r s).Adj X.val Y.val} := by
      simp [neighbors, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card {Y : Cls r s // (IG r s).Adj X.val Y ∧ rowPattern Y.val L = q} :=
      Nat.card_congr e
    _ = n01 L c d X.val.val := by simpa only [X.property, ← hq] using hcount

omit [Fintype κ] in
/-- In the reverse interchange of Case 3, row `w` is added to the `01` rows. -/
theorem n01_reverse_flip (M : Mat ι κ) (L w : ι) (c d : κ)
    (hw : w ≠ L) (hwc : M w c = true) (hwd : M w d = false) :
    n01 L c d (flipOn M {(L, d), (L, c), (w, d), (w, c)}) = n01 L c d M + 1 := by
  have hnot : w ∉ Finset.univ.filter
      (fun a => a ≠ L ∧ M a c = false ∧ M a d = true) := by simp [hwc]
  have hset : Finset.univ.filter (fun a => a ≠ L ∧
      flipOn M {(L, d), (L, c), (w, d), (w, c)} a c = false ∧
      flipOn M {(L, d), (L, c), (w, d), (w, c)} a d = true) =
      insert w (Finset.univ.filter (fun a => a ≠ L ∧ M a c = false ∧ M a d = true)) := by
    ext a
    by_cases haw : a = w
    · subst a
      simp [flipOn, hw, hwc, hwd]
    by_cases haL : a = L
    · subst a
      simp [Ne.symm hw]
    · simp [flipOn, haw, haL]
  unfold n01
  rw [hset, Finset.card_insert_of_notMem hnot]

theorem reverse_neighbor_count (h41 : Lemma41) (c d : κ) (hc : c ∈ p) (hd : d ∉ p)
    (hq : q = insert d (p.erase c)) (Y : Fiber r s L q) :
    (neighbors (fun (Y : Fiber r s L q) (X : Fiber r s L p) =>
      (IG r s).Adj X.val Y.val) Y).card = n10 L c d Y.val.val := by
  have hcd : c ≠ d := fun heq => hd (heq ▸ hc)
  have hdq : d ∈ q := by simp [hq]
  have hcq : c ∉ q := by simp [hq, hcd]
  have heq : neighbors (fun (Y : Fiber r s L q) (X : Fiber r s L p) =>
      (IG r s).Adj X.val Y.val) Y =
      neighbors (fun (Y : Fiber r s L q) (X : Fiber r s L p) =>
        (IG r s).Adj Y.val X.val) Y := by
    ext X
    simp only [mem_neighbors]
    exact (IG r s).adj_comm X.val Y.val
  rw [heq, fiber_neighbor_count h41 d c hdq hcq (reverse_pattern hc hd hq) Y,
    (swap_counts Y.val.val L c d).1]

omit [DecidableEq ι] in
/-- The neighbors in the original fiber are a clique, by Lemma 4.1 with columns reversed. -/
theorem reverse_neighbors_adjacent (h41 : Lemma41) (c d : κ) (hc : c ∈ p) (hd : d ∉ p)
    (hq : q = insert d (p.erase c)) (Y : Fiber r s L q) (X X' : Fiber r s L p)
    (hX : (IG r s).Adj X.val Y.val) (hX' : (IG r s).Adj X'.val Y.val)
    (hne : X ≠ X') : (fiberGraph r s L p).Adj X X' := by
  classical
  have hcd : c ≠ d := fun heq => hd (heq ▸ hc)
  have hdq : d ∈ q := by simp [hq]
  have hcq : c ∉ q := by simp [hq, hcd]
  have hp := reverse_pattern hc hd hq
  exact (h41 ι κ r s L d c Y.val
    (by simpa only [Y.property] using hdq)
    (by simpa only [Y.property] using hcq)).2.2.2 X.val X'.val hX.symm
    (by rw [X.property, Y.property, ← hp]) hX'.symm
    (by rw [X'.property, Y.property, ← hp]) (fun heq => hne (Subtype.ext heq))

/-- The last count in Case 3: for `δ = 1`, an edge has equal forward and reverse degrees. -/
theorem delta_one_count (h41 : Lemma41) (c d : κ) (hc : c ∈ p) (hd : d ∉ p)
    (hq : q = insert d (p.erase c)) (hδ : (s d : ℤ) - s c + 1 = 1)
    (X : Fiber r s L p) (Y : Fiber r s L q) (hXY : (IG r s).Adj X.val Y.val) :
    (neighbors (fun (X : Fiber r s L p) (Y : Fiber r s L q) =>
      (IG r s).Adj X.val Y.val) X).card =
    (neighbors (fun (Y : Fiber r s L q) (X : Fiber r s L p) =>
      (IG r s).Adj X.val Y.val) Y).card := by
  have hcd : c ≠ d := fun heq => hd (heq ▸ hc)
  have hdq : d ∈ q := by simp [hq]
  have hcq : c ∉ q := by simp [hq, hcd]
  have hp := reverse_pattern hc hd hq
  obtain ⟨hbalance, hdescription, _, _⟩ := h41 ι κ r s L d c Y.val
    (by simpa only [Y.property] using hdq) (by simpa only [Y.property] using hcq)
  obtain ⟨w, hw, hwd, hwc, hflip⟩ := (hdescription X.val).mp
    ⟨hXY.symm, by rw [X.property, Y.property, ← hp]⟩
  rw [fiber_neighbor_count h41 c d hc hd hq X, reverse_neighbor_count h41 c d hc hd hq Y,
    hflip, n01_reverse_flip Y.val.val L w c d hw hwc hwd]
  rw [(swap_counts Y.val.val L c d).1, (swap_counts Y.val.val L c d).2] at hbalance
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem rowPattern_swap (M : Mat ι κ) (L : ι) (c d : κ)
    (hM : rowPattern M L = p) (hc : c ∈ p) (hd : d ∉ p) :
    rowPattern (fun i j => M i (Equiv.swap c d j)) L = insert d (p.erase c) := by
  have hmem (j : κ) : M L j = true ↔ j ∈ p := by
    rw [← hM]
    simp [rowPattern]
  ext j
  simp only [rowPattern, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hmem]
  by_cases hjc : j = c
  · subst j
    have hcd : c ≠ d := fun heq => hd (heq ▸ hc)
    simp [hcd, hd]
  by_cases hjd : j = d
  · subst j
    simp [hc]
  · simp [Equiv.swap_apply_of_ne_of_ne hjc hjd, hjc, hjd]

omit [DecidableEq ι] in
/-- Pull a coloring back along the column-swap automorphism, restricted from `F_q` to `F_p`.
This is the coloring form of the fiber isomorphism used in Case 2 of the paper. -/
theorem swap_fiber_bipartite (hCS : Fact22ColSwap) (c d : κ) (hc : c ∈ p) (hd : d ∉ p)
    (hq : q = insert d (p.erase c)) (hs : s c = s d)
    (hb : IsBipartite (fiberGraph r s L p)) : IsBipartite (fiberGraph r s L q) := by
  classical
  obtain ⟨e, he⟩ := hCS ι κ r s c d hs
  obtain ⟨col, hcol⟩ := hb
  have hcd : c ≠ d := fun heq => hd (heq ▸ hc)
  have hdq : d ∈ q := by simp [hq]
  have hcq : c ∉ q := by simp [hq, hcd]
  have hp := reverse_pattern hc hd hq
  let f : Fiber r s L q → Fiber r s L p := fun Y => ⟨e Y.val, by
    rw [he Y.val, Equiv.swap_comm c d]
    exact (rowPattern_swap Y.val.val L d c Y.property hdq hcq).trans hp.symm⟩
  refine ⟨fun Y => col (f Y), ?_⟩
  intro Y Y' hYY'
  apply hcol (f Y) (f Y')
  change (IG r s).Adj (e Y.val) (e Y'.val)
  exact e.map_rel_iff.mpr hYY'

omit [DecidableEq ι] in
/-- (F2) supplies the exchanged columns and an oriented edge between adjacent fibers. -/
theorem adjacent_patterns (hF2 : ObservationF2)
    (p q : {p : Finset κ // Realizable r s L p}) (hpq : (QL r s L).Adj p q) :
    ∃ c d : κ, c ∈ p.val ∧ d ∉ p.val ∧ q.val = insert d (p.val.erase c) ∧
      ∃ X : Fiber r s L p.val, ∃ Y : Fiber r s L q.val, (IG r s).Adj X.val Y.val := by
  classical
  have hne : p.val ≠ q.val := fun h => hpq.ne (Subtype.ext h)
  obtain ⟨_, hedge⟩ := hpq
  have oriented : ∃ X Y : Cls r s,
      rowPattern X.val L = p.val ∧ rowPattern Y.val L = q.val ∧ (IG r s).Adj X Y := by
    rcases hedge with h | h
    · exact h
    · obtain ⟨Y, X, hY, hX, hYX⟩ := h
      exact ⟨X, Y, hX, hY, hYX.symm⟩
  obtain ⟨X, Y, hX, hY, hXY⟩ := oriented
  obtain ⟨c, d, _, _, hc, _, _, hd, hq, _⟩ := hF2 ι κ r s L X Y hXY
    (by simpa only [hX, hY] using hne)
  refine ⟨c, d, ?_, ?_, ?_, ⟨X, hX⟩, ⟨Y, hY⟩, hXY⟩
  · simpa only [hX] using hc
  · simpa only [hX] using hd
  · simpa only [hX, hY] using hq

end Matrices

end Brualdi.InterchangeV5.Step

namespace Brualdi.InterchangeV5

/-- **Lemma 4.6** (step lemma), conditional on the earlier fiber statements and column swapping.
Ryser's theorem is used only to make the source fiber connected in the bipartite case. -/
theorem lemma46_of (hF1 : ObservationF1) (hF2 : ObservationF2) (h41 : Lemma41)
    (h42 : Corollary42) (hCS : Fact22ColSwap) : Lemma46 := by
  classical
  intro ι κ _ _ _ _ r s L p q hpq x
  obtain ⟨c, d, hc, hd, hq, X₀, Y₀, hXY₀⟩ := Step.adjacent_patterns hF2 p q hpq
  let E := fun (X : Fiber r s L p.val) (Y : Fiber r s L q.val) => (IG r s).Adj X.val Y.val
  let δ : ℤ := (s d : ℤ) - s c + 1
  have hcd : c ≠ d := fun heq => hd (heq ▸ hc)
  have hdq : d ∈ q.val := by simp [hq]
  have hcq : c ∉ q.val := by simp [hq, hcd]
  -- Corollary 4.2(a) packages the positive-degree consequence of Lemma 4.1.
  have hf1 (hδ : 1 ≤ δ) (X : Fiber r s L p.val) : ∃ Y, E X Y := by
    have hs : s c ≤ s d := by dsimp [δ] at hδ; omega
    obtain ⟨Y, hXY, hY⟩ := (h42 ι κ r s L p.val c d p.property hc hd).1 hs X.val X.property
    exact ⟨⟨Y, hY.trans hq.symm⟩, hXY⟩
  have hf (X : Fiber r s L p.val) : δ ≤ ((Step.neighbors E X).card : ℤ) := by
    have hbalance := (h41 ι κ r s L c d X.val
      (by simpa only [X.property] using hc) (by simpa only [X.property] using hd)).1
    have hcount := Step.fiber_neighbor_count h41 c d hc hd hq X
    change (Step.neighbors E X).card = _ at hcount
    rw [hcount]
    dsimp [δ]
    omega
  have hr (Y : Fiber r s L q.val) :
      2 - δ ≤ ((Step.neighbors (fun Y X => E X Y) Y).card : ℤ) := by
    have hbalance := (h41 ι κ r s L d c Y.val
      (by simpa only [Y.property] using hdq) (by simpa only [Y.property] using hcq)).1
    rw [(Step.swap_counts Y.val.val L c d).1, (Step.swap_counts Y.val.val L c d).2] at hbalance
    have hcount := Step.reverse_neighbor_count h41 c d hc hd hq Y
    change (Step.neighbors (fun Y X => E X Y) Y).card = _ at hcount
    rw [hcount]
    dsimp [δ]
    omega
  have hclique (Y : Fiber r s L q.val) (X X' : Fiber r s L p.val)
      (hX : E X Y) (hX' : E X' Y) (hne : X ≠ X') : (fiberGraph r s L p.val).Adj X X' :=
    Step.reverse_neighbors_adjacent h41 c d hc hd hq Y X X' hX hX' hne
  have hswap (hδ : δ = 1) (hb : IsBipartite (fiberGraph r s L p.val)) :
      IsBipartite (fiberGraph r s L q.val) := by
    apply Step.swap_fiber_bipartite hCS c d hc hd hq _ hb
    dsimp [δ] at hδ
    omega
  have htransfer (hδ : δ = 1) (X : Fiber r s L p.val) (Y : Fiber r s L q.val)
      (hXY : E X Y) : (Step.neighbors E X).card =
      (Step.neighbors (fun Y X => E X Y) Y).card :=
    Step.delta_one_count h41 c d hc hd hq hδ X Y hXY
  obtain ⟨ha, hb⟩ := Step.step_of_counts (fiberGraph r s L p.val) (fiberGraph r s L q.val)
    E δ (Step.fiber_connected hF1 p.property) ⟨X₀, Y₀, hXY₀⟩ hf1 hf hr hclique hswap htransfer x
  constructor
  · obtain ⟨y, hy, Y, hY⟩ := ha
    exact ⟨y, hy, Y.val, Y.property, hY⟩
  · intro hnb z hz
    obtain ⟨y, hy, Y, hYz, hY⟩ := hb hnb ⟨z, hz⟩
    exact ⟨y, hy, Y.val, Y.property, (fun heq => hYz (Subtype.ext heq)), hY⟩

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.lemma46_of
