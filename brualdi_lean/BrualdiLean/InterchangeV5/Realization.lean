/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Supplement
import BrualdiLean.InterchangeV5.ClassIsos
import BrualdiLean.InterchangeV5.Assembly

/-!
# Split realization graphs: Corollary 1.3 and Section 7

The correspondence records the edges between the clique and the independent set.
Its converse constructs the split graph associated with a matrix. Corollary 1.3
is conditional on Theorem 1.1. The counting argument uses ordered internal
edge counts, equal to the paper's `2e_H(U)`, and additive natural-number
identities in place of subtracting degree sums. This avoids truncated subtraction.

The existing `Assembly.mh_iso` transports maximal Hamiltonicity, and
`Iso.reindexIso` identifies the row and column subtypes in the converse.
No cited theorem is used; Theorem 1.1 remains an explicit hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Brualdi.InterchangeV5.Real

open Classical
open scoped BigOperators
open Brualdi.Ledger

variable {V : Type} [Fintype V] [DecidableEq V]

def count (H : SimpleGraph V) (A : Finset V) (v : V) : ℕ :=
  (A.filter (H.Adj v)).card

lemma count_split (H : SimpleGraph V) (K : Finset V) (v : V) :
    deg H v = count H K v + count H Kᶜ v := by
  simp only [deg, count, Finset.card_filter]
  exact (Finset.sum_add_sum_compl K (fun w => if H.Adj v w then 1 else 0)).symm

lemma count_cross (H : SimpleGraph V) (A B : Finset V) :
    ∑ v ∈ A, count H B v = ∑ w ∈ B, count H A w := by
  simp only [count, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  rw [H.adj_comm]

lemma count_le (H : SimpleGraph V) (K : Finset V) (v : V) (hv : v ∈ K) :
    count H K v ≤ K.card - 1 := by
  have hs : K.filter (H.Adj v) ⊆ K.erase v := by
    intro w hw
    obtain ⟨hwK, hw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, hwK⟩
  simpa only [count, Finset.card_erase_of_mem hv] using Finset.card_le_card hs

lemma count_clique (H : SimpleGraph V) (K : Finset V)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (v : V) (hv : v ∈ K) :
    count H K v = K.card - 1 := by
  have he : K.filter (H.Adj v) = K.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hw, ha⟩
      exact ⟨ha.ne.symm, hw⟩
    · rintro ⟨hne, hw⟩
      exact ⟨hw, hc v hv w hw hne.symm⟩
  simp [count, he, hv]

lemma count_independent (H : SimpleGraph V) (I : Finset V)
    (hi : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) (v : V) (hv : v ∈ I) :
    count H I v = 0 := by
  simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w hw => hi v hv w hw

lemma sum_degree (H : SimpleGraph V) (A K : Finset V) :
    ∑ v ∈ A, deg H v = (∑ v ∈ A, count H K v) + ∑ v ∈ A, count H Kᶜ v := by
  simp_rw [count_split H K]
  exact Finset.sum_add_distrib

/-- Equality in the edge-end bound forces the same split partition in every realization. -/
lemma fixed_split (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V)
    (hd : ∀ v, deg Sg v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v) (H : Realization d) :
    (∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.val.Adj u v) ∧
    (∀ u ∉ K, ∀ v ∉ K, ¬ H.val.Adj u v) := by
  have hi' : ∀ u ∈ Kᶜ, ∀ v ∈ Kᶜ, ¬ Sg.Adj u v := by simpa using hi
  have hsk : ∑ v ∈ K, deg Sg v =
      K.card * (K.card - 1) + ∑ v ∈ K, count Sg Kᶜ v := by
    rw [sum_degree Sg K K]
    congr 1
    calc
      _ = ∑ _v ∈ K, (K.card - 1) :=
        Finset.sum_congr rfl (fun v hv => count_clique Sg K hc v hv)
      _ = _ := by simp
  have hsi : ∑ v ∈ Kᶜ, deg Sg v = ∑ v ∈ K, count Sg Kᶜ v := by
    rw [sum_degree Sg Kᶜ K, count_cross Sg Kᶜ K]
    have hz : ∑ v ∈ Kᶜ, count Sg Kᶜ v = 0 :=
      Finset.sum_eq_zero (fun v hv => count_independent Sg Kᶜ hi' v hv)
    rw [hz, add_zero]
  have hdk : ∑ v ∈ K, deg H.val v = ∑ v ∈ K, deg Sg v := by
    simp only [H.property, hd]
  have hdi : ∑ v ∈ Kᶜ, deg H.val v = ∑ v ∈ Kᶜ, deg Sg v := by
    simp only [H.property, hd]
  rw [sum_degree H.val K K, hsk] at hdk
  rw [sum_degree H.val Kᶜ K, count_cross H.val Kᶜ K, hsi] at hdi
  have hbound : ∑ v ∈ K, count H.val K v ≤ K.card * (K.card - 1) := by
    calc
      _ ≤ ∑ _v ∈ K, (K.card - 1) :=
        Finset.sum_le_sum (fun v hv => count_le H.val K v hv)
      _ = _ := by simp
  have hmax : ∑ v ∈ K, count H.val K v = K.card * (K.card - 1) := by omega
  have hzero : ∑ v ∈ Kᶜ, count H.val Kᶜ v = 0 := by omega
  have hmax' : ∀ v ∈ K, count H.val K v = K.card - 1 := by
    apply (Finset.sum_eq_sum_iff_of_le (fun v hv => count_le H.val K v hv)).mp
    simpa using hmax
  constructor
  · intro u hu v hv huv
    have hs : K.filter (H.val.Adj u) ⊆ K.erase u := by
      intro w hw
      obtain ⟨hwK, hw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, hwK⟩
    have he := Finset.eq_of_subset_of_card_le hs (by
      simpa only [count, Finset.card_erase_of_mem hu] using (hmax' u hu).ge)
    have hm : v ∈ K.filter (H.val.Adj u) := he.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    exact (Finset.mem_filter.mp hm).2
  · intro u hu v hv ha
    have hz := (Finset.sum_eq_zero_iff.mp hzero) u (Finset.mem_compl.mpr hu)
    have he : Kᶜ.filter (H.val.Adj u) = ∅ := Finset.card_eq_zero.mp hz
    have hm : v ∈ Kᶜ.filter (H.val.Adj u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hv, ha⟩
    simp only [he, Finset.notMem_empty] at hm

def splitGraph (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K}) : SimpleGraph V where
  Adj u v := if hu : u ∈ K then
    if hv : v ∈ K then u ≠ v else M ⟨u, hu⟩ ⟨v, hv⟩ = true
    else if hv : v ∈ K then M ⟨v, hv⟩ ⟨u, hu⟩ = true else False
  symm := ⟨by
    intro u v
    dsimp
    split_ifs <;> simp_all [ne_comm]⟩
  loopless := ⟨by
    intro u
    dsimp
    split_ifs <;> simp_all⟩

lemma split_kk (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K})
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    (splitGraph K M).Adj u v ↔ u ≠ v := by simp [splitGraph, hu, hv]

lemma split_ki (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K})
    (u : {v // v ∈ K}) (v : {v // v ∉ K}) :
    (splitGraph K M).Adj u.val v.val ↔ M u v = true := by
  simp [splitGraph, u.property, v.property]

lemma split_ii (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K})
    {u v : V} (hu : u ∉ K) (hv : v ∉ K) :
    ¬ (splitGraph K M).Adj u v := by simp [splitGraph, hu, hv]

def matrix (K : Finset V) (H : SimpleGraph V) : Mat {v // v ∈ K} {v // v ∉ K} :=
  fun u v => decide (H.Adj u.val v.val)

lemma matrix_row (K : Finset V) (H : SimpleGraph V) (v : {v // v ∈ K}) :
    (rowPattern (matrix K H) v).card = count H Kᶜ v.val := by
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr w.property, by
      simpa [rowPattern, matrix] using hw⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro w hw
    obtain ⟨hwK, ha⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, Finset.mem_compl.mp hwK⟩, by simpa [rowPattern, matrix] using ha, rfl⟩

lemma matrix_col (K : Finset V) (H : SimpleGraph V) (v : {v // v ∉ K}) :
    (colPattern (matrix K H) v).card = count H K v.val := by
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨w.property, by
      simpa [colPattern, matrix, H.adj_comm] using hw⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro w hw
    obtain ⟨hwK, ha⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwK⟩, by simpa [colPattern, matrix, H.adj_comm] using ha, rfl⟩

lemma matrix_split (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K}) :
    matrix K (splitGraph K M) = M := by
  funext u v
  simp [matrix, split_ki]

lemma split_matrix (K : Finset V) (H : SimpleGraph V)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ H.Adj u v) : splitGraph K (matrix K H) = H := by
  ext u v
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · simp only [split_kk K _ hu hv]
    exact ⟨hc u hu v hv, fun h => h.ne⟩
  · simp [splitGraph, hu, hv, matrix]
  · simp [splitGraph, hu, hv, matrix, H.adj_comm]
  · simp [splitGraph, hu, hv, hi u hu v hv]

lemma matrix_margins (d : V → ℕ) (K : Finset V) (H : SimpleGraph V)
    (hd : ∀ v, deg H v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ H.Adj u v) :
    HasMargins (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
      (fun v : {v // v ∉ K} => d v.val) (matrix K H) := by
  constructor
  · intro v
    rw [matrix_row]
    have hh := count_split H K v.val
    rw [hd, count_clique H K hc v.val v.property] at hh
    have hp := Finset.card_pos.mpr ⟨v.val, v.property⟩
    dsimp
    omega
  · intro v
    rw [matrix_col]
    have hh := count_split H K v.val
    have hz : count H Kᶜ v.val = 0 := count_independent H Kᶜ
      (by simpa only [Finset.mem_compl] using hi) v.val (Finset.mem_compl.mpr v.property)
    rw [hd] at hh
    dsimp
    omega

lemma degree_split_row (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K})
    (v : {v // v ∈ K}) :
    deg (splitGraph K M) v.val = K.card - 1 + (rowPattern M v).card := by
  rw [count_split _ K, count_clique _ K (fun u hu w hw huw =>
    (split_kk K M hu hw).mpr huw) v.val v.property]
  rw [← matrix_row, matrix_split]

lemma degree_split_col (K : Finset V) (M : Mat {v // v ∈ K} {v // v ∉ K})
    (v : {v // v ∉ K}) :
    deg (splitGraph K M) v.val = (colPattern M v).card := by
  rw [count_split _ K]
  have hz : count (splitGraph K M) Kᶜ v.val = 0 :=
    count_independent _ Kᶜ (fun u hu w hw =>
      split_ii K M (Finset.mem_compl.mp hu) (Finset.mem_compl.mp hw))
      v.val (Finset.mem_compl.mpr v.property)
  rw [hz, add_zero, ← matrix_col, matrix_split]

def encode (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V)
    (hd : ∀ v, deg Sg v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v) (H : Realization d) :
    Cls (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
      (fun v : {v // v ∉ K} => d v.val) :=
  ⟨matrix K H.val, matrix_margins d K H.val H.property
    (fixed_split d Sg K hd hc hi H).1 (fixed_split d Sg K hd hc hi H).2⟩

def decode (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V)
    (hd : ∀ v, deg Sg v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v)
    (M : Cls (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
      (fun v : {v // v ∉ K} => d v.val)) : Realization d :=
  ⟨splitGraph K M.val, by
    intro v
    by_cases hv : v ∈ K
    · rw [degree_split_row K M.val ⟨v, hv⟩, M.property.1]
      have hh := count_split Sg K v
      rw [hd, count_clique Sg K hc v hv] at hh
      have hp := Finset.card_pos.mpr ⟨v, hv⟩
      dsimp
      omega
    · exact (degree_split_col K M.val ⟨v, hv⟩).trans (M.property.2 ⟨v, hv⟩)⟩

def matrixEquiv (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V)
    (hd : ∀ v, deg Sg v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v) :
    Realization d ≃ Cls (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
      (fun v : {v // v ∉ K} => d v.val) where
  toFun := encode d Sg K hd hc hi
  invFun := decode d Sg K hd hc
  left_inv H := Subtype.ext (split_matrix K H.val
    (fixed_split d Sg K hd hc hi H).1 (fixed_split d Sg K hd hc hi H).2)
  right_inv M := Subtype.ext (matrix_split K M.val)

lemma cross_ne (K : Finset V) (u : {v // v ∈ K}) (v : {v // v ∉ K}) :
    u.val ≠ v.val := by
  intro he
  exact v.property (he ▸ u.property)

lemma cross_pair (K : Finset V) (u a : {v // v ∈ K}) (v b : {v // v ∉ K}) :
    s(u.val, v.val) = s(a.val, b.val) ↔ u = a ∧ v = b := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨hu, hv⟩ | ⟨hu, _⟩)
    · exact ⟨Subtype.ext hu, Subtype.ext hv⟩
    · exact (cross_ne K u b hu).elim
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

lemma internal_pair_ne (K : Finset V) (a : {v // v ∈ K}) (b : {v // v ∉ K})
    (x y : V) (hxy : (x ∈ K ↔ y ∈ K)) : s(x, y) ≠ s(a.val, b.val) := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact b.property (hxy.mp a.property)
  · exact b.property (hxy.mpr a.property)

lemma rectangle_update {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M N : Mat ι κ) (i i' : ι) (j j' : κ)
    (hi : i ≠ i') (hj : j ≠ j')
    (h1 : M i j = true) (h2 : M i' j' = true)
    (h3 : M i j' = false) (h4 : M i' j = false)
    (h5 : N i j = false) (h6 : N i' j' = false)
    (h7 : N i j' = true) (h8 : N i' j = true)
    (ho : ∀ a b, ¬ ((a = i ∨ a = i') ∧ (b = j ∨ b = j')) → N a b = M a b)
    (u : ι) (v : κ) :
    N u v = true ↔
      ((M u v = true ∧ ¬ (u = i ∧ v = j) ∧ ¬ (u = i' ∧ v = j')) ∨
        (u = i ∧ v = j') ∨ (u = i' ∧ v = j)) := by
  have hout := ho u v
  by_cases hui : u = i <;> by_cases hui' : u = i' <;>
    by_cases hvj : v = j <;> by_cases hvj' : v = j' <;> simp_all

lemma split_switch (K : Finset V) {M N : Mat {v // v ∈ K} {v // v ∉ K}}
    (h : Interchange M N) : TwoSwitch (splitGraph K M) (splitGraph K N) := by
  obtain ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, ho⟩ := h
  have hf := rectangle_update M N i i' j j' hi hj h1 h2 h3 h4 h5 h6 h7 h8 ho
  refine ⟨i.val, j.val, j'.val, i'.val, cross_ne K i j', (cross_ne K i' j).symm,
    (split_ki K M i j).mpr h1, ((split_ki K M i' j').mpr h2).symm, ?_, ?_, ?_⟩
  · simpa only [split_ki, h3] using Bool.false_ne_true
  · rw [SimpleGraph.adj_comm, split_ki, h4]
    exact Bool.false_ne_true
  · have hxy (u : {v // v ∈ K}) (v : {v // v ∉ K}) :
        (splitGraph K N).Adj u.val v.val ↔
          (((splitGraph K M).Adj u.val v.val ∧ s(u.val, v.val) ≠ s(i.val, j.val) ∧
            s(u.val, v.val) ≠ s(j'.val, i'.val)) ∨
            s(u.val, v.val) = s(i.val, j'.val) ∨ s(u.val, v.val) = s(j.val, i'.val)) := by
      rw [split_ki, split_ki, Sym2.eq_swap (a := j'.val) (b := i'.val),
        Sym2.eq_swap (a := j.val) (b := i'.val)]
      simpa only [ne_eq, cross_pair] using hf u v
    intro x y
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · have hn (a : {v // v ∈ K}) (b : {v // v ∉ K}) :=
        internal_pair_ne K a b x y (by simp [hx, hy])
      simp only [split_kk K _ hx hy, Sym2.eq_swap (a := j'.val) (b := i'.val),
        Sym2.eq_swap (a := j.val) (b := i'.val)]
      simp only [ne_eq, hn, not_false_eq_true, and_true, or_false]
    · exact hxy ⟨x, hx⟩ ⟨y, hy⟩
    · rw [SimpleGraph.adj_comm (G := splitGraph K N),
        SimpleGraph.adj_comm (G := splitGraph K M), Sym2.eq_swap (a := x) (b := y)]
      exact hxy ⟨y, hy⟩ ⟨x, hx⟩
    · have hn (a : {v // v ∈ K}) (b : {v // v ∉ K}) :=
        internal_pair_ne K a b x y (by simp [hx, hy])
      simp only [Sym2.eq_swap (a := j'.val) (b := i'.val),
        Sym2.eq_swap (a := j.val) (b := i'.val)]
      simp only [split_ii K N hx hy, split_ii K M hx hy, hn,
        false_and, or_self]

lemma switch_rectangle (K : Finset V) (H H' : SimpleGraph V)
    (i i' : {v // v ∈ K}) (j j' : {v // v ∉ K}) (hi : i ≠ i') (hj : j ≠ j')
    (h1 : H.Adj i.val j.val) (h2 : H.Adj i'.val j'.val)
    (h3 : ¬ H.Adj i.val j'.val) (h4 : ¬ H.Adj i'.val j.val)
    (he : ∀ x y, H'.Adj x y ↔
      ((H.Adj x y ∧ s(x, y) ≠ s(i.val, j.val) ∧ s(x, y) ≠ s(j'.val, i'.val)) ∨
        s(x, y) = s(i.val, j'.val) ∨ s(x, y) = s(j.val, i'.val))) :
    Interchange (matrix K H) (matrix K H') := by
  have hf (u : {v // v ∈ K}) (v : {v // v ∉ K}) :
      matrix K H' u v = true ↔
        ((matrix K H u v = true ∧ ¬ (u = i ∧ v = j) ∧ ¬ (u = i' ∧ v = j')) ∨
          (u = i ∧ v = j') ∨ (u = i' ∧ v = j)) := by
    simp only [matrix, decide_eq_true_eq]
    rw [he, Sym2.eq_swap (a := j'.val) (b := i'.val),
      Sym2.eq_swap (a := j.val) (b := i'.val)]
    simp only [ne_eq, cross_pair]
  refine ⟨i, i', j, j', hi, hj, by simp [matrix, h1], by simp [matrix, h2],
    by simp [matrix, h3], by simp [matrix, h4], ?_, ?_, ?_, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    simp [hf, hi, hj]
  · apply Bool.eq_false_iff.mpr
    simp [hf, hi.symm, hj.symm]
  · apply (hf i j').mpr
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · apply (hf i' j).mpr
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · intro u v huv
    apply Bool.eq_iff_iff.mpr
    rw [hf]
    have hn1 : ¬ (u = i ∧ v = j) := by tauto
    have hn2 : ¬ (u = i' ∧ v = j') := by tauto
    have hn3 : ¬ (u = i ∧ v = j') := by tauto
    have hn4 : ¬ (u = i' ∧ v = j) := by tauto
    simp only [hn1, hn2, hn3, hn4, not_false_eq_true, and_true, or_false]

lemma changed_cross (K : Finset V) (H H' : SimpleGraph V)
    (hc' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H'.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ H.Adj u v)
    {u v : V} (ha : H.Adj u v) (hn : ¬ H'.Adj u v) :
    (u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K) := by
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · exact (hn (hc' u hu v hv ha.ne)).elim
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩
  · exact (hi u hu v hv ha).elim

lemma switch_matrix (K : Finset V) (H H' : SimpleGraph V)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ H.Adj u v)
    (hc' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H'.Adj u v)
    (hi' : ∀ u ∉ K, ∀ v ∉ K, ¬ H'.Adj u v)
    (h : TwoSwitch H H') : Interchange (matrix K H) (matrix K H') := by
  obtain ⟨a, b, c, e, hac, hbe, hab, hce, hnac, hnbe, he⟩ := h
  have hab' := hab.ne
  have hce' := hce.ne
  have hae : a ≠ e := by
    rintro rfl
    exact hnbe hab.symm
  have hbc : b ≠ c := by
    rintro rfl
    exact hnac hab
  have hnab : ¬ H'.Adj a b := by
    rw [he]
    simp [hab', hac, hbe, hae, hbc, Ne.symm]
  have hnce : ¬ H'.Adj c e := by
    rw [he]
    simp [hac, hbe, hce', hae, hbc, Ne.symm]
  have h'ac : H'.Adj a c := (he a c).mpr (Or.inr (Or.inl rfl))
  have hx1 := changed_cross K H H' hc' hi hab hnab
  have hx2 := changed_cross K H H' hc' hi hce hnce
  have hx3 := changed_cross K H' H hc hi' h'ac hnac
  rcases hx1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hcK : c ∉ K := by tauto
    have heK : e ∈ K := by tauto
    exact switch_rectangle K H H' ⟨a, ha⟩ ⟨e, heK⟩ ⟨b, hb⟩ ⟨c, hcK⟩
      (fun hh => hae (congrArg Subtype.val hh))
      (fun hh => hbc (congrArg Subtype.val hh)) hab hce.symm hnac
      (fun hh => hnbe hh.symm) he
  · have hcK : c ∈ K := by tauto
    have heK : e ∉ K := by tauto
    apply switch_rectangle K H H' ⟨b, hb⟩ ⟨c, hcK⟩ ⟨a, ha⟩ ⟨e, heK⟩
      (fun hh => hbc (congrArg Subtype.val hh))
      (fun hh => hae (congrArg Subtype.val hh)) hab.symm hce hnbe
      (fun hh => hnac hh.symm)
    intro x y
    rw [he, Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := e) (b := c)]
    tauto

lemma graph_adj_matrix (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V)
    (hd : ∀ v, deg Sg v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v) (H H' : Realization d) :
    (RealizationGraph d).Adj H H' ↔ Interchange (matrix K H.val) (matrix K H'.val) := by
  obtain ⟨hcH, hiH⟩ := fixed_split d Sg K hd hc hi H
  obtain ⟨hcH', hiH'⟩ := fixed_split d Sg K hd hc hi H'
  constructor
  · rintro ⟨_, h | h⟩
    · exact switch_matrix K H.val H'.val hcH hiH hcH' hiH' h
    · exact Iso.interchange_symm (switch_matrix K H'.val H.val hcH' hiH' hcH hiH h)
  · intro h
    refine ⟨fun he => Iso.interchange_ne h (by rw [he]), Or.inl ?_⟩
    have hs := split_switch K h
    rwa [split_matrix K H.val hcH hiH, split_matrix K H'.val hcH' hiH'] at hs

def graphIso (d : V → ℕ) (Sg : SimpleGraph V) (K : Finset V)
    (hd : ∀ v, deg Sg v = d v)
    (hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v)
    (hi : ∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v) :
    RealizationGraph d ≃g IG (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
      (fun v : {v // v ∉ K} => d v.val) where
  toEquiv := matrixEquiv d Sg K hd hc hi
  map_rel_iff' := by
    intro H H'
    rw [Iso.ig_adj_iff, graph_adj_matrix d Sg K hd hc hi]
    rfl

section SumIndices

variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rows : Finset (ι ⊕ κ) := Finset.univ.filter (fun v => v.isLeft = true)

@[simp] lemma inl_rows (i : ι) : Sum.inl i ∈ rows ι κ := by simp [rows]

@[simp] lemma inr_not_rows (j : κ) : Sum.inr j ∉ rows ι κ := by simp [rows]

def rowIndex : ι ≃ {v // v ∈ rows ι κ} :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i, inl_rows ι κ i⟩) (by
    constructor
    · intro i i' he
      exact Sum.inl.inj (congrArg Subtype.val he)
    · rintro ⟨i | j, h⟩
      · exact ⟨i, rfl⟩
      · exact (inr_not_rows ι κ j h).elim)

def colIndex : κ ≃ {v // v ∉ rows ι κ} :=
  Equiv.ofBijective (fun j => ⟨Sum.inr j, inr_not_rows ι κ j⟩) (by
    constructor
    · intro j j' he
      exact Sum.inr.inj (congrArg Subtype.val he)
    · rintro ⟨i | j, h⟩
      · exact (h (inl_rows ι κ i)).elim
      · exact ⟨j, rfl⟩)

@[simp] lemma rowIndex_val (i : ι) : (rowIndex ι κ i).val = Sum.inl i := rfl

@[simp] lemma colIndex_val (j : κ) : (colIndex ι κ j).val = Sum.inr j := rfl

lemma card_rows : (rows ι κ).card = Fintype.card ι := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (rowIndex ι κ)).symm

end SumIndices

end Brualdi.InterchangeV5.Real

namespace Brualdi.InterchangeV5

/-- Section 7: the split realization graph is the interchange graph of its cross-edge matrices. -/
theorem correspondence : Correspondence := by
  classical
  intro V _ _ d Sg K hd hc hi
  refine ⟨Real.graphIso d Sg K hd hc hi, ?_⟩
  intro H v w
  change decide (H.val.Adj v.val w.val) = true ↔ H.val.Adj v.val w.val
  simp only [decide_eq_true_eq]

/-- Corollary 1.3, conditional on the paper's Theorem 1.1. -/
theorem corollary13_of (h11 : Theorem11) : Corollary13 := by
  intro V _ _ d hs
  classical
  obtain ⟨Sg, K, hd, hc, hi⟩ := hs
  obtain ⟨e, _⟩ := correspondence V d Sg K hd hc hi
  exact Assembly.mh_iso e (h11 _ _ _ _ ⟨e ⟨Sg, hd⟩⟩)

/-- Section 7, converse: a nonempty matrix class is the realization graph of a split sequence. -/
theorem correspondenceConverse : CorrespondenceConverse := by
  intro ι κ _ _ _ _ r s hne
  classical
  obtain ⟨M⟩ := hne
  let K := Real.rows ι κ
  let er := Real.rowIndex ι κ
  let ec := Real.colIndex ι κ
  let P := Iso.reindexEquiv er.symm ec.symm r s M
  let Sg := Real.splitGraph K P.val
  let d : ι ⊕ κ → ℕ := Sum.elim (fun i => r i + Fintype.card ι - 1) s
  change IsSplitSequence d ∧ Nonempty (IG r s ≃g RealizationGraph d)
  have hK : K.card = Fintype.card ι := Real.card_rows ι κ
  have hd : ∀ v, deg Sg v = d v := by
    rintro (i | j)
    · have hh := Real.degree_split_row K P.val (er i)
      rw [P.property.1] at hh
      simp only [Equiv.symm_apply_apply, hK] at hh
      change deg Sg (Sum.inl i) = Fintype.card ι - 1 + r i at hh
      have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      dsimp [d]
      omega
    · have hh := Real.degree_split_col K P.val (ec j)
      rw [P.property.2] at hh
      simp only [Equiv.symm_apply_apply] at hh
      exact hh
  have hc : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Sg.Adj u v :=
    fun u hu v hv huv => (Real.split_kk K P.val hu hv).mpr huv
  have hi : ∀ u ∉ K, ∀ v ∉ K, ¬ Sg.Adj u v :=
    fun u hu v hv => Real.split_ii K P.val hu hv
  refine ⟨⟨Sg, K, hd, hc, hi⟩, ?_⟩
  obtain ⟨e, _⟩ := correspondence (ι ⊕ κ) d Sg K hd hc hi
  have hr : (fun i => d (er i).val + 1 - K.card) = r := by
    funext i
    have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    change r i + Fintype.card ι - 1 + 1 - K.card = r i
    rw [hK]
    omega
  have hs : (fun j => d (ec j).val) = s := rfl
  have f := Iso.reindexIso er ec
    (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
    (fun v : {v // v ∉ K} => d v.val)
  change IG (fun v : {v // v ∈ K} => d v.val + 1 - K.card)
    (fun v : {v // v ∉ K} => d v.val) ≃g
      IG (fun i => d (er i).val + 1 - K.card) (fun j => d (ec j).val) at f
  rw [hr, hs] at f
  exact ⟨f.symm.trans e.symm⟩

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.correspondence
#print axioms Brualdi.InterchangeV5.corollary13_of
#print axioms Brualdi.InterchangeV5.correspondenceConverse
