/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Row-pattern matroids: Lemma 4.3 and Corollary 4.4

The basis-exchange proof follows a directed cycle supplied by Lemma 2.5.
The quotient isomorphism uses (F2) and Corollary 4.2, and its Hamilton-connectedness
uses Naddef–Pulleyblank after excluding hypercubes by parity coloring.
All numbered results are conditional on the statements proved in other modules.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

namespace Mat

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∈ rowPattern M i ↔ M i j = true := by
  simp [rowPattern]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem not_mem_rowPattern (M : Mat ι κ) (i : ι) (j : κ) :
    j ∉ rowPattern M i ↔ M i j = false := by
  simp [rowPattern]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem cycle_fst_injective {M : Mat ι κ} (C : DirCycle M)
    {a b : (ι ⊕ κ) × (ι ⊕ κ)}
    (ha : a ∈ C.verts.zip (C.verts.rotate 1))
    (hb : b ∈ C.verts.zip (C.verts.rotate 1)) (h : a.1 = b.1) : a = b := by
  have hf : (C.verts.zip (C.verts.rotate 1)).map Prod.fst = C.verts :=
    List.map_fst_zip (by simp)
  exact List.inj_on_of_nodup_map (hf.symm ▸ C.nodup) ha hb h

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem cycle_snd_injective {M : Mat ι κ} (C : DirCycle M)
    {a b : (ι ⊕ κ) × (ι ⊕ κ)}
    (ha : a ∈ C.verts.zip (C.verts.rotate 1))
    (hb : b ∈ C.verts.zip (C.verts.rotate 1)) (h : a.2 = b.2) : a = b := by
  have hs : (C.verts.zip (C.verts.rotate 1)).map Prod.snd = C.verts.rotate 1 :=
    List.map_snd_zip (by simp)
  exact List.inj_on_of_nodup_map (hs.symm ▸ (List.nodup_rotate.mpr C.nodup)) ha hb h

omit [Fintype ι] [Fintype κ] in
/-- The same cell-membership expansion as `Gamma.mem_cells`, copied to keep
this conditional proof independent of the parallel Gamma module. -/
theorem mem_cells {M : Mat ι κ} (C : DirCycle M) (i : ι) (j : κ) :
    (i, j) ∈ C.cells ↔
      (Sum.inl i, Sum.inr j) ∈ C.verts.zip (C.verts.rotate 1) ∨
      (Sum.inr j, Sum.inl i) ∈ C.verts.zip (C.verts.rotate 1) := by
  simp only [DirCycle.cells, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hc⟩
    cases x <;> cases y <;> simp_all [arcCell]
  · rintro (h | h)
    · exact ⟨(Sum.inl i, Sum.inr j), h, rfl⟩
    · exact ⟨(Sum.inr j, Sum.inl i), h, rfl⟩

omit [Fintype ι] [Fintype κ] in
/-- A simple directed cycle containing a `1` in a row contains exactly one
other cell in that row, and its entry is `0`. -/
theorem cycle_row_cells {M : Mat ι κ} (C : DirCycle M) (L : ι) (e : κ)
    (he : M L e = true) (hce : (L, e) ∈ C.cells) :
    ∃ f : κ, M L f = false ∧ (∀ j, (L, j) ∈ C.cells ↔ j = e ∨ j = f) := by
  have hout : (Sum.inl L, Sum.inr e) ∈ C.verts.zip (C.verts.rotate 1) := by
    rcases (mem_cells C L e).mp hce with h | h
    · exact h
    · have hz := C.arcs _ h
      simp [GammaArc, he] at hz
  have hf : (C.verts.zip (C.verts.rotate 1)).map Prod.fst = C.verts :=
    List.map_fst_zip (by simp)
  have hs : (C.verts.zip (C.verts.rotate 1)).map Prod.snd = C.verts.rotate 1 :=
    List.map_snd_zip (by simp)
  have hL : Sum.inl L ∈ C.verts := by
    rw [← hf]
    exact List.mem_map.mpr ⟨_, hout, rfl⟩
  have hrot : Sum.inl L ∈ (C.verts.zip (C.verts.rotate 1)).map Prod.snd := by
    rw [hs]
    simpa using hL
  obtain ⟨⟨v, w⟩, hvw, hw⟩ := List.mem_map.mp hrot
  dsimp at hw
  subst w
  cases v with
  | inl i => exact (C.arcs _ hvw).elim
  | inr f =>
    refine ⟨f, C.arcs _ hvw, fun j => ?_⟩
    rw [mem_cells]
    constructor
    · rintro (hj | hj)
      · have hh := cycle_fst_injective C hj hout rfl
        exact Or.inl (by simpa using congrArg Prod.snd hh)
      · have hh := cycle_snd_injective C hj hvw rfl
        exact Or.inr (by simpa using congrArg Prod.fst hh)
    · rintro (rfl | rfl)
      · exact Or.inl hout
      · exact Or.inr hvw

omit [Fintype ι] in
theorem flip_cycle_rowPattern {M : Mat ι κ} (C : DirCycle M) (L : ι) (e f : κ)
    (he : M L e = true) (hf : M L f = false)
    (hcells : ∀ j, (L, j) ∈ C.cells ↔ j = e ∨ j = f) :
    rowPattern (flipOn M C.cells) L = insert f ((rowPattern M L).erase e) := by
  have hef : e ≠ f := by rintro rfl; simp_all
  ext j
  by_cases hje : j = e
  · subst j
    simp [flipOn, hcells, he, hef]
  by_cases hjf : j = f
  · subst j
    simp [flipOn, hcells, hf]
  simp [flipOn, hcells, hje, hjf]

/-- The exchange step in the printed proof of Lemma 4.3. -/
theorem realizable_exchange (h25 : Lemma25) (r : ι → ℕ) (s : κ → ℕ) (L : ι)
    {p q : Finset κ} {e : κ} (hp : Realizable r s L p) (hq : Realizable r s L q)
    (hep : e ∈ p) (heq : e ∉ q) :
    ∃ f ∈ q, f ∉ p ∧ Realizable r s L (insert f (p.erase e)) := by
  obtain ⟨M, rfl⟩ := hp
  obtain ⟨N, rfl⟩ := hq
  have heM := (mem_rowPattern M.val L e).mp hep
  have heN := (not_mem_rowPattern N.val L e).mp heq
  obtain ⟨hflip, hdecomp⟩ := h25 ι κ r s M.val M.property
  obtain ⟨Cs, _, hcover⟩ := hdecomp N.val N.property
  obtain ⟨C, hC, hce⟩ := (hcover L e).mp (by simp [heM, heN])
  obtain ⟨f, hfM, hcells⟩ := cycle_row_cells C L e heM hce
  have hcf : (L, f) ∈ C.cells := (hcells f).mpr (Or.inr rfl)
  have hfN : N.val L f = true := by
    have hdiff := (hcover L f).mpr ⟨C, hC, hcf⟩
    cases hn : N.val L f <;> simp_all
  refine ⟨f, (mem_rowPattern _ _ _).mpr hfN,
    (not_mem_rowPattern _ _ _).mpr hfM, ⟨flipOn M.val C.cells, hflip C⟩, ?_⟩
  exact flip_cycle_rowPattern C L e f heM hfM hcells

omit [DecidableEq ι] [DecidableEq κ] in
theorem realizable_card {r : ι → ℕ} {s : κ → ℕ} {L : ι} {p : Finset κ}
    (hp : Realizable r s L p) : p.card = r L := by
  obtain ⟨M, rfl⟩ := hp
  exact M.property.1 L

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem sdiff_exchange {p : Finset κ} {c d : κ} (hc : c ∈ p) (hd : d ∉ p) :
    p \ insert d (p.erase c) = {c} := by
  have hcd : c ≠ d := by rintro rfl; exact hd hc
  ext j
  by_cases hj : j = c <;> simp_all

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
/-- Equal-sized patterns with one element removed differ by one exchange. -/
theorem exchange_of_sdiff_one {p q : Finset κ} (hcard : p.card = q.card)
    (hdiff : (p \ q).card = 1) :
    ∃ c d : κ, c ∈ p ∧ d ∉ p ∧ q = insert d (p.erase c) := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((Finset.card_sdiff_comm hcard).symm.trans hdiff)
  have hcp : c ∈ p ∧ c ∉ q := by
    have hh : c ∈ p \ q := by simp [hc]
    exact Finset.mem_sdiff.mp hh
  have hdq : d ∈ q ∧ d ∉ p := by
    have hh : d ∈ q \ p := by simp [hd]
    exact Finset.mem_sdiff.mp hh
  refine ⟨c, d, hcp.1, hdq.2, ?_⟩
  ext j
  have h₁ : (j ∈ p ∧ j ∉ q) ↔ j = c := by
    simpa using Finset.ext_iff.mp hc j
  have h₂ : (j ∈ q ∧ j ∉ p) ↔ j = d := by
    simpa using Finset.ext_iff.mp hd j
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

/-- (F2) and Corollary 4.2(b) characterize quotient adjacency. -/
theorem ql_adj_iff (hF2 : ObservationF2) (h42 : Corollary42)
    (r : ι → ℕ) (s : κ → ℕ) (L : ι)
    (p q : {p : Finset κ // Realizable r s L p}) :
    (QL r s L).Adj p q ↔ (p.val \ q.val).card = 1 := by
  constructor
  · intro hpq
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
    rw [hX] at hc hd
    rw [hX, hY] at hq
    rw [hq, sdiff_exchange hc hd]
    simp
  · intro hpq
    obtain ⟨c, d, hc, hd, heq⟩ := exchange_of_sdiff_one
      ((realizable_card p.property).trans (realizable_card q.property).symm) hpq
    have hq : Realizable r s L (insert d (p.val.erase c)) := heq ▸ q.property
    have h := (h42 ι κ r s L p.val c d p.property hc hd).2 p.property hq
    have eq : (⟨insert d (p.val.erase c), hq⟩ : {p // Realizable r s L p}) = q :=
      Subtype.ext heq.symm
    exact eq ▸ h

/-- Identify vertices by their underlying patterns. -/
def quotientBasisIso (hF2 : ObservationF2) (h42 : Corollary42)
    (r : ι → ℕ) (s : κ → ℕ) (L : ι) (B : BaseFamily κ)
    (hB : ∀ p, B.Base p ↔ Realizable r s L p) : QL r s L ≃g basisGraph B where
  toEquiv :=
    { toFun := fun p => ⟨p.val, (hB p.val).mpr p.property⟩
      invFun := fun p => ⟨p.val, (hB p.val).mp p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := by
    intro p q
    rw [ql_adj_iff hF2 h42]
    change (basisGraph B).Adj ⟨p.val, _⟩ ⟨q.val, _⟩ ↔ _
    rw [basisGraph, SimpleGraph.fromRel_adj]
    have hcard := (realizable_card p.property).trans (realizable_card q.property).symm
    rw [← Finset.card_sdiff_comm hcard, or_self]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      intro heq
      have hv : p.val = q.val := congrArg (fun z : {p // B.Base p} => z.val) heq
      simp [hv] at h

omit [Fintype ι] [DecidableEq ι] in
/-- Changing one bit changes the number of true bits by one. -/
theorem bit_count_step (x y : κ → Bool) (i : κ) (hi : x i ≠ y i)
    (hrest : ∀ j, j ≠ i → x j = y j) :
    (Finset.univ.filter (fun j => x j = true)).card + 1 =
        (Finset.univ.filter (fun j => y j = true)).card ∨
      (Finset.univ.filter (fun j => y j = true)).card + 1 =
        (Finset.univ.filter (fun j => x j = true)).card := by
  let S := Finset.univ.filter (fun j => x j = true)
  let T := Finset.univ.filter (fun j => y j = true)
  change S.card + 1 = T.card ∨ T.card + 1 = S.card
  have herase : S.erase i = T.erase i := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [S, T, hj, hrest j hj]
  cases hx : x i <;> cases hy : y i
  · exact (hi (hx.trans hy.symm)).elim
  · have hxm : i ∉ S := by simp [S, hx]
    have hym : i ∈ T := by simp [T, hy]
    have heq : S = T.erase i := by simpa [Finset.erase_eq_of_notMem hxm] using herase
    exact Or.inl (heq ▸ Finset.card_erase_add_one hym)
  · have hxm : i ∈ S := by simp [S, hx]
    have hym : i ∉ T := by simp [T, hy]
    have heq : S.erase i = T := by simpa [Finset.erase_eq_of_notMem hym] using herase
    exact Or.inr (heq ▸ Finset.card_erase_add_one hxm)
  · exact (hi (hx.trans hy.symm)).elim

/-- The hypercube is properly colored by parity of the number of true bits. -/
theorem hypercube_bipartite (t : ℕ) : IsBipartite (hypercube t) := by
  let col : (Fin t → Bool) → Bool := fun x =>
    decide ((Finset.univ.filter (fun i => x i = true)).card % 2 = 1)
  refine ⟨col, ?_⟩
  intro x y hxy hcol
  have hdiff : (Finset.univ.filter (fun i => x i ≠ y i)).card = 1 := by
    rcases hxy.2 with h | h
    · exact h
    · simpa only [ne_comm] using h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff
  have hbit : x i ≠ y i := by
    have hm : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := by simp [hi]
    exact (Finset.mem_filter.mp hm).2
  have hrest : ∀ j, j ≠ i → x j = y j := by
    intro j hji
    by_contra hne
    have hm : j ∈ Finset.univ.filter (fun j => x j ≠ y j) := by simp [hne]
    rw [hi, Finset.mem_singleton] at hm
    exact hji hm
  have hstep := bit_count_step x y i hbit hrest
  dsimp [col] at hcol
  have hparity : ((Finset.univ.filter (fun i => x i = true)).card % 2 = 1) ↔
      ((Finset.univ.filter (fun i => y i = true)).card % 2 = 1) := by
    constructor
    · intro hx
      by_contra hy
      simp [hx, hy] at hcol
    · intro hy
      by_contra hx
      simp [hx, hy] at hcol
  omega

theorem bipartite_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsBipartite H) : IsBipartite G := by
  obtain ⟨col, hc⟩ := h
  exact ⟨fun v => col (e v), fun u v huv => hc (e u) (e v) (e.map_rel_iff.mpr huv)⟩

theorem hamConnected_of_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : Brualdi.Ledger.IsHamConnected H) : Brualdi.Ledger.IsHamConnected G := by
  intro u v huv
  exact Brualdi.Ledger.hasHamPath_iso e (h (e u) (e v) (fun he => huv (e.injective he)))

end Mat

/-- **Lemma 4.3.** Realizable row patterns form a matroid basis family,
conditional on the directed-cycle statement of Lemma 2.5. -/
theorem lemma43_of (h25 : Lemma25) : Lemma43 := by
  intro ι κ _ _ _ _ r s L hnonempty
  obtain ⟨M⟩ := hnonempty
  refine ⟨{ Base := Realizable r s L
            exists_base := ⟨rowPattern M.val L, M, rfl⟩
            exchange := Mat.realizable_exchange h25 r s L }, ?_⟩
  intro p
  rfl

/-- **Corollary 4.4.** The row quotient is a matroid basis graph and is
Hamilton-connected when nonbipartite, conditional on Lemma 4.3, (F2), and
Corollary 4.2. The sole cited input is Theorem 2.3 (Naddef–Pulleyblank). -/
theorem corollary44_of (h43 : Lemma43) (hF2 : ObservationF2) (h42 : Corollary42) :
    Corollary44 := by
  classical
  intro ι κ _ _ _ _ r s L hnonempty
  obtain ⟨B, hB⟩ := h43 ι κ r s L hnonempty
  let e := Mat.quotientBasisIso hF2 h42 r s L B hB
  refine ⟨⟨B, ⟨e⟩⟩, fun hnb => ?_⟩
  rcases naddef_pulleyblank κ B with ⟨t, ⟨f⟩⟩ | hhc
  · exact (hnb (Mat.bipartite_of_iso (e.trans f) (Mat.hypercube_bipartite t))).elim
  · exact Mat.hamConnected_of_iso e hhc

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.lemma43_of
#print axioms Brualdi.InterchangeV5.corollary44_of
