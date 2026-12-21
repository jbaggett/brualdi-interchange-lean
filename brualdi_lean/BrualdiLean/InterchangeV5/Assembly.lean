/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Conditional assembly of the v5 manuscript

Theorem 1.1 (including its `Basic.lean` formulation), Corollary 1.2,
Corollary 2.8 and Corollary 3.4, conditional on the numbered intermediate results.
The hypotheses are the unchanged propositions in `Statements.lean`.

The product proofs follow Section 2.1, Corollaries 2.8 and 3.4, and Section 7. For the cardinality
comparisons in Section 7, inclusions of layers (one of them not surjective)
replace the manuscript's product-cardinality and division argument. Finite
products are split with `Fin.insertNthEquiv`; their coloring is recursive XOR.
Only Corollary 2.8 uses a cited axiom, namely Theorem 2.2 (`brualdi_6_3_4`).
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5.Assembly

open Brualdi.Ledger

variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

lemma hamPath_iso (e : G ≃g H) {u v : V}
    (h : HasHamPath H (e u) (e v)) : HasHamPath G u v := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(p.map e.symm.toHom).copy (by simp) (by simp), ?_⟩
  intro x
  simpa only [SimpleGraph.Walk.support_copy] using
    (hp.map e.symm.toHom e.symm.bijective) x

lemma hamConnected_iso (e : G ≃g H) (h : IsHamConnected H) : IsHamConnected G :=
  fun u v huv => hamPath_iso e (h (e u) (e v) (fun he => huv (e.injective he)))

omit [DecidableEq V] [DecidableEq W] in
lemma bipartite_iso (e : G ≃g H) (h : IsBipartite H) : IsBipartite G := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun x => c (e x), fun u v huv => hc _ _ (e.toHom.map_adj huv)⟩

lemma mh_iso (e : G ≃g H) (h : IsMH H) : IsMH G := by
  rcases h with h | ⟨c, hc, hs, hl⟩
  · exact Or.inl (hamConnected_iso e h)
  · exact Or.inr ⟨fun x => c (e x), fun u v huv => hc _ _ (e.toHom.map_adj huv),
      hs.comp e.surjective, fun u v huv => hamPath_iso e (hl _ _ huv)⟩

lemma hl_iso (e : G ≃g H) (h : IsHL H) : IsHL G := by
  obtain ⟨hconn, c, hc, hl⟩ := h
  exact ⟨hconn.map e.symm.toHom e.symm.surjective,
    fun x => c (e x), fun u v huv => hc _ _ (e.toHom.map_adj huv),
    fun u v huv => hamPath_iso e (hl _ _ huv)⟩

lemma hamiltonPath_iso (e : G ≃g H) (h : HasHamiltonPath H) : HasHamiltonPath G := by
  obtain ⟨u, v, hp⟩ := h
  refine ⟨e.symm u, e.symm v, hamPath_iso e ?_⟩
  simpa using hp

lemma mh_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : IsMH G :=
  Or.inl (fun u v huv => (huv (Subsingleton.elim u v)).elim)

omit [DecidableEq V] in
lemma card_three_of_not_bipartite [Fintype V] (h : ¬ IsBipartite G) :
    3 ≤ Fintype.card V := by
  by_contra hn
  have hcard : Fintype.card V ≤ 2 := by omega
  let e := Fintype.equivFin V
  let c : V → Bool := fun x => decide ((e x).val = 0)
  have hi : Function.Injective c := by
    intro x y hxy
    apply e.injective
    apply Fin.ext
    have hx := (e x).isLt
    have hy := (e y).isLt
    have he : ((e x).val = 0) ↔ ((e y).val = 0) := by
      simpa only [c, decide_eq_decide] using hxy
    omega
  exact h ⟨c, fun x y hxy hc => hxy.ne (hi hc)⟩

lemma mh_of_hl [Fintype V] (h : IsHL G) (hcard : 2 ≤ Fintype.card V) : IsMH G := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨hc, c, hp, hl⟩ := h
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨y, hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
  have hne := hp x y hxy
  refine Or.inr ⟨c, hp, ?_, hl⟩
  intro b
  by_cases hx : c x = b
  · exact ⟨x, hx⟩
  · refine ⟨y, ?_⟩
    cases hx' : c x <;> cases hy : c y <;> cases b <;> simp_all

lemma hamiltonPath_of_mh [Nonempty V] (h : IsMH G) : HasHamiltonPath G := by
  rcases h with hc | ⟨c, _, hs, hl⟩
  · rcases subsingleton_or_nontrivial V with hsub | hnt
    · letI := hsub
      obtain ⟨x⟩ := ‹Nonempty V›
      exact ⟨x, x, .nil, SimpleGraph.Walk.IsHamiltonian.of_subsingleton⟩
    · letI := hnt
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      exact ⟨x, y, hc x y hxy⟩
  · obtain ⟨x, hx⟩ := hs false
    obtain ⟨y, hy⟩ := hs true
    exact ⟨x, y, hl x y (by simp [hx, hy])⟩

lemma fin_margins {m n : ℕ} (r : Fin m → ℕ) (s : Fin n → ℕ)
    (M : Mat (Fin m) (Fin n)) : Brualdi.HasMargins r s M ↔ HasMargins r s M := by
  simp [Brualdi.HasMargins, Brualdi.rowSum, Brualdi.colSum, HasMargins,
    rowPattern, colPattern, Finset.sum_boole]

/-- The identity on matrices identifies the two margin encodings. -/
def finIso {m n : ℕ} (r : Fin m → ℕ) (s : Fin n → ℕ) :
    Brualdi.flipGraph r s ≃g IG r s where
  toEquiv := Equiv.subtypeEquivRight (fin_margins r s)
  map_rel_iff' := by
    intro x y
    change (_ ≠ _ ∧ _) ↔ (x ≠ y ∧ _)
    rw [(Equiv.subtypeEquivRight (fin_margins r s)).injective.ne_iff]
    rfl

lemma piBox_adj {T : Type} {U : T → Type} (F : ∀ i, SimpleGraph (U i))
    (x y : ∀ i, U i) :
    (piBox F).Adj x y ↔ ∃ i, (F i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · obtain ⟨i, hi, he⟩ := h
      exact ⟨i, hi.symm, fun j hj => (he j hj).symm⟩
  · intro h
    obtain ⟨i, hi, heq⟩ := h
    exact ⟨fun he => hi.ne (congrFun he i), Or.inl ⟨i, hi, heq⟩⟩

/-- Separating any selected coordinate of a finite Cartesian product. -/
def piSplit {n : ℕ} {U : Fin (n + 1) → Type} (F : ∀ i, SimpleGraph (U i))
    (i : Fin (n + 1)) :
    piBox F ≃g (F i □ piBox (fun j => F (i.succAbove j))) where
  toEquiv := (Fin.insertNthEquiv U i).symm
  map_rel_iff' := by
    intro x y
    change ((F i).Adj (x i) (y i) ∧ (fun j => x (i.succAbove j)) =
      (fun j => y (i.succAbove j)) ∨
      (piBox (fun j => F (i.succAbove j))).Adj
        (fun j => x (i.succAbove j)) (fun j => y (i.succAbove j)) ∧ x i = y i) ↔ _
    rw [piBox_adj, piBox_adj]
    constructor
    · rintro (⟨ha, he⟩ | ⟨⟨j, ha, he⟩, hi⟩)
      · refine ⟨i, ha, ?_⟩
        intro k hk
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        exact congrFun he l
      · refine ⟨i.succAbove j, ha, ?_⟩
        intro k hk
        by_cases hki : k = i
        · subst k
          exact hi
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hki
          exact he l (fun hl => hk (congrArg i.succAbove hl))
    · rintro ⟨k, ha, he⟩
      by_cases hki : k = i
      · subst k
        exact Or.inl ⟨ha, funext (fun j => he _ (i.succAbove_ne j))⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        exact Or.inr ⟨⟨j, ha, fun l hl => he _
          (fun heq => hl (Fin.succAbove_right_injective heq))⟩,
          he i (i.ne_succAbove j)⟩

def piCongr {T : Type} {U U' : T → Type}
    {F : ∀ i, SimpleGraph (U i)} {F' : ∀ i, SimpleGraph (U' i)}
    (e : ∀ i, F i ≃g F' i) : piBox F ≃g piBox F' where
  toEquiv := Equiv.piCongrRight (fun i => (e i).toEquiv)
  map_rel_iff' := by
    intro x y
    simp only [piBox_adj, Equiv.piCongrRight_apply, Pi.map_apply, RelIso.coe_fn_toEquiv,
      RelIso.map_rel_iff, EmbeddingLike.apply_eq_iff_eq]

def boxCongr {V' W' : Type} {G' : SimpleGraph V'} {H' : SimpleGraph W'}
    (e : G ≃g G') (f : H ≃g H') : G □ H ≃g G' □ H' where
  toEquiv := e.toEquiv.prodCongr f.toEquiv
  map_rel_iff' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    simp only [SimpleGraph.boxProd_adj, Equiv.prodCongr_apply, Prod.map_apply,
      RelIso.coe_fn_toEquiv, RelIso.map_rel_iff, EmbeddingLike.apply_eq_iff_eq]

noncomputable def singletonIso [Subsingleton V] [Nonempty V]
    [Subsingleton W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) : G ≃g H where
  toEquiv := Equiv.ofBijective (fun _ => Classical.choice ‹Nonempty W›)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ =>
      ⟨Classical.choice ‹Nonempty V›, Subsingleton.elim _ _⟩⟩
  map_rel_iff' := by
    intro x y
    have : x = y := Subsingleton.elim _ _
    subst y
    simp

noncomputable def singletonBox [Subsingleton V] [Nonempty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : G □ H ≃g H where
  toEquiv := Equiv.ofBijective Prod.snd ⟨fun x y he =>
    Prod.ext (Subsingleton.elim _ _) he,
    fun y => ⟨(Classical.choice ‹Nonempty V›, y), rfl⟩⟩
  map_rel_iff' := by
    intro x y
    have he : x.1 = y.1 := Subsingleton.elim _ _
    simp [SimpleGraph.boxProd_adj, he]

omit [DecidableEq V] [DecidableEq W] in
lemma box_bipartite (hG : IsBipartite G) (hH : IsBipartite H) : IsBipartite (G □ H) := by
  obtain ⟨c, hc⟩ := hG
  obtain ⟨d, hd⟩ := hH
  refine ⟨fun x => (c x.1).xor (d x.2), ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ (⟨hxx, hyy⟩ | ⟨hyy, hxx⟩)
  · dsimp at hyy ⊢
    subst y'
    have := hc x x' hxx
    cases hx : c x <;> cases hx' : c x' <;> cases hy : d y <;> simp_all
  · dsimp at hxx ⊢
    subst x'
    have := hd y y' hyy
    cases hx : c x <;> cases hy : d y <;> cases hy' : d y' <;> simp_all

lemma pi_bipartite (n : ℕ) {U : Fin n → Type} (F : ∀ i, SimpleGraph (U i))
    (hb : ∀ i, IsBipartite (F i)) : IsBipartite (piBox F) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => false, ?_⟩
    intro x y hxy
    obtain ⟨i, _⟩ := (piBox_adj F x y).mp hxy
    exact Fin.elim0 i
  | succ n ih =>
    exact bipartite_iso (piSplit F 0)
      (box_bipartite (hb 0) (ih _ (fun j => hb (Fin.succAbove 0 j))))

lemma layer_injective {T : Type} [DecidableEq T] {U : T → Type}
    (b : ∀ i, U i) (i : T) : Function.Injective (fun x => Function.update b i x) := by
  intro x y hxy
  simpa using congrFun hxy i

lemma factor_card_le {T : Type} [Fintype T] [DecidableEq T] {U : T → Type}
    [∀ i, Fintype (U i)] (b : ∀ i, U i) (i : T) :
    Fintype.card (U i) ≤ Fintype.card (∀ i, U i) :=
  Fintype.card_le_of_injective _ (layer_injective b i)

/-- The strict bound is proved by a layer missing a vertex, rather than by dividing
the product of cardinalities as in Section 7. -/
lemma factor_card_lt {T : Type} [Fintype T] [DecidableEq T] {U : T → Type}
    [∀ i, Fintype (U i)] (b : ∀ i, U i) (i k : T) (hik : i ≠ k)
    [Nontrivial (U k)] : Fintype.card (U i) < Fintype.card (∀ i, U i) := by
  obtain ⟨z, hz⟩ := exists_ne (b k)
  apply Fintype.card_lt_of_injective_of_notMem _ (layer_injective b i)
    (b := Function.update b k z)
  rintro ⟨x, hx⟩
  have he := congrFun hx k
  have : b k = z := by simpa [Function.update_of_ne hik.symm] using he
  exact hz this.symm

lemma factor_bipartite {T : Type} [DecidableEq T] {U : T → Type}
    (F : ∀ i, SimpleGraph (U i)) (b : ∀ i, U i) (h : IsBipartite (piBox F))
    (i : T) : IsBipartite (F i) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => c (Function.update b i x), ?_⟩
  intro x y hxy
  apply hc
  apply (piBox_adj _ _ _).mpr
  exact ⟨i, by simpa using hxy, fun j hj => by simp [Function.update_of_ne hj]⟩

lemma pi_hl (h32 : Lemma32) : ∀ (n : ℕ) (U : Fin n → Type)
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (F : ∀ i, SimpleGraph (U i)),
    1 ≤ n → (∀ i, IsHL (F i)) → (∀ i, 2 ≤ Fintype.card (U i)) → IsHL (piBox F) := by
  intro n
  induction n with
  | zero => intro U _ _ F hn; omega
  | succ n ih =>
    intro U _ _ F _ hhl hcard
    cases n with
    | zero =>
      exact hl_iso ((piSplit F 0).trans
        ((SimpleGraph.boxProdComm _ _).trans (singletonBox _ _))) (hhl 0)
    | succ n =>
      let F' := fun j => F (Fin.succAbove 0 j)
      have ht := ih _ F' (by omega) (fun j => hhl _) (fun j => hcard _)
      let b := fun j => Classical.choice (hhl (Fin.succAbove 0 j)).1.nonempty
      have hct : 2 ≤ Fintype.card (∀ j, U (Fin.succAbove 0 j)) :=
        (hcard _).trans (factor_card_le b 0)
      exact hl_iso (piSplit F 0) (h32 _ _ _ _ (hhl 0) ht (hcard 0) hct)

lemma invariant_bipartite_ct (hperm : Fact22Permutation) (hcomp : Fact22Complement)
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (hi : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (hIF : IsInvariantFree r s) (hb : IsBipartite (IG r s)) :
    Nonempty (IG r s ≃g CompleteTranspositionGraph (Fintype.card ι)) := by
  have hni : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hnk : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨heq, hones | hcompl⟩ := (brualdi_6_3_4 ι κ r s hni hnk hIF).2.mp hb
  · have hr : r = fun _ => 1 := funext hones.1
    have hs : s = fun _ => 1 := funext hones.2
    subst r
    subst s
    exact hperm ι κ (Fintype.card ι) rfl heq.symm
  · obtain ⟨e, _⟩ := hcomp ι κ r s hIF.1
    have hr : (fun i => Fintype.card κ - r i) = fun _ => 1 := by
      funext i
      rw [hcompl.1 i]
      omega
    have hs : (fun j => Fintype.card ι - s j) = fun _ => 1 := by
      funext j
      rw [hcompl.2 j, heq]
      omega
    have hp : Nonempty (IG (fun i => Fintype.card κ - r i)
        (fun j => Fintype.card ι - s j) ≃g CompleteTranspositionGraph (Fintype.card ι)) := by
      rw [hr, hs]
      exact hperm ι κ (Fintype.card ι) rfl heq.symm
    obtain ⟨ep⟩ := hp
    exact ⟨e.trans ep⟩

/-- Add the Hamilton-path factors one at a time to a Hamilton-connected factor.
The cardinality lower bound is preserved by the inclusion of a layer. -/
lemma pi_hc_append (h31 : Lemma31) [Fintype W] (hH : IsHamConnected H)
    (hcard : 3 ≤ Fintype.card W) : ∀ (n : ℕ) (U : Fin n → Type)
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (F : ∀ i, SimpleGraph (U i)),
    (∀ i, HasHamiltonPath (F i)) → IsHamConnected (piBox F □ H) := by
  intro n
  induction n with
  | zero =>
    intro U _ _ F _
    exact hamConnected_iso (singletonBox _ _) hH
  | succ n ih =>
    intro U _ _ F hp
    let F' := fun j => F (Fin.succAbove 0 j)
    have htail := ih _ F' (fun j => hp _)
    let b := fun j => Classical.choose (hp (Fin.succAbove 0 j))
    have hle : Fintype.card W ≤ Fintype.card ((∀ j, U (Fin.succAbove 0 j)) × W) :=
      Fintype.card_le_of_injective (fun w => (b, w)) (fun _ _ h => congrArg Prod.snd h)
    apply hamConnected_iso ((boxCongr (piSplit F 0) (RelIso.refl _)).trans
      (SimpleGraph.boxProdAssoc _ _ _))
    exact h31 _ _ _ _ (hp 0) htail (hcard.trans hle)

lemma pi_hc (h31 : Lemma31) {n : ℕ} {U : Fin (n + 1) → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (F : ∀ i, SimpleGraph (U i))
    (k : Fin (n + 1)) (hk : IsHamConnected (F k)) (hcard : 3 ≤ Fintype.card (U k))
    (hp : ∀ i, i ≠ k → HasHamiltonPath (F i)) : IsHamConnected (piBox F) := by
  apply hamConnected_iso ((piSplit F k).trans (SimpleGraph.boxProdComm _ _))
  exact pi_hc_append h31 hk hcard n _ _ (fun j => hp _ (k.succAbove_ne j))

lemma assembly_step (h27 : Proposition27) (h31 : Lemma31) (h34 : Corollary34)
    (h61 : Theorem61) (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (r : ι → ℕ) (s : κ → ℕ)
    (ih : MHBelow (Fintype.card (Cls r s))) (_hn : Nonempty (Cls r s)) : IsMH (IG r s) := by
  classical
  by_cases hsmall : Fintype.card (Cls r s) ≤ 1
  · haveI : Subsingleton (Cls r s) := Fintype.card_le_one_iff_subsingleton.mp hsmall
    exact mh_of_subsingleton _
  have htwo : 2 ≤ Fintype.card (Cls r s) := by omega
  by_cases hb : IsBipartite (IG r s)
  · exact mh_of_hl (h34 ι κ r s hb htwo) htwo
  obtain ⟨t, I, J, ht, _, _, _, R, S, _, ⟨e, _⟩, hIF⟩ := h27 ι κ r s htwo
  let b := fun k => Classical.choice (hIF k).1
  have heq : Fintype.card (Cls r s) = Fintype.card (∀ k, Cls (R k) (S k)) :=
    Fintype.card_congr e.toEquiv
  have hk : ∃ k, ¬ IsBipartite (IG (R k) (S k)) := by
    by_contra! hall
    exact hb (bipartite_iso e (pi_bipartite t _ hall))
  obtain ⟨k, hk⟩ := hk
  have hkcard := card_three_of_not_bipartite hk
  have hkle : Fintype.card (Cls (R k) (S k)) ≤ Fintype.card (Cls r s) :=
    (factor_card_le b k).trans_eq heq.symm
  have ihk : MHBelow (Fintype.card (Cls (R k) (S k))) := by
    intro α β _ _ _ _ r' s' hn' hlt
    exact ih α β r' s' hn' (hlt.trans_le hkle)
  have hhc := h61 (I k) (J k) (R k) (S k) (hIF k) hk ihk
  have hp : ∀ j, j ≠ k → HasHamiltonPath (IG (R j) (S j)) := by
    intro j hj
    haveI : Nontrivial (Cls (R k) (S k)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hjlt : Fintype.card (Cls (R j) (S j)) < Fintype.card (Cls r s) :=
      (factor_card_lt b j k hj).trans_eq heq.symm
    haveI := (hIF j).1
    exact hamiltonPath_of_mh (ih (I j) (J j) (R j) (S j) (hIF j).1 hjlt)
  refine Or.inl (hamConnected_iso e ?_)
  cases t with
  | zero => omega
  | succ n => exact pi_hc h31 _ k hhc hkcard hp

end Brualdi.InterchangeV5.Assembly

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-- Theorem 1.1, by strong induction over all finite row and column index types. -/
theorem theorem11_of (h27 : Proposition27) (h31 : Lemma31) (h34 : Corollary34)
    (h61 : Theorem61) : Theorem11 := by
  have hbelow : ∀ N, MHBelow N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro ι κ _ _ _ _ r s hn hlt
      exact Assembly.assembly_step h27 h31 h34 h61 ι κ r s (ih _ hlt) hn
  intro ι κ _ _ _ _ r s hn
  exact hbelow (Fintype.card (Cls r s) + 1) ι κ r s hn (Nat.lt_succ_self _)

/-- Theorem 1.1 in the finite-index encoding of `Basic.lean`, conditional on Theorem 1.1. -/
theorem theorem11Fin_of (h : Theorem11) : Theorem11Fin := by
  intro m n r s
  classical
  let e := Assembly.finIso r s
  by_cases hn : Nonempty (Cls r s)
  · exact Assembly.mh_iso e (h _ _ r s hn)
  · haveI : IsEmpty (Cls r s) := not_nonempty_iff.mp hn
    exact Or.inl (fun x => isEmptyElim (e x))

/-- Corollary 1.2: close a Hamilton path with its prescribed edge. -/
theorem corollary12_of (h : Theorem11) : Corollary12 := by
  intro ι κ _ _ _ _ r s hcard X Y hXY
  have hm := h ι κ r s ⟨X⟩
  have hp : HasHamPath (IG r s) Y X := by
    rcases hm with hc | ⟨c, hc, _, hl⟩
    · exact hc Y X hXY.ne.symm
    · exact hl Y X (hc Y X hXY.symm)
  obtain ⟨p, hp⟩ := hp
  refine ⟨SimpleGraph.Walk.cons hXY p, ?_, by simp⟩
  refine ⟨SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using hp.isPath
  · simp only [SimpleGraph.Walk.length_cons]
    have := hp.length_eq
    omega
  · intro z
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons]
    exact hp z

/-- Corollary 2.8, from the block decomposition and the permutation/complement identifications. -/
theorem corollary28_of (h27 : Proposition27) (hperm : Fact22Permutation)
    (hcomp : Fact22Complement) : Corollary28 := by
  intro ι κ _ _ _ _ r s hn hb
  classical
  by_cases htwo : 2 ≤ Fintype.card (Cls r s)
  · obtain ⟨t, I, J, ht, _, _, hdim, R, S, _, ⟨e, _⟩, hIF⟩ := h27 ι κ r s htwo
    let b := fun k => Classical.choice (hIF k).1
    have hbp := Assembly.bipartite_iso e.symm hb
    have he : ∀ k, Nonempty (IG (R k) (S k) ≃g CompleteTranspositionGraph (I k).card) := by
      intro k
      have hc := Assembly.invariant_bipartite_ct hperm hcomp
        (I k) (J k) (R k) (S k) (by simpa using (hdim k).1)
        (by simpa using (hdim k).2) (hIF k) (Assembly.factor_bipartite _ b hbp k)
      rw [Fintype.card_coe] at hc
      exact hc
    exact ⟨t, fun k => (I k).card, fun k => (hdim k).1, fun _ => ht,
      ⟨e.trans (Assembly.piCongr (fun k => Classical.choice (he k)))⟩⟩
  · haveI : Nonempty (Cls r s) := hn
    haveI : Subsingleton (Cls r s) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let a : Fin 0 → ℕ := Fin.elim0
    exact ⟨0, a, fun k => Fin.elim0 k, fun h => (htwo h).elim,
      ⟨Assembly.singletonIso _ _⟩⟩

/-- Corollary 3.4, by induction on the nonempty product supplied by Corollary 2.8. -/
theorem corollary34_of (h28 : Corollary28) (h33 : Proposition33)
    (h32 : Lemma32) : Corollary34 := by
  intro ι κ _ _ _ _ r s hb hcard
  classical
  have hn : Nonempty (Cls r s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t, a, ha, ht, ⟨e⟩⟩ := h28 ι κ r s hn hb
  apply Assembly.hl_iso e
  apply Assembly.pi_hl h32 t _ _ (ht hcard) (fun k => h33 (a k) (ha k))
  intro k
  simpa only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_two] using
    Nat.factorial_le (ha k)

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.theorem11_of
#print axioms Brualdi.InterchangeV5.theorem11Fin_of
#print axioms Brualdi.InterchangeV5.corollary12_of
#print axioms Brualdi.InterchangeV5.corollary28_of
#print axioms Brualdi.InterchangeV5.corollary34_of
