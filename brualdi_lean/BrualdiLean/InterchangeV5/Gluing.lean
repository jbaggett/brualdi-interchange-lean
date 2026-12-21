import BrualdiLean.InterchangeV5.Statements

/-!
# Section 6: gluing Hamilton paths of fibers

Theorem 6.1 of the paper, conditional on the named statements from Sections 2, 4,
and 5. The partition-gluing theorem is stated separately from the endpoint construction.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

namespace Gluing

theorem admissible_symm {W : Type} [Fintype W] {F : SimpleGraph W} {x y : W}
    (h : IsAdmissiblePartner F x y) : IsAdmissiblePartner F y x := by
  rcases h with ⟨hc, he⟩ | ⟨hb, hc, hh⟩ | ⟨hb, hn⟩
  · exact Or.inl ⟨hc, he.symm⟩
  · exact Or.inr (Or.inl ⟨hb, hc, fun col hp => (hh col hp).symm⟩)
  · exact Or.inr (Or.inr ⟨hb, hn.symm⟩)

theorem bipartite_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsBipartite H) : IsBipartite G := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun v => c (e v), fun _ _ ha => hc _ _ (e.map_rel_iff.mpr ha)⟩

theorem hamConnected_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : IsHamConnected H) : IsHamConnected G := by
  intro x y hxy
  exact hasHamPath_iso e (h _ _ (fun he => hxy (e.injective he)))

theorem mh_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : IsMH H) : IsMH G := by
  rcases h with h | ⟨c, hc, hs, hh⟩
  · exact Or.inl (hamConnected_iso e h)
  · exact Or.inr ⟨fun v => c (e v), fun _ _ ha => hc _ _ (e.map_rel_iff.mpr ha),
      hs.comp e.surjective, hamLaceable_iso e hh⟩

theorem triangle_not_bipartite {V : Type} {G : SimpleGraph V}
    (ht : HasTriangle G) : ¬ IsBipartite G := by
  rintro ⟨c, hc⟩
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := ht
  have h1 := hc _ _ hxy
  have h2 := hc _ _ hyz
  have h3 := hc _ _ hxz
  cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all

/-- A bridge between vertex-disjoint paths preserves both simplicity and their full supports. -/
theorem join_paths {V : Type} {G : SimpleGraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk w z) (hp : p.IsPath) (hq : q.IsPath)
    (hd : List.Disjoint p.support q.support) (he : G.Adj v w) :
    ∃ t : G.Walk u z, t.IsPath ∧ t.support = p.support ++ q.support := by
  refine ⟨p.append (q.cons he), ?_, ?_⟩
  · apply SimpleGraph.Walk.IsPath.mk'
    simpa only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      List.tail_cons] using List.nodup_append.mpr
        ⟨hp.support_nodup, hq.support_nodup, fun a ha b hb heq => hd ha (heq ▸ hb)⟩
  · simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]

section Partition

variable {V P : Type} [DecidableEq V]
    (G : SimpleGraph V) (f : V → P)

/-- The subgraph induced by one part of a partition. -/
abbrev partGraph (a : P) : SimpleGraph {v : V // f v = a} := G.comap Subtype.val

/-- Include a Hamilton path of a part in the ambient graph. -/
theorem include_part {a : P} {x y : {v : V // f v = a}}
    (h : HasHamPath (partGraph G f a) x y) :
    ∃ p : G.Walk x.val y.val, p.IsPath ∧ ∀ v, v ∈ p.support ↔ f v = a := by
  obtain ⟨p, hp⟩ := h
  let inc : partGraph G f a →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨p.map inc, ?_, ?_⟩
  · apply SimpleGraph.Walk.IsPath.mk'
    simpa only [SimpleGraph.Walk.support_map] using
      hp.isPath.support_nodup.map (show Function.Injective inc from Subtype.val_injective)
  · intro v
    simp only [SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨w, _, rfl⟩
      exact w.property
    · intro hv
      exact ⟨⟨v, hv⟩, hp.mem_support _, rfl⟩

/-- Concatenate the chosen paths over a simple quotient walk. The support is exactly the
union of the visited parts. -/
theorem glue_partition_path {Q : SimpleGraph P} {a b : P} (p : Q.Walk a b)
    (hp : p.IsPath) (x y : ∀ c, {v : V // f v = c})
    (hf : ∀ c, HasHamPath (partGraph G f c) (x c) (y c))
    (he : p.support.IsChain (fun c d => G.Adj (y c).val (x d).val)) :
    ∃ t : G.Walk (x a).val (y b).val,
      t.IsPath ∧ ∀ v, v ∈ t.support ↔ f v ∈ p.support := by
  induction p with
  | @nil a =>
    obtain ⟨t, ht, hs⟩ := include_part G f (hf a)
    exact ⟨t, ht, fun v => by simpa using hs v⟩
  | @cons a c b hac p ih =>
    have hp' : p.IsPath ∧ a ∉ p.support := by simpa using hp
    have he' := List.isChain_cons.mp he
    have hedge : G.Adj (y a).val (x c).val := he'.1 c (by cases p <;> simp)
    obtain ⟨t, ht, hs⟩ := ih hp'.1 he'.2
    obtain ⟨s, hs', hss⟩ := include_part G f (hf a)
    have hd : List.Disjoint s.support t.support := by
      intro v hv hv'
      exact hp'.2 ((hss v).mp hv ▸ (hs v).mp hv')
    obtain ⟨w, hw, hws⟩ := join_paths s t hs' ht hd hedge
    refine ⟨w, hw, fun v => ?_⟩
    simp only [hws, List.mem_append, hss, hs, SimpleGraph.Walk.support_cons,
      List.mem_cons]

/-- **Partition gluing (Section 6).** A Hamilton path of the quotient, Hamilton paths of
all its parts, and edges joining their successive ends give an ambient Hamilton path.
The chain hypothesis asks for edges only between successive parts of the chosen path. -/
theorem glue_partition {Q : SimpleGraph P} {a b : P} (p : Q.Walk a b)
    [DecidableEq P] (hp : p.IsHamiltonian) (x y : ∀ c, {v : V // f v = c})
    (hf : ∀ c, HasHamPath (partGraph G f c) (x c) (y c))
    (he : p.support.IsChain (fun c d => G.Adj (y c).val (x d).val)) :
    HasHamPath G (x a).val (y b).val := by
  obtain ⟨t, ht, hs⟩ := glue_partition_path G f p hp.isPath x y hf he
  exact ⟨t, ht.isHamiltonian_of_mem (fun v => (hs v).mpr (hp.mem_support _))⟩

end Partition

section EndpointConstruction

variable {V P : Type} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : SimpleGraph V) (f : V → P) (Q : SimpleGraph P)

omit [Fintype V] [DecidableEq P] in
/-- Prepend one fiber path and its outgoing bridge to an already constructed tail. -/
theorem prepend_part {a c b : P} (p : Q.Walk c b) (ha : a ∉ p.support)
    {x y : {v : V // f v = a}} {u z : V}
    (hf : HasHamPath (partGraph G f a) x y) (he : G.Adj y.val u)
    (t : G.Walk u z) (ht : t.IsPath) (hs : ∀ v, v ∈ t.support ↔ f v ∈ p.support) :
    ∃ w : G.Walk x.val z, w.IsPath ∧ ∀ v, v ∈ w.support ↔ f v ∈ a :: p.support := by
  obtain ⟨s, hsp, hss⟩ := include_part G f hf
  have hd : List.Disjoint s.support t.support := by
    intro v hv hv'
    exact ha ((hss v).mp hv ▸ (hs v).mp hv')
  obtain ⟨w, hw, hws⟩ := join_paths s t hsp ht hd he
  exact ⟨w, hw, fun v => by simp only [hws, List.mem_append, hss, hs, List.mem_cons]⟩

variable
    (hpath : ∀ a (x y : {v : V // f v = a}),
      IsAdmissiblePartner (partGraph G f a) x y → HasHamPath (partGraph G f a) x y)
    (hstep : ∀ a b, Q.Adj a b → ∀ x : {v : V // f v = a},
      ∃ (y : {v : V // f v = a}) (z : {v : V // f v = b}),
        IsAdmissiblePartner (partGraph G f a) x y ∧ G.Adj y.val z.val)
    (havoid : ∀ a b, Q.Adj a b → ¬ IsBipartite (partGraph G f b) →
      ∀ (x : {v : V // f v = a}) (w : {v : V // f v = b}),
      ∃ (y : {v : V // f v = a}) (z : {v : V // f v = b}),
        IsAdmissiblePartner (partGraph G f a) x y ∧ G.Adj y.val z.val ∧ z.val ≠ w.val)

include hpath hstep havoid

/-- Forward choices ending at a prescribed vertex of a non-bipartite last fiber.
The last bridge uses Lemma 4.6(b) to avoid that prescribed vertex. -/
theorem lift_to_nonbipartite {a b : P} (p : Q.Walk a b) (hp : p.IsPath)
    (hb : ¬ IsBipartite (partGraph G f b))
    (x : {v : V // f v = a}) (y : {v : V // f v = b}) (hne : x.val ≠ y.val) :
    ∃ t : G.Walk x.val y.val, t.IsPath ∧ ∀ v, v ∈ t.support ↔ f v ∈ p.support := by
  induction p with
  | @nil a =>
    have had : IsAdmissiblePartner (partGraph G f a) x y :=
      Or.inr (Or.inr ⟨hb, fun he => hne (congrArg Subtype.val he.symm)⟩)
    obtain ⟨t, ht, hs⟩ := include_part G f (hpath a x y had)
    exact ⟨t, ht, fun v => by simpa using hs v⟩
  | @cons a c b hac p ih =>
    have hp' : p.IsPath ∧ a ∉ p.support := by simpa using hp
    obtain ⟨exit, entry, had, hedge, hne'⟩ :
        ∃ (exit : {v : V // f v = a}) (entry : {v : V // f v = c}),
          IsAdmissiblePartner (partGraph G f a) x exit ∧
            G.Adj exit.val entry.val ∧ entry.val ≠ y.val := by
      by_cases hcb : c = b
      · subst c
        exact havoid a b hac hb x y
      · obtain ⟨exit, entry, had, hedge⟩ := hstep a c hac x
        refine ⟨exit, entry, had, hedge, fun he => hcb ?_⟩
        exact entry.property.symm.trans ((congrArg f he).trans y.property)
    obtain ⟨t, ht, hs⟩ := ih hp'.1 hb entry y hne'
    exact prepend_part G f Q p hp'.2 (hpath a x exit had) hedge t ht hs

/-- The forward pass up to the first non-bipartite fiber, then the backward pass from the
other end. Lean expresses the backward pass by reversing the remaining quotient walk.
This is the printed choice procedure, choosing the first available pivot and using no
explicit integer index for it. -/
theorem lift_with_pivot {a b : P} (p : Q.Walk a b) (hp : p.IsPath)
    (hpivot : ∃ c ∈ p.support, ¬ IsBipartite (partGraph G f c))
    (x : {v : V // f v = a}) (y : {v : V // f v = b}) (hne : x.val ≠ y.val) :
    ∃ t : G.Walk x.val y.val, t.IsPath ∧ ∀ v, v ∈ t.support ↔ f v ∈ p.support := by
  induction p with
  | @nil a =>
    obtain ⟨c, hc, hb⟩ := hpivot
    have hca : c = a := by simpa using hc
    subst c
    exact lift_to_nonbipartite G f Q hpath hstep havoid .nil hp hb x y hne
  | @cons a c b hac p ih =>
    by_cases ha : ¬ IsBipartite (partGraph G f a)
    · obtain ⟨t, ht, hs⟩ := lift_to_nonbipartite G f Q hpath hstep havoid
        (p.cons hac).reverse hp.reverse ha y x hne.symm
      refine ⟨t.reverse, ht.reverse, fun v => ?_⟩
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hs v
    · have hp' : p.IsPath ∧ a ∉ p.support := by simpa using hp
      have hpivot' : ∃ d ∈ p.support, ¬ IsBipartite (partGraph G f d) := by
        obtain ⟨d, hd, hn⟩ := hpivot
        rcases List.mem_cons.mp hd with he | he
        · subst d
          exact (ha hn).elim
        · exact ⟨d, he, hn⟩
      obtain ⟨exit, entry, had, hedge, hne'⟩ :
          ∃ (exit : {v : V // f v = a}) (entry : {v : V // f v = c}),
            IsAdmissiblePartner (partGraph G f a) x exit ∧
              G.Adj exit.val entry.val ∧ entry.val ≠ y.val := by
        by_cases hcb : c = b
        · subst c
          have hnil : p.Nil := hp'.1.nil_iff_eq.mpr rfl
          cases hnil
          obtain ⟨d, hd, hn⟩ := hpivot'
          have hdb : d = b := by simpa using hd
          subst d
          exact havoid a b hac hn x y
        · obtain ⟨exit, entry, had, hedge⟩ := hstep a c hac x
          refine ⟨exit, entry, had, hedge, fun he => hcb ?_⟩
          exact entry.property.symm.trans ((congrArg f he).trans y.property)
      obtain ⟨t, ht, hs⟩ := ih hp'.1 hpivot' entry y hne'
      exact prepend_part G f Q p hp'.2 (hpath a x exit had) hedge t ht hs

end EndpointConstruction

theorem nonbipartite_card {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : ¬ IsBipartite G) : 3 ≤ Fintype.card V := by
  by_contra hn
  have hc : Fintype.card V ≤ Fintype.card Bool := by simp only [Fintype.card_bool]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h ⟨e, fun _ _ ha he => ha.ne (e.injective he)⟩

theorem admissible_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {x y : V}
    (h : IsAdmissiblePartner H (e x) (e y)) : IsAdmissiblePartner G x y := by
  have hc := Fintype.card_congr e.toEquiv
  rcases h with ⟨hn, he⟩ | ⟨hb, hn, hh⟩ | ⟨hb, hn⟩
  · exact Or.inl ⟨hc.trans hn, e.injective he⟩
  · refine Or.inr (Or.inl ⟨bipartite_iso e hb, by omega, ?_⟩)
    intro col hcol
    have hh' := hh (fun w => col (e.symm w))
      (fun _ _ ha => hcol _ _ (e.symm.map_rel_iff.mpr ha))
    simpa using hh'
  · exact Or.inr (Or.inr ⟨fun hg => hb (bipartite_iso e.symm hg),
      fun he => hn (congrArg e he)⟩)

section Rows

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ) (L : ι)

/-- The partition map, with its realizability witness. -/
def patternProjection (M : Cls r s) : {p : Finset κ // Realizable r s L p} :=
  ⟨rowPattern M.val L, M, rfl⟩

/-- The normalized partition fiber and the manuscript's fiber are the same induced graph. -/
def fiberIso (p : {p : Finset κ // Realizable r s L p}) :
    partGraph (IG r s) (patternProjection r s L) p ≃g fiberGraph r s L p.val where
  toFun x := ⟨x.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨x.val, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Each fiber is strictly smaller when two different patterns occur. -/
theorem fiber_card_lt (M N : Cls r s)
    (hne : rowPattern M.val L ≠ rowPattern N.val L) (p : Finset κ) :
    Fintype.card (Fiber r s L p) < Fintype.card (Cls r s) := by
  by_cases hm : rowPattern M.val L = p
  · exact Fintype.card_subtype_lt (x := N) (fun hn => hne (hm.trans hn.symm))
  · exact Fintype.card_subtype_lt (x := M) hm

omit [DecidableEq ι] in
/-- **Fiber gluing in Theorem 6.1.** Given a Hamilton path of `Q_L`, Hamilton paths
from `x p` to `y p` in its fibers, and bridges between successive ends, their concatenation
is a Hamilton path of the interchange graph from `x p₀` to `y p_h`. -/
theorem _root_.Brualdi.InterchangeV5.fiber_path_gluing
    {a b : {p : Finset κ // Realizable r s L p}}
    (p : (QL r s L).Walk a b) (hp : p.IsHamiltonian)
    (x y : ∀ q : {p : Finset κ // Realizable r s L p}, Fiber r s L q.val)
    (hf : ∀ q, HasHamPath (fiberGraph r s L q.val) (x q) (y q))
    (he : p.support.IsChain (fun q q' => (IG r s).Adj (y q).val (x q').val)) :
    HasHamPath (IG r s) (x a).val (y b).val := by
  let x' := fun q => (fiberIso r s L q).symm (x q)
  let y' := fun q => (fiberIso r s L q).symm (y q)
  have hf' : ∀ q, HasHamPath (partGraph (IG r s) (patternProjection r s L) q)
      (x' q) (y' q) := by
    intro q
    apply hasHamPath_iso (fiberIso r s L q)
    simpa [x', y'] using hf q
  exact glue_partition (IG r s) (patternProjection r s L) p hp x' y' hf' he

/-- The row version of the gluing argument of Theorem 6.1. -/
theorem row_argument (hF1 : ObservationF1) (h44 : Corollary44) (h45 : Lemma45)
    (hadm : AdmissiblePath) (h46 : Lemma46)
    (hIF : IsInvariantFree r s) (hn : 3 ≤ Fintype.card κ)
    (hbelow : MHBelow (Fintype.card (Cls r s)))
    (M N : Cls r s) (hdiff : rowPattern M.val L ≠ rowPattern N.val L)
    (X : Cls r s) (hnb : ¬ IsBipartite (fiberGraph r s L (rowPattern X.val L))) :
    HasHamPath (IG r s) M N := by
  classical
  let f := patternProjection r s L
  let Q := QL r s L
  have hmh : ∀ p, IsMH (partGraph (IG r s) f p) := by
    intro p
    obtain ⟨e, _⟩ := hF1 ι κ r s L p.val p.property
    have hlt := fiber_card_lt r s L M N hdiff p.val
    have hcard := Fintype.card_congr e.toEquiv
    obtain ⟨A, hA⟩ := p.property
    have hne : Nonempty (Cls (fun i : {i : ι // i ≠ L} => r i.val)
        (fun j => s j - if j ∈ p.val then 1 else 0)) := ⟨e ⟨A, hA⟩⟩
    exact mh_iso ((fiberIso r s L p).trans e)
      (hbelow _ _ _ _ hne (by omega))
  have hpath : ∀ p (x y : {v : Cls r s // f v = p}),
      IsAdmissiblePartner (partGraph (IG r s) f p) x y →
      HasHamPath (partGraph (IG r s) f p) x y :=
    fun p x y h => hadm _ _ x y (hmh p) h
  have hstep : ∀ p q, Q.Adj p q → ∀ x : {v : Cls r s // f v = p},
      ∃ (y : {v : Cls r s // f v = p}) (z : {v : Cls r s // f v = q}),
        IsAdmissiblePartner (partGraph (IG r s) f p) x y ∧ (IG r s).Adj y.val z.val := by
    intro p q hpq x
    obtain ⟨y, hy, Y, hY, he⟩ := (h46 ι κ r s L p q hpq ((fiberIso r s L p) x)).1
    refine ⟨(fiberIso r s L p).symm y, ⟨Y, Subtype.ext hY⟩, ?_, he⟩
    apply admissible_iso (fiberIso r s L p)
    simpa using hy
  have havoid : ∀ p q, Q.Adj p q → ¬ IsBipartite (partGraph (IG r s) f q) →
      ∀ (x : {v : Cls r s // f v = p}) (w : {v : Cls r s // f v = q}),
      ∃ (y : {v : Cls r s // f v = p}) (z : {v : Cls r s // f v = q}),
        IsAdmissiblePartner (partGraph (IG r s) f p) x y ∧
          (IG r s).Adj y.val z.val ∧ z.val ≠ w.val := by
    intro p q hpq hq x w
    have hq' : ¬ IsBipartite (fiberGraph r s L q.val) :=
      fun hb => hq (bipartite_iso (fiberIso r s L q) hb)
    obtain ⟨y, hy, Y, hY, hne, he⟩ :=
      (h46 ι κ r s L p q hpq ((fiberIso r s L p) x)).2 hq' w.val
        (congrArg Subtype.val w.property)
    refine ⟨(fiberIso r s L p).symm y, ⟨Y, Subtype.ext hY⟩, ?_, he, hne⟩
    apply admissible_iso (fiberIso r s L p)
    simpa using hy
  have hQ : IsHamConnected Q :=
    (h44 ι κ r s L hIF.1).2 (triangle_not_bipartite (h45 ι κ r s L hIF hn))
  have hab : f M ≠ f N := fun he => hdiff (congrArg Subtype.val he)
  obtain ⟨p, hp⟩ := hQ (f M) (f N) hab
  have hpivot : ∃ q ∈ p.support, ¬ IsBipartite (partGraph (IG r s) f q) := by
    refine ⟨f X, hp.mem_support _, fun hb => hnb ?_⟩
    exact bipartite_iso (fiberIso r s L (f X)).symm hb
  obtain ⟨t, ht, hs⟩ := lift_with_pivot (IG r s) f Q hpath hstep havoid p hp.isPath
    hpivot ⟨M, rfl⟩ ⟨N, rfl⟩ (fun he => hab (congrArg f he))
  exact ⟨t, ht.isHamiltonian_of_mem (fun v => (hs v).mpr (hp.mem_support _))⟩

end Rows

section ClassReductions

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℕ) (s : κ → ℕ)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Non-bipartiteness and Proposition 2.7 give the dimension bounds needed in Section 6.
Deviation in this sub-step: any block already has at least two rows and columns, so
the dimension bounds do not require first proving that the block is unique. -/
theorem dimension_bounds (h27 : Proposition27) (hnb : ¬ IsBipartite (IG r s)) :
    2 ≤ Fintype.card ι ∧ 2 ≤ Fintype.card κ := by
  classical
  have hc := nonbipartite_card hnb
  obtain ⟨t, I, J, ht, _, _, hs, _⟩ := h27 ι κ r s (by omega)
  let k : Fin t := ⟨0, by omega⟩
  exact ⟨(hs k).1.trans (Finset.card_le_univ _),
    (hs k).2.trans (Finset.card_le_univ _)⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- A variable Boolean cell takes both values somewhere in the class. -/
theorem variable_values {i : ι} {j : κ} (h : IsVariable r s i j) :
    ∃ M N : Cls r s, M.val i j = true ∧ N.val i j = false := by
  obtain ⟨M, N, hne⟩ := h
  cases hM : M.val i j with
  | false =>
    have hN : N.val i j = true := by cases hN : N.val i j <;> simp_all
    exact ⟨N, M, hN, hM⟩
  | true =>
    have hN : N.val i j = false := by cases hN : N.val i j <;> simp_all
    exact ⟨M, N, hM, hN⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- All column sums are strictly between zero and the number of rows. -/
theorem column_bounds (hIF : IsInvariantFree r s) (i : ι) (j : κ) :
    0 < s j ∧ s j < Fintype.card ι := by
  obtain ⟨M, N, hM, hN⟩ := variable_values r s (hIF.2 i j)
  have hm : i ∈ colPattern M.val j := by simp [colPattern, hM]
  have hn : i ∉ colPattern N.val j := by simp [colPattern, hN]
  refine ⟨?_, ?_⟩
  · rw [← M.property.2 j]
    exact Finset.card_pos.mpr ⟨i, hm⟩
  · rw [← N.property.2 j, ← Finset.card_univ]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
      fun he => hn (he ▸ Finset.mem_univ i)⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- In an invariant-free class with two rows every column sum equals one. -/
theorem two_rows_column_sums (hIF : IsInvariantFree r s) (hm : Fintype.card ι = 2) :
    ∀ j, s j = 1 := by
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hi
  intro j
  have h := column_bounds r s hIF i j
  omega

omit [DecidableEq ι] [DecidableEq κ] in
/-- The two-row case of Theorem 6.1 uses precisely the cited Johnson-graph theorem. -/
theorem two_rows (hJ : Fact22Johnson) (hIF : IsInvariantFree r s)
    (hm : Fintype.card ι = 2) : IsHamConnected (IG r s) := by
  classical
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hi
  obtain ⟨M⟩ := hIF.1
  obtain ⟨e⟩ := hJ ι κ r s hm (two_rows_column_sums r s hIF hm) hIF.1 i
  have hr : r i ≤ Fintype.card κ := by
    rw [← M.property.1 i]
    exact Finset.card_le_univ _
  exact hamConnected_iso e (alspach_johnson _ _ hr)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transposition carries invariant-freeness, using the stipulated action on matrices. -/
theorem invariantFree_transpose (e : IG r s ≃g IG s r)
    (he : ∀ M, (e M).val = transposeMat M.val) (hIF : IsInvariantFree r s) :
    IsInvariantFree s r := by
  refine ⟨hIF.1.map e, ?_⟩
  intro j i
  obtain ⟨M, N, hne⟩ := hIF.2 i j
  refine ⟨e M, e N, ?_⟩
  simpa only [he, transposeMat] using hne

/-- Cardinality, hence the induction threshold, is unchanged by transposition. -/
theorem below_transpose (e : IG r s ≃g IG s r)
    (h : MHBelow (Fintype.card (Cls r s))) : MHBelow (Fintype.card (Cls s r)) := by
  simpa only [Fintype.card_congr e.toEquiv] using h

end ClassReductions

end Gluing

/-- **Theorem 6.1.** Conditional on the stated results from Sections 2, 4, and 5,
an invariant-free non-bipartite class is Hamilton-connected under `MHBelow`. -/
theorem theorem61_of (h27 : Proposition27) (hF1 : ObservationF1) (h44 : Corollary44)
    (h45 : Lemma45) (hadm : AdmissiblePath) (h46 : Lemma46) (h52 : Lemma52)
    (hJ : Fact22Johnson) (hT : Fact22Transpose) : Theorem61 := by
  intro ι κ _ _ _ _ r s hIF hnb hbelow
  have hd := Gluing.dimension_bounds r s h27 hnb
  obtain ⟨e, he⟩ := hT ι κ r s
  have hIFT := Gluing.invariantFree_transpose r s e he hIF
  have hnbT : ¬ IsBipartite (IG s r) := fun hb => hnb (Gluing.bipartite_iso e hb)
  have hbelowT := Gluing.below_transpose r s e hbelow
  by_cases hm : Fintype.card ι = 2
  · exact Gluing.two_rows r s hJ hIF hm
  by_cases hn : Fintype.card κ = 2
  · exact Gluing.hamConnected_iso e (Gluing.two_rows s r hJ hIFT hn)
  have hm3 : 3 ≤ Fintype.card ι := by omega
  have hn3 : 3 ≤ Fintype.card κ := by omega
  intro M N hMN
  rcases h52 ι κ r s hIF hm3 hn3 hnb M N hMN with hrow | hcol
  · obtain ⟨L, hdif, X₀, X₁, X₂, _, _, _, _, hf⟩ := hrow
    exact Gluing.row_argument r s L hF1 h44 h45 hadm h46 hIF hn3 hbelow M N hdif X₀ hf
  · obtain ⟨L, hdif, X₀, X₁, X₂, _, _, _, _, hf⟩ := hcol
    apply hasHamPath_iso e
    apply Gluing.row_argument s r L hF1 h44 h45 hadm h46 hIFT hm3 hbelowT
      (e M) (e N) ?_ (e X₀) ?_
    · simpa only [he, rowPattern, colPattern, transposeMat] using hdif
    · rw [he X₀]
      exact hf

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.Gluing.glue_partition
#print axioms Brualdi.InterchangeV5.fiber_path_gluing
#print axioms Brualdi.InterchangeV5.theorem61_of
