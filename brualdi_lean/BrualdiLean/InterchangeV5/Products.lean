/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Hamilton paths in Cartesian products

This file proves Lemmas 3.1 and 3.2 of the v5 manuscript.

The product constructions are copied from `ProductDirect.lean` in the authors' formalization of
realization graphs (December 2026), so that this development is self-contained.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5.Prod

open SimpleGraph

universe u v

variable {WA : Type u} {WB : Type v}
variable [DecidableEq WA] [DecidableEq WB] [Fintype WA] [Fintype WB]
variable {A : SimpleGraph WA} {B : SimpleGraph WB}

private def layerWalk (a : WA) {x y : WB} (p : B.Walk x y) :
    (A □ B).Walk (a, x) (a, y) :=
  p.boxProdRight A a

private def crossWalk {a b : WA} (hab : A.Adj a b) (x : WB) :
    (A □ B).Walk (a, x) (b, x) :=
  (SimpleGraph.boxProd_adj_left.mpr hab).toWalk

private lemma support_layerWalk (a : WA) {x y : WB} (p : B.Walk x y) :
    (layerWalk (A := A) a p).support = p.support.map (fun z => (a, z)) := by
  change (p.map (A.boxProdRight B a).toHom).support = _
  rw [SimpleGraph.Walk.support_map]
  rfl

private lemma mem_support_layerWalk_iff (a : WA) {x y : WB} (p : B.Walk x y)
    (hp : p.IsHamiltonian) (z : WA × WB) :
    z ∈ (layerWalk (A := A) a p).support ↔ z.1 = a := by
  rw [support_layerWalk]
  constructor
  · simp only [List.mem_map]
    rintro ⟨w, -, rfl⟩
    rfl
  · intro h
    rcases z with ⟨z₁, z₂⟩
    simp only at h
    subst z₁
    exact List.mem_map.mpr ⟨z₂, hp.mem_support z₂, rfl⟩

private lemma layerWalk_isPath (a : WA) {x y : WB} {p : B.Walk x y}
    (hp : p.IsHamiltonian) : (layerWalk (A := A) a p).IsPath := by
  apply SimpleGraph.Walk.map_isPath_of_injective
  · exact fun _ _ h => congrArg Prod.snd h
  · exact hp.isPath

private lemma support_cross_append {a b c d : WA} {x y z : WB}
    (p : (A □ B).Walk (a, x) (b, y)) (hab : A.Adj b c)
    (q : (A □ B).Walk (c, y) (d, z)) :
    ((p.concat (SimpleGraph.boxProd_adj_left.mpr hab)).append q).support =
      p.support ++ q.support := by
  rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat]
  simp only [List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil p),
    List.tail_cons, List.singleton_append, List.append_assoc]
  rw [q.cons_tail_support]

private lemma cross_append_isPath {a b c d : WA} {x y z : WB}
    {p : (A □ B).Walk (a, x) (b, y)} {hab : A.Adj b c}
    {q : (A □ B).Walk (c, y) (d, z)}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ w, w ∈ p.support → w ∈ q.support → False) :
    ((p.concat (SimpleGraph.boxProd_adj_left.mpr hab)).append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_cross_append (hab := hab)]
  exact hp.support_nodup.append hq.support_nodup
    (List.disjoint_left.mpr fun w hw₁ hw₂ => hdisj w hw₁ hw₂)

private structure HasFirstLayerEdge {a b c d : WA} {x y : WB}
    (r : A.Walk a b) (p : (A □ B).Walk (c, x) (d, y)) where
  s : WB
  t : WB
  adj : B.Adj s t
  before : (A □ B).Walk (c, x) (a, s)
  after : (A □ B).Walk (a, t) (d, y)
  decomp : p = (before.append (adj.toWalk.boxProdRight A a)).append after

private structure StripWitness {a b x y : WA} {u v : WB}
    (r : A.Walk a b) where
  walk : (A □ B).Walk (x, u) (y, v)
  isPath : walk.IsPath
  support_iff : ∀ z, z ∈ walk.support ↔ z.1 ∈ r.support
  firstEdge : HasFirstLayerEdge (B := B) r walk

private lemma exists_away_from_two (h3 : 3 ≤ Fintype.card WB) (x y : WB) :
    ∃ z : WB, z ≠ x ∧ z ≠ y := by
  classical
  by_contra h
  have hall : ∀ z : WB, z = x ∨ z = y := by
    intro z
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      by_contra hzy
      exact h ⟨z, hzx, hzy⟩
  have hsub : (Finset.univ : Finset WB) ⊆ {x, y} := by
    intro z _hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hall z
  have hc := Finset.card_le_card hsub
  have hxy : ({x, y} : Finset WB).card ≤ 2 := Finset.card_le_two
  simp only [Finset.card_univ] at hc
  omega

private noncomputable def awayFromTwo (h3 : 3 ≤ Fintype.card WB) (x y : WB) : WB :=
  Classical.choose (exists_away_from_two h3 x y)

private lemma awayFromTwo_ne_left (h3 : 3 ≤ Fintype.card WB) (x y : WB) :
    awayFromTwo h3 x y ≠ x :=
  (Classical.choose_spec (exists_away_from_two h3 x y)).1

private lemma awayFromTwo_ne_right (h3 : 3 ≤ Fintype.card WB) (x y : WB) :
    awayFromTwo h3 x y ≠ y :=
  (Classical.choose_spec (exists_away_from_two h3 x y)).2

private structure StartsWithTwoEdges {x y : WB} (p : B.Walk x y) where
  z : WB
  t : WB
  first : B.Adj x z
  second : B.Adj z t
  rest : B.Walk t y
  decomp : p = .cons first (.cons second rest)

private def startsWithTwoEdges {x y : WB} (p : B.Walk x y)
    (hp : p.IsHamiltonian) (h3 : 3 ≤ Fintype.card WB) : StartsWithTwoEdges p := by
  have hlen : 2 ≤ p.length := by
    rw [hp.length_eq]
    omega
  cases p with
  | nil => simp at hlen
  | cons h q =>
      cases q with
      | nil => simp at hlen
      | cons h' q' => exact ⟨_, _, h, h', q', rfl⟩

private def firstEdge_of_layerWalk {x y : WB} (hxy : x ≠ y)
    {p : B.Walk x y} (hp : p.IsHamiltonian) (a : WA) :
    HasFirstLayerEdge (B := B) (.nil : A.Walk a a) (layerWalk (A := A) a p) := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons hxz q =>
      exact ⟨x, _, hxz, .nil, layerWalk (A := A) a q, rfl⟩

private def firstEdge_reverse {a b c d : WA} {x y : WB}
    {r : A.Walk a b} {p : (A □ B).Walk (c, x) (d, y)}
    (h : HasFirstLayerEdge (B := B) r p) :
    HasFirstLayerEdge (B := B) r p.reverse := by
  rcases h with ⟨s, t, hst, ru, rv, hp⟩
  refine ⟨t, s, hst.symm, rv.reverse, ru.reverse, ?_⟩
  rw [hp, SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_append]
  rw [SimpleGraph.Walk.append_assoc]
  congr 2

private def reverseStrip {a b x y : WA} {u v : WB} {r : A.Walk a b}
    (w : StripWitness (B := B) r (x := x) (y := y) (u := u) (v := v)) :
    StripWitness (B := B) r (x := y) (y := x) (u := v) (v := u) where
  walk := w.walk.reverse
  isPath := w.isPath.reverse
  support_iff := by
    intro z
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, w.support_iff]
  firstEdge := firstEdge_reverse w.firstEdge

private def firstEdge_subwalk_cross_append {a b c d e : WA} {u v w : WB}
    {r : A.Walk a b} {p : (A □ B).Walk (a, u) (c, v)}
    {q : (A □ B).Walk (d, v) (e, w)} (hcd : A.Adj c d)
    (hp : HasFirstLayerEdge (B := B) r p) :
    HasFirstLayerEdge (B := B) r
      ((p.concat (SimpleGraph.boxProd_adj_left.mpr hcd)).append q) := by
  rcases hp with ⟨s, t, hst, ru, rv, he⟩
  refine ⟨s, t, hst, ru, rv.append
    ((SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr hcd) q)), ?_⟩
  rw [he, SimpleGraph.Walk.concat_append]
  simp [SimpleGraph.Walk.append_assoc]

private noncomputable def prepend_to_tail {a b c y : WA} {u z v : WB}
    {r : A.Walk b c} (hab : A.Adj a b) (ha : a ∉ r.support)
    {p : B.Walk u z} (hp : p.IsHamiltonian) (huz : u ≠ z)
    (q : StripWitness (B := B) r (x := b) (y := y) (u := z) (v := v)) :
    StripWitness (B := B) (.cons hab r) (x := a) (y := y) (u := u) (v := v) := by
  let p' := layerWalk (A := A) a p
  let w := (p'.concat (SimpleGraph.boxProd_adj_left.mpr hab)).append q.walk
  refine
    { walk := w
      isPath := ?_
      support_iff := ?_
      firstEdge := ?_ }
  · have hw : ((p'.concat (SimpleGraph.boxProd_adj_left.mpr hab)).append q.walk).IsPath := by
      apply cross_append_isPath (p := p') (q := q.walk) (hab := hab)
        (layerWalk_isPath a hp) q.isPath
      intro t htp htq
      have hta : t.1 = a := (mem_support_layerWalk_iff a p hp t).mp htp
      have htr : t.1 ∈ r.support := (q.support_iff t).mp htq
      exact ha (hta ▸ htr)
    exact hw
  · intro t
    change t ∈ ((p'.concat _).append q.walk).support ↔ _
    rw [support_cross_append (p := p') (q := q.walk) (hab := hab), List.mem_append,
      mem_support_layerWalk_iff a p hp, q.support_iff]
    simp
  · apply firstEdge_subwalk_cross_append (p := p') (q := q.walk)
      (r := .cons hab r) (hcd := hab)
    rcases firstEdge_of_layerWalk huz hp a with ⟨s, t, hst, ru, rv, he⟩
    exact ⟨s, t, hst, ru, rv, he⟩

private noncomputable def absorb_head {a b c x y : WA} {u v : WB}
    {r : A.Walk b c} (hab : A.Adj a b) (ha : a ∉ r.support)
    (hB : Brualdi.Ledger.IsHamConnected B)
    (q : StripWitness (B := B) r (x := x) (y := y) (u := u) (v := v)) :
    StripWitness (B := B) (.cons hab r) (x := x) (y := y) (u := u) (v := v) := by
  rcases q.firstEdge with ⟨s, t, hst, ru, rv, hq⟩
  let p : B.Walk s t := Classical.choose (hB s t hst.ne)
  have hp : p.IsHamiltonian := Classical.choose_spec (hB s t hst.ne)
  let p' := layerWalk (A := A) a p
  let enter := crossWalk (B := B) hab.symm s
  let leave := crossWalk (B := B) hab t
  let e := (enter.append p').append leave
  let w := (ru.append e).append rv
  have hqSupport : q.walk.support = ru.support ++ (b, t) :: rv.support.tail := by
    rw [hq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append]
    change ru.support ++ (layerWalk (A := A) b hst.toWalk).support.tail ++
      rv.support.tail = _
    rw [support_layerWalk]
    simp [List.append_assoc]
  have heSupport : e.support = (b, s) :: p'.support ++ [(b, t)] := by
    simp [e, enter, leave, crossWalk, SimpleGraph.Walk.support_append]
  have hwSupport : w.support = ru.support ++ p'.support ++ (b, t) :: rv.support.tail := by
    simp [w, SimpleGraph.Walk.support_append, heSupport, List.append_assoc]
  refine
    { walk := w
      isPath := ?_
      support_iff := ?_
      firstEdge := ?_ }
  · rw [SimpleGraph.Walk.isPath_def, hwSupport]
    have hbase : (ru.support ++ (b, t) :: rv.support.tail).Nodup := by
      rw [← hqSupport]
      exact q.isPath.support_nodup
    have hmid : p'.support.Nodup := (layerWalk_isPath a hp).support_nodup
    have hsep : ∀ z, z ∈ p'.support →
        z ∈ ru.support ++ (b, t) :: rv.support.tail → False := by
      intro z hzmid hzbase
      have hza : z.1 = a := (mem_support_layerWalk_iff a p hp z).mp hzmid
      have hzq : z ∈ q.walk.support := by
        rw [hqSupport]
        exact hzbase
      exact ha (hza ▸ (q.support_iff z).mp hzq)
    have hleft : ru.support.Nodup := hbase.of_append_left
    have hright : ((b, t) :: rv.support.tail).Nodup := hbase.of_append_right
    have hlr : List.Disjoint ru.support ((b, t) :: rv.support.tail) := hbase.disjoint
    have hlm : List.Disjoint ru.support p'.support := by
      exact List.disjoint_left.mpr fun z hzl hzm =>
        hsep z hzm (List.mem_append.mpr (Or.inl hzl))
    have hmr : List.Disjoint p'.support ((b, t) :: rv.support.tail) := by
      exact List.disjoint_left.mpr fun z hzm hzr =>
        hsep z hzm (List.mem_append.mpr (Or.inr hzr))
    exact (hleft.append hmid hlm).append hright (by
      rw [List.disjoint_left]
      intro z hz hzr
      rcases List.mem_append.mp hz with hzl | hzm
      · exact (List.disjoint_left.mp hlr hzl hzr)
      · exact (List.disjoint_left.mp hmr hzm hzr))
  · intro z
    rw [hwSupport]
    have hold : z ∈ ru.support ++ (b, t) :: rv.support.tail ↔
        z.1 ∈ r.support := by
      rw [← hqSupport]
      exact q.support_iff z
    have hmid : z ∈ p'.support ↔ z.1 = a := mem_support_layerWalk_iff a p hp z
    simp only [List.mem_append, List.mem_cons] at hold hmid ⊢
    aesop
  · rcases firstEdge_of_layerWalk hst.ne hp a with
      ⟨s', t', hs't', ru', rv', hp'⟩
    refine ⟨s', t', hs't', (ru.append enter).append ru',
      (rv'.append leave).append rv, ?_⟩
    simp only [w, e]
    change (ru.append ((enter.append (layerWalk (A := A) a p)).append leave)).append rv = _
    rw [hp']
    simp [SimpleGraph.Walk.append_assoc]

private noncomputable def close_in_first_layer {a b c : WA} {u z t v : WB}
    {r : A.Walk b c} (hab : A.Adj a b) (ha : a ∉ r.support)
    (huz : B.Adj u z) (hzt : B.Adj z t) (rest : B.Walk t v)
    (hp : (SimpleGraph.Walk.cons huz (.cons hzt rest)).IsHamiltonian)
    (q : StripWitness (B := B) r (x := b) (y := b) (u := z) (v := t)) :
    StripWitness (B := B) (.cons hab r) (x := a) (y := a) (u := u) (v := v) := by
  let first := layerWalk (A := A) a huz.toWalk
  let last := layerWalk (A := A) a rest
  let middle := (first.concat (SimpleGraph.boxProd_adj_left.mpr hab)).append q.walk
  let w := (middle.concat (SimpleGraph.boxProd_adj_left.mpr hab.symm)).append last
  have hfirstSupport : first.support = [(a, u), (a, z)] := by
    rw [show first = layerWalk (A := A) a huz.toWalk from rfl, support_layerWalk]
    rfl
  have hlastSupport : last.support = rest.support.map (fun x => (a, x)) :=
    support_layerWalk a rest
  have hmiddleSupport : middle.support = first.support ++ q.walk.support := by
    exact support_cross_append first hab q.walk
  have hwSupport : w.support = first.support ++ q.walk.support ++ last.support := by
    rw [support_cross_append (p := middle) (hab := hab.symm) (q := last), hmiddleSupport]
  have hheadUnion : ∀ x : WB,
      (a, x) ∈ first.support ∨ (a, x) ∈ last.support := by
    intro x
    have hx := hp.mem_support x
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · left; simp [hfirstSupport]
    · left; simp [hfirstSupport]
    · right
      rw [hlastSupport]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
  refine
    { walk := w
      isPath := ?_
      support_iff := ?_
      firstEdge := ?_ }
  · rw [SimpleGraph.Walk.isPath_def, hwSupport]
    have hleft : first.support.Nodup := by
      rw [hfirstSupport]
      simp [huz.ne]
    have hmid : q.walk.support.Nodup := q.isPath.support_nodup
    have hright : last.support.Nodup := by
      rw [hlastSupport]
      exact hp.isPath.of_cons.of_cons.support_nodup.map
        (fun _ _ h => congrArg Prod.snd h)
    have hlr : List.Disjoint first.support last.support := by
      rw [List.disjoint_left]
      intro x hxfirst hxlast
      rw [hfirstSupport] at hxfirst
      rw [hlastSupport] at hxlast
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxfirst
      rcases List.mem_map.mp hxlast with ⟨y, hy, hxy⟩
      have hxu : x.2 = u ∨ x.2 = z := by
        rcases hxfirst with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hxy2 : x.2 = y := congrArg Prod.snd hxy.symm
      have hnodup := hp.isPath.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
      rcases hxu with hxu | hxz
      · have huy : u = y := hxu.symm.trans hxy2
        exact hnodup.1 (Or.inr (huy.symm ▸ hy))
      · have hzy : z = y := hxz.symm.trans hxy2
        exact hnodup.2.1 (hzy.symm ▸ hy)
    have hheadMid : ∀ x, x ∈ first.support ++ last.support →
        x ∈ q.walk.support → False := by
      intro x hxhead hxmid
      have hxa : x.1 = a := by
        rcases List.mem_append.mp hxhead with hxfirst | hxlast
        · rw [hfirstSupport] at hxfirst
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxfirst
          rcases hxfirst with rfl | rfl <;> rfl
        · rw [hlastSupport] at hxlast
          rcases List.mem_map.mp hxlast with ⟨y, -, rfl⟩
          rfl
      exact ha (hxa ▸ (q.support_iff x).mp hxmid)
    have hfm : List.Disjoint first.support q.walk.support := by
      exact List.disjoint_left.mpr fun x hxf hxm =>
        hheadMid x (List.mem_append.mpr (Or.inl hxf)) hxm
    have hml : List.Disjoint q.walk.support last.support := by
      exact List.disjoint_left.mpr fun x hxm hxl =>
        hheadMid x (List.mem_append.mpr (Or.inr hxl)) hxm
    exact (hleft.append hmid hfm).append hright (by
      rw [List.disjoint_left]
      intro x hx hxl
      rcases List.mem_append.mp hx with hxf | hxm
      · exact List.disjoint_left.mp hlr hxf hxl
      · exact List.disjoint_left.mp hml hxm hxl)
  · intro x
    rw [hwSupport]
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hxfirst | hxmid
        · rw [hfirstSupport] at hxfirst
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxfirst
          rcases hxfirst with rfl | rfl <;> simp
        · have hxr := (q.support_iff x).mp hxmid
          simp [hxr]
      · rw [hlastSupport] at hx
        rcases List.mem_map.mp hx with ⟨y, -, rfl⟩
        simp
    · intro hx
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with hxa | hxr
      · rcases x with ⟨x₁, x₂⟩
        simp only at hxa
        subst x₁
        rcases hheadUnion x₂ with hxfirst | hxlast
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hxfirst)))
        · exact List.mem_append.mpr (Or.inr hxlast)
      · exact List.mem_append.mpr
          (Or.inl (List.mem_append.mpr (Or.inr ((q.support_iff x).mpr hxr))))
  · refine ⟨u, z, huz, .nil, ?_, ?_⟩
    · exact ((SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr hab) q.walk).concat
        (SimpleGraph.boxProd_adj_left.mpr hab.symm)).append last
    · simp only [w, middle, first, layerWalk, SimpleGraph.Walk.boxProdRight,
        SimpleGraph.Walk.concat_append, SimpleGraph.Walk.map_cons,
        SimpleGraph.Walk.map_nil, SimpleGraph.Walk.nil_append]
      rw [← SimpleGraph.Walk.append_assoc]

private noncomputable def stripWitness
    (hB : Brualdi.Ledger.IsHamConnected B) (h3 : 3 ≤ Fintype.card WB)
    {a b : WA} (r : A.Walk a b) (hr : r.IsPath)
    {x y : WA} {u v : WB} (hx : x ∈ r.support) (hy : y ∈ r.support)
    (hne : (x, u) ≠ (y, v)) :
    StripWitness (B := B) r (x := x) (y := y) (u := u) (v := v) := by
  induction r generalizing x y u v with
  | @nil a₀ =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx hy
      subst x
      subst y
      have huv : u ≠ v := by
        intro huv
        exact hne (Prod.ext rfl huv)
      let p : B.Walk u v := Classical.choose (hB u v huv)
      have hp : p.IsHamiltonian := Classical.choose_spec (hB u v huv)
      refine
        { walk := layerWalk (A := A) a₀ p
          isPath := layerWalk_isPath a₀ hp
          support_iff := ?_
          firstEdge := firstEdge_of_layerWalk huv hp a₀ }
      intro z
      rw [mem_support_layerWalk_iff a₀ p hp]
      simp
  | @cons a c b hac r ih =>
      have hrtail : r.IsPath := hr.of_cons
      have ha : a ∉ r.support := (SimpleGraph.Walk.cons_isPath_iff hac r).mp hr |>.2
      have hx' : x = a ∨ x ∈ r.support := by simpa using hx
      have hy' : y = a ∨ y ∈ r.support := by simpa using hy
      by_cases hxa : x = a
      · subst x
        by_cases hya : y = a
        · subst y
          have huv : u ≠ v := by
            intro huv
            exact hne (Prod.ext rfl huv)
          let p : B.Walk u v := Classical.choose (hB u v huv)
          have hp : p.IsHamiltonian := Classical.choose_spec (hB u v huv)
          rcases startsWithTwoEdges p hp h3 with ⟨z, t, huz, hzt, rest, hpEq⟩
          have hp' : (SimpleGraph.Walk.cons huz (.cons hzt rest)).IsHamiltonian := by
            rw [← hpEq]
            exact hp
          have hneTail : (c, z) ≠ (c, t) := by
            intro h
            exact hzt.ne (congrArg Prod.snd h)
          let q := ih hrtail (SimpleGraph.Walk.start_mem_support r)
            (SimpleGraph.Walk.start_mem_support r) hneTail
          exact close_in_first_layer hac ha huz hzt rest hp' q
        · have hyTail : y ∈ r.support := hy'.resolve_left hya
          let z := awayFromTwo h3 u v
          have hzu : z ≠ u := awayFromTwo_ne_left h3 u v
          have hzv : z ≠ v := awayFromTwo_ne_right h3 u v
          let p : B.Walk u z := Classical.choose (hB u z hzu.symm)
          have hp : p.IsHamiltonian := Classical.choose_spec (hB u z hzu.symm)
          have hneTail : (c, z) ≠ (y, v) := by
            intro h
            exact hzv (congrArg Prod.snd h)
          let q := ih hrtail (SimpleGraph.Walk.start_mem_support r) hyTail hneTail
          exact prepend_to_tail hac ha hp hzu.symm q
      · have hxTail : x ∈ r.support := hx'.resolve_left hxa
        by_cases hya : y = a
        · subst y
          let z := awayFromTwo h3 v u
          have hzv : z ≠ v := awayFromTwo_ne_left h3 v u
          have hzu : z ≠ u := awayFromTwo_ne_right h3 v u
          let p : B.Walk v z := Classical.choose (hB v z hzv.symm)
          have hp : p.IsHamiltonian := Classical.choose_spec (hB v z hzv.symm)
          have hneTail : (c, z) ≠ (x, u) := by
            intro h
            exact hzu (congrArg Prod.snd h)
          let q := ih hrtail (SimpleGraph.Walk.start_mem_support r) hxTail hneTail
          exact reverseStrip (prepend_to_tail hac ha hp hzv.symm q)
        · have hyTail : y ∈ r.support := hy'.resolve_left hya
          let q := ih hrtail hxTail hyTail hne
          exact absorb_head hac ha hB q

theorem boxProd_hamConnected_of_traceable
    (hA : ∃ a b : WA, Brualdi.Ledger.HasHamPath A a b)
    (hB : Brualdi.Ledger.IsHamConnected B) (h3 : 3 ≤ Fintype.card WB) :
    Brualdi.Ledger.IsHamConnected (A □ B) := by
  intro s t hst
  rcases hA with ⟨a, b, p, hp⟩
  let w := stripWitness hB h3 p hp.isPath
    (hp.mem_support s.1) (hp.mem_support t.1) hst
  refine ⟨w.walk, w.isPath.isHamiltonian_of_mem ?_⟩
  intro z
  exact (w.support_iff z).mpr (hp.mem_support z.1)

private lemma exists_opposite_color (c : WB → Bool)
    (hbal : (Finset.univ.filter (fun x => c x = true)).card =
      (Finset.univ.filter (fun x => c x = false)).card) (x : WB) :
    ∃ y : WB, c x ≠ c y := by
  classical
  by_cases hx : c x = true
  · have hpos : 0 < (Finset.univ.filter (fun y => c y = true)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    have hpos' : 0 < (Finset.univ.filter (fun y => c y = false)).card := by
      rwa [← hbal]
    rcases Finset.card_pos.mp hpos' with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [hx, hy]
  · have hx' : c x = false := by
      cases h : c x <;> simp_all
    have hpos : 0 < (Finset.univ.filter (fun y => c y = false)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hx']⟩
    have hpos' : 0 < (Finset.univ.filter (fun y => c y = true)).card := by
      rwa [hbal]
    rcases Finset.card_pos.mp hpos' with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [hx', hy]

private noncomputable def oppositeColorPoint (c : WB → Bool)
    (hbal : (Finset.univ.filter (fun x => c x = true)).card =
      (Finset.univ.filter (fun x => c x = false)).card) (x : WB) : WB :=
  Classical.choose (exists_opposite_color c hbal x)

private lemma oppositeColorPoint_spec (c : WB → Bool)
    (hbal : (Finset.univ.filter (fun x => c x = true)).card =
      (Finset.univ.filter (fun x => c x = false)).card) (x : WB) :
    c x ≠ c (oppositeColorPoint c hbal x) :=
  Classical.choose_spec (exists_opposite_color c hbal x)

private structure SnakeWitness {a b : WA} (r : A.Walk a b) (u v : WB) where
  walk : (A □ B).Walk (a, u) (b, v)
  isPath : walk.IsPath
  support_iff : ∀ z, z ∈ walk.support ↔ z.1 ∈ r.support

private noncomputable def snakeWitness (cA : WA → Bool) (cB : WB → Bool)
    (hcA : ∀ x y, A.Adj x y → cA x ≠ cA y)
    (hbalB : (Finset.univ.filter (fun x => cB x = true)).card =
      (Finset.univ.filter (fun x => cB x = false)).card)
    (hB : Brualdi.Ledger.IsHamLaceable B cB)
    {a b : WA} (r : A.Walk a b) (hr : r.IsPath) (u v : WB)
    (hcol : Bool.xor (cA a) (cB u) ≠ Bool.xor (cA b) (cB v)) :
    SnakeWitness (B := B) r u v := by
  induction r generalizing u with
  | @nil a₀ =>
      have huv : cB u ≠ cB v := by
        intro huv
        exact hcol (by rw [huv])
      let p : B.Walk u v := Classical.choose (hB u v huv)
      have hp : p.IsHamiltonian := Classical.choose_spec (hB u v huv)
      refine
        { walk := layerWalk (A := A) a₀ p
          isPath := layerWalk_isPath a₀ hp
          support_iff := ?_ }
      intro z
      rw [mem_support_layerWalk_iff a₀ p hp]
      simp
  | @cons a c b hac r ih =>
      have hrtail : r.IsPath := hr.of_cons
      have ha : a ∉ r.support := (SimpleGraph.Walk.cons_isPath_iff hac r).mp hr |>.2
      let z := oppositeColorPoint cB hbalB u
      have huz : cB u ≠ cB z := oppositeColorPoint_spec cB hbalB u
      have hacCol : cA a ≠ cA c := hcA a c hac
      have hsame : Bool.xor (cA c) (cB z) = Bool.xor (cA a) (cB u) := by
        revert hacCol huz
        cases h₁ : cA a <;> cases h₂ : cA c <;>
          cases h₃ : cB u <;> cases h₄ : cB z <;> simp_all [Bool.xor]
      let p : B.Walk u z := Classical.choose (hB u z huz)
      have hp : p.IsHamiltonian := Classical.choose_spec (hB u z huz)
      have htailCol : Bool.xor (cA c) (cB z) ≠ Bool.xor (cA b) (cB v) := by
        rw [hsame]
        exact hcol
      let q := ih hrtail z htailCol
      let p' := layerWalk (A := A) a p
      let w := (p'.concat (SimpleGraph.boxProd_adj_left.mpr hac)).append q.walk
      refine
        { walk := w
          isPath := ?_
          support_iff := ?_ }
      · apply cross_append_isPath (p := p') (q := q.walk) (hab := hac)
          (layerWalk_isPath a hp) q.isPath
        intro t htp htq
        have hta : t.1 = a := (mem_support_layerWalk_iff a p hp t).mp htp
        have htr : t.1 ∈ r.support := (q.support_iff t).mp htq
        exact ha (hta ▸ htr)
      · intro t
        change t ∈ ((p'.concat _).append q.walk).support ↔ _
        rw [support_cross_append (p := p') (q := q.walk) (hab := hac), List.mem_append,
          mem_support_layerWalk_iff a p hp, q.support_iff]
        simp

theorem boxProd_hamLaceable_of_balanced
    (cA : WA → Bool) (cB : WB → Bool)
    (hcA : ∀ x y, A.Adj x y → cA x ≠ cA y)
    (hcB : ∀ x y, B.Adj x y → cB x ≠ cB y)
    (hbalA : (Finset.univ.filter (fun x => cA x = true)).card =
      (Finset.univ.filter (fun x => cA x = false)).card)
    (hbalB : (Finset.univ.filter (fun x => cB x = true)).card =
      (Finset.univ.filter (fun x => cB x = false)).card)
    (hA : Brualdi.Ledger.IsHamLaceable A cA)
    (hB : Brualdi.Ledger.IsHamLaceable B cB) :
    Brualdi.Ledger.IsHamLaceable (A □ B)
      (fun p => Bool.xor (cA p.1) (cB p.2)) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ hcol
  change Bool.xor (cA a) (cB u) ≠ Bool.xor (cA b) (cB v) at hcol
  have hcases :
      (cA a ≠ cA b ∧ cB u = cB v) ∨ (cA a = cA b ∧ cB u ≠ cB v) := by
    revert hcol
    cases h₁ : cA a <;> cases h₂ : cA b <;>
      cases h₃ : cB u <;> cases h₄ : cB v <;> simp_all [Bool.xor]
  rcases hcases with hcase | hcase
  · rcases hA a b hcase.1 with ⟨p, hp⟩
    let w := snakeWitness cA cB hcA hbalB hB p hp.isPath u v hcol
    refine ⟨w.walk, w.isPath.isHamiltonian_of_mem ?_⟩
    intro z
    exact (w.support_iff z).mpr (hp.mem_support z.1)
  · rcases hB u v hcase.2 with ⟨p, hp⟩
    have hcol' : Bool.xor (cB u) (cA a) ≠ Bool.xor (cB v) (cA b) := by
      revert hcol
      cases h₁ : cA a <;> cases h₂ : cA b <;>
        cases h₃ : cB u <;> cases h₄ : cB v <;> simp_all [Bool.xor]
    let w := snakeWitness (A := B) (B := A) cB cA hcB hbalA hA
      p hp.isPath a b hcol'
    have hw : w.walk.IsHamiltonian := w.isPath.isHamiltonian_of_mem fun z =>
      (w.support_iff z).mpr (hp.mem_support z.1)
    refine ⟨w.walk.map (SimpleGraph.boxProdComm B A).toHom, ?_⟩
    exact SimpleGraph.Walk.IsHamiltonian.map (SimpleGraph.boxProdComm B A).toHom
      (SimpleGraph.boxProdComm B A).toEquiv.bijective hw

/- The next two small list lemmas are copied from `Thm15.lean` and
`Tournament/PortalSkeleton.lean`, respectively.  They are reproduced here to keep this module
independent of the older proof tree. -/

/-- Exact color-class counts along an alternating list. -/
private theorem alt_count {α : Type u} (f : α → Bool) :
    ∀ (l : List α), List.IsChain (fun x y => f x ≠ f y) l →
    ∀ (hne : l ≠ []) (c : Bool), f (l.head hne) = c →
    (l.filter (fun x => f x = c)).length = (l.length + 1) / 2 ∧
    (l.filter (fun x => f x = !c)).length = l.length / 2
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, c, hhead => by
    have ha : f a = c := hhead
    constructor
    · simp [ha]
    · have : ¬ (f a = !c) := by
        rw [ha]
        cases c <;> simp
      simp [this]
  | a :: b :: l, h, _, c, hhead => by
    obtain ⟨hne, htail⟩ := List.isChain_cons_cons.mp h
    have ha : f a = c := hhead
    have hb : f b = !c := by
      rw [ha] at hne
      cases hfb : f b <;> cases c <;> simp_all
    have ih := alt_count f (b :: l) htail (by simp) (!c) hb
    rw [Bool.not_not] at ih
    obtain ⟨ih1, ih2⟩ := ih
    have hfilc : ((a :: b :: l).filter (fun x => f x = c)).length
        = ((b :: l).filter (fun x => f x = c)).length + 1 := by
      rw [List.filter_cons]
      simp [ha]
    have hfilnc : ((a :: b :: l).filter (fun x => f x = !c)).length
        = ((b :: l).filter (fun x => f x = !c)).length := by
      rw [List.filter_cons]
      have : ¬ (f a = !c) := by
        rw [ha]
        cases c <;> simp
      simp [this]
    constructor
    · rw [hfilc, ih2]
      simp only [List.length_cons]
      omega
    · rw [hfilnc, ih1]
      simp only [List.length_cons]

/-- A proper Boolean color alternates along a nonempty chain. -/
private theorem color_getLast {W : Type*} {G : SimpleGraph W} {col : W → Bool}
    (hp : ∀ x y : W, G.Adj x y → col x ≠ col y) :
    ∀ (l : List W) (a : W) (h : (a :: l).IsChain G.Adj),
      col ((a :: l).getLast (List.cons_ne_nil a l)) =
        Bool.xor (col a) (l.length % 2 == 1)
  | [], a, _ => by simp
  | c :: rest, a, h => by
      have hadj : G.Adj a c := by cases h with | cons_cons hh _ => exact hh
      have hrest : (c :: rest).IsChain G.Adj := by
        cases h with | cons_cons _ hh => exact hh
      have ih := color_getLast hp rest c hrest
      have hac : col c = !col a := by
        have := hp a c hadj
        cases hx : col a <;> cases hy : col c <;> simp_all
      rw [List.getLast_cons_cons, ih, hac]
      have : (c :: rest).length % 2 = (rest.length + 1) % 2 := by simp
      rw [this]
      rcases Nat.even_or_odd rest.length with he | ho
      · have h0 : rest.length % 2 = 0 := Nat.even_iff.mp he
        have h1 : (rest.length + 1) % 2 = 1 := by omega
        cases hx : col a <;> simp [h0, h1]
      · have h1 : rest.length % 2 = 1 := Nat.odd_iff.mp ho
        have h0 : (rest.length + 1) % 2 = 0 := by omega
        cases hx : col a <;> simp [h0, h1]

/-- A Hamilton path on an even vertex set, under a proper coloring, has equally many vertices of
each color.  Copied from `Thm15.lean`. -/
private theorem hamiltonian_even_balanced {W : Type u} [DecidableEq W] [Fintype W]
    {G : SimpleGraph W} {a b : W} {p : G.Walk a b} (hham : p.IsHamiltonian)
    {col : W → Bool} (hp : Brualdi.Ledger.IsProper2Coloring G col)
    (heven : Even (Fintype.card W)) :
    (Finset.univ.filter (fun v => col v = true)).card =
      (Finset.univ.filter (fun v => col v = false)).card := by
  classical
  have hnd := hham.isPath.support_nodup
  have hchain : List.IsChain (fun x y => col x ≠ col y) p.support :=
    p.isChain_adj_support.imp (fun {x y} hxy => hp x y hxy)
  have hlen : p.support.length = Fintype.card W := hham.length_support
  have hnenil : p.support ≠ [] := p.support_ne_nil
  have hbridge : ∀ c : Bool, (p.support.filter (fun w => col w = c)).length =
      (Finset.univ.filter (fun w => col w = c)).card := by
    intro c
    have hnd2 : (p.support.filter (fun w => decide (col w = c))).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd2]
    congr 1
    ext w
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq]
    exact and_iff_right (hham.mem_support w)
  obtain ⟨hc1, hc2⟩ := alt_count col p.support hchain hnenil _ rfl
  set c0 := col (p.support.head hnenil) with hc0
  have heq : (p.support.length + 1) / 2 = p.support.length / 2 := by
    obtain ⟨k, hk⟩ := heven
    rw [hlen] at *
    omega
  rw [heq] at hc1
  have hcc : (Finset.univ.filter (fun w => col w = c0)).card =
      (Finset.univ.filter (fun w => col w = !c0)).card := by
    rw [← hbridge, ← hbridge, hc1, hc2]
  cases hcase : c0
  · rw [hcase] at hcc
    simpa using hcc.symm
  · rw [hcase] at hcc
    simpa using hcc

/-- The coloring supplied by `IsHL` is balanced once the connected graph has at least two
vertices. -/
private theorem balanced_of_hl {W : Type u} [DecidableEq W] [Fintype W]
    {G : SimpleGraph W} {col : W → Bool}
    (hconn : G.Connected) (hproper : Brualdi.Ledger.IsProper2Coloring G col)
    (hlace : Brualdi.Ledger.IsHamLaceable G col) (h2 : 2 ≤ Fintype.card W) :
    (Finset.univ.filter (fun w => col w = true)).card =
      (Finset.univ.filter (fun w => col w = false)).card := by
  classical
  letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := hconn.nonempty
  obtain ⟨y, hxy⟩ := hconn.preconnected.exists_adj_of_nontrivial x
  obtain ⟨p, hp⟩ := hlace x y (hproper x y hxy)
  have hne : p.support ≠ [] := p.support_ne_nil
  have hends : col (p.support.head hne) ≠ col (p.support.getLast hne) := by
    rw [p.head_support, p.getLast_support]
    exact hproper x y hxy
  have hevenSupport : Even p.support.length := by
    cases hsupp : p.support with
    | nil => exact absurd hsupp hne
    | cons a l =>
        have hchain : (a :: l).IsChain G.Adj := by
          rw [← hsupp]
          exact p.isChain_adj_support
        have hodd : l.length % 2 = 1 := by
          have hlt : l.length % 2 < 2 := Nat.mod_lt _ (by omega)
          by_contra hnot
          have hzero : l.length % 2 = 0 := by omega
          have heq := color_getLast hproper l a hchain
          rw [hzero] at heq
          simp at heq
          apply hends
          simpa [hsupp] using heq.symm
        use (a :: l).length / 2
        simp only [List.length_cons]
        omega
  apply hamiltonian_even_balanced hp hproper
  rw [← hp.length_support]
  exact hevenSupport

/- Copied from `Sec4.lean`: the xor of proper colorings is proper on the Cartesian product. -/
private theorem boxProd_proper_color {colA : WA → Bool} {colB : WB → Bool}
    (hA : ∀ u v, A.Adj u v → colA u ≠ colA v)
    (hB : ∀ u v, B.Adj u v → colB u ≠ colB v) :
    ∀ p q : WA × WB, (A □ B).Adj p q →
      Bool.xor (colA p.1) (colB p.2) ≠ Bool.xor (colA q.1) (colB q.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ hadj h
  rw [SimpleGraph.boxProd_adj] at hadj
  rcases hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hA a a' ha (by
      revert h
      rw [hb]
      cases colA a <;> cases colA a' <;> cases colB b' <;> decide)
  · exact hB b b' hb (by
      revert h
      rw [ha]
      cases colB b <;> cases colB b' <;> cases colA a' <;> decide)

end Brualdi.InterchangeV5.Prod


namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-- **Lemma 3.1.** A Cartesian product of a traceable graph with a Hamilton-connected graph
on at least three vertices is Hamilton-connected. -/
theorem lemma31 : Lemma31 := by
  intro V W _ _ _ _ A H hA hH h3
  exact Prod.boxProd_hamConnected_of_traceable hA hH h3

/-- **Lemma 3.2.** A Cartesian product of two Hamilton-laceable graphs, each with at least two
vertices, is Hamilton-laceable. -/
theorem lemma32 : Lemma32 := by
  intro V W _ _ _ _ A H hA hH hV hW
  rcases hA with ⟨hAconn, cA, hcA, hlA⟩
  rcases hH with ⟨hHconn, cH, hcH, hlH⟩
  refine ⟨hAconn.boxProd hHconn, ?_⟩
  refine ⟨fun p => Bool.xor (cA p.1) (cH p.2),
    Prod.boxProd_proper_color hcA hcH, ?_⟩
  exact Prod.boxProd_hamLaceable_of_balanced cA cH hcA hcH
    (Prod.balanced_of_hl hAconn hcA hlA hV)
    (Prod.balanced_of_hl hHconn hcH hlH hW) hlA hlH

#print axioms lemma31
#print axioms lemma32

end Brualdi.InterchangeV5

