import BrualdiLean.InterchangeV5.Defs

/-!
# Alspach's theorem: Johnson graphs are Hamilton-connected

This module proves Theorem 2.4 of the paper (Alspach, Theorem 1.1).
The proof uses induction on the size of an arbitrary finite ground set. Unlike
the published double induction, choose a ground element in the second endpoint
but not the first. Splitting by membership in this element puts the endpoints
in different parts. In the interior range, choose a bridge avoiding both
endpoints, and concatenate the two inductively supplied Hamilton paths.
The boundary ranks give singleton or complete graphs. No complementation,
vertex relabeling, or insertion of a path into an existing edge is needed.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5.Lit.Alspach

open Brualdi.Ledger

variable {α : Type} [DecidableEq α]

/-- The rank-`k` subsets of a finite ground set. -/
abbrev Vertex (S : Finset α) (k : ℕ) := {s : Finset α // s ⊆ S ∧ s.card = k}

/-- Johnson adjacency on a finite ground set. -/
def graph (S : Finset α) (k : ℕ) : SimpleGraph (Vertex S k) :=
  SimpleGraph.fromRel (fun s t => (s.val ∩ t.val).card = k - 1)

theorem adj_iff {S : Finset α} {k : ℕ} {s t : Vertex S k} :
    (graph S k).Adj s t ↔ s ≠ t ∧ (s.val ∩ t.val).card = k - 1 := by
  simp [graph, SimpleGraph.fromRel, Finset.inter_comm]

/-- A duplicate-free list in a complete graph is a walk support.
Adapted from `Tournament/PortalSkeleton.lean`, `isChain_of_complete`. -/
theorem chain_of_complete {V : Type} {G : SimpleGraph V}
    (hG : ∀ x y, x ≠ y → G.Adj x y) :
    ∀ (l : List V), l.Nodup → l.IsChain G.Adj
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: l, h => .cons_cons
      (hG a b (fun hab => (List.nodup_cons.mp h).1 (by simp [hab])))
      (chain_of_complete hG _ h.of_cons)

/-- Complete graphs are Hamilton-connected. Adapted from the axiom-free
`completeGraph_hamConnected` in `RealizationGraph/ConeRook.lean`. -/
theorem complete_hamConnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : ∀ x y, x ≠ y → G.Adj x y) : IsHamConnected G := by
  intro u v huv
  let route : List V := u :: (((Finset.univ.erase u).erase v).toList ++ [v])
  have hne : route ≠ [] := by simp [route]
  have hnd : route.Nodup := by
    simp only [route, List.nodup_cons]
    refine ⟨by simp [huv], ?_⟩
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst y
    subst x
    simp at hx
  have hhead : route.head hne = u := by simp [route]
  have hlast : route.getLast hne = v := by simp [route]
  let p : G.Walk u v :=
    (SimpleGraph.Walk.ofSupport route hne (chain_of_complete hG _ hnd)).copy hhead hlast
  refine ⟨p, ?_⟩
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa [p] using hnd)
  apply hp.isHamiltonian_of_mem
  intro z
  have hz : z ∈ route := by
    by_cases hzu : z = u
    · simp [route, hzu]
    by_cases hzv : z = v
    · simp [route, hzv]
    · simp [route, hzu, hzv]
  simpa [p] using hz

theorem inter_card_lt {S : Finset α} {k : ℕ} {s t : Vertex S k} (hne : s ≠ t) :
    (s.val ∩ t.val).card < k := by
  have hle := Finset.card_le_card (Finset.inter_subset_left : s.val ∩ t.val ⊆ s.val)
  rw [s.property.2] at hle
  by_contra h
  have he : (s.val ∩ t.val).card = k := by omega
  have hs := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (show s.val.card ≤ (s.val ∩ t.val).card by rw [s.property.2, he])
  have ht := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (show t.val.card ≤ (s.val ∩ t.val).card by rw [t.property.2, he])
  exact hne (Subtype.ext (hs.symm.trans ht))

/-- Boundary ranks are complete graphs, including the vacuous singleton cases. -/
theorem boundary_hamConnected [Fintype α] (S : Finset α) (k : ℕ)
    (hb : k ≤ 1 ∨ S.card ≤ k + 1) : IsHamConnected (graph S k) := by
  apply complete_hamConnected
  intro s t hne
  refine adj_iff.mpr ⟨hne, ?_⟩
  have hi := inter_card_lt hne
  have hc := Finset.card_union_add_card_inter s.val t.val
  have hu := Finset.card_le_card (Finset.union_subset s.property.1 t.property.1)
  rw [s.property.2, t.property.2] at hc
  rcases hb with hb | hb <;> omega

/-- A nonempty proper rank has more than one subset of its ground set. -/
theorem exists_other_vertex {S : Finset α} {k : ℕ} (u : Vertex S k)
    (hk : 0 < k) (hS : k < S.card) : ∃ w : Vertex S k, w ≠ u := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < u.val.card by rw [u.property.2]; exact hk)
  obtain ⟨b, hbS, hbu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show u.val.card < S.card by rw [u.property.2]; exact hS)
  let w : Vertex S k := ⟨insert b (u.val.erase a),
    Finset.insert_subset hbS ((Finset.erase_subset _ _).trans u.property.1), by
      rw [Finset.card_insert_of_notMem (fun h => hbu (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, u.property.2]
      omega⟩
  refine ⟨w, ?_⟩
  intro he
  apply hbu
  have hb : b ∈ w.val := Finset.mem_insert_self _ _
  simpa [he] using hb

/-- Deleting one element of a set of size at least two can avoid any prescribed set. -/
theorem exists_erase_ne (s t : Finset α) (hs : 2 ≤ s.card) :
    ∃ a ∈ s, s.erase a ≠ t := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  by_cases hat : s.erase a = t
  · exact ⟨b, hb, fun hbt => hab ((Finset.erase_inj s ha).mp (hat.trans hbt.symm))⟩
  · exact ⟨a, ha, hat⟩

theorem pivot_not_mem {S : Finset α} {k : ℕ} {x : α}
    (s : Vertex (S.erase x) k) : x ∉ s.val := by
  intro h
  exact (Finset.mem_erase.mp (s.property.1 h)).1 rfl

/-- Include the part omitting the pivot. -/
def omitVertex {S : Finset α} {k : ℕ} (x : α) (s : Vertex (S.erase x) k) :
    Vertex S k :=
  ⟨s.val, (s.property.1.trans (Finset.erase_subset _ _)), s.property.2⟩

theorem omitVertex_injective {S : Finset α} {k : ℕ} (x : α) :
    Function.Injective (omitVertex (S := S) (k := k) x) := by
  intro s t h
  apply Subtype.ext
  exact congrArg (fun z : Vertex S k => z.val) h

def omitHom {S : Finset α} {k : ℕ} (x : α) : graph (S.erase x) k →g graph S k where
  toFun := omitVertex x
  map_rel' := by
    intro s t h
    obtain ⟨hne, hc⟩ := adj_iff.mp h
    exact adj_iff.mpr ⟨fun he => hne (omitVertex_injective x he), hc⟩

/-- Include the part containing the pivot by inserting it. -/
def addVertex {S : Finset α} {k : ℕ} {x : α} (hx : x ∈ S) (hk : 0 < k)
    (s : Vertex (S.erase x) (k - 1)) : Vertex S k :=
  ⟨insert x s.val, Finset.insert_subset hx (s.property.1.trans (Finset.erase_subset _ _)), by
    rw [Finset.card_insert_of_notMem (pivot_not_mem s), s.property.2]
    omega⟩

theorem addVertex_injective {S : Finset α} {k : ℕ} {x : α}
    (hx : x ∈ S) (hk : 0 < k) : Function.Injective (addVertex hx hk) := by
  intro s t h
  have he := congrArg (fun z : Vertex S k => z.val.erase x) h
  apply Subtype.ext
  simpa [addVertex, Finset.erase_insert, Finset.erase_eq_of_notMem (pivot_not_mem s),
    Finset.erase_eq_of_notMem (pivot_not_mem t)] using he

def addHom {S : Finset α} {k : ℕ} {x : α} (hx : x ∈ S) (hk : 2 ≤ k) :
    graph (S.erase x) (k - 1) →g graph S k where
  toFun := addVertex hx (by omega)
  map_rel' := by
    intro s t h
    obtain ⟨hne, hc⟩ := adj_iff.mp h
    refine adj_iff.mpr ⟨fun he => hne (addVertex_injective hx (by omega) he), ?_⟩
    change (insert x s.val ∩ insert x t.val).card = k - 1
    rw [← Finset.insert_inter_distrib,
      Finset.card_insert_of_notMem (fun hm => pivot_not_mem s (Finset.mem_inter.mp hm).1), hc]
    omega

/-- Remove the pivot from a vertex in the containing part. -/
def removeVertex {S : Finset α} {k : ℕ} {x : α} (s : Vertex S k) (hx : x ∈ s.val) :
    Vertex (S.erase x) (k - 1) :=
  ⟨s.val.erase x, Finset.erase_subset_erase _ s.property.1, by
    rw [Finset.card_erase_of_mem hx, s.property.2]⟩

theorem add_remove {S : Finset α} {k : ℕ} {x : α} (hx : x ∈ S) (hk : 0 < k)
    (s : Vertex S k) (hs : x ∈ s.val) : addVertex hx hk (removeVertex s hs) = s := by
  apply Subtype.ext
  exact Finset.insert_erase hs

def deleteVertex {S : Finset α} {k : ℕ} (s : Vertex S k) {a : α} (ha : a ∈ s.val) :
    Vertex S (k - 1) :=
  ⟨s.val.erase a, (Finset.erase_subset _ _).trans s.property.1, by
    rw [Finset.card_erase_of_mem ha, s.property.2]⟩

/-- Each choice of a deleted element gives an edge across the partition. -/
theorem cross_adj {S : Finset α} {k : ℕ} {x : α} (hx : x ∈ S) (hk : 0 < k)
    (s : Vertex (S.erase x) k) {a : α} (ha : a ∈ s.val) :
    (graph S k).Adj (omitVertex x s) (addVertex hx hk (deleteVertex s ha)) := by
  refine adj_iff.mpr ⟨?_, ?_⟩
  · intro h
    have he := congrArg (fun z : Vertex S k => x ∈ z.val) h
    have hnot := pivot_not_mem s
    simp [omitVertex, addVertex, hnot] at he
  · change (s.val ∩ insert x (s.val.erase a)).card = k - 1
    rw [Finset.inter_insert_of_notMem (pivot_not_mem s),
      Finset.inter_eq_right.mpr (Finset.erase_subset _ _),
      Finset.card_erase_of_mem ha, s.property.2]

/-- A bridge joins disjoint paths. Copied from `InterchangeV5/Gluing.lean`,
`Gluing.join_paths`, whose proof uses only walk and list lemmas. -/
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

/-- Join Hamilton paths of two injected graphs whose images partition the target. -/
theorem join_mapped_paths {A B V : Type} [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {G : SimpleGraph A} {H : SimpleGraph B} {K : SimpleGraph V}
    (f : G →g K) (g : H →g K) (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ a b, f a ≠ g b) (hc : ∀ v, (∃ a, f a = v) ∨ ∃ b, g b = v)
    {u w : A} {z v : B} (hp : HasHamPath G u w) (hq : HasHamPath H z v)
    (he : K.Adj (f w) (g z)) : HasHamPath K (f u) (g v) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  have hpf : (p.map f).IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa only [SimpleGraph.Walk.support_map] using hp.isPath.support_nodup.map hf)
  have hqg : (q.map g).IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa only [SimpleGraph.Walk.support_map] using hq.isPath.support_nodup.map hg)
  have hdisj : List.Disjoint (p.map f).support (q.map g).support := by
    intro t ht ht'
    rw [SimpleGraph.Walk.support_map] at ht ht'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨b, _, hb⟩ := List.mem_map.mp ht'
    exact hd a b hb.symm
  obtain ⟨r, hr, hrs⟩ := join_paths (p.map f) (q.map g) hpf hqg hdisj he
  refine ⟨r, hr.isHamiltonian_of_mem ?_⟩
  intro t
  rw [hrs, List.mem_append, SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
  rcases hc t with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map.mpr ⟨a, hp.mem_support a, rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨b, hq.mem_support b, rfl⟩)

/-- Theorem 2.4 (Alspach), on an arbitrary finite ground set.
The induction splits at an element separating the prescribed endpoints. -/
theorem graph_hamConnected [Fintype α] (S : Finset α) (k : ℕ) (hk : k ≤ S.card) :
    IsHamConnected (graph S k) := by
  classical
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases hb : k ≤ 1 ∨ S.card ≤ k + 1
    · exact boundary_hamConnected S k hb
    have hk2 : 2 ≤ k := by omega
    have hsize : k + 2 ≤ S.card := by omega
    intro u v huv
    have hvu : ¬v.val ⊆ u.val := by
      intro h
      have he := Finset.eq_of_subset_of_card_le h
        (show u.val.card ≤ v.val.card by rw [u.property.2, v.property.2])
      exact huv (Subtype.ext he.symm)
    obtain ⟨x, hxv, hxu⟩ := Finset.not_subset.mp hvu
    have hx : x ∈ S := v.property.1 hxv
    have hcard : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
    let u₀ : Vertex (S.erase x) k :=
      ⟨u.val, Finset.subset_erase.mpr ⟨u.property.1, hxu⟩, u.property.2⟩
    let v₀ : Vertex (S.erase x) (k - 1) := removeVertex v hxv
    obtain ⟨w, hwu⟩ := exists_other_vertex u₀ (by omega) (by omega)
    obtain ⟨a, ha, hav⟩ := exists_erase_ne w.val v₀.val (by rw [w.property.2]; omega)
    let z : Vertex (S.erase x) (k - 1) := deleteVertex w ha
    have hzv : z ≠ v₀ := by
      intro h
      exact hav (congrArg (fun t : Vertex (S.erase x) (k - 1) => t.val) h)
    have hsmall := ih (S.erase x) (Finset.erase_ssubset hx)
    have hp : HasHamPath (graph (S.erase x) k) u₀ w :=
      hsmall k (by omega) u₀ w hwu.symm
    have hq : HasHamPath (graph (S.erase x) (k - 1)) z v₀ :=
      hsmall (k - 1) (by omega) z v₀ hzv
    have hd : ∀ s t, omitHom (S := S) (k := k) x s ≠ addHom hx hk2 t := by
      intro s t h
      have he := congrArg (fun v : Vertex S k => x ∈ v.val) h
      have hnot := pivot_not_mem s
      simp [omitHom, omitVertex, addHom, addVertex, hnot] at he
    have hc : ∀ v : Vertex S k,
        (∃ s, omitHom x s = v) ∨ ∃ t, addHom hx hk2 t = v := by
      intro t
      by_cases hxt : x ∈ t.val
      · exact Or.inr ⟨removeVertex t hxt, add_remove hx (by omega) t hxt⟩
      · exact Or.inl ⟨⟨t.val, Finset.subset_erase.mpr ⟨t.property.1, hxt⟩,
          t.property.2⟩, Subtype.ext rfl⟩
    have hjoin := join_mapped_paths (omitHom x) (addHom hx hk2)
      (omitVertex_injective x) (addVertex_injective hx (by omega)) hd hc hp hq
      (cross_adj hx (by omega) w ha)
    have hstart : omitHom x u₀ = u := Subtype.ext rfl
    have hend : addHom hx hk2 v₀ = v := add_remove hx (by omega) v hxv
    simpa only [hstart, hend] using hjoin

/-- The finite-ground-set presentation specializes to the existing Johnson graph. -/
def johnsonIso (n k : ℕ) :
    Brualdi.Johnson.Jgraph n k ≃g graph (Finset.univ : Finset (Fin n)) k where
  toFun s := ⟨s.val, Finset.subset_univ _, s.property⟩
  invFun s := ⟨s.val, s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro s t
    simp [graph, Brualdi.Johnson.Jgraph, SimpleGraph.fromRel_adj,
      Equiv.coe_fn_mk, Subtype.ext_iff]

end Brualdi.InterchangeV5.Lit.Alspach

namespace Brualdi.InterchangeV5

open Brualdi.Ledger

/-- **Theorem 2.4** (Alspach, Theorem 1.1): every Johnson graph is Hamilton-connected. -/
theorem alspach_johnson_proof (n k : ℕ) (hk : k ≤ n) : IsHamConnected (Brualdi.Johnson.Jgraph n k) := by
  let e := Lit.Alspach.johnsonIso n k
  have h := Lit.Alspach.graph_hamConnected (Finset.univ : Finset (Fin n)) k (by simpa using hk)
  intro u v huv
  exact hasHamPath_iso e (h (e u) (e v) (fun he => huv (e.injective he)))

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.Lit.Alspach.graph_hamConnected
#print axioms Brualdi.InterchangeV5.alspach_johnson_proof
