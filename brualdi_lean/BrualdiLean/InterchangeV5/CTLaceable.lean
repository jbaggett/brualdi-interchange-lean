/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Statements

/-!
# Proposition 3.3: complete transposition graphs are Hamilton-laceable

The proof follows the layer induction in Section 3 of the paper.
We use the entry in position `0`, rather than the last position, as the layer
coordinate, so that Mathlib's `Equiv.Perm.decomposeFin` supplies the relabeling.
The two claims in the paper become `layer_path` and `chain_layers`. Paths are
Mathlib walks throughout; their support lists record disjointness and coverage.
For the splice we choose the first edge of the layer path.
No cited theorem is used.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

open Brualdi.Ledger SimpleGraph

namespace CT

section Paths

variable {V : Type*} {G : SimpleGraph V}

/-- A path whose vertex set is exactly the predicate `S`. -/
def PathOn (G : SimpleGraph V) (S : V → Prop) (s t : V) : Prop :=
  ∃ p : G.Walk s t, p.IsPath ∧ ∀ z, z ∈ p.support ↔ S z

-- Copied and generalized from `support_cross_append` in
-- `BrualdiLean/RealizationGraph/BipartiteDirect.lean`; no import of that module.
lemma support_join {a b c d : V} (p : G.Walk a b) (h : G.Adj b c)
    (q : G.Walk c d) :
    ((p.concat h).append q).support = p.support ++ q.support := by
  rw [Walk.support_append, Walk.support_concat]
  simp only [List.singleton_append, List.append_assoc]
  rw [q.cons_tail_support]

lemma join_isPath {a b c d : V} {p : G.Walk a b} {h : G.Adj b c}
    {q : G.Walk c d} (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ z, z ∈ p.support → z ∈ q.support → False) :
    ((p.concat h).append q).IsPath := by
  rw [Walk.isPath_def, support_join]
  exact hp.support_nodup.append hq.support_nodup
    (List.disjoint_left.mpr fun z hz hz' => hd z hz hz')

/-- Join two disjoint paths by an edge, preserving their exact vertex sets. -/
lemma pathOn_join {S T : V → Prop} {a b c d : V}
    (hp : PathOn G S a b) (hq : PathOn G T c d) (h : G.Adj b c)
    (hd : ∀ z, S z → T z → False) :
    PathOn G (fun z => S z ∨ T z) a d := by
  obtain ⟨p, hpp, hps⟩ := hp
  obtain ⟨q, hqp, hqs⟩ := hq
  refine ⟨(p.concat h).append q,
    join_isPath hpp hqp (fun z hz hz' => hd z ((hps z).mp hz) ((hqs z).mp hz')), ?_⟩
  intro z
  rw [support_join, List.mem_append, hps, hqs]

/-- Replace the first edge of a path on `S` by a path through its complement. -/
lemma splice_first_edge [DecidableEq V] {S : V → Prop} {x y t u v : V}
    (hxy : G.Adj x y) (p : G.Walk y t)
    (hp : (Walk.cons hxy p).IsPath)
    (hS : ∀ z, z ∈ (Walk.cons hxy p).support ↔ S z)
    (q : PathOn G (fun z => ¬ S z) u v)
    (hxu : G.Adj x u) (hvy : G.Adj v y) : HasHamPath G x t := by
  have hxS : S x := (hS x).mp (Walk.start_mem_support _)
  have hsingle : PathOn G (fun z => z = x) x x :=
    ⟨.nil, Walk.IsPath.nil, by simp⟩
  obtain ⟨left, hlp, hls⟩ := pathOn_join hsingle q hxu (by
    intro z hz hn
    subst z
    exact hn hxS)
  have hrest := (Walk.cons_isPath_iff hxy p).mp hp
  refine ⟨(left.concat hvy).append p, ?_⟩
  apply Walk.IsPath.isHamiltonian_of_mem
  · apply join_isPath hlp hrest.1
    intro z hz hpz
    rcases (hls z).mp hz with rfl | hn
    · exact hrest.2 hpz
    · exact hn ((hS z).mp (by simp [Walk.support_cons, hpz]))
  · intro z
    rw [support_join, List.mem_append]
    by_cases hz : S z
    · have hzmem := (hS z).mpr hz
      simp only [Walk.support_cons, List.mem_cons] at hzmem
      rcases hzmem with hzx | hzp
      · exact Or.inl ((hls z).mpr (Or.inl hzx))
      · exact Or.inr hzp
    · exact Or.inl ((hls z).mpr (Or.inr hz))

end Paths

section Layers

variable {V K : Type*} {G : SimpleGraph V}
    {f : V → K} {col : V → Bool}

lemma bool_two_steps {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Claim (ii) of Proposition 3.3, expressed for an arbitrary ordered family of layers. -/
lemma chain_layers
    (hproper : IsProper2Coloring G col)
    (hlayer : ∀ i s t, f s = i → f t = i → col s ≠ col t →
      PathOn G (fun z => f z = i) s t)
    (hopposite : ∀ s, ∃ e, f e = f s ∧ col s ≠ col e)
    (hjump : ∀ s j, f s ≠ j → ∃ u, f u = j ∧ G.Adj s u)
    (layers : List K) (hnd : layers.Nodup) (hne : layers ≠ [])
    (s t : V) (hs : f s = layers.head hne) (ht : f t = layers.getLast hne)
    (hst : col s ≠ col t) : PathOn G (fun z => f z ∈ layers) s t := by
  induction layers generalizing s with
  | nil => exact (hne rfl).elim
  | cons i tail ih =>
    have hs' : f s = i := by simpa using hs
    cases tail with
    | nil =>
      have ht' : f t = i := by simpa using ht
      simpa only [List.mem_singleton] using hlayer i s t hs' ht' hst
    | cons j rest =>
      have hi : i ∉ j :: rest := (List.nodup_cons.mp hnd).1
      have hij : i ≠ j := fun h => hi (by simp [h])
      obtain ⟨e, he, hse⟩ := hopposite s
      have hei : f e = i := he.trans hs'
      obtain ⟨u, hu, heu⟩ := hjump e j (by rwa [hei])
      have hsu : col s = col u := bool_two_steps hse (hproper e u heu)
      have hut : col u ≠ col t := by rwa [← hsu]
      have ht' : f t = (j :: rest).getLast (by simp) := by simpa using ht
      have hq := ih (List.nodup_cons.mp hnd).2 (by simp) u
        (by simpa using hu) ht' hut
      have hp := hlayer i s e hs' hei hse
      have hjoined := pathOn_join hp hq heu (by
        intro z hzi hzt
        exact hi (hzi ▸ hzt))
      simpa only [List.mem_cons] using hjoined

/-- The final two cases of the paper's induction: chain distinct endpoint layers,
or replace the first edge of a path in their common layer. -/
lemma layered_laceable [DecidableEq V] [Finite K] [Nontrivial K]
    (hproper : IsProper2Coloring G col)
    (hlayer : ∀ i s t, f s = i → f t = i → col s ≠ col t →
      PathOn G (fun z => f z = i) s t)
    (hopposite : ∀ s, ∃ e, f e = f s ∧ col s ≠ col e)
    (hjump : ∀ s j, f s ≠ j → ∃ u, f u = j ∧ G.Adj s u) :
    IsHamLaceable G col := by
  classical
  letI := Fintype.ofFinite K
  intro s t hst
  by_cases hsame : f s = f t
  · obtain ⟨p, hp, hps⟩ := hlayer (f s) s t rfl hsame.symm hst
    cases p with
    | nil => exact (hst rfl).elim
    | @cons s y t hsy p =>
      let others := (Finset.univ.erase (f s)).toList
      have hne : others ≠ [] := by
        intro hempty
        obtain ⟨j, hj⟩ := exists_ne (f s)
        have hjmem : j ∈ others := by simp [others, hj]
        simp [hempty] at hjmem
      have hfirst : f s ≠ others.head hne := by
        have hm := List.head_mem hne
        have : others.head hne ≠ f s := by
          simpa only [others, Finset.mem_toList, Finset.mem_erase,
            Finset.mem_univ, and_true] using hm
        exact this.symm
      have hlast : f s ≠ others.getLast hne := by
        have hm := List.getLast_mem hne
        have : others.getLast hne ≠ f s := by
          simpa only [others, Finset.mem_toList, Finset.mem_erase,
            Finset.mem_univ, and_true] using hm
        exact this.symm
      have hy : f y = f s := (hps y).mp (by simp)
      obtain ⟨u, hu, hsu⟩ := hjump s (others.head hne) hfirst
      obtain ⟨v, hv, hyv⟩ := hjump y (others.getLast hne) (by rwa [hy])
      have huy : col u = col y :=
        bool_two_steps (hproper s u hsu).symm (hproper s y hsy)
      have huv : col u ≠ col v := by rw [huy]; exact hproper y v hyv
      have hq := chain_layers hproper hlayer hopposite hjump others
        (Finset.nodup_toList _) hne u v hu hv huv
      have hq' : PathOn G (fun z => ¬ f z = f s) u v := by
        simpa [others] using hq
      exact splice_first_edge hsy p hp hps hq' hsu hyv.symm
  · let middle := ((Finset.univ.erase (f s)).erase (f t)).toList
    let layers := f s :: middle ++ [f t]
    have hnd : layers.Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨by simp [middle, hsame], ?_⟩
      apply List.nodup_append.mpr
      refine ⟨Finset.nodup_toList _, by simp, ?_⟩
      intro a ha b hb
      have hb' : b = f t := by simpa using hb
      subst b
      have ha' : a ≠ f t ∧ a ≠ f s := by simpa [middle] using ha
      exact ha'.1
    obtain ⟨p, hp, hps⟩ := chain_layers hproper hlayer hopposite hjump layers hnd
      (by simp [layers]) s t (by simp [layers]) (by simp [layers]) hst
    refine ⟨p, hp.isHamiltonian_of_mem ?_⟩
    intro z
    apply (hps z).mpr
    simp [layers, middle]
    tauto

end Layers

section Permutations

open Equiv Equiv.Perm

/-- Relabel the permutations in the layer whose entry in position `0` is `i`. -/
def layerEmbed (n : ℕ) (i : Fin (n + 1)) (u : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  decomposeFin.symm (i, u)

@[simp] lemma decompose_layerEmbed (n : ℕ) (i : Fin (n + 1)) (u : Perm (Fin n)) :
    decomposeFin (layerEmbed n i u) = (i, u) := by
  simp [layerEmbed]

@[simp] lemma layerEmbed_coords {n : ℕ} (s : Perm (Fin (n + 1))) :
    layerEmbed n (decomposeFin s).1 (decomposeFin s).2 = s := by
  simp [layerEmbed]

lemma layerEmbed_injective (n : ℕ) (i : Fin (n + 1)) :
    Function.Injective (layerEmbed n i) := by
  intro u v h
  have := congrArg (fun s => (decomposeFin s).2) h
  simpa using this

/-- The layer embedding preserves and reflects adjacency. The decomposition
identity used here is the axiom-free `ct_weld_adj` from `ColemanDefs.lean`. -/
lemma layer_adj {n : ℕ} (i : Fin (n + 1)) (u v : Perm (Fin n)) :
    (CompleteTranspositionGraph (n + 1)).Adj (layerEmbed n i u) (layerEmbed n i v) ↔
      (CompleteTranspositionGraph n).Adj u v := by
  rw [← ct_weld_adj]
  simp only [decompose_layerEmbed, weldGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h.elim (fun h => h.2) (fun h => (h.1 rfl).elim)
    · exact h.elim (fun h => h.2.symm) (fun h => (h.1 rfl).elim)
  · intro h
    refine ⟨?_, Or.inl (Or.inl ⟨trivial, h⟩)⟩
    intro heq
    exact (CompleteTranspositionGraph n).ne_of_adj h (congrArg Prod.snd heq)

def layerHom (n : ℕ) (i : Fin (n + 1)) :
    CompleteTranspositionGraph n →g CompleteTranspositionGraph (n + 1) where
  toFun := layerEmbed n i
  map_rel' := (layer_adj i _ _).mpr

-- Adapted from the small `layerColor_ne_iff` lemma in
-- `BrualdiLean/RealizationGraph/BipartiteDirect.lean`.
/-- Relabeling a layer multiplies every sign by the same constant sign. -/
lemma layerColor_ne_iff (n : ℕ) (i : Fin (n + 1)) (u v : Perm (Fin n)) :
    CompleteTranspositionColor (n + 1) (layerEmbed n i u) ≠
        CompleteTranspositionColor (n + 1) (layerEmbed n i v) ↔
      CompleteTranspositionColor n u ≠ CompleteTranspositionColor n v := by
  simp only [CompleteTranspositionColor, layerEmbed, decomposeFin.symm_sign]
  by_cases hi : i = 0 <;>
    rcases Int.units_eq_one_or (Perm.sign u) with hu | hu <;>
    rcases Int.units_eq_one_or (Perm.sign v) with hv | hv <;>
    simp [hi, hu, hv]

/-- Claim (i): the induction hypothesis supplies a spanning path in each layer. -/
lemma layer_path {n : ℕ}
    (hIH : IsHamLaceable (CompleteTranspositionGraph n) (CompleteTranspositionColor n))
    (i : Fin (n + 1)) (s t : Perm (Fin (n + 1)))
    (hs : (decomposeFin s).1 = i) (ht : (decomposeFin t).1 = i)
    (hst : CompleteTranspositionColor (n + 1) s ≠ CompleteTranspositionColor (n + 1) t) :
    PathOn (CompleteTranspositionGraph (n + 1)) (fun z => (decomposeFin z).1 = i) s t := by
  let u := (decomposeFin s).2
  let v := (decomposeFin t).2
  have hsu : layerEmbed n i u = s := by
    rw [← hs]
    exact layerEmbed_coords s
  have htv : layerEmbed n i v = t := by
    rw [← ht]
    exact layerEmbed_coords t
  have huv : CompleteTranspositionColor n u ≠ CompleteTranspositionColor n v := by
    rw [← layerColor_ne_iff n i u v, hsu, htv]
    exact hst
  obtain ⟨p, hp⟩ := hIH u v huv
  refine ⟨(p.map (layerHom n i)).copy hsu htv, ?_, ?_⟩
  · simpa only [Walk.isPath_copy] using
      Walk.map_isPath_of_injective (layerEmbed_injective n i) hp.isPath
  · intro z
    rw [Walk.support_copy, Walk.support_map]
    constructor
    · rintro hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact congrArg Prod.fst (decompose_layerEmbed n i w)
    · intro hz
      refine List.mem_map.mpr ⟨(decomposeFin z).2, hp.mem_support _, ?_⟩
      change layerEmbed n i (decomposeFin z).2 = z
      rw [← hz]
      exact layerEmbed_coords z

/-- Right multiplication by a nontrivial transposition is an edge. -/
lemma adj_mul_swap {a : ℕ} (s : Perm (Fin a)) {i j : Fin a} (hij : i ≠ j) :
    (CompleteTranspositionGraph a).Adj s (s * swap i j) := by
  rw [CompleteTranspositionGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hij (Equiv.mul_swap_eq_iff.mp h.symm), Or.inl ?_⟩
  exact ⟨i, j, hij, by simp⟩

/-- Both parity classes are inhabited, witnessed by one fixed transposition.
This replaces the paper's appeal to connectedness and the size of the layer. -/
lemma opposite_vertex {a : ℕ} (ha : 2 ≤ a) (s : Perm (Fin a)) :
    ∃ t, CompleteTranspositionColor a s ≠ CompleteTranspositionColor a t := by
  let i : Fin a := ⟨0, by omega⟩
  let j : Fin a := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  exact ⟨s * swap i j, completeTransposition_balanced a _ _ (adj_mul_swap s hij)⟩

lemma layer_opposite {n : ℕ} (hn : 2 ≤ n) (s : Perm (Fin (n + 1))) :
    ∃ e, (decomposeFin e).1 = (decomposeFin s).1 ∧
      CompleteTranspositionColor (n + 1) s ≠ CompleteTranspositionColor (n + 1) e := by
  obtain ⟨v, hv⟩ := opposite_vertex hn (decomposeFin s).2
  refine ⟨layerEmbed n (decomposeFin s).1 v, by simp, ?_⟩
  have h := (layerColor_ne_iff n (decomposeFin s).1 (decomposeFin s).2 v).mpr hv
  simpa only [layerEmbed_coords] using h

/-- The paper's cross-layer neighbor `μ_j(s)`, with position `0` distinguished.
The construction uses its adjacency and destination layer; uniqueness is unnecessary
and is not asserted separately here. -/
def jumpTo {n : ℕ} (s : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Perm (Fin (n + 1)) := s * swap 0 (s⁻¹ j)

lemma jumpTo_layer {n : ℕ} (s : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (decomposeFin (jumpTo s j)).1 = j := by
  rw [decomposeFin_fst]
  exact mul_swap_zero_apply_zero s j

lemma jumpTo_adj {n : ℕ} {s : Perm (Fin (n + 1))} {j : Fin (n + 1)}
    (hj : (decomposeFin s).1 ≠ j) :
    (CompleteTranspositionGraph (n + 1)).Adj s (jumpTo s j) := by
  apply adj_mul_swap
  intro h
  apply hj
  rw [decomposeFin_fst, h]
  simp

/-- The induction step of Proposition 3.3. -/
lemma laceable_succ {n : ℕ} (hn : 2 ≤ n)
    (hIH : IsHamLaceable (CompleteTranspositionGraph n) (CompleteTranspositionColor n)) :
    IsHamLaceable (CompleteTranspositionGraph (n + 1))
      (CompleteTranspositionColor (n + 1)) := by
  letI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply layered_laceable (f := fun s => (decomposeFin s).1)
    (completeTransposition_balanced (n + 1)) (layer_path hIH) (layer_opposite hn)
  intro s j hj
  exact ⟨jumpTo s j, jumpTo_layer s j, jumpTo_adj hj⟩

/-- The base case `CT₂ = K₂`, using the two-vertex lemma from `ColemanDefs.lean`. -/
lemma laceable_two :
    IsHamLaceable (CompleteTranspositionGraph 2) (CompleteTranspositionColor 2) := by
  apply laceable_card_two
  · simp [Fintype.card_perm]
  · exact ⟨1, 1 * swap (0 : Fin 2) 1, adj_mul_swap 1 (by decide)⟩

lemma laceable (a : ℕ) (ha : 2 ≤ a) :
    IsHamLaceable (CompleteTranspositionGraph a) (CompleteTranspositionColor a) := by
  induction a with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · exact laceable_succ hn (ih hn)
    · have hn1 : n = 1 := by omega
      subst n
      exact laceable_two

/-- A Hamilton path starting at any vertex reaches every vertex, so laceability
with both colors inhabited also supplies the connectedness required by `IsHL`. -/
lemma connected (a : ℕ) (ha : 2 ≤ a)
    (hlace : IsHamLaceable (CompleteTranspositionGraph a) (CompleteTranspositionColor a)) :
    (CompleteTranspositionGraph a).Connected := by
  refine { preconnected := ?_ }
  intro s t
  obtain ⟨u, hu⟩ := opposite_vertex ha s
  obtain ⟨p, hp⟩ := hlace s u hu
  exact (p.takeUntil t (hp.mem_support t)).reachable

end Permutations

end CT

/-- **Proposition 3.3.** For `a ≥ 2`, the complete transposition graph `CT_a`
is Hamilton-laceable, by the layer induction printed in Section 3. -/
theorem proposition33 : Proposition33 := by
  intro a ha
  have hlace := CT.laceable a ha
  exact ⟨CT.connected a ha hlace, CompleteTranspositionColor a,
    completeTransposition_balanced a, hlace⟩

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.proposition33
