/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Defs
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Theorem 2.3 (Naddef and Pulleyblank)

`naddef_pulleyblank_proof` proves the exact statement of Theorem 2.3 of the paper:
every finite matroid basis graph is a hypercube or Hamilton-connected. This is Naddef and
Pulleyblank (1981), Corollary 3.3.2. No cited theorem is assumed.

## Proof route

A bridge from finset basis families to Mathlib matroids gives equal base sizes and symmetric
exchange, the latter from circuit-cocircuit orthogonality. A coordinate with both values splits
the bases into two strictly smaller faces. Each vertex has a crossing neighbor (N); distinct
crossing neighbors of a vertex are adjacent (T); and a crossing edge extends across an edge
within either face to an edge or a square (S1 and S0). `GraphSplit` records these verified
properties at the graph boundary.

For bipartite basis graphs, (T) makes the crossing neighbors unique, and (S1) and (S0) show that
the resulting matching is a graph isomorphism of the faces. The whole graph is their Cartesian
prism. Induction on the number of bases therefore identifies every bipartite basis graph with
a cube, independently of Hamilton-connectedness.

The main induction uses a coordinate in the directed difference of the requested endpoints.
The endpoints then lie in opposite smaller faces. Singleton faces are handled by a Hamilton
path from the other endpoint followed by a crossing edge. Two nontrivial Hamilton-connected
faces use `hamPath_of_hamConnected_faces`, whose symmetric-exchange proof is retained below.
For a Hamilton-connected face and a cube face, (N) and (T) give a crossing edge with the required
endpoints. For two cube faces, failure of a crossing edge between the far parity classes also
forbids edges between the near parity classes: apply (S1) to two neighbors and then (T).
The two face colorings would consequently color the whole graph, a contradiction. The two face
Hamilton paths are joined across the compatible crossing edge.

Cube parity is defined by recursive xor. Cube laceability follows by induction from the snake
construction copied from `InterchangeV5/Products.lean`; small cubes are complete, and two distinct
coordinate flips give two neighbors in dimensions at least two.

## Differences from the published proof

This is a direct finite-matroid proof of Corollary 3.3.2, without constructing the basis polytope,
separators, or two-valued components. The containing face retains the split element in every
base, so the induction measure is the number of bases, not the ground-set size. Symmetric
exchange proves the Hamilton-connected-face case directly by union-intersection cancellation.
The mixed and two-cube cases use the crossing properties and Boolean colorings above. In the
two-cube case, (T) supplies the adjacency contradiction directly, without another exchange-set
calculation. The independent bipartite classification avoids needing a separate theorem that
bipartite Hamilton-connected graphs have at most two vertices.

The earlier small-base, constant-coordinate, connectivity, and midpoint-property results are
retained. The midpoint property is the incidence-vector form of NP (1981), Theorem 3.3.1.
Copied helpers name their source files. Only `InterchangeV5.Defs` and Mathlib are imported, and
the axiom traces at the end check the main theorem and the principal intermediate results.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

namespace Lit.NP

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The finset basis axiom gives Mathlib's set-valued exchange axiom. -/
theorem set_exchange (B : BaseFamily α) :
    Matroid.ExchangeProperty (fun X : Set α => ∃ A : Finset α, B.Base A ∧ ↑A = X) := by
  rintro _ _ ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩ e ⟨heA, heC⟩
  obtain ⟨f, hfC, hfA, hD⟩ := B.exchange hA hC heA heC
  refine ⟨f, ⟨hfC, hfA⟩, insert f (A.erase e), hD, ?_⟩
  simp

/-- View a finite basis family as a Mathlib matroid on the entire ambient type. -/
noncomputable def toMatroid (B : BaseFamily α) : Matroid α :=
  Matroid.ofExistsFiniteIsBase Set.univ
    (fun X => ∃ A : Finset α, B.Base A ∧ ↑A = X)
    (by obtain ⟨A, hA⟩ := B.exists_base; exact ⟨↑A, ⟨A, hA, rfl⟩, A.finite_toSet⟩)
    (set_exchange B) (by simp)

@[scoped simp] theorem toMatroid_isBase (B : BaseFamily α) (A : Finset α) :
    (toMatroid B).IsBase ↑A ↔ B.Base A := by
  change (∃ C : Finset α, B.Base C ∧ (C : Set α) = ↑A) ↔ B.Base A
  simp

/-- All bases have equal cardinality, with no rank assumption added to `BaseFamily`. -/
theorem card_eq (B : BaseFamily α) {A C : Finset α}
    (hA : B.Base A) (hC : B.Base C) : A.card = C.card := by
  have h := ((toMatroid_isBase B A).2 hA).ncard_eq_ncard_of_isBase
    ((toMatroid_isBase B C).2 hC)
  simpa using h

/-- The two directed differences have the same cardinality. -/
theorem sdiff_card_eq (B : BaseFamily α) {A C : Finset α}
    (hA : B.Base A) (hC : B.Base C) : (A \ C).card = (C \ A).card := by
  have h := card_eq B hA hC
  have h₁ := Finset.card_sdiff_add_card_inter A C
  have h₂ := Finset.card_sdiff_add_card_inter C A
  rw [Finset.inter_comm C A] at h₂
  omega

/-- Symmetric basis exchange, obtained from circuit-cocircuit orthogonality. -/
theorem symmetric_exchange (B : BaseFamily α) {A C : Finset α} {e : α}
    (hA : B.Base A) (hC : B.Base C) (heA : e ∈ A) (heC : e ∉ C) :
    ∃ f ∈ C, f ∉ A ∧ B.Base (insert f (A.erase e)) ∧
      B.Base (insert e (C.erase f)) := by
  let M := toMatroid B
  have hAM : M.IsBase ↑A := (toMatroid_isBase B A).2 hA
  have hCM : M.IsBase ↑C := (toMatroid_isBase B C).2 hC
  have heE : e ∈ M.E := hAM.subset_ground heA
  have hc := hCM.fundCircuit_isCircuit heE heC
  have hd := M.fundCocircuit_isCocircuit heA hAM
  have hnontriv := hc.isCocircuit_inter_nontrivial hd
    ⟨e, M.mem_fundCircuit e ↑C, M.mem_fundCocircuit e ↑A⟩
  obtain ⟨f, ⟨hfCircuit, hfCocircuit⟩, hfe⟩ := hnontriv.exists_ne e
  have hfC : f ∈ C :=
    (Set.mem_insert_iff.1 (M.fundCircuit_subset_insert e ↑C hfCircuit)).resolve_left hfe
  have hfOutside : f ∈ M.E ∧ f ∉ (A : Set α) :=
    (Set.mem_insert_iff.1 (M.fundCocircuit_subset_insert_compl e ↑A hfCocircuit)).resolve_left hfe
  have hswapA := hAM.exchange_isBase_of_indep' heA hfOutside.2
    ((hAM.indep.mem_fundCircuit_iff (by rw [hAM.closure_eq]; exact hfOutside.1)
      hfOutside.2).1 (hAM.mem_fundCocircuit_iff_mem_fundCircuit.1 hfCocircuit))
  have hswapC := hCM.exchange_isBase_of_indep' hfC heC
    ((hCM.indep.mem_fundCircuit_iff (by rw [hCM.closure_eq]; exact heE)
      heC).1 hfCircuit)
  refine ⟨f, hfC, hfOutside.2, (toMatroid_isBase B _).1 ?_,
    (toMatroid_isBase B _).1 ?_⟩
  · simpa [Finset.coe_insert, Finset.coe_erase, Set.insert_sdiff_singleton_comm hfe] using hswapA
  · simpa [Finset.coe_insert, Finset.coe_erase,
      Set.insert_sdiff_singleton_comm hfe.symm] using hswapC

/-- The directed difference used in the definition is already symmetric on bases. -/
theorem adj_iff (B : BaseFamily α) (X Y : {A : Finset α // B.Base A}) :
    (basisGraph B).Adj X Y ↔ (X.val \ Y.val).card = 1 := by
  change (X ≠ Y ∧ ((X.val \ Y.val).card = 1 ∨ (Y.val \ X.val).card = 1)) ↔ _
  rw [sdiff_card_eq B Y.property X.property]
  constructor
  · tauto
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp at h

omit [Fintype α] in
/-- Removing an element of a base and adding a new one gives precisely one lost element.
Adapted from `InterchangeV5/Matroid.lean`, `Matroid.sdiff_exchange`. -/
theorem sdiff_exchange {A : Finset α} {e f : α} (he : e ∈ A) (hf : f ∉ A) :
    A \ insert f (A.erase e) = {e} := by
  have hef : e ≠ f := by rintro rfl; exact hf he
  ext a
  by_cases ha : a = e <;> simp_all

/-- An exchange really is an edge of the basis graph. -/
theorem exchange_adj (B : BaseFamily α) {A : Finset α} {e f : α}
    (hA : B.Base A) (he : e ∈ A) (hf : f ∉ A)
    (hD : B.Base (insert f (A.erase e))) :
    (basisGraph B).Adj ⟨A, hA⟩ ⟨insert f (A.erase e), hD⟩ := by
  rw [adj_iff, sdiff_exchange he hf]
  simp

/-- Recover the exchanged elements from adjacency.
Adapted from `InterchangeV5/Matroid.lean`, `Matroid.exchange_of_sdiff_one`. -/
theorem adj_iff_exchange (B : BaseFamily α) (X Y : {A : Finset α // B.Base A}) :
    (basisGraph B).Adj X Y ↔
      ∃ e ∈ X.val, ∃ f ∉ X.val, Y.val = insert f (X.val.erase e) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 ((adj_iff B X Y).1 h)
    obtain ⟨f, hf⟩ := Finset.card_eq_one.1 ((adj_iff B Y X).1 h.symm)
    have heX : e ∈ X.val ∧ e ∉ Y.val := by
      have hh : e ∈ X.val \ Y.val := by simp [he]
      exact Finset.mem_sdiff.1 hh
    have hfY : f ∈ Y.val ∧ f ∉ X.val := by
      have hh : f ∈ Y.val \ X.val := by simp [hf]
      exact Finset.mem_sdiff.1 hh
    refine ⟨e, heX.1, f, hfY.2, ?_⟩
    ext a
    have h₁ : (a ∈ X.val ∧ a ∉ Y.val) ↔ a = e := by
      simpa using Finset.ext_iff.1 he a
    have h₂ : (a ∈ Y.val ∧ a ∉ X.val) ↔ a = f := by
      simpa using Finset.ext_iff.1 hf a
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  · rintro ⟨e, he, f, hf, hY⟩
    rw [adj_iff, hY, sdiff_exchange he hf]
    simp

/-- Distinct bases have a nonempty directed difference. -/
theorem sdiff_nonempty (B : BaseFamily α) (X Y : {A : Finset α // B.Base A})
    (hXY : X ≠ Y) : (X.val \ Y.val).Nonempty := by
  rw [Finset.sdiff_nonempty]
  intro hsub
  apply hXY
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (card_eq B Y.property X.property).le)

omit [Fintype α] in
/-- Exchanging toward a target reduces the directed difference by exactly one. -/
theorem exchange_sdiff {A C : Finset α} {e f : α} (hfC : f ∈ C) :
    insert f (A.erase e) \ C = (A \ C).erase e := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨rfl | h, hn⟩
    · exact (hn hfC).elim
    · exact ⟨h.1, h.2, hn⟩
  · rintro ⟨hne, hA, hn⟩
    exact ⟨Or.inr ⟨hne, hA⟩, hn⟩

/-- Basis exchange constructs a walk of length exactly the directed difference. -/
theorem exists_walk_length (B : BaseFamily α) (X Y : {A : Finset α // B.Base A}) :
    ∃ p : (basisGraph B).Walk X Y, p.length = (X.val \ Y.val).card := by
  classical
  induction hn : (X.val \ Y.val).card using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hXY : X = Y
    · subst Y
      exact ⟨.nil, by simpa using hn⟩
    obtain ⟨e, he⟩ := sdiff_nonempty B X Y hXY
    obtain ⟨f, hfY, hfX, hZ⟩ := B.exchange X.property Y.property
      (Finset.mem_sdiff.1 he).1 (Finset.mem_sdiff.1 he).2
    let Z : {A : Finset α // B.Base A} := ⟨insert f (X.val.erase e), hZ⟩
    have hdiff : (Z.val \ Y.val).card + 1 = (X.val \ Y.val).card := by
      change (insert f (X.val.erase e) \ Y.val).card + 1 = _
      rw [exchange_sdiff hfY]
      exact Finset.card_erase_add_one he
    obtain ⟨p, hp⟩ := ih (Z.val \ Y.val).card (by omega) Z rfl
    refine ⟨.cons (exchange_adj B X.property (Finset.mem_sdiff.1 he).1 hfX hZ) p, ?_⟩
    simpa [hp, hn] using hdiff

/-- Every basis graph is connected; this includes the one-base case. -/
theorem connected (B : BaseFamily α) : (basisGraph B).Connected := by
  obtain ⟨A, hA⟩ := B.exists_base
  letI : Nonempty {A : Finset α // B.Base A} := ⟨⟨A, hA⟩⟩
  refine ⟨fun X Y => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_length B X Y
  exact ⟨p⟩

/-- Keep one nonempty coordinate face on the same ground type. The containing face is the
contraction face with the contracted element retained in every base. -/
def face (B : BaseFamily α) (e : α) (b : Bool)
    (hne : ∃ A, B.Base A ∧ (e ∈ A ↔ b = true)) : BaseFamily α where
  Base A := B.Base A ∧ (e ∈ A ↔ b = true)
  exists_base := hne
  exchange := by
    rintro A C a ⟨hA, heA⟩ ⟨hC, heC⟩ haA haC
    obtain ⟨f, hfC, hfA, hD⟩ := B.exchange hA hC haA haC
    have hea : e ≠ a := by
      rintro rfl
      exact haC (heC.2 (heA.1 haA))
    have hef : e ≠ f := by
      rintro rfl
      exact hfA (heA.2 (heC.1 hfC))
    exact ⟨f, hfC, hfA, hD, by simpa [hea, hef] using heA⟩

/-- The inclusion of a coordinate face preserves and reflects adjacency. -/
def faceEmbedding (B : BaseFamily α) (e : α) (b : Bool)
    (hne : ∃ A, B.Base A ∧ (e ∈ A ↔ b = true)) :
    basisGraph (face B e b hne) ↪g basisGraph B where
  toFun X := ⟨X.val, X.property.1⟩
  inj' := by
    intro X Y h
    exact Subtype.ext (congrArg (fun Z : {A : Finset α // B.Base A} => Z.val) h)
  map_rel_iff' := by intro X Y; simp only [adj_iff]; rfl

noncomputable local instance vertexFintype (B : BaseFamily α) :
    Fintype {A : Finset α // B.Base A} := Fintype.ofFinite _

/-- Both faces are smaller whenever the chosen coordinate takes both values. -/
theorem face_card_lt (B : BaseFamily α) (e : α) (b : Bool)
    (hne : ∃ A, B.Base A ∧ (e ∈ A ↔ b = true))
    (hopp : ∃ C, B.Base C ∧ ¬ (e ∈ C ↔ b = true)) :
    Fintype.card {A : Finset α // (face B e b hne).Base A} <
      Fintype.card {A : Finset α // B.Base A} := by
  obtain ⟨C, hC, hc⟩ := hopp
  refine Fintype.card_lt_of_injective_of_notMem (faceEmbedding B e b hne)
    (faceEmbedding B e b hne).injective (b := ⟨C, hC⟩) ?_
  rintro ⟨X, hX⟩
  have hXC : X.val = C := congrArg Subtype.val hX
  exact hc (hXC ▸ X.property.2)

/-- Every base containing the split element has a neighbor avoiding it. -/
theorem neighbor_avoiding (B : BaseFamily α) (e : α)
    (havoid : ∃ C, B.Base C ∧ e ∉ C) (X : {A : Finset α // B.Base A})
    (heX : e ∈ X.val) :
    ∃ Y : {A : Finset α // B.Base A}, e ∉ Y.val ∧ (basisGraph B).Adj X Y := by
  obtain ⟨C, hC, heC⟩ := havoid
  obtain ⟨f, _, hfX, hY⟩ := B.exchange X.property hC heX heC
  have hef : e ≠ f := by rintro rfl; exact hfX heX
  exact ⟨⟨insert f (X.val.erase e), hY⟩, by simp [hef],
    exchange_adj B X.property heX hfX hY⟩

/-- Every base avoiding the split element has a neighbor containing it. -/
theorem neighbor_containing (B : BaseFamily α) (e : α)
    (hcontain : ∃ C, B.Base C ∧ e ∈ C) (X : {A : Finset α // B.Base A})
    (heX : e ∉ X.val) :
    ∃ Y : {A : Finset α // B.Base A}, e ∈ Y.val ∧ (basisGraph B).Adj X Y := by
  obtain ⟨C, hC, heC⟩ := hcontain
  obtain ⟨f, hfX, _, _, hY⟩ := symmetric_exchange B hC X.property heC heX
  exact ⟨⟨insert e (X.val.erase f), hY⟩, Finset.mem_insert_self _ _,
    exchange_adj B X.property hfX heX hY⟩

/-- A crossing edge removes exactly the split element from its containing endpoint. -/
theorem crossing_adj_iff (B : BaseFamily α) (e : α)
    (X Y : {A : Finset α // B.Base A}) (heX : e ∈ X.val) (heY : e ∉ Y.val) :
    (basisGraph B).Adj X Y ↔
      ∃ f ∈ Y.val, f ∉ X.val ∧ Y.val = insert f (X.val.erase e) := by
  constructor
  · intro h
    obtain ⟨a, haX, f, hfX, hY⟩ := (adj_iff_exchange B X Y).1 h
    have hea : e = a := by
      by_contra hne
      apply heY
      rw [hY]
      simp [hne, heX]
    subst a
    exact ⟨f, by simp [hY], hfX, hY⟩
  · rintro ⟨f, _, hfX, hY⟩
    exact (adj_iff_exchange B X Y).2 ⟨e, heX, f, hfX, hY⟩

omit [Fintype α] in
/-- Symmetric exchange preserves the union and intersection of its two bases. -/
theorem exchange_union_inter {A C : Finset α} {e f : α}
    (heA : e ∈ A) (heC : e ∉ C) (hfA : f ∉ A) (hfC : f ∈ C) :
    insert f (A.erase e) ∪ insert e (C.erase f) = A ∪ C ∧
      insert f (A.erase e) ∩ insert e (C.erase f) = A ∩ C := by
  have hef : e ≠ f := by rintro rfl; exact hfA heA
  constructor <;> ext a <;>
    by_cases hae : a = e <;> by_cases haf : a = f <;> simp_all

/-- Nonadjacent distinct bases have a different pair with the same union and intersection.
This is the finset form of the midpoint property in Naddef--Pulleyblank (1981), Theorem 3.3.1. -/
theorem alternative_pair (B : BaseFamily α) (X Y : {A : Finset α // B.Base A})
    (hXY : X ≠ Y) (hnot : ¬ (basisGraph B).Adj X Y) :
    ∃ U V : {A : Finset α // B.Base A},
      U ≠ X ∧ U ≠ Y ∧ V ≠ X ∧ V ≠ Y ∧ U ≠ V ∧
      U.val ∪ V.val = X.val ∪ Y.val ∧ U.val ∩ V.val = X.val ∩ Y.val := by
  obtain ⟨e, he⟩ := sdiff_nonempty B X Y hXY
  obtain ⟨heX, heY⟩ := Finset.mem_sdiff.1 he
  obtain ⟨f, hfY, hfX, hU, hV⟩ := symmetric_exchange B X.property Y.property heX heY
  let U : {A : Finset α // B.Base A} := ⟨insert f (X.val.erase e), hU⟩
  let V : {A : Finset α // B.Base A} := ⟨insert e (Y.val.erase f), hV⟩
  have hXU : (basisGraph B).Adj X U := exchange_adj B X.property heX hfX hU
  have hYV : (basisGraph B).Adj Y V := exchange_adj B Y.property hfY heY hV
  have hef : e ≠ f := by rintro rfl; exact hfX heX
  refine ⟨U, V, hXU.ne.symm, ?_, ?_, hYV.ne.symm, ?_,
    (exchange_union_inter heX heY hfX hfY).1, (exchange_union_inter heX heY hfX hfY).2⟩
  · rintro rfl
    exact hnot hXU
  · rintro rfl
    exact hnot hYV.symm
  · intro hUV
    have heU : e ∉ U.val := by simp [U, hef]
    have heV : e ∈ V.val := Finset.mem_insert_self _ _
    exact heU (hUV ▸ heV)

/-- An edge cannot admit an alternative pair of bases with the same union and intersection. -/
theorem adjacent_pair_rigid (B : BaseFamily α) (X Y U V : {A : Finset α // B.Base A})
    (hXY : (basisGraph B).Adj X Y)
    (hunion : U.val ∪ V.val = X.val ∪ Y.val)
    (hinter : U.val ∩ V.val = X.val ∩ Y.val) : U = X ∨ U = Y := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 ((adj_iff B X Y).1 hXY)
  have hcommon : X.val ∩ Y.val ⊆ U.val := by
    rw [← hinter]
    exact Finset.inter_subset_left
  have hUunion : U.val ⊆ X.val ∪ Y.val := by
    rw [← hunion]
    exact Finset.subset_union_left
  by_cases heU : e ∈ U.val
  · left
    apply Subtype.ext
    symm
    apply Finset.eq_of_subset_of_card_le ?_ (card_eq B U.property X.property).le
    intro a ha
    by_cases haY : a ∈ Y.val
    · exact hcommon (Finset.mem_inter.2 ⟨ha, haY⟩)
    have hae : a = e := by
      have : a ∈ X.val \ Y.val := Finset.mem_sdiff.2 ⟨ha, haY⟩
      simpa [he] using this
    exact hae ▸ heU
  · right
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le ?_ (card_eq B Y.property U.property).le
    intro a ha
    rcases Finset.mem_union.1 (hUunion ha) with haX | haY
    · by_contra haY
      have hae : a = e := by
        have : a ∈ X.val \ Y.val := Finset.mem_sdiff.2 ⟨haX, haY⟩
        simpa [he] using this
      exact heU (hae ▸ ha)
    · exact haY

/-- In a containing base with a unique neighbor across the split, the added element belongs
to every avoiding base. This is the matroid form of the unique-neighbor control in NP Lemma 2.4. -/
theorem unique_neighbor_avoiding (B : BaseFamily α) (e : α)
    (X Y : {A : Finset α // B.Base A}) (heX : e ∈ X.val) (heY : e ∉ Y.val)
    (hXY : (basisGraph B).Adj X Y)
    (hunique : ∀ Z : {A : Finset α // B.Base A},
      e ∉ Z.val → (basisGraph B).Adj X Z → Z = Y) :
    ∃ f ∉ X.val, Y.val = insert f (X.val.erase e) ∧
      ∀ Z : {A : Finset α // B.Base A}, e ∉ Z.val → f ∈ Z.val := by
  obtain ⟨f, hfY, hfX, hY⟩ := (crossing_adj_iff B e X Y heX heY).1 hXY
  refine ⟨f, hfX, hY, ?_⟩
  intro Z heZ
  obtain ⟨g, hgZ, hgX, hD⟩ := B.exchange X.property Z.property heX heZ
  let D : {A : Finset α // B.Base A} := ⟨insert g (X.val.erase e), hD⟩
  have heg : e ≠ g := by rintro rfl; exact hgX heX
  have hDY := hunique D (by simp [D, heg]) (exchange_adj B X.property heX hgX hD)
  have hfD : f ∈ D.val := hDY ▸ hfY
  have hfg : f = g := by
    simpa [D, hfX] using hfD
  exact hfg ▸ hgZ

/-- The dual unique-neighbor control: the removed element is absent from every containing base. -/
theorem unique_neighbor_containing (B : BaseFamily α) (e : α)
    (X Y : {A : Finset α // B.Base A}) (heX : e ∉ X.val) (heY : e ∈ Y.val)
    (hXY : (basisGraph B).Adj X Y)
    (hunique : ∀ Z : {A : Finset α // B.Base A},
      e ∈ Z.val → (basisGraph B).Adj X Z → Z = Y) :
    ∃ f ∈ X.val, Y.val = insert e (X.val.erase f) ∧
      ∀ Z : {A : Finset α // B.Base A}, e ∈ Z.val → f ∉ Z.val := by
  obtain ⟨f, hfX, hfY, hX⟩ := (crossing_adj_iff B e Y X heY heX).1 hXY.symm
  have hY : Y.val = insert e (X.val.erase f) := by
    rw [hX]
    simp [hfY, Finset.insert_erase heY]
  refine ⟨f, hfX, hY, ?_⟩
  intro Z heZ
  obtain ⟨g, hgX, hgZ, _, hD⟩ := symmetric_exchange B Z.property X.property heZ heX
  let D : {A : Finset α // B.Base A} := ⟨insert e (X.val.erase g), hD⟩
  have hDY := hunique D (Finset.mem_insert_self _ _)
    (exchange_adj B X.property hgX heX hD)
  have hfD : f ∉ D.val := hDY ▸ hfY
  have hfg : f = g := by
    by_contra hfg
    exact hfD (by simp [D, hfg, hfX])
  exact hfg ▸ hgZ

/-- Distinct bases with no edge force at least four distinct bases, by symmetric exchange. -/
theorem four_le_of_nonadjacent (B : BaseFamily α)
    (X Y : {A : Finset α // B.Base A}) (hXY : X ≠ Y) (hnot : ¬ (basisGraph B).Adj X Y) :
    4 ≤ Fintype.card {A : Finset α // B.Base A} := by
  classical
  obtain ⟨U, V, hUX, hUY, hVX, hVY, hUV, _, _⟩ := alternative_pair B X Y hXY hnot
  have hfour : ({X, Y, U, V} : Finset {A : Finset α // B.Base A}).card = 4 := by
    simp [hXY, hUX.symm, hUY.symm, hVX.symm, hVY.symm, hUV]
  have hle := Finset.card_le_univ ({X, Y, U, V} : Finset {A : Finset α // B.Base A})
  omega

/-- The induction's small basis graphs are complete. -/
theorem complete_of_card_le_three (B : BaseFamily α)
    (hcard : Fintype.card {A : Finset α // B.Base A} ≤ 3) : basisGraph B = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro X Y hXY
  by_contra hnot
  have := four_le_of_nonadjacent B X Y hXY hnot
  omega

/-- A list without repeated vertices is a walk in the complete graph.
Copied from `RealizationGraph/ConeRook.lean`, `nodup_isChain_complete`. -/
theorem nodup_isChain_complete {V : Type} : ∀ {l : List V}, l.Nodup →
    l.IsChain (SimpleGraph.completeGraph V).Adj
  | [], _ => .nil
  | [_], _ => .singleton _
  | x :: y :: zs, h => by
      exact .cons_cons (by
        simpa using fun hxy => (List.nodup_cons.mp h).1 (by simp [hxy]))
        (nodup_isChain_complete (List.nodup_cons.mp h).2)

/-- Every finite complete graph is Hamilton-connected.
Adapted from `RealizationGraph/ConeRook.lean`, `completeGraph_hamConnected`. -/
theorem complete_hamConnected {V : Type} [Finite V] [DecidableEq V] :
    Brualdi.Ledger.IsHamConnected (SimpleGraph.completeGraph V) := by
  letI := Fintype.ofFinite V
  intro u v huv
  let route : List V := u :: (((Finset.univ.erase u).erase v).toList ++ [v])
  have hrouteNe : route ≠ [] := by simp [route]
  have hrouteNodup : route.Nodup := by
    rw [show route = u :: (((Finset.univ.erase u).erase v).toList ++ [v]) from rfl,
      List.nodup_cons]
    refine ⟨by simp [huv], ?_⟩
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst y
    subst x
    simp at hx
  have hrouteChain : route.IsChain (SimpleGraph.completeGraph V).Adj :=
    nodup_isChain_complete hrouteNodup
  have hhead : route.head hrouteNe = u := by simp [route]
  have hlast : route.getLast hrouteNe = v := by simp [route]
  let P : (SimpleGraph.completeGraph V).Walk u v :=
    (SimpleGraph.Walk.ofSupport route hrouteNe hrouteChain).copy hhead hlast
  refine ⟨P, ?_⟩
  have hPpath : P.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa [P, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_ofSupport] using hrouteNodup)
  apply hPpath.isHamiltonian_of_mem
  intro z
  have hz : z ∈ route := by
    by_cases hzu : z = u
    · simp [route, hzu]
    by_cases hzv : z = v
    · simp [route, hzv]
    · simp [route, hzu, hzv]
  simpa [P, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport] using hz

/-- If every coordinate is constant on the bases, there is only one base. -/
theorem subsingleton_of_no_split (B : BaseFamily α)
    (h : ¬ ∃ e, (∃ A, B.Base A ∧ e ∈ A) ∧ (∃ C, B.Base C ∧ e ∉ C)) :
    Subsingleton {A : Finset α // B.Base A} := by
  constructor
  intro X Y
  by_contra hXY
  obtain ⟨e, he⟩ := sdiff_nonempty B X Y hXY
  obtain ⟨heX, heY⟩ := Finset.mem_sdiff.1 he
  exact h ⟨e, ⟨X.val, X.property, heX⟩, Y.val, Y.property, heY⟩

/-- The single-base graph is the zero-dimensional hypercube. -/
noncomputable def cubeZeroIso (B : BaseFamily α)
    [Subsingleton {A : Finset α // B.Base A}] : basisGraph B ≃g hypercube 0 := by
  let A := Classical.choose B.exists_base
  have hA := Classical.choose_spec B.exists_base
  letI : Inhabited {A : Finset α // B.Base A} := ⟨⟨A, hA⟩⟩
  letI : Unique {A : Finset α // B.Base A} := Unique.mk' _
  exact
    { toEquiv := Equiv.ofUnique _ _
      map_rel_iff' := by
        intro X Y
        have hXY : X = Y := Subsingleton.elim _ _
        subst Y
        simp }

/-- Include a Hamilton path of a coordinate face in the whole basis graph.
Adapted from `InterchangeV5/Gluing.lean`, `Gluing.include_part`. -/
theorem include_face (B : BaseFamily α) (e : α) (b : Bool)
    (hne : ∃ A, B.Base A ∧ (e ∈ A ↔ b = true))
    (X Y : {A : Finset α // (face B e b hne).Base A})
    (h : Brualdi.Ledger.HasHamPath (basisGraph (face B e b hne)) X Y) :
    ∃ p : (basisGraph B).Walk (faceEmbedding B e b hne X) (faceEmbedding B e b hne Y),
      p.IsPath ∧ ∀ Z, Z ∈ p.support ↔ (e ∈ Z.val ↔ b = true) := by
  obtain ⟨p, hp⟩ := h
  let inc := faceEmbedding B e b hne
  refine ⟨p.map inc.toHom, ?_, ?_⟩
  · exact SimpleGraph.Walk.map_isPath_of_injective inc.injective hp.isPath
  · intro Z
    simp only [SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨W, _, rfl⟩
      exact W.property.2
    · intro hZ
      exact ⟨⟨Z.val, Z.property, hZ⟩, hp.mem_support _, rfl⟩

/-- Join disjoint paths by a crossing edge.
Copied from `InterchangeV5/Gluing.lean`, `Gluing.join_paths`. -/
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

/-- The path-concatenation step of NP Theorem 2.10, once the compatible crossing edge and
the two face paths have been supplied. Singleton face paths are allowed. -/
theorem glue_face_paths (B : BaseFamily α) (e : α)
    (h₁ : ∃ A, B.Base A ∧ (e ∈ A ↔ true = true))
    (h₀ : ∃ A, B.Base A ∧ (e ∈ A ↔ false = true))
    (X U : {A : Finset α // (face B e true h₁).Base A})
    (V Y : {A : Finset α // (face B e false h₀).Base A})
    (hp : Brualdi.Ledger.HasHamPath (basisGraph (face B e true h₁)) X U)
    (hq : Brualdi.Ledger.HasHamPath (basisGraph (face B e false h₀)) V Y)
    (he : (basisGraph B).Adj (faceEmbedding B e true h₁ U) (faceEmbedding B e false h₀ V)) :
    Brualdi.Ledger.HasHamPath (basisGraph B)
      (faceEmbedding B e true h₁ X) (faceEmbedding B e false h₀ Y) := by
  obtain ⟨p, hp', hs⟩ := include_face B e true h₁ X U hp
  obtain ⟨q, hq', ht⟩ := include_face B e false h₀ V Y hq
  have hd : List.Disjoint p.support q.support := by
    intro Z hZp hZq
    have hZ : e ∈ Z.val := (hs Z).1 hZp |>.2 rfl
    exact Bool.false_ne_true ((ht Z).1 hZq |>.1 hZ)
  obtain ⟨t, htp, hts⟩ := join_paths p q hp' hq' hd he
  refine ⟨t, htp.isHamiltonian_of_mem fun Z => ?_⟩
  rw [hts, List.mem_append, hs, ht]
  by_cases hZ : e ∈ Z.val <;> simp [hZ]

omit [Fintype α] in
/-- A set is determined by its union and intersection with a fixed second set. -/
theorem union_inter_cancel {A C D : Finset α}
    (huni : A ∪ C = D ∪ C) (hint : A ∩ C = D ∩ C) : A = D := by
  ext a
  have hu := Finset.ext_iff.1 huni a
  have hi := Finset.ext_iff.1 hint a
  simp only [Finset.mem_union, Finset.mem_inter] at hu hi
  tauto

/-- Under failure of a crossing edge away from the prescribed endpoints, symmetric exchange
replaces any other pair across the split by exactly those endpoints. -/
theorem pair_eq_of_no_crossing (B : BaseFamily α) (e : α)
    (X Y U V : {A : Finset α // B.Base A})
    (heU : e ∈ U.val) (heV : e ∉ V.val) (hUX : U ≠ X) (hVY : V ≠ Y)
    (hno : ∀ A C : {S : Finset α // B.Base S},
      e ∈ A.val → e ∉ C.val → A ≠ X → C ≠ Y → ¬ (basisGraph B).Adj A C) :
    U.val ∪ V.val = X.val ∪ Y.val ∧ U.val ∩ V.val = X.val ∩ Y.val := by
  classical
  obtain ⟨f, hfV, hfU, hA, hC⟩ := symmetric_exchange B U.property V.property heU heV
  let A : {S : Finset α // B.Base S} := ⟨insert f (U.val.erase e), hA⟩
  let C : {S : Finset α // B.Base S} := ⟨insert e (V.val.erase f), hC⟩
  have hef : e ≠ f := by rintro rfl; exact hfU heU
  have heA : e ∉ A.val := by simp [A, hef]
  have heC : e ∈ C.val := Finset.mem_insert_self _ _
  have hAY : A = Y := by
    by_contra hn
    exact hno U A heU heA hUX hn (exchange_adj B U.property heU hfU hA)
  have hCX : C = X := by
    by_contra hn
    exact hno C V heC heV hn hVY (exchange_adj B V.property hfV heV hC).symm
  have hpair : A.val ∪ C.val = U.val ∪ V.val ∧ A.val ∩ C.val = U.val ∩ V.val :=
    exchange_union_inter heU heV hfU hfV
  rw [hAY, hCX, Finset.union_comm Y.val X.val, Finset.inter_comm Y.val X.val] at hpair
  exact ⟨hpair.1.symm, hpair.2.symm⟩

/-- If neither face is a singleton, failure of an endpoint-avoiding crossing edge forces a
bipartite graph. This proves the obstruction step of NP Theorem 2.10, Case 1,
directly for matroids. -/
theorem bipartite_of_no_crossing (B : BaseFamily α) (e : α)
    (X Y : {A : Finset α // B.Base A}) (heX : e ∈ X.val) (heY : e ∉ Y.val)
    (h₁ : ∃ U : {A : Finset α // B.Base A}, e ∈ U.val ∧ U ≠ X)
    (h₀ : ∃ V : {A : Finset α // B.Base A}, e ∉ V.val ∧ V ≠ Y)
    (hno : ∀ A C : {S : Finset α // B.Base S},
      e ∈ A.val → e ∉ C.val → A ≠ X → C ≠ Y → ¬ (basisGraph B).Adj A C) :
    IsBipartite (basisGraph B) := by
  classical
  obtain ⟨U, heU, hUX⟩ := h₁
  obtain ⟨V, heV, hVY⟩ := h₀
  have hpair := pair_eq_of_no_crossing B e X Y U V heU heV hUX hVY hno
  have hUY : U ≠ Y := by rintro rfl; exact heY heU
  have hnotXY : ¬ (basisGraph B).Adj X Y := by
    intro ha
    exact (adjacent_pair_rigid B X Y U V ha hpair.1 hpair.2).elim hUX hUY
  have hnotUV : ¬ (basisGraph B).Adj U V := hno U V heU heV hUX hVY
  have hclass : ∀ Z : {A : Finset α // B.Base A}, Z = X ∨ Z = Y ∨ Z = U ∨ Z = V := by
    intro Z
    by_cases hZX : Z = X
    · exact Or.inl hZX
    by_cases hZY : Z = Y
    · exact Or.inr (Or.inl hZY)
    by_cases heZ : e ∈ Z.val
    · right; right; left
      have h := pair_eq_of_no_crossing B e X Y Z V heZ heV hZX hVY hno
      exact Subtype.ext (union_inter_cancel (h.1.trans hpair.1.symm) (h.2.trans hpair.2.symm))
    · right; right; right
      have h := pair_eq_of_no_crossing B e X Y U Z heU heZ hUX hZY hno
      apply Subtype.ext
      apply union_inter_cancel (C := U.val)
      · simpa only [Finset.union_comm] using h.1.trans hpair.1.symm
      · simpa only [Finset.inter_comm] using h.2.trans hpair.2.symm
  have hVX : V ≠ X := by rintro rfl; exact heV heX
  have hnotYX : ¬ (basisGraph B).Adj Y X := fun h => hnotXY h.symm
  have hnotVU : ¬ (basisGraph B).Adj V U := fun h => hnotUV h.symm
  refine ⟨fun Z => decide (Z = X ∨ Z = Y), ?_⟩
  intro A C hAC
  rcases hclass A with rfl | rfl | rfl | rfl <;>
    rcases hclass C with rfl | rfl | rfl | rfl <;>
    simp_all

/-- In the nonbipartite case, two nontrivial faces have a crossing edge that avoids the two
prescribed endpoints. This is the edge needed when both faces are Hamilton-connected. -/
theorem crossing_edge_away (B : BaseFamily α) (e : α)
    (X Y : {A : Finset α // B.Base A}) (heX : e ∈ X.val) (heY : e ∉ Y.val)
    (h₁ : ∃ U : {A : Finset α // B.Base A}, e ∈ U.val ∧ U ≠ X)
    (h₀ : ∃ V : {A : Finset α // B.Base A}, e ∉ V.val ∧ V ≠ Y)
    (hnb : ¬ IsBipartite (basisGraph B)) :
    ∃ U V : {A : Finset α // B.Base A},
      e ∈ U.val ∧ e ∉ V.val ∧ U ≠ X ∧ V ≠ Y ∧ (basisGraph B).Adj U V := by
  classical
  by_contra hno
  apply hnb
  apply bipartite_of_no_crossing B e X Y heX heY h₁ h₀
  intro U V heU heV hUX hVY hUV
  exact hno ⟨U, V, heU, heV, hUX, hVY, hUV⟩

/-- NP Theorem 2.10, Case 1: distinct ends in opposite nontrivial Hamilton-connected faces
are joined by an ambient Hamilton path, provided the whole basis graph is nonbipartite. -/
theorem hamPath_of_hamConnected_faces (B : BaseFamily α) (e : α)
    (h₁ : ∃ A, B.Base A ∧ (e ∈ A ↔ true = true))
    (h₀ : ∃ A, B.Base A ∧ (e ∈ A ↔ false = true))
    [Nontrivial {A : Finset α // (face B e true h₁).Base A}]
    [Nontrivial {A : Finset α // (face B e false h₀).Base A}]
    (hc₁ : Brualdi.Ledger.IsHamConnected (basisGraph (face B e true h₁)))
    (hc₀ : Brualdi.Ledger.IsHamConnected (basisGraph (face B e false h₀)))
    (hnb : ¬ IsBipartite (basisGraph B))
    (X : {A : Finset α // (face B e true h₁).Base A})
    (Y : {A : Finset α // (face B e false h₀).Base A}) :
    Brualdi.Ledger.HasHamPath (basisGraph B)
      (faceEmbedding B e true h₁ X) (faceEmbedding B e false h₀ Y) := by
  have heX : e ∈ X.val := X.property.2.mpr rfl
  have heY : e ∉ Y.val := fun h => Bool.false_ne_true (Y.property.2.mp h)
  have hother₁ : ∃ U : {A : Finset α // B.Base A},
      e ∈ U.val ∧ U ≠ faceEmbedding B e true h₁ X := by
    obtain ⟨U, hUX⟩ := exists_ne X
    exact ⟨faceEmbedding B e true h₁ U, U.property.2.mpr rfl,
      fun h => hUX ((faceEmbedding B e true h₁).injective h)⟩
  have hother₀ : ∃ V : {A : Finset α // B.Base A},
      e ∉ V.val ∧ V ≠ faceEmbedding B e false h₀ Y := by
    obtain ⟨V, hVY⟩ := exists_ne Y
    exact ⟨faceEmbedding B e false h₀ V,
      fun h => Bool.false_ne_true (V.property.2.mp h),
      fun h => hVY ((faceEmbedding B e false h₀).injective h)⟩
  obtain ⟨U, V, heU, heV, hUX, hVY, hUV⟩ := crossing_edge_away B e
    (faceEmbedding B e true h₁ X) (faceEmbedding B e false h₀ Y) heX heY hother₁ hother₀ hnb
  let U' : {A : Finset α // (face B e true h₁).Base A} :=
    ⟨U.val, U.property, by simp [heU]⟩
  let V' : {A : Finset α // (face B e false h₀).Base A} :=
    ⟨V.val, V.property, by simp [heV]⟩
  apply glue_face_paths B e h₁ h₀ X U' V' Y
  · apply hc₁ X U'
    intro h
    exact hUX (congrArg (faceEmbedding B e true h₁) h).symm
  · apply hc₀ V' Y
    intro h
    exact hVY (congrArg (faceEmbedding B e false h₀) h)
  · exact hUV

/-- A nonempty directed difference contained in a singleton witnesses adjacency. -/
theorem adj_of_sdiff_subset (B : BaseFamily α)
    (X Y : {A : Finset α // B.Base A}) (hXY : X ≠ Y) (a : α)
    (hsub : X.val \ Y.val ⊆ {a}) : (basisGraph B).Adj X Y := by
  rw [adj_iff]
  have hlo := Finset.card_pos.mpr (sdiff_nonempty B X Y hXY)
  have hhi := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hhi
  omega

/-- (T), containing side: distinct crossing neighbors form an edge. -/
theorem crossing_neighbors_avoiding (B : BaseFamily α) (e : α)
    (X Y Z : {A : Finset α // B.Base A}) (heX : e ∈ X.val)
    (heY : e ∉ Y.val) (heZ : e ∉ Z.val) (hXY : (basisGraph B).Adj X Y)
    (hXZ : (basisGraph B).Adj X Z) (hYZ : Y ≠ Z) : (basisGraph B).Adj Y Z := by
  obtain ⟨f, _, hf, hY⟩ := (crossing_adj_iff B e X Y heX heY).1 hXY
  obtain ⟨g, _, hg, hZ⟩ := (crossing_adj_iff B e X Z heX heZ).1 hXZ
  apply adj_of_sdiff_subset B Y Z hYZ f
  intro a ha
  simp only [Finset.mem_sdiff, hY, hZ, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton] at *
  tauto

/-- (T), avoiding side: distinct crossing neighbors form an edge. -/
theorem crossing_neighbors_containing (B : BaseFamily α) (e : α)
    (X Y Z : {A : Finset α // B.Base A}) (heX : e ∉ X.val)
    (heY : e ∈ Y.val) (heZ : e ∈ Z.val) (hXY : (basisGraph B).Adj X Y)
    (hXZ : (basisGraph B).Adj X Z) (hYZ : Y ≠ Z) : (basisGraph B).Adj Y Z := by
  obtain ⟨f, _, _, hX⟩ := (crossing_adj_iff B e Y X heY heX).1 hXY.symm
  obtain ⟨g, _, _, hX'⟩ := (crossing_adj_iff B e Z X heZ heX).1 hXZ.symm
  apply adj_of_sdiff_subset B Y Z hYZ g
  intro a ha
  obtain ⟨haY, haZ⟩ := Finset.mem_sdiff.1 ha
  have hae : a ≠ e := by rintro rfl; exact haZ heZ
  have haX : a ∈ X.val := by rw [hX]; simp [hae, haY]
  rw [hX'] at haX
  simpa [haZ] using haX

/-- (S1): a crossing edge extends across a containing-face edge to an edge or a square.
Symmetric exchange supplies the avoiding endpoint. -/
theorem crossing_square_containing (B : BaseFamily α) (e : α)
    (X X' Y : {A : Finset α // B.Base A})
    (heX : e ∈ X.val) (heX' : e ∈ X'.val) (heY : e ∉ Y.val)
    (hXX' : (basisGraph B).Adj X X') (hXY : (basisGraph B).Adj X Y) :
    ∃ Y' : {A : Finset α // B.Base A}, e ∉ Y'.val ∧
      (basisGraph B).Adj X' Y' ∧ (Y' = Y ∨ (basisGraph B).Adj Y Y') := by
  obtain ⟨a, haX, b, hbX, hX'⟩ := (adj_iff_exchange B X X').1 hXX'
  obtain ⟨f, _, hfX, hY⟩ := (crossing_adj_iff B e X Y heX heY).1 hXY
  have hbe : b ≠ e := by rintro rfl; exact hbX heX
  have hbX' : b ∈ X'.val := by simp [hX']
  by_cases hbY : b ∈ Y.val
  · refine ⟨Y, heY, adj_of_sdiff_subset B X' Y ?_ e ?_, Or.inl rfl⟩
    · intro h; exact heY (h ▸ heX')
    · intro z hz
      simp only [Finset.mem_sdiff] at hz
      have hzb : z ≠ b := by rintro rfl; exact hz.2 hbY
      have hzX : z ∈ X.val :=
        (by simpa [hX', hzb] using hz.1 : z ≠ a ∧ z ∈ X.val).2
      have hze : z = e := by
        by_contra hze
        exact hz.2 (by simp [hY, hze, hzX])
      simpa using hze
  · obtain ⟨g, hgY, hgX', _, hW⟩ :=
      symmetric_exchange B X'.property Y.property hbX' hbY
    let W : {A : Finset α // B.Base A} := ⟨insert b (Y.val.erase g), hW⟩
    have heW : e ∉ W.val := by simp [W, Ne.symm hbe, heY]
    refine ⟨W, heW, adj_of_sdiff_subset B X' W ?_ e ?_,
      Or.inr (exchange_adj B Y.property hgY hbY hW)⟩
    · intro h; exact heW (h ▸ heX')
    · intro z hz
      obtain ⟨hzX', hzW⟩ := Finset.mem_sdiff.1 hz
      have hzb : z ≠ b := by rintro rfl; exact hzW (Finset.mem_insert_self _ _)
      have hzg : z ≠ g := by rintro rfl; exact hgX' hzX'
      have hzX : z ∈ X.val := (by simpa [hX', hzb] using hzX' : z ≠ a ∧ z ∈ X.val).2
      have hzY : z ∉ Y.val := by
        intro hzY; exact hzW (by simp [W, hzg, hzY])
      have hze : z = e := by
        by_contra hze
        exact hzY (by simp [hY, hze, hzX])
      simpa using hze

/-- (S0): the avoiding-face version of the crossing-square property. -/
theorem crossing_square_avoiding (B : BaseFamily α) (e : α)
    (Y Y' X : {A : Finset α // B.Base A})
    (heY : e ∉ Y.val) (heY' : e ∉ Y'.val) (heX : e ∈ X.val)
    (hYY' : (basisGraph B).Adj Y Y') (hYX : (basisGraph B).Adj Y X) :
    ∃ X' : {A : Finset α // B.Base A}, e ∈ X'.val ∧
      (basisGraph B).Adj Y' X' ∧ (X' = X ∨ (basisGraph B).Adj X X') := by
  obtain ⟨a, haY, b, hbY, hY'⟩ := (adj_iff_exchange B Y Y').1 hYY'
  obtain ⟨f, hfY, hfX, hY⟩ := (crossing_adj_iff B e X Y heX heY).1 hYX.symm
  have hX : X.val = insert e (Y.val.erase f) := by
    rw [hY]
    simp [hfX, Finset.insert_erase heX]
  have hae : a ≠ e := by rintro rfl; exact heY haY
  have hab : a ≠ b := by rintro rfl; exact hbY haY
  have haY' : a ∉ Y'.val := by simp [hY', hab]
  by_cases haX : a ∈ X.val
  · obtain ⟨g, hgY', hgX, hW, _⟩ :=
      symmetric_exchange B X.property Y'.property haX haY'
    let W : {A : Finset α // B.Base A} := ⟨insert g (X.val.erase a), hW⟩
    have heW : e ∈ W.val := by simp [W, Ne.symm hae, heX]
    refine ⟨W, heW, (adj_of_sdiff_subset B W Y' ?_ e ?_).symm,
      Or.inr (exchange_adj B X.property haX hgX hW)⟩
    · intro h; exact heY' (h ▸ heW)
    · intro z hz
      obtain ⟨hzW, hzY'⟩ := Finset.mem_sdiff.1 hz
      have hzg : z ≠ g := by rintro rfl; exact hzY' hgY'
      have hzXa : z ≠ a ∧ z ∈ X.val := by simpa [W, hzg] using hzW
      have hze : z = e := by
        by_contra hze
        have hzY : z ∈ Y.val := (by simpa [hX, hze] using hzXa.2 :
          z ≠ f ∧ z ∈ Y.val).2
        exact hzY' (by simp [hY', hzXa.1, hzY])
      simpa using hze
  · refine ⟨X, heX, (adj_of_sdiff_subset B X Y' ?_ e ?_).symm, Or.inl rfl⟩
    · intro h; exact heY' (h ▸ heX)
    · intro z hz
      obtain ⟨hzX, hzY'⟩ := Finset.mem_sdiff.1 hz
      have hza : z ≠ a := by rintro rfl; exact haX hzX
      have hze : z = e := by
        by_contra hze
        have hzY : z ∈ Y.val := (by simpa [hX, hze] using hzX :
          z ≠ f ∧ z ∈ Y.val).2
        exact hzY' (by simp [hY', hza, hzY])
      simpa using hze

/-! The following layer and snake constructions are copied from
`InterchangeV5/Products.lean`. The balanced-color hypothesis is weakened to the
existence of an opposite-color vertex; that is all the construction uses. -/
section ProductPaths
open SimpleGraph
variable {WA WB : Type} [DecidableEq WA] [DecidableEq WB]
variable [Fintype WA] [Fintype WB] {A : SimpleGraph WA} {B : SimpleGraph WB}

private def layerWalk (a : WA) {x y : WB} (p : B.Walk x y) :
    (A □ B).Walk (a, x) (a, y) :=
  p.boxProdRight A a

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

private structure SnakeWitness {a b : WA} (r : A.Walk a b) (u v : WB) where
  walk : (A □ B).Walk (a, u) (b, v)
  isPath : walk.IsPath
  support_iff : ∀ z, z ∈ walk.support ↔ z.1 ∈ r.support

private noncomputable def snakeWitness (cA : WA → Bool) (cB : WB → Bool)
    (hcA : ∀ x y, A.Adj x y → cA x ≠ cA y)
    (hoppB : ∀ x, ∃ y, cB x ≠ cB y)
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
      let z := Classical.choose (hoppB u)
      have huz : cB u ≠ cB z := Classical.choose_spec (hoppB u)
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

theorem boxProd_hamLaceable
    (cA : WA → Bool) (cB : WB → Bool)
    (hcA : ∀ x y, A.Adj x y → cA x ≠ cA y)
    (hcB : ∀ x y, B.Adj x y → cB x ≠ cB y)
    (hoppA : ∀ x, ∃ y, cA x ≠ cA y)
    (hoppB : ∀ x, ∃ y, cB x ≠ cB y)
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
    let w := snakeWitness cA cB hcA hoppB hB p hp.isPath u v hcol
    refine ⟨w.walk, w.isPath.isHamiltonian_of_mem ?_⟩
    intro z
    exact (w.support_iff z).mpr (hp.mem_support z.1)
  · rcases hB u v hcase.2 with ⟨p, hp⟩
    have hcol' : Bool.xor (cB u) (cA a) ≠ Bool.xor (cB v) (cA b) := by
      revert hcol
      cases h₁ : cA a <;> cases h₂ : cA b <;>
        cases h₃ : cB u <;> cases h₄ : cB v <;> simp_all [Bool.xor]
    let w := snakeWitness (A := B) (B := A) cB cA hcB hoppA hA
      p hp.isPath a b hcol'
    have hw : w.walk.IsHamiltonian := w.isPath.isHamiltonian_of_mem fun z =>
      (w.support_iff z).mpr (hp.mem_support z.1)
    refine ⟨w.walk.map (SimpleGraph.boxProdComm B A).toHom, ?_⟩
    exact SimpleGraph.Walk.IsHamiltonian.map (SimpleGraph.boxProdComm B A).toHom
      (SimpleGraph.boxProdComm B A).toEquiv.bijective hw

end ProductPaths

/-- Adjacency of bit words means that exactly one coordinate changes.
Adapted from `InterchangeV5/Remarks.lean`, `Rem.differing_coordinate_iff`. -/
theorem cube_adj_iff {n : ℕ} (x y : Fin n → Bool) :
    (hypercube n).Adj x y ↔ ∃ k, x k ≠ y k ∧ ∀ l, l ≠ k → x l = y l := by
  have hc : (Finset.univ.filter (fun i => x i ≠ y i)).card = 1 ↔
      ∃ k, x k ≠ y k ∧ ∀ l, l ≠ k → x l = y l := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
      refine ⟨k, ?_, ?_⟩
      · have hm : k ∈ Finset.univ.filter (fun i => x i ≠ y i) := by rw [hk]; simp
        exact (Finset.mem_filter.mp hm).2
      · intro l hl
        by_contra hn
        have hm : l ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hn]
        rw [hk, Finset.mem_singleton] at hm
        exact hl hm
    · rintro ⟨k, hk, hr⟩
      apply Finset.card_eq_one.mpr
      refine ⟨k, ?_⟩
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hn; by_contra hl; exact hn (hr l hl)
      · rintro rfl; exact hk
  constructor
  · intro h
    apply hc.mp
    rcases h.2 with h | h
    · exact h
    · simpa only [ne_comm] using h
  · intro h
    refine ⟨?_, Or.inl (hc.mpr h)⟩
    intro heq
    exact h.choose_spec.1 (congrFun heq h.choose)

/-- Splitting off the first bit identifies `K₂ □ Qₙ` with `Qₙ₊₁`. -/
def cubeConsIso (n : ℕ) :
    ((⊤ : SimpleGraph Bool).boxProd (hypercube n)) ≃g hypercube (n + 1) where
  toEquiv := Fin.consEquiv (fun _ => Bool)
  map_rel_iff' := by
    rintro ⟨a, x⟩ ⟨b, y⟩
    change (hypercube (n + 1)).Adj (Fin.cons a x) (Fin.cons b y) ↔ _
    rw [cube_adj_iff, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨k, hk, hr⟩
      cases k using Fin.cases with
      | zero =>
        exact Or.inl ⟨hk, funext fun i => hr i.succ (Fin.succ_ne_zero i)⟩
      | succ i =>
        refine Or.inr ⟨(cube_adj_iff x y).mpr ⟨i, hk, ?_⟩, ?_⟩
        · intro j hji; exact hr j.succ (fun h => hji (Fin.succ_injective _ h))
        · exact hr 0 (Fin.succ_ne_zero i).symm
    · rintro (⟨hab, rfl⟩ | ⟨hxy, rfl⟩)
      · refine ⟨0, hab, ?_⟩
        intro l hl
        cases l using Fin.cases with
        | zero => exact (hl rfl).elim
        | succ j => rfl
      · obtain ⟨i, hi, hr⟩ := (cube_adj_iff x y).mp hxy
        refine ⟨i.succ, hi, ?_⟩
        intro l hl
        cases l using Fin.cases with
        | zero => rfl
        | succ j => exact hr j (fun h => hl (congrArg Fin.succ h))

/-- Parity of a bit word, evaluated recursively by xor. -/
def cubeColor : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, x => Bool.xor (x 0) (cubeColor n (Fin.tail x))

/-- Bit parity is a proper coloring of the hypercube. -/
theorem cubeColor_proper (n : ℕ) :
    Brualdi.Ledger.IsProper2Coloring (hypercube n) (cubeColor n) := by
  induction n with
  | zero =>
    intro x y h
    obtain ⟨k, _⟩ := (cube_adj_iff x y).mp h
    exact Fin.elim0 k
  | succ n ih =>
    intro x y h hcol
    have ha := (cubeConsIso n).symm.map_rel_iff.mpr h
    change ((⊤ : SimpleGraph Bool).boxProd (hypercube n)).Adj
      (x 0, Fin.tail x) (y 0, Fin.tail y) at ha
    rcases SimpleGraph.boxProd_adj.mp ha with ⟨hbit, htail⟩ | ⟨htail, hbit⟩
    · change Fin.tail x = Fin.tail y at htail
      have hn : x 0 ≠ y 0 := hbit
      simp only [cubeColor, htail] at hcol
      exact hn (Bool.xor_left_inj.mp hcol)
    · change x 0 = y 0 at hbit
      have hn := ih _ _ htail
      simp only [cubeColor, hbit] at hcol
      exact hn (Bool.xor_right_inj.mp hcol)

/-- A positive-dimensional cube has an opposite-parity vertex at every vertex. -/
theorem cubeColor_opposite (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) :
    ∃ y, cubeColor n x ≠ cubeColor n y := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨Fin.cons (!(x 0)) (Fin.tail x), ?_⟩
    simp [cubeColor]

/-- The zero- and one-dimensional cubes are Hamilton-connected. -/
theorem cube_small_hamConnected (n : ℕ) (hn : n ≤ 1) :
    Brualdi.Ledger.IsHamConnected (hypercube n) := by
  interval_cases n
  · intro u v huv
    exact (huv (Subsingleton.elim _ _)).elim
  · have hcomplete : hypercube 1 = ⊤ := by
      rw [SimpleGraph.eq_top_iff_forall_ne_adj]
      intro x y hxy
      apply (cube_adj_iff x y).mpr
      refine ⟨0, ?_, ?_⟩
      · intro h
        apply hxy
        funext i
        simpa [Fin.eq_zero i] using h
      · intro i hi
        exact (hi (Fin.eq_zero i)).elim
    rw [hcomplete]
    exact complete_hamConnected

/-- Every hypercube is Hamilton-laceable for its parity coloring. The induction uses the
snake construction copied from `InterchangeV5/Products.lean`. -/
theorem cube_hamLaceable (n : ℕ) :
    Brualdi.Ledger.IsHamLaceable (hypercube n) (cubeColor n) := by
  induction n with
  | zero => intro x y h; exact (h rfl).elim
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      intro x y h
      exact cube_small_hamConnected 1 (by omega) x y (fun heq => h (congrArg _ heq))
    have hp := boxProd_hamLaceable (A := (⊤ : SimpleGraph Bool)) (B := hypercube n)
      id (cubeColor n) (fun _ _ h => h) (cubeColor_proper n)
      (fun x => ⟨!x, by cases x <;> decide⟩)
      (cubeColor_opposite n (by omega))
      (fun u v h => complete_hamConnected u v h) ih
    intro x y h
    exact Brualdi.Ledger.hasHamPath_iso (cubeConsIso n).symm (hp _ _ h)

/-- Every vertex of a cube of dimension at least two has two distinct neighbors. -/
theorem cube_two_neighbors (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Bool) :
    ∃ y z, y ≠ z ∧ (hypercube n).Adj x y ∧ (hypercube n).Adj x z := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have ha (k : Fin n) : (hypercube n).Adj x (Function.update x k (!(x k))) := by
    apply (cube_adj_iff _ _).mpr
    refine ⟨k, by simp, ?_⟩
    intro l hl
    simp [Function.update_of_ne hl]
  refine ⟨Function.update x i (!(x i)), Function.update x j (!(x j)), ?_, ha i, ha j⟩
  intro h
  have heq := congrFun h i
  simpa [Function.update_of_ne hij] using heq

/-- The coordinate-split properties used below, stated entirely at the graph boundary. -/
structure GraphSplit {V V₁ V₀ : Type} (G : SimpleGraph V)
    (H : SimpleGraph V₁) (K : SimpleGraph V₀) where
  left : H ↪g G
  right : K ↪g G
  disjoint : ∀ x y, left x ≠ right y
  cover : ∀ v, (∃ x, left x = v) ∨ ∃ y, right y = v
  neighbor_left : ∀ x, ∃ y, G.Adj (left x) (right y)
  neighbor_right : ∀ y, ∃ x, G.Adj (left x) (right y)
  triangle_left : ∀ x y z, G.Adj (left x) (right y) →
    G.Adj (left x) (right z) → y ≠ z → K.Adj y z
  triangle_right : ∀ y x z, G.Adj (left x) (right y) →
    G.Adj (left z) (right y) → x ≠ z → H.Adj x z
  square_left : ∀ x x' y, H.Adj x x' → G.Adj (left x) (right y) →
    ∃ y', G.Adj (left x') (right y') ∧ (y' = y ∨ K.Adj y y')
  square_right : ∀ y y' x, K.Adj y y' → G.Adj (left x) (right y) →
    ∃ x', G.Adj (left x') (right y') ∧ (x' = x ∨ H.Adj x x')

/-- Coordinate faces satisfy (N), (T), (S1), and (S0). -/
noncomputable def basisSplit (B : BaseFamily α) (e : α)
    (h₁ : ∃ A, B.Base A ∧ (e ∈ A ↔ true = true))
    (h₀ : ∃ A, B.Base A ∧ (e ∈ A ↔ false = true)) :
    GraphSplit (basisGraph B) (basisGraph (face B e true h₁))
      (basisGraph (face B e false h₀)) where
  left := faceEmbedding B e true h₁
  right := faceEmbedding B e false h₀
  disjoint := by
    intro X Y h
    have heX := X.property.2.mpr rfl
    have heY : e ∉ Y.val := by simpa [faceEmbedding] using Y.property.2
    exact heY ((congrArg Subtype.val h) ▸ heX)
  cover := by
    intro Z
    by_cases hz : e ∈ Z.val
    · exact Or.inl ⟨⟨Z.val, Z.property, by simp [hz]⟩, rfl⟩
    · exact Or.inr ⟨⟨Z.val, Z.property, by simp [hz]⟩, rfl⟩
  neighbor_left := by
    intro X
    obtain ⟨Y, heY, hXY⟩ := neighbor_avoiding B e (by simpa using h₀)
      (faceEmbedding B e true h₁ X) (X.property.2.mpr rfl)
    exact ⟨⟨Y.val, Y.property, by simp [heY]⟩, hXY⟩
  neighbor_right := by
    intro Y
    obtain ⟨X, heX, hYX⟩ := neighbor_containing B e (by simpa using h₁)
      (faceEmbedding B e false h₀ Y) (by simpa [faceEmbedding] using Y.property.2)
    exact ⟨⟨X.val, X.property, by simp [heX]⟩, hYX.symm⟩
  triangle_left := by
    intro X Y Z hXY hXZ hYZ
    apply (faceEmbedding B e false h₀).map_rel_iff.mp
    apply crossing_neighbors_avoiding B e _ _ _ (X.property.2.mpr rfl)
      (by simpa [faceEmbedding] using Y.property.2) (by simpa [faceEmbedding] using Z.property.2) hXY hXZ
    exact fun h => hYZ ((faceEmbedding B e false h₀).injective h)
  triangle_right := by
    intro Y X Z hXY hZY hXZ
    apply (faceEmbedding B e true h₁).map_rel_iff.mp
    apply crossing_neighbors_containing B e _ _ _
      (by simpa [faceEmbedding] using Y.property.2) (X.property.2.mpr rfl) (Z.property.2.mpr rfl)
      hXY.symm hZY.symm
    exact fun h => hXZ ((faceEmbedding B e true h₁).injective h)
  square_left := by
    intro X X' Y hXX' hXY
    obtain ⟨Z, heZ, hX'Z, hZ⟩ := crossing_square_containing B e _ _ _
      (X.property.2.mpr rfl) (X'.property.2.mpr rfl) (by simpa [faceEmbedding] using Y.property.2)
      ((faceEmbedding B e true h₁).map_rel_iff.mpr hXX') hXY
    refine ⟨⟨Z.val, Z.property, by simp [heZ]⟩, hX'Z, ?_⟩
    rcases hZ with hZ | hZ
    · exact Or.inl (Subtype.ext (congrArg (fun W : {A : Finset α // B.Base A} => W.val) hZ))
    · exact Or.inr ((faceEmbedding B e false h₀).map_rel_iff.mp hZ)
  square_right := by
    intro Y Y' X hYY' hXY
    obtain ⟨Z, heZ, hY'Z, hZ⟩ := crossing_square_avoiding B e _ _ _
      (by simpa [faceEmbedding] using Y.property.2) (by simpa [faceEmbedding] using Y'.property.2) (X.property.2.mpr rfl)
      ((faceEmbedding B e false h₀).map_rel_iff.mpr hYY') hXY.symm
    refine ⟨⟨Z.val, Z.property, by simp [heZ]⟩, hY'Z.symm, ?_⟩
    rcases hZ with hZ | hZ
    · exact Or.inl (Subtype.ext (congrArg (fun W : {A : Finset α // B.Base A} => W.val) hZ))
    · exact Or.inr ((faceEmbedding B e true h₁).map_rel_iff.mp hZ)

/-- Three pairwise adjacent vertices obstruct every Boolean coloring. -/
theorem triangle_not_bipartite {V : Type} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : ¬ IsBipartite G := by
  rintro ⟨c, hc⟩
  exact hc y z hyz ((Bool.eq_not_iff.mpr (hc x y hxy).symm).trans
    (Bool.eq_not_iff.mpr (hc x z hxz).symm).symm)

/-- Every vertex has two distinct neighbors. -/
def TwoNeighbors {W : Type} (J : SimpleGraph W) : Prop :=
  ∀ x, ∃ y z, y ≠ z ∧ J.Adj x y ∧ J.Adj x z

/-- The inductive face alternatives needed for paths: Hamilton-connected, or properly
Hamilton-laceable with at least two neighbors at every vertex. -/
def PathRich {W : Type} [DecidableEq W] (J : SimpleGraph W) : Prop :=
  Brualdi.Ledger.IsHamConnected J ∨ ∃ c : W → Bool,
    Brualdi.Ledger.IsProper2Coloring J c ∧ Brualdi.Ledger.IsHamLaceable J c ∧ TwoNeighbors J

/-- Cubes supply the required face-path alternatives, including dimensions zero and one. -/
theorem cube_pathRich (n : ℕ) : PathRich (hypercube n) := by
  by_cases hn : n ≤ 1
  · exact Or.inl (cube_small_hamConnected n hn)
  · exact Or.inr ⟨cubeColor n, cubeColor_proper n, cube_hamLaceable n,
      cube_two_neighbors n (by omega)⟩

/-- The face-path alternatives transport along graph isomorphisms. -/
theorem pathRich_of_iso {W Z : Type} [DecidableEq W] [DecidableEq Z]
    {J : SimpleGraph W} {L : SimpleGraph Z} (e : J ≃g L) (h : PathRich L) : PathRich J := by
  rcases h with hc | ⟨c, hp, hl, hd⟩
  · left
    intro x y hxy
    exact Brualdi.Ledger.hasHamPath_iso e (hc _ _ (e.injective.ne hxy))
  · refine Or.inr ⟨fun x => c (e x), fun x y hxy => hp _ _ (e.map_rel_iff.mpr hxy),
      Brualdi.Ledger.hamLaceable_iso e hl, ?_⟩
    intro x
    obtain ⟨y, z, hyz, hxy, hxz⟩ := hd (e x)
    refine ⟨e.symm y, e.symm z, e.symm.injective.ne hyz, ?_, ?_⟩
    · exact e.map_rel_iff.mp (by simpa using hxy)
    · exact e.map_rel_iff.mp (by simpa using hxz)

/-- The single-vertex Hamilton path. Copied from `InterchangeV5/Remarks.lean`,
`Rem.singleton_path`. -/
theorem singleton_path {W : Type} [DecidableEq W] [Subsingleton W]
    (J : SimpleGraph W) (w : W) : Brualdi.Ledger.HasHamPath J w w := by
  refine ⟨.nil, ?_⟩
  intro z
  simp [Subsingleton.elim z w]

/-- Every vertex of a graph with the face-path alternatives starts a Hamilton path. -/
theorem pathRich_path_from {W : Type} [DecidableEq W] {J : SimpleGraph W}
    (h : PathRich J) (w : W) : ∃ z, Brualdi.Ledger.HasHamPath J w z := by
  classical
  rcases h with hc | ⟨c, hp, hl, hd⟩
  · rcases subsingleton_or_nontrivial W with hs | hn
    · letI := hs
      exact ⟨w, singleton_path J w⟩
    · letI := hn
      obtain ⟨z, hz⟩ := exists_ne w
      exact ⟨z, hc w z hz.symm⟩
  · obtain ⟨z, _, _, hz, _⟩ := hd w
    exact ⟨z, hl w z (hp w z hz)⟩

section Splits
variable {V V₁ V₀ : Type} {G : SimpleGraph V}
  {H : SimpleGraph V₁} {K : SimpleGraph V₀}

/-- In a bipartite split, the crossing edges give a graph isomorphism of the faces. -/
theorem GraphSplit.matching (s : GraphSplit G H K) (hb : IsBipartite G) :
    ∃ m : H ≃g K, ∀ x, G.Adj (s.left x) (s.right (m x)) := by
  classical
  have ul (x : V₁) (y z : V₀) (hy : G.Adj (s.left x) (s.right y))
      (hz : G.Adj (s.left x) (s.right z)) : y = z := by
    by_contra hne
    exact triangle_not_bipartite hy hz
      (s.right.map_rel_iff.mpr (s.triangle_left x y z hy hz hne)) hb
  have ur (y : V₀) (x z : V₁) (hx : G.Adj (s.left x) (s.right y))
      (hz : G.Adj (s.left z) (s.right y)) : x = z := by
    by_contra hne
    exact triangle_not_bipartite hx.symm hz.symm
      (s.left.map_rel_iff.mpr (s.triangle_right y x z hx hz hne)) hb
  let m : V₁ → V₀ := fun x => Classical.choose (s.neighbor_left x)
  have hm (x : V₁) : G.Adj (s.left x) (s.right (m x)) :=
    Classical.choose_spec (s.neighbor_left x)
  have hbij : Function.Bijective m := by
    constructor
    · intro x z h
      apply ur (m x) x z (hm x)
      rw [h]; exact hm z
    · intro y
      obtain ⟨x, hx⟩ := s.neighbor_right y
      exact ⟨x, ul x (m x) y (hm x) hx⟩
  refine ⟨{ toEquiv := Equiv.ofBijective m hbij, map_rel_iff' := ?_ }, hm⟩
  intro x z
  change K.Adj (m x) (m z) ↔ H.Adj x z
  constructor
  · intro h
    obtain ⟨x', hx', hstep⟩ := s.square_right (m x) (m z) x h (hm x)
    have heq := ur (m z) x' z hx' (hm z)
    rcases hstep with hstep | hstep
    · have hxz : G.Adj (s.left x) (s.right (m z)) := hstep ▸ hx'
      exact (triangle_not_bipartite (s.right.map_rel_iff.mpr h) (hm x).symm hxz.symm hb).elim
    · simpa only [heq] using hstep
  · intro h
    obtain ⟨y, hy, hstep⟩ := s.square_left x z (m x) h (hm x)
    have heq := ul z y (m z) hy (hm z)
    rcases hstep with hstep | hstep
    · have hzy : G.Adj (s.left z) (s.right (m x)) := hstep ▸ hy
      exact (triangle_not_bipartite (s.left.map_rel_iff.mpr h) (hm x) hzy hb).elim
    · simpa only [heq] using hstep

/-- A bipartite coordinate split is the Cartesian product of one face with `K₂`. -/
theorem GraphSplit.prism (s : GraphSplit G H K) (hb : IsBipartite G) :
    Nonempty (G ≃g (⊤ : SimpleGraph Bool).boxProd H) := by
  classical
  obtain ⟨m, hm⟩ := s.matching hb
  have hcross (x y : V₁) : G.Adj (s.left x) (s.right (m y)) ↔ x = y := by
    constructor
    · intro h
      by_contra hne
      exact triangle_not_bipartite h.symm (hm y).symm
        (s.left.map_rel_iff.mpr (s.triangle_right (m y) x y h (hm y) hne)) hb
    · rintro rfl; exact hm x
  let f : Bool × V₁ → V := fun p => if p.1 then s.left p.2 else s.right (m p.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨b, x⟩ ⟨c, y⟩ h
      cases b <;> cases c
      · exact Prod.ext rfl (m.injective (s.right.injective h))
      · exact (s.disjoint y (m x) h.symm).elim
      · exact (s.disjoint x (m y) h).elim
      · exact Prod.ext rfl (s.left.injective h)
    · intro v
      rcases s.cover v with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨(true, x), hx⟩
      · refine ⟨(false, m.symm y), ?_⟩
        simpa [f] using hy
  have hsame (x y : V₁) :
      G.Adj (s.right (m x)) (s.right (m y)) ↔ H.Adj x y :=
    s.right.map_rel_iff.trans m.map_rel_iff
  let iso : (⊤ : SimpleGraph Bool).boxProd H ≃g G :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := by
        rintro ⟨b, x⟩ ⟨c, y⟩
        change G.Adj (f (b, x)) (f (c, y)) ↔ _
        cases b <;> cases c
        · simpa [f, SimpleGraph.boxProd_adj] using hsame x y
        · have h : G.Adj (s.right (m x)) (s.left y) ↔ x = y :=
            (G.adj_comm _ _).trans ((hcross y x).trans eq_comm)
          simpa [f, SimpleGraph.boxProd_adj] using h
        · simpa [f, SimpleGraph.boxProd_adj] using hcross x y
        · simpa [f, SimpleGraph.boxProd_adj] using
            (s.left.map_rel_iff : G.Adj (s.left x) (s.left y) ↔ H.Adj x y) }
  exact ⟨iso.symm⟩

/-- Reverse the names of the two faces. -/
def GraphSplit.swap (s : GraphSplit G H K) : GraphSplit G K H where
  left := s.right
  right := s.left
  disjoint := fun y x h => s.disjoint x y h.symm
  cover := fun v => (s.cover v).symm
  neighbor_left := fun y => (s.neighbor_right y).imp fun x h => h.symm
  neighbor_right := fun x => (s.neighbor_left x).imp fun y h => h.symm
  triangle_left := fun y x z h₁ h₂ hn => s.triangle_right y x z h₁.symm h₂.symm hn
  triangle_right := fun x y z h₁ h₂ hn => s.triangle_left x y z h₁.symm h₂.symm hn
  square_left := by
    intro y y' x h hxy
    obtain ⟨x', hx', hs⟩ := s.square_right y y' x h hxy.symm
    exact ⟨x', hx'.symm, hs⟩
  square_right := by
    intro x x' y h hxy
    obtain ⟨y', hy', hs⟩ := s.square_left x x' y h hxy.symm
    exact ⟨y', hy'.symm, hs⟩

/-- Join Hamilton paths in the two faces across a crossing edge.
This is the graph-boundary version of `glue_face_paths` above. -/
theorem GraphSplit.glue [DecidableEq V] [DecidableEq V₁] [DecidableEq V₀]
    (s : GraphSplit G H K) (x p : V₁) (q y : V₀)
    (hp : Brualdi.Ledger.HasHamPath H x p) (hq : Brualdi.Ledger.HasHamPath K q y)
    (he : G.Adj (s.left p) (s.right q)) :
    Brualdi.Ledger.HasHamPath G (s.left x) (s.right y) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hd : List.Disjoint (a.map s.left.toHom).support (b.map s.right.toHom).support := by
    intro z hza hzb
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hza hzb
    obtain ⟨u, _, hu⟩ := hza
    obtain ⟨v, _, hv⟩ := hzb
    exact s.disjoint u v (hu.trans hv.symm)
  obtain ⟨t, ht, hs⟩ := join_paths (a.map s.left.toHom) (b.map s.right.toHom)
    (SimpleGraph.Walk.map_isPath_of_injective s.left.injective ha.isPath)
    (SimpleGraph.Walk.map_isPath_of_injective s.right.injective hb.isPath) hd he
  refine ⟨t, ht.isHamiltonian_of_mem fun z => ?_⟩
  rw [hs, List.mem_append]
  rcases s.cover z with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · left
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨u, ha.mem_support u, rfl⟩
  · right
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨v, hb.mem_support v, rfl⟩

/-- Proper face colorings that disagree across each crossing edge color the whole graph. -/
theorem GraphSplit.bipartite_of_coloring (s : GraphSplit G H K)
    (cH : V₁ → Bool) (cK : V₀ → Bool)
    (hH : Brualdi.Ledger.IsProper2Coloring H cH)
    (hK : Brualdi.Ledger.IsProper2Coloring K cK)
    (hcross : ∀ x y, G.Adj (s.left x) (s.right y) → cH x ≠ cK y) : IsBipartite G := by
  classical
  let col : V → Bool := fun v => if h : ∃ x, s.left x = v then cH (Classical.choose h)
    else cK (Classical.choose ((s.cover v).resolve_left h))
  have hl (x : V₁) : col (s.left x) = cH x := by
    dsimp only [col]
    rw [dif_pos (show ∃ z, s.left z = s.left x from ⟨x, rfl⟩)]
    congr 1
    exact s.left.injective (Classical.choose_spec
      (show ∃ z, s.left z = s.left x from ⟨x, rfl⟩))
  have hr (y : V₀) : col (s.right y) = cK y := by
    have hn : ¬ ∃ x, s.left x = s.right y := by
      rintro ⟨x, hx⟩; exact s.disjoint x y hx
    dsimp only [col]
    rw [dif_neg hn]
    congr 1
    exact s.right.injective (Classical.choose_spec ((s.cover (s.right y)).resolve_left hn))
  refine ⟨col, ?_⟩
  intro u v huv
  rcases s.cover u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases s.cover v with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [hl, hl]; exact hH _ _ (s.left.map_rel_iff.mp huv)
  · rw [hl, hr]; exact hcross _ _ huv
  · rw [hr, hl]; exact (hcross _ _ huv.symm).symm
  · rw [hr, hr]; exact hK _ _ (s.right.map_rel_iff.mp huv)

/-- The mixed case: a two-neighbor bipartite face has a far-parity crossing edge avoiding
any prescribed vertex of the other face. -/
theorem GraphSplit.mixed_crossing (s : GraphSplit G H K) (cK : V₀ → Bool)
    (hcK : Brualdi.Ledger.IsProper2Coloring K cK) (hdK : TwoNeighbors K)
    (x : V₁) (y : V₀) :
    ∃ p q, p ≠ x ∧ cK q ≠ cK y ∧ G.Adj (s.left p) (s.right q) := by
  classical
  by_contra hno
  obtain ⟨y₁, y₂, hne, hy₁, hy₂⟩ := hdK y
  have far (z : V₀) (hz : K.Adj y z) : cK z ≠ cK y := (hcK y z hz).symm
  have cross (z : V₀) (hz : K.Adj y z) : G.Adj (s.left x) (s.right z) := by
    obtain ⟨p, hp⟩ := s.neighbor_right z
    have hpx : p = x := by
      by_contra hpx
      exact hno ⟨p, z, hpx, far z hz, hp⟩
    exact hpx ▸ hp
  have h := s.triangle_left x y₁ y₂ (cross y₁ hy₁) (cross y₂ hy₂) hne
  exact hcK y₁ y₂ h ((Bool.eq_not_iff.mpr (far y₁ hy₁)).trans
    (Bool.eq_not_iff.mpr (far y₂ hy₂)).symm)

/-- The two-colored-face case. If far-parity pairs never cross, the square and triangle
properties forbid near-parity pairs too; the face colors then color the whole graph. -/
theorem GraphSplit.colored_crossing (s : GraphSplit G H K)
    (cH : V₁ → Bool) (cK : V₀ → Bool)
    (hcH : Brualdi.Ledger.IsProper2Coloring H cH)
    (hcK : Brualdi.Ledger.IsProper2Coloring K cK) (hdH : TwoNeighbors H)
    (hnb : ¬ IsBipartite G) (x : V₁) (y : V₀) :
    ∃ p q, cH p ≠ cH x ∧ cK q ≠ cK y ∧ G.Adj (s.left p) (s.right q) := by
  classical
  by_contra hno
  have far (p : V₁) (q : V₀) (hp : cH p ≠ cH x) (hq : cK q ≠ cK y)
      (he : G.Adj (s.left p) (s.right q)) : False := hno ⟨p, q, hp, hq, he⟩
  have near (p : V₁) (q : V₀) (hp : cH p = cH x) (hq : cK q = cK y)
      (he : G.Adj (s.left p) (s.right q)) : False := by
    obtain ⟨p₁, p₂, hne, hp₁, hp₂⟩ := hdH p
    have hfar (z : V₁) (hz : H.Adj p z) : cH z ≠ cH x := by
      rw [← hp]; exact (hcH p z hz).symm
    have cross (z : V₁) (hz : H.Adj p z) : G.Adj (s.left z) (s.right q) := by
      obtain ⟨q', hq', hstep⟩ := s.square_left p z q hz he
      rcases hstep with heq | hstep
      · exact heq ▸ hq'
      · have hfar' : cK q' ≠ cK y := by
          rw [← hq]; exact (hcK q q' hstep).symm
        exact (far z q' (hfar z hz) hfar' hq').elim
    have ha := s.triangle_right q p₁ p₂ (cross p₁ hp₁) (cross p₂ hp₂) hne
    exact hcH p₁ p₂ ha ((Bool.eq_not_iff.mpr (hfar p₁ hp₁)).trans
      (Bool.eq_not_iff.mpr (hfar p₂ hp₂)).symm)
  apply hnb
  apply s.bipartite_of_coloring cH (fun q => Bool.xor (cH x) (Bool.xor (cK q) (cK y))) hcH
  · intro q q' h hcol
    exact hcK q q' h (Bool.xor_left_inj.mp (Bool.xor_right_inj.mp hcol))
  · intro p q he
    have hnotFar : ¬ (cH p ≠ cH x ∧ cK q ≠ cK y) := fun h => far p q h.1 h.2 he
    have hnotNear : ¬ (cH p = cH x ∧ cK q = cK y) := fun h => near p q h.1 h.2 he
    cases ha : cH p <;> cases hb : cH x <;> cases hc : cK q <;> cases hd : cK y <;>
      simp [ha, hb, hc, hd] at hnotFar hnotNear ⊢

/-- All remaining induction cases, including singleton faces. The Hamilton-connected pair
case is supplied separately by the matroid symmetric-exchange lemma proved above. -/
theorem GraphSplit.hamPath_of_rich_faces [DecidableEq V] [DecidableEq V₁] [DecidableEq V₀]
    (s : GraphSplit G H K) (rH : PathRich H) (rK : PathRich K)
    (hnb : ¬ IsBipartite G) (x : V₁) (y : V₀)
    (hHC : Nontrivial V₁ → Nontrivial V₀ →
      Brualdi.Ledger.IsHamConnected H → Brualdi.Ledger.IsHamConnected K →
        Brualdi.Ledger.HasHamPath G (s.left x) (s.right y)) :
    Brualdi.Ledger.HasHamPath G (s.left x) (s.right y) := by
  classical
  rcases subsingleton_or_nontrivial V₁ with hs₁ | hn₁
  · letI := hs₁
    obtain ⟨q, ⟨a, ha⟩⟩ := pathRich_path_from rK y
    have hq : Brualdi.Ledger.HasHamPath K q y :=
      ⟨a.reverse, fun z => by simpa [SimpleGraph.Walk.support_reverse] using ha z⟩
    obtain ⟨p, hp⟩ := s.neighbor_right q
    apply s.glue x x q y (singleton_path H x) hq
    simpa only [Subsingleton.elim p x] using hp
  rcases subsingleton_or_nontrivial V₀ with hs₀ | hn₀
  · letI := hs₀
    obtain ⟨p, hp⟩ := pathRich_path_from rH x
    obtain ⟨q, hq⟩ := s.neighbor_left p
    apply s.glue x p y y hp (singleton_path K y)
    simpa only [Subsingleton.elim q y] using hq
  rcases rH with hcH | ⟨cH, hpH, hlH, hdH⟩
  · rcases rK with hcK | ⟨cK, hpK, hlK, hdK⟩
    · exact hHC hn₁ hn₀ hcH hcK
    · obtain ⟨p, q, hp, hq, he⟩ := s.mixed_crossing cK hpK hdK x y
      exact s.glue x p q y (hcH x p hp.symm) (hlK q y hq) he
  · rcases rK with hcK | ⟨cK, hpK, hlK, hdK⟩
    · obtain ⟨q, p, hq, hp, he⟩ := s.swap.mixed_crossing cH hpH hdH y x
      exact s.glue x p q y (hlH x p hp.symm) (hcK q y hq) he.symm
    · obtain ⟨p, q, hp, hq, he⟩ := s.colored_crossing cH cK hpH hpK hdH hnb x y
      exact s.glue x p q y (hlH x p hp.symm) (hlK q y hq) he

end Splits

/-- Every bipartite matroid basis graph is a cube. This induction uses only the bipartite
face and the matching isomorphism, independently of Hamilton-connectedness. -/
theorem bipartite_cube (B : BaseFamily α) (hb : IsBipartite (basisGraph B)) :
    ∃ t : ℕ, Nonempty (basisGraph B ≃g hypercube t) := by
  classical
  suffices aux : ∀ n, ∀ C : BaseFamily α,
      Fintype.card {A : Finset α // C.Base A} = n → IsBipartite (basisGraph C) →
        ∃ t : ℕ, Nonempty (basisGraph C ≃g hypercube t) from aux _ B rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hcard hbC
    by_cases hs : ∃ e, (∃ A, C.Base A ∧ e ∈ A) ∧ (∃ A, C.Base A ∧ e ∉ A)
    · obtain ⟨e, hc, ha⟩ := hs
      have h₁ : ∃ A, C.Base A ∧ (e ∈ A ↔ true = true) := by simpa using hc
      have h₀ : ∃ A, C.Base A ∧ (e ∈ A ↔ false = true) := by simpa using ha
      have hlt := face_card_lt C e true h₁ (by simpa using ha)
      have hb₁ : IsBipartite (basisGraph (face C e true h₁)) := by
        obtain ⟨col, hcol⟩ := hbC
        exact ⟨fun X => col (faceEmbedding C e true h₁ X), fun X Y hXY =>
          hcol _ _ ((faceEmbedding C e true h₁).map_rel_iff.mpr hXY)⟩
      obtain ⟨t, ⟨q⟩⟩ := ih _ (by omega) (face C e true h₁) rfl hb₁
      obtain ⟨p⟩ := (basisSplit C e h₁ h₀).prism hbC
      exact ⟨t + 1, ⟨p.trans ((SimpleGraph.boxProdComm _ _).trans
        ((Brualdi.Ledger.boxProdCongrRight q _).trans
          ((SimpleGraph.boxProdComm _ _).trans (cubeConsIso t))))⟩⟩
    · letI := subsingleton_of_no_split C hs
      exact ⟨0, ⟨cubeZeroIso C⟩⟩

/-- Strong induction on the number of bases proves the full dichotomy. In the nonbipartite
branch, a coordinate in the endpoint difference places the endpoints in opposite smaller faces. -/
theorem dichotomy (B : BaseFamily α) :
    (∃ t : ℕ, Nonempty (basisGraph B ≃g hypercube t)) ∨
      Brualdi.Ledger.IsHamConnected (basisGraph B) := by
  classical
  suffices aux : ∀ n, ∀ C : BaseFamily α,
      Fintype.card {A : Finset α // C.Base A} = n →
      (∃ t : ℕ, Nonempty (basisGraph C ≃g hypercube t)) ∨
        Brualdi.Ledger.IsHamConnected (basisGraph C) from aux _ B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hcard
    by_cases hb : IsBipartite (basisGraph C)
    · exact Or.inl (bipartite_cube C hb)
    have rich (D : BaseFamily α) (hD : Fintype.card {A : Finset α // D.Base A} < n) :
        PathRich (basisGraph D) := by
      rcases ih _ hD D rfl with ⟨t, ⟨q⟩⟩ | hc
      · exact pathRich_of_iso q (cube_pathRich t)
      · exact Or.inl hc
    right
    intro X Y hXY
    obtain ⟨e, he⟩ := sdiff_nonempty C X Y hXY
    obtain ⟨heX, heY⟩ := Finset.mem_sdiff.mp he
    have h₁ : ∃ A, C.Base A ∧ (e ∈ A ↔ true = true) :=
      ⟨X.val, X.property, by simp [heX]⟩
    have h₀ : ∃ A, C.Base A ∧ (e ∈ A ↔ false = true) :=
      ⟨Y.val, Y.property, by simp [heY]⟩
    have hlt₁ := face_card_lt C e true h₁ ⟨Y.val, Y.property, by simp [heY]⟩
    have hlt₀ := face_card_lt C e false h₀ ⟨X.val, X.property, by simp [heX]⟩
    let x : {A : Finset α // (face C e true h₁).Base A} :=
      ⟨X.val, X.property, by simp [heX]⟩
    let y : {A : Finset α // (face C e false h₀).Base A} :=
      ⟨Y.val, Y.property, by simp [heY]⟩
    let s := basisSplit C e h₁ h₀
    change Brualdi.Ledger.HasHamPath (basisGraph C) (s.left x) (s.right y)
    apply s.hamPath_of_rich_faces (rich _ (by omega)) (rich _ (by omega)) hb x y
    intro hn₁ hn₀ hc₁ hc₀
    letI := hn₁
    letI := hn₀
    exact hamPath_of_hamConnected_faces C e h₁ h₀ hc₁ hc₀ hb x y

end Lit.NP

/-- **Theorem 2.3** (Naddef–Pulleyblank 1981, Corollary 3.3.2).
Every finite matroid basis graph is a hypercube or Hamilton-connected. The binders and conclusion
are exactly those of `naddef_pulleyblank` in `Cited.lean`. -/
theorem naddef_pulleyblank_proof (α : Type) [Fintype α] [DecidableEq α] (B : BaseFamily α) :
    (∃ t : ℕ, Nonempty (basisGraph B ≃g hypercube t)) ∨ Brualdi.Ledger.IsHamConnected (basisGraph B) :=
  Lit.NP.dichotomy B

/-- **Theorem 2.3, small cases.** With at most three bases the basis graph is complete, hence
Hamilton-connected. This proves the initial cases of NP's induction, not its general conclusion. -/
theorem naddef_pulleyblank_small (α : Type) [Fintype α] [DecidableEq α] (B : BaseFamily α)
    (hcard : Nat.card {X : Finset α // B.Base X} ≤ 3) :
    Brualdi.Ledger.IsHamConnected (basisGraph B) := by
  classical
  letI : Fintype {X : Finset α // B.Base X} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  rw [Lit.NP.complete_of_card_le_three B hcard]
  exact Lit.NP.complete_hamConnected

/-- **Theorem 2.3, constant-coordinate case.** If no coordinate splits the bases into two
nonempty faces, the basis graph is `Q₀`. -/
theorem naddef_pulleyblank_no_split (α : Type) [Fintype α] [DecidableEq α] (B : BaseFamily α)
    (h : ¬ ∃ e, (∃ A, B.Base A ∧ e ∈ A) ∧ (∃ C, B.Base C ∧ e ∉ C)) :
    Nonempty (basisGraph B ≃g hypercube 0) := by
  letI := Lit.NP.subsingleton_of_no_split B h
  exact ⟨Lit.NP.cubeZeroIso B⟩

/-- **Theorem 2.3, combinatorial-set prerequisite.** NP (1981), Theorem 3.3.1: two distinct
bases are nonadjacent exactly when another pair has the same union and intersection. -/
theorem naddef_pulleyblank_combinatorial (α : Type) [Fintype α] [DecidableEq α]
    (B : BaseFamily α) (X Y : {A : Finset α // B.Base A}) (hXY : X ≠ Y) :
    ¬ (basisGraph B).Adj X Y ↔
      ∃ U V : {A : Finset α // B.Base A},
        U ≠ X ∧ U ≠ Y ∧ V ≠ X ∧ V ≠ Y ∧ U ≠ V ∧
        U.val ∪ V.val = X.val ∪ Y.val ∧ U.val ∩ V.val = X.val ∩ Y.val := by
  constructor
  · exact Lit.NP.alternative_pair B X Y hXY
  · rintro ⟨U, V, hUX, hUY, _, _, _, huni, hint⟩ hAdj
    exact (Lit.NP.adjacent_pair_rigid B X Y U V hAdj huni hint).elim hUX hUY

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.naddef_pulleyblank_small
#print axioms Brualdi.InterchangeV5.naddef_pulleyblank_no_split
#print axioms Brualdi.InterchangeV5.naddef_pulleyblank_combinatorial
#print axioms Brualdi.InterchangeV5.Lit.NP.connected
#print axioms Brualdi.InterchangeV5.Lit.NP.face
#print axioms Brualdi.InterchangeV5.Lit.NP.faceEmbedding
#print axioms Brualdi.InterchangeV5.Lit.NP.face_card_lt
#print axioms Brualdi.InterchangeV5.Lit.NP.neighbor_avoiding
#print axioms Brualdi.InterchangeV5.Lit.NP.neighbor_containing
#print axioms Brualdi.InterchangeV5.Lit.NP.crossing_adj_iff
#print axioms Brualdi.InterchangeV5.Lit.NP.unique_neighbor_avoiding
#print axioms Brualdi.InterchangeV5.Lit.NP.unique_neighbor_containing
#print axioms Brualdi.InterchangeV5.Lit.NP.glue_face_paths
#print axioms Brualdi.InterchangeV5.Lit.NP.bipartite_of_no_crossing
#print axioms Brualdi.InterchangeV5.Lit.NP.hamPath_of_hamConnected_faces
#print axioms Brualdi.InterchangeV5.Lit.NP.bipartite_cube
#print axioms Brualdi.InterchangeV5.Lit.NP.cube_hamLaceable
#print axioms Brualdi.InterchangeV5.Lit.NP.crossing_square_containing
#print axioms Brualdi.InterchangeV5.Lit.NP.crossing_square_avoiding

#print axioms Brualdi.InterchangeV5.naddef_pulleyblank_proof
#print axioms Brualdi.InterchangeV5.Lit.NP.GraphSplit.mixed_crossing
#print axioms Brualdi.InterchangeV5.Lit.NP.GraphSplit.colored_crossing
