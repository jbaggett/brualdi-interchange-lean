/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.InterchangeV5.Supplement
import BrualdiLean.InterchangeV5.Blocks
import BrualdiLean.InterchangeV5.Matroid
import BrualdiLean.InterchangeV5.Example62
import BrualdiLean.InterchangeV5.Assembly

/-!
# Further claims in Sections 1–4 and Example 6.2

This module proves the claims added after the statement audit of `Supplement.lean`:
the lower bound for Hamilton cycles, bipartiteness of finite Cartesian products,
the equivalence of the basis-family definitions, rectangle adjacency, the minimum
directed-cycle length, uniqueness of blocks, the description of CT₃, quotient
adjacency, symmetry of admissible partners, and the remaining Example 6.2 facts.

For CT₃ and Example 6.2, the concrete claims are checked by kernel reduction on
six permutations and the twelve matrices already classified in `Example62.lean`.
For block uniqueness, direct comparison of overlapping rectangles replaces the
paper's identification with components of the variable-cell bipartite graph.
-/

set_option autoImplicit false

namespace Brualdi.InterchangeV5

namespace Cov

/-- The even permutations first, and the three transpositions second. -/
def ct3Vertex : Fin 3 ⊕ Fin 3 → Equiv.Perm (Fin 3) :=
  Sum.elim ![1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]
    ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]

lemma ct3Vertex_injective : Function.Injective ct3Vertex := by decide

noncomputable def ct3Equiv : (Fin 3 ⊕ Fin 3) ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ct3Vertex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ct3Vertex_injective, by simp [Fintype.card_perm, Nat.factorial]⟩)

lemma ct3_adjacency : ∀ x y : Fin 3 ⊕ Fin 3,
    (Brualdi.Ledger.CompleteTranspositionGraph 3).Adj (ct3Vertex x) (ct3Vertex y) ↔
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y := by
  unfold Brualdi.Ledger.CompleteTranspositionGraph Equiv.Perm.IsSwap
  simp only [SimpleGraph.fromRel_adj]
  unfold completeBipartiteGraph
  decide

/-- The Example 6.2 graph on the twelve indices of the printed list. -/
def ex62Graph : SimpleGraph (Fin 12) where
  Adj i j := Interchange (Ex62.matrix i) (Ex62.matrix j)
  symm := ⟨fun _ _ => Fibers.interchange_symm⟩
  loopless := ⟨fun _ h => Fibers.interchange_ne h rfl⟩

instance : DecidableRel ex62Graph.Adj := fun _ _ => Ex62.decidableInterchange _ _

noncomputable def ex62Iso : ex62Graph ≃g IG R62 S62 where
  toEquiv := Ex62.classEquiv
  map_rel_iff' := Fibers.ig_adj_iff

-- The paper reports the count in Figure 3. We check its unordered edge set
-- on the twelve previously classified matrices, rather than all Boolean matrices.
set_option maxHeartbeats 400000 in
-- Allow the bounded kernel computation of the edge set on twelve vertices.
lemma ex62_edges : ex62Graph.edgeFinset.card = 33 := by decide

set_option maxHeartbeats 400000 in
-- Allow the bounded kernel check of the 144 ordered pairs of listed matrices.
lemma ex62_small_fiber_adj : ∀ i j : Fin 12,
    rowPattern (Ex62.matrix i) 2 ≠ {0} →
    rowPattern (Ex62.matrix i) 2 = rowPattern (Ex62.matrix j) 2 →
    i ≠ j → Interchange (Ex62.matrix i) (Ex62.matrix j) := by decide

lemma ex62_exit : ∀ j : Fin 12, rowPattern (Ex62.matrix j) 2 = {0} →
    (Interchange (Ex62.matrix 5) (Ex62.matrix j) ↔
      Ex62.matrix j = ex62Path[6]! ∨ Ex62.matrix j = ex62Path[8]!) := by decide

noncomputable def ex62FiberIso (c : Fin 4) (hc : c ≠ 0) :
    fiberGraph R62 S62 2 {c} ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Fintype.equivFinOfCardEq (Ex62.other_fiber_card c hc)
  map_rel_iff' := by
    intro X Y
    simp only [SimpleGraph.top_adj, ne_eq, Equiv.apply_eq_iff_eq]
    change X ≠ Y ↔ (IG R62 S62).Adj X.val Y.val
    constructor
    · intro hne
      obtain ⟨i, hi⟩ := Ex62.vertex_surjective X.val
      obtain ⟨j, hj⟩ := Ex62.vertex_surjective Y.val
      rw [← hi, ← hj, Fibers.ig_adj_iff]
      apply ex62_small_fiber_adj i j
      · change rowPattern (Ex62.vertex i).val 2 ≠ {0}
        rw [hi, X.property]
        simpa using hc
      · change rowPattern (Ex62.vertex i).val 2 = rowPattern (Ex62.vertex j).val 2
        rw [hi, hj, X.property, Y.property]
      · intro hij
        apply hne
        exact Subtype.ext (hi.symm.trans ((congrArg Ex62.vertex hij).trans hj))
    · intro h hXY
      exact h.ne (congrArg Subtype.val hXY)

/-- Equal line sums and exactly two changed entries force opposite original bits. -/
lemma opposite_bits {α : Type} [Fintype α]
    (f g : α → Bool) (a b : α) (hab : a ≠ b)
    (hc : (Finset.univ.filter (fun x => f x = true)).card =
      (Finset.univ.filter (fun x => g x = true)).card)
    (ha : f a ≠ g a) (hb : f b ≠ g b)
    (hout : ∀ x, x ≠ a → x ≠ b → f x = g x) : f a ≠ f b := by
  classical
  simp only [Finset.card_filter] at hc
  have hrest : (∑ x ∈ (Finset.univ.erase a).erase b, if f x = true then 1 else 0) =
      ∑ x ∈ (Finset.univ.erase a).erase b, if g x = true then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    rw [hout x (Finset.mem_erase.mp hx'.2).1 hx'.1]
  have hba : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ _ hba, ← Finset.sum_erase_add _ _ hba, hrest] at hc
  cases hfa : f a <;> cases hga : g a <;> cases hfb : f b <;> cases hgb : g b <;>
    simp only [hfa, hga, hfb, hgb, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false] at hc ha hb ⊢ <;> omega

/-- A nonempty rectangle in either disjoint presentation has a matching rectangle. -/
lemma matching_rectangle {ι κ T U : Type}
    (I : T → Finset ι) (J : T → Finset κ) (I' : U → Finset ι) (J' : U → Finset κ)
    (hI : Pairwise (fun k l => Disjoint (I k) (I l)))
    (hJ : Pairwise (fun k l => Disjoint (J k) (J l)))
    (hI' : Pairwise (fun k l => Disjoint (I' k) (I' l)))
    (hJ' : Pairwise (fun k l => Disjoint (J' k) (J' l)))
    (hcover : ∀ i j, (∃ k, i ∈ I k ∧ j ∈ J k) ↔ ∃ l, i ∈ I' l ∧ j ∈ J' l)
    (k : T) (hne : (I k).Nonempty ∧ (J k).Nonempty) :
    ∃ l, I k ×ˢ J k = I' l ×ˢ J' l := by
  classical
  obtain ⟨i, hi⟩ := hne.1
  obtain ⟨j, hj⟩ := hne.2
  obtain ⟨l, hil, hjl⟩ := (hcover i j).mp ⟨k, hi, hj⟩
  have uniqueI : ∀ a b x, x ∈ I a → x ∈ I b → a = b := by
    intro a b x ha hb
    by_contra hn
    exact Finset.disjoint_left.mp (hI hn) ha hb
  have uniqueJ : ∀ a b x, x ∈ J a → x ∈ J b → a = b := by
    intro a b x ha hb
    by_contra hn
    exact Finset.disjoint_left.mp (hJ hn) ha hb
  have uniqueI' : ∀ a b x, x ∈ I' a → x ∈ I' b → a = b := by
    intro a b x ha hb
    by_contra hn
    exact Finset.disjoint_left.mp (hI' hn) ha hb
  have uniqueJ' : ∀ a b x, x ∈ J' a → x ∈ J' b → a = b := by
    intro a b x ha hb
    by_contra hn
    exact Finset.disjoint_left.mp (hJ' hn) ha hb
  have hrows : I k = I' l := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, hxa, hja⟩ := (hcover x j).mp ⟨k, hx, hj⟩
      simpa [uniqueJ' a l j hja hjl] using hxa
    · intro hx
      obtain ⟨a, hxa, hja⟩ := (hcover x j).mpr ⟨l, hx, hjl⟩
      simpa [uniqueJ a k j hja hj] using hxa
  have hcols : J k = J' l := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, hia, hxa⟩ := (hcover i x).mp ⟨k, hi, hx⟩
      simpa [uniqueI' a l i hia hil] using hxa
    · intro hx
      obtain ⟨a, hia, hxa⟩ := (hcover i x).mpr ⟨l, hil, hx⟩
      simpa [uniqueI a k i hia hi] using hxa
  exact ⟨l, by rw [hrows, hcols]⟩

/-- A directed triangle is impossible because each arc changes sides. -/
lemma no_directed_triangle {ι κ : Type} (M : Mat ι κ) (x y z : ι ⊕ κ) :
    ¬ (GammaArc M x y ∧ GammaArc M y z ∧ GammaArc M z x) := by
  cases x <;> cases y <;> cases z <;> simp [GammaArc]

end Cov

/-- Section 3: CT₃ is the complete bipartite graph K₃,₃. -/
theorem remarkCT3 : RemarkCT3 := by
  exact ⟨(show completeBipartiteGraph (Fin 3) (Fin 3) ≃g
    Brualdi.Ledger.CompleteTranspositionGraph 3 from
      { toEquiv := Cov.ct3Equiv, map_rel_iff' := Cov.ct3_adjacency _ _ }).symm⟩

/-- Example 6.2: the three K₂ fibers, 33 edges, and the two permitted exits. -/
theorem example62More : Example62More := by
  refine ⟨fun c hc => ⟨Cov.ex62FiberIso c hc⟩, ?_, ?_⟩
  · rw [← Nat.card_congr Cov.ex62Iso.mapEdgeSet, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card]
    exact Cov.ex62_edges
  · intro X Y hx hy
    change X.val = (Ex62.vertex 5).val at hx
    have hX : X = Ex62.vertex 5 := Subtype.ext hx
    subst X
    obtain ⟨j, rfl⟩ := Ex62.vertex_surjective Y
    rw [Fibers.ig_adj_iff]
    exact Cov.ex62_exit j hy

/-- Section 2.2: four changed cells in a rectangle are exactly an interchange. -/
theorem fact22Adjacency : Fact22Adjacency := by
  intro ι κ _ _ _ _ r s M N
  rw [Fibers.ig_adj_iff]
  constructor
  · rintro ⟨i, i', j, j', hi, hj, h1, h2, h3, h4, h5, h6, h7, h8, hout⟩
    refine ⟨i, i', j, j', hi, hj, ?_⟩
    intro a b
    constructor
    · intro hne
      by_contra hn
      exact hne (hout a b hn).symm
    · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp only [h1, h2, h3, h4, h5, h6, h7, h8] <;> decide
  · rintro ⟨i, i', j, j', hi, hj, hdiff⟩
    have h1 := (hdiff i j).mpr (by tauto)
    have h2 := (hdiff i' j').mpr (by tauto)
    have h3 := (hdiff i j').mpr (by tauto)
    have h4 := (hdiff i' j).mpr (by tauto)
    have hout : ∀ a b, ¬ ((a = i ∨ a = i') ∧ (b = j ∨ b = j')) →
        N.val a b = M.val a b := by
      intro a b hn
      exact (not_not.mp (fun he => hn ((hdiff a b).mp he))).symm
    have hr := Cov.opposite_bits (M.val i) (N.val i) j j' hj
      ((M.property.1 i).trans (N.property.1 i).symm) h1 h3
      (fun b hb hb' => (hout i b (by tauto)).symm)
    have hc := Cov.opposite_bits (fun a => M.val a j) (fun a => N.val a j) i i' hi
      ((M.property.2 j).trans (N.property.2 j).symm) h1 h4
      (fun a ha ha' => (hout a j (by tauto)).symm)
    have hr' := Cov.opposite_bits (M.val i') (N.val i') j j' hj
      ((M.property.1 i').trans (N.property.1 i').symm) h4 h2
      (fun b hb hb' => (hout i' b (by tauto)).symm)
    have other : ∀ a b : Bool, a ≠ b → b = !a := by decide
    have eC := other _ _ hr
    have eD := other _ _ hc
    have eB : M.val i' j' = M.val i j := by
      rw [other _ _ hr', eD, Bool.not_not]
    have eA' := other _ _ h1
    have eB' : N.val i' j' = !M.val i j := by rw [other _ _ h2, eB]
    have eC' : N.val i j' = M.val i j := by rw [other _ _ h3, eC, Bool.not_not]
    have eD' : N.val i' j = M.val i j := by rw [other _ _ h4, eD, Bool.not_not]
    cases he : M.val i j
    · simp only [he, Bool.not_false] at eC eD eB eA' eB' eC' eD'
      exact ⟨i, i', j', j, hi, hj.symm, eC, eD, he, eB,
        eC', eD', eA', eB', fun a b hab => hout a b (by tauto)⟩
    · simp only [he, Bool.not_true] at eC eD eB eA' eB' eC' eD'
      exact ⟨i, i', j, j', hi, hj, he, eB, eC, eD, eA', eB', eC', eD', hout⟩

/-- Section 2.1: a finite product is bipartite exactly when its factors are. -/
theorem remarkPiBoxBipartite : RemarkPiBoxBipartite := by
  classical
  intro t W G hne
  exact ⟨fun h k => Assembly.factor_bipartite G (fun i => Classical.choice (hne i)) h k,
    Assembly.pi_bipartite t G⟩

/-- Section 2.4: an alternating directed cycle has at least four vertices. -/
theorem remarkDirCycleLength : RemarkDirCycleLength := by
  intro ι κ _ _ _ _ M C
  obtain ⟨l, hn, hlen, harcs⟩ := C
  change 4 ≤ l.length
  rcases l with _ | ⟨x, l⟩
  · simp at hlen
  rcases l with _ | ⟨y, l⟩
  · simp at hlen
  rcases l with _ | ⟨z, l⟩
  · have hxy := harcs (x, y) (by simp [List.rotate])
    have hyx := harcs (y, x) (by simp [List.rotate])
    cases x <;> cases y <;> simp_all [GammaArc]
  rcases l with _ | ⟨w, l⟩
  · apply False.elim
    apply Cov.no_directed_triangle M x y z
    exact ⟨harcs (x, y) (by simp [List.rotate]),
      harcs (y, z) (by simp [List.rotate]), harcs (z, x) (by simp [List.rotate])⟩
  · simp

/-- Section 4: quotient edges are exactly exchanges of one element. -/
theorem remarkQLAdj : RemarkQLAdj := by
  intro ι κ _ _ _ _ r s L p q
  exact Mat.ql_adj_iff observationF2 corollary42 r s L p q

/-- Proposition 2.7: the variable rectangles determine the blocks uniquely. -/
theorem remarkBlocksUnique : RemarkBlocksUnique := by
  intro ι κ _ _ _ _ r s t t' I J I' J' hI hJ hI' hJ' hne hne' hv hv'
  have hcover := fun i j => (hv i j).symm.trans (hv' i j)
  apply Finset.Subset.antisymm
  · intro R hR
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨l, hl⟩ := Cov.matching_rectangle I J I' J' hI hJ hI' hJ' hcover k (hne k)
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl.symm⟩
  · intro R hR
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨k, hk⟩ := Cov.matching_rectangle I' J' I J hI' hJ' hI hJ
      (fun i j => (hcover i j).symm) l (hne' l)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩

/-- Section 1: a Hamilton cycle requires at least three vertices. -/
theorem brualdiFirstQuestionConverse : BrualdiFirstQuestionConverse := by
  intro ι κ _ _ _ _ r s ⟨X, c, hc⟩
  rw [← hc.length_eq]
  exact hc.isCycle.three_le_length

/-- Section 2.1: the two encodings of the basis-exchange axiom agree. -/
theorem isBasisFamilyIff : IsBasisFamilyIff := by
  intro α _ _ F
  constructor
  · rintro ⟨hne, hex⟩
    refine ⟨⟨(· ∈ F), hne, ?_⟩, fun _ => Iff.rfl⟩
    intro A B e hA hB he heB
    obtain ⟨f, hf, hnew⟩ := hex A hA B hB e (Finset.mem_sdiff.mpr ⟨he, heB⟩)
    exact ⟨f, (Finset.mem_sdiff.mp hf).1, (Finset.mem_sdiff.mp hf).2, hnew⟩
  · rintro ⟨B, hB⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨X, hX⟩ := B.exists_base
      exact ⟨X, (hB X).mp hX⟩
    · intro X hX Y hY e he
      obtain ⟨f, hf, hnf, hnew⟩ := B.exchange ((hB X).mpr hX) ((hB Y).mpr hY)
        (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
      exact ⟨f, Finset.mem_sdiff.mpr ⟨hf, hnf⟩, (hB _).mp hnew⟩

/-- Section 4: admissibility of a partner is symmetric. -/
theorem remarkAdmissibleSymm : RemarkAdmissibleSymm := by
  intro W _ F x y h
  rcases h with ⟨hcard, hxy⟩ | ⟨hb, hcard, hcol⟩ | ⟨hb, hxy⟩
  · exact Or.inl ⟨hcard, hxy.symm⟩
  · exact Or.inr (Or.inl ⟨hb, hcard, fun col hc => (hcol col hc).symm⟩)
  · exact Or.inr (Or.inr ⟨hb, hxy.symm⟩)

end Brualdi.InterchangeV5

#print axioms Brualdi.InterchangeV5.brualdiFirstQuestionConverse
#print axioms Brualdi.InterchangeV5.isBasisFamilyIff
#print axioms Brualdi.InterchangeV5.remarkAdmissibleSymm
#print axioms Brualdi.InterchangeV5.remarkPiBoxBipartite
#print axioms Brualdi.InterchangeV5.remarkDirCycleLength
#print axioms Brualdi.InterchangeV5.remarkQLAdj
#print axioms Brualdi.InterchangeV5.remarkBlocksUnique
#print axioms Brualdi.InterchangeV5.fact22Adjacency
#print axioms Brualdi.InterchangeV5.remarkCT3
#print axioms Brualdi.InterchangeV5.example62More
