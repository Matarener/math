import Mathlib

/-!
# Even edge sets in graphs of large girth

If `H ≤ G` is a nonempty subgraph in which every vertex has even degree,
then `H` contains a cycle, and therefore `H` has at least `girth G` edges.

This is the combinatorial fact behind the "light weight" part of the hash layer:
the vertex-parity map of a graph of girth `g` never vanishes on a nonzero
vector of Hamming weight `< g`.
-/

namespace Magnif

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonempty graph in which every vertex has even degree is not acyclic. -/
theorem not_isAcyclic_of_even_degree (H : SimpleGraph V) [DecidableRel H.Adj]
    (hne : H ≠ ⊥) (heven : ∀ v, Even (H.degree v)) : ¬ H.IsAcyclic := by
  intro hacyc
  obtain ⟨u, v, huv⟩ : ∃ u v, H.Adj u v := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext a b; simp [hcon a b])
  set c := H.connectedComponentMk u with hc
  have htree : c.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent c
  have hu : u ∈ c.supp := by simp [hc]
  have hv : v ∈ c.supp := by
    simp only [hc, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact huv.reachable.symm
  have : Nontrivial c := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, by
    intro h; exact huv.ne (congrArg Subtype.val h)⟩⟩
  classical
  obtain ⟨w, hw⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hsub : H.neighborSet w ⊆ c.supp := by
    intro x hx
    have hwc : (w : V) ∈ c.supp := w.2
    rw [ConnectedComponent.mem_supp_iff] at hwc ⊢
    rw [← hwc]
    exact ConnectedComponent.eq.mpr ((mem_neighborSet _ _ _).mp hx).reachable.symm
  have hdeg : c.toSimpleGraph.degree w = H.degree w := by
    unfold ConnectedComponent.toSimpleGraph
    convert degree_induce_of_neighborSet_subset (G := H) (s := c.supp) (v := w) hsub
    all_goals exact Iff.rfl
  have h1 : H.degree w = 1 := by rw [← hdeg]; convert hw
  have := heven w
  rw [h1] at this
  exact Nat.not_even_one this

/-- **Even edge sets are long.** If `H ≤ G`, `H` has an edge, and every vertex has even
`H`-degree, then the extended girth of `G` is at most the number of edges of `H`. -/
theorem egirth_le_card_edges_of_even (G H : SimpleGraph V) [DecidableRel H.Adj]
    (hle : H ≤ G) (hne : H ≠ ⊥) (heven : ∀ v, Even (H.degree v)) :
    G.egirth ≤ H.edgeFinset.card := by
  have hcyc := not_isAcyclic_of_even_degree H hne heven
  obtain ⟨a, w, hw, heq⟩ := exists_egirth_eq_length.mpr hcyc
  calc G.egirth ≤ H.egirth := egirth_anti hle
    _ = w.length := heq
    _ ≤ H.edgeFinset.card := by
      exact_mod_cast hw.isTrail.length_le_card_edgeFinset

/-- Contrapositive form used for the hash layer: an edge set with fewer than `girth`
edges always has a vertex of odd degree (so its vertex-parity vector is nonzero). -/
theorem exists_odd_degree_of_card_lt (G H : SimpleGraph V) [DecidableRel H.Adj]
    (hle : H ≤ G) (hne : H ≠ ⊥) (hsmall : (H.edgeFinset.card : ℕ∞) < G.egirth) :
    ∃ v, ¬ Even (H.degree v) := by
  by_contra hcon
  push Not at hcon
  exact absurd (egirth_le_card_edges_of_even G H hle hne hcon) (not_le.mpr hsmall)

end Magnif

namespace Magnif

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex-parity layer: the input is a set `S` of edges (the support of a 0/1 vector on
`E(G)`), the output at vertex `v` is the parity of the number of edges of `S` at `v`. -/
def vertexParity (S : Finset (Sym2 V)) (v : V) : ZMod 2 :=
  ((S.filter fun e => v ∈ e).card : ZMod 2)

/-- **Light-weight lemma for one hash layer.** If `S` is a nonempty set of edges of `G` with
fewer than `girth G` elements, the vertex-parity vector of `S` is nonzero. -/
theorem vertexParity_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hne : S.Nonempty)
    (hsmall : (S.card : ℕ∞) < G.egirth) :
    vertexParity S ≠ 0 := by
  classical
  set H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) with hH
  have hdiag : ∀ e ∈ S, ¬ e.IsDiag := by
    intro e he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS he))
  have hedges : H.edgeFinset = S := by
    ext e
    rw [mem_edgeFinset, hH, edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · intro h; exact ⟨h, hdiag e h⟩
  have hle : H ≤ G := by
    intro a b hab
    rw [hH, fromEdgeSet_adj] at hab
    exact (mem_edgeFinset.mp (hS hab.1))
  have hHne : H ≠ ⊥ := by
    intro hbot
    obtain ⟨e, he⟩ := hne
    have h1 : e ∈ H.edgeFinset := by rw [hedges]; exact he
    have h2 : e ∈ H.edgeSet := mem_edgeFinset.mp h1
    rw [hbot] at h2
    simp at h2
  have hdeg : ∀ v, H.degree v = (S.filter fun e => v ∈ e).card := by
    intro v
    rw [← card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp only [mem_incidenceFinset, mem_filter, incidenceSet, Set.mem_ofPred_eq]
    rw [← mem_edgeFinset, hedges]
  intro hzero
  have heven : ∀ v, Even (H.degree v) := by
    intro v
    have h0 := congrFun hzero v
    simp only [vertexParity, Pi.zero_apply] at h0
    rw [hdeg v]
    exact (ZMod.natCast_eq_zero_iff_even).mp h0
  have h3 := egirth_le_card_edges_of_even G H hle hHne heven
  have h4 : G.egirth ≤ (S.card : ℕ∞) := by
    convert h3 using 3
    apply Finset.coe_inj.mp
    rw [coe_edgeFinset, hH, edgeSet_fromEdgeSet]
    ext e
    simp only [Finset.mem_coe, Set.mem_sdiff]
    exact ⟨fun h => ⟨h, hdiag e h⟩, fun h => h.1⟩
  exact absurd h4 (not_le.mpr hsmall)

end Magnif
