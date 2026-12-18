import CutScore

open SimpleGraph

namespace MostafaUnicyclic

theorem trail_uses_bridge_iff_disconnected {V : Type*} {G : SimpleGraph V}
    {u v a b : V} (bridge : G.IsBridge s(u, v)) (p : G.Walk a b)
    (trail : p.IsTrail) :
    s(u, v) ∈ p.edges ↔ ¬ (G.deleteEdges {s(u, v)}).Reachable a b := by
  let D := G.deleteEdges {s(u, v)}
  change s(u, v) ∈ p.edges ↔ ¬ D.Reachable a b
  refine ⟨?_, p.mem_edges_of_not_reachable_deleteEdges⟩
  intro used ab
  by_cases av : D.Reachable a v
  · have au : ¬ D.Reachable a u := fun au => (G.isBridge_iff.mp bridge) (au.symm.trans av)
    have bu : ¬ D.Reachable b u := fun bu => au (ab.trans bu)
    have au' : ¬ (G.deleteEdges {s(v, u)}).Reachable a u := by
      simpa only [Sym2.eq_swap (a := v) (b := u)] using au
    have bu' : ¬ (G.deleteEdges {s(v, u)}).Reachable b u := by
      simpa only [Sym2.eq_swap (a := v) (b := u)] using bu
    exact trail.notMem_edges_of_not_reachable au' bu'
      (by simpa only [Sym2.eq_swap (a := v) (b := u)] using used)
  · exact trail.notMem_edges_of_not_reachable av (fun bv => av (ab.trans bv)) used

theorem reachable_bridge_side {V : Type*} {G : SimpleGraph V} (conn : G.Connected)
    {u v a : V} (bridge : G.IsBridge s(u, v)) :
    (G.deleteEdges {s(u, v)}).Reachable a u ∨
      (G.deleteEdges {s(u, v)}).Reachable a v := by
  by_contra! h
  obtain ⟨p, hshort⟩ := conn.exists_walk_length_eq_dist a u
  have trail := (p.isPath_of_length_eq_dist hshort).isTrail
  have used := p.mem_edges_of_not_reachable_deleteEdges h.1
  exact trail.notMem_edges_of_not_reachable h.2 (G.isBridge_iff.mp bridge) used

theorem reachable_iff_same_bridge_side {V : Type*} {G : SimpleGraph V} (conn : G.Connected)
    {u v a b : V} (bridge : G.IsBridge s(u, v)) :
    (G.deleteEdges {s(u, v)}).Reachable a b ↔
      ((G.deleteEdges {s(u, v)}).Reachable a v ↔
        (G.deleteEdges {s(u, v)}).Reachable b v) := by
  constructor
  · intro ab
    exact ⟨fun av => ab.symm.trans av, ab.trans⟩
  · intro same
    obtain au | av := reachable_bridge_side (a := a) conn bridge
    · obtain bu | bv := reachable_bridge_side (a := b) conn bridge
      · exact au.trans bu.symm
      · exact ((G.isBridge_iff.mp bridge) (au.symm.trans (same.mpr bv))).elim
    · exact av.trans (same.mp av).symm

theorem degree_two_visits_iff_uses_edge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {v u a b : Fin n} (degree : G.degree v = 2)
    (adj : G.Adj v u) (av : a ≠ v) (bv : b ≠ v)
    (p : G.Walk a b) (path : p.IsPath) :
    v ∈ p.support ↔ s(u, v) ∈ p.edges := by
  constructor
  · intro visits
    obtain ⟨i, hi, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp visits
    have hi_pos : i ≠ 0 := fun h => av (by simpa [h] using hi)
    have hi_lt : i < p.length := lt_of_le_of_ne hi_le fun h => bv (by simpa [h] using hi)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos
    have before : G.Adj v (p.getVert j) := by
      rw [← hi]
      exact (p.adj_getVert_succ (by omega)).symm
    have after : G.Adj v (p.getVert (j + 2)) := by
      rw [← hi]
      exact p.adj_getVert_succ hi_lt
    have distinct : p.getVert j ≠ p.getVert (j + 2) := by
      intro equal
      have equation := path.getVert_injOn (show j ≤ p.length by omega)
        (show j + 2 ≤ p.length by omega) equal
      omega
    have neighbors : G.neighborFinset v = {p.getVert j, p.getVert (j + 2)} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [before, after]
      · simpa [distinct] using degree.le
    have member := (G.mem_neighborFinset v u).mpr adj
    rw [neighbors, Finset.mem_insert, Finset.mem_singleton] at member
    apply (p.mk_mem_edges_iff_exists).mpr
    rcases member with h | h
    · exact ⟨j, by omega, by rw [h, ← hi]⟩
    · exact ⟨j + 1, hi_lt, by rw [h, ← hi, Sym2.eq_swap]⟩
  · exact p.snd_mem_support_of_mem_edges

noncomputable def bridgeSide {V : Type*} (G : SimpleGraph V) (u v a : V) : Bool := by
  classical
  exact decide ((G.deleteEdges {s(u, v)}).Reachable a v)

theorem bridge_betweenness_lower {n : ℕ} (G : SimpleGraph (Fin n))
    (conn : G.Connected) {u v : Fin n} (bridge : G.IsBridge s(u, v)) :
    ((Finset.univ.filter fun a => a ≠ v ∧ bridgeSide G u v a = false).card : ℚ) *
      ((Finset.univ.filter fun a => a ≠ v ∧ bridgeSide G u v a = true).card : ℚ) ≤
      mostafaProblemTwoBetweenness G v := by
  apply score_ge_geodesic_cut G conn v (bridgeSide G u v)
  intro a b _ _ _ p _ separated
  have disconnected : ¬ (G.deleteEdges {s(u, v)}).Reachable a b := by
    rw [reachable_iff_same_bridge_side conn bridge]
    classical
    simpa only [bridgeSide, ne_eq, decide_eq_decide] using separated
  exact p.snd_mem_support_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges disconnected)

theorem degree_two_bridge_betweenness {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (conn : G.Connected) {u v : Fin n} (degree : G.degree v = 2)
    (adj : G.Adj v u) (bridge : G.IsBridge s(u, v)) :
    mostafaProblemTwoBetweenness G v =
      ((Finset.univ.filter fun a => a ≠ v ∧ bridgeSide G u v a = false).card : ℚ) *
      ((Finset.univ.filter fun a => a ≠ v ∧ bridgeSide G u v a = true).card : ℚ) := by
  apply score_of_geodesic_cut G conn v (bridgeSide G u v)
  intro a b _ av bv p hp
  have path := p.isPath_of_length_eq_dist hp
  rw [degree_two_visits_iff_uses_edge G degree adj av bv p path,
    trail_uses_bridge_iff_disconnected bridge p path.isTrail,
    reachable_iff_same_bridge_side (a := a) (b := b) conn bridge]
  classical
  simp only [bridgeSide, ne_eq, decide_eq_decide]

#print axioms MostafaUnicyclic.bridge_betweenness_lower
#print axioms MostafaUnicyclic.degree_two_bridge_betweenness

end MostafaUnicyclic
