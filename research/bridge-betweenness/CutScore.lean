import Target

open SimpleGraph
open scoped BigOperators

namespace MostafaUnicyclic

private theorem card_ordered_cut_pairs {n : ℕ} (v : Fin n) (side : Fin n → Bool) :
    let left := Finset.univ.filter fun x => x ≠ v ∧ side x = false
    let right := Finset.univ.filter fun x => x ≠ v ∧ side x = true
    let endpoints : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
    (endpoints.filter fun p => side p.1 ≠ side p.2).card = left.card * right.card := by
  dsimp only
  classical
  let left : Finset (Fin n) := Finset.univ.filter fun x => x ≠ v ∧ side x = false
  let right : Finset (Fin n) := Finset.univ.filter fun x => x ≠ v ∧ side x = true
  let endpoints : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
  let across := endpoints.filter fun p => side p.1 ≠ side p.2
  let canonical (p : Fin n × Fin n) := if p.1 < p.2 then p else p.swap
  have memberships {x y : Fin n} (h : (x, y) ∈ left.product right) :
      (x ≠ v ∧ side x = false) ∧ (y ≠ v ∧ side y = true) := by
    simpa [left, right] using h
  have image : (left.product right).image canonical = across := by
    ext p
    rcases p with ⟨a, b⟩
    constructor
    · intro member
      obtain ⟨⟨x, y⟩, hx, eq⟩ := Finset.mem_image.mp member
      rw [← eq]
      have ⟨⟨xv, xside⟩, yv, yside⟩ := memberships hx
      have different : x ≠ y := by
        intro eq
        simp [eq, yside] at xside
      rcases lt_or_gt_of_ne different with h | h
      · simp [across, endpoints, canonical, h, xv, yv, xside, yside]
      · simp [across, endpoints, canonical, h, h.not_gt, xv, yv, xside, yside]
    · intro member
      have h : a < b ∧ a ≠ v ∧ b ≠ v ∧ side a ≠ side b := by
        simpa [across, endpoints, and_assoc] using member
      obtain ⟨before, av, bv, different⟩ := h
      cases ha : side a <;> cases hb : side b
      · exact (different (ha.trans hb.symm)).elim
      · exact Finset.mem_image.mpr ⟨(a, b), by simp [left, right, av, bv, ha, hb],
          by simp [canonical, before]⟩
      · exact Finset.mem_image.mpr ⟨(b, a), by simp [left, right, av, bv, ha, hb],
          by simp [canonical, before.not_gt]⟩
      · exact (different (ha.trans hb.symm)).elim
  have injective : Set.InjOn canonical (left.product right) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hb eq
    have ⟨⟨_, aSide⟩, _, bSide⟩ := memberships ha
    have ⟨⟨_, cSide⟩, _, dSide⟩ := memberships hb
    by_cases ab : a < b <;> by_cases cd : c < d <;> simp [canonical, ab, cd] at eq ⊢
    · exact eq
    · rcases eq with ⟨rfl, _⟩
      simp [aSide] at dSide
    · rcases eq with ⟨rfl, _⟩
      simp [bSide] at cSide
    · exact eq.symm
  change across.card = left.card * right.card
  rw [← image, Finset.card_image_of_injOn injective]
  exact Finset.card_product _ _

/-- Count unordered endpoint pairs across a two-part cut and calculate the
betweenness score when the through-vertex condition agrees with the cut. -/
theorem score_of_geodesic_cut {n : ℕ} (G : SimpleGraph (Fin n))
    (connected : G.Connected) (v : Fin n) (side : Fin n → Bool)
    (crossing : ∀ {a b : Fin n}, a < b → a ≠ v → b ≠ v →
      ∀ w : G.Walk a b, w.length = G.dist a b →
        (v ∈ w.support ↔ side a ≠ side b)) :
    mostafaProblemTwoBetweenness G v =
      ((Finset.univ.filter fun x => x ≠ v ∧ side x = false).card : ℚ) *
      ((Finset.univ.filter fun x => x ≠ v ∧ side x = true).card : ℚ) := by
  classical
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  let left : Finset (Fin n) := Finset.univ.filter fun x => x ≠ v ∧ side x = false
  let right : Finset (Fin n) := Finset.univ.filter fun x => x ≠ v ∧ side x = true
  let endpoints : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
  let across := endpoints.filter fun p => side p.1 ≠ side p.2
  change (∑ p ∈ endpoints,
      (let geodesics := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
       ((geodesics.filter fun w => v ∈ w.support).card : ℚ) / (geodesics.card : ℚ))) =
    (left.card : ℚ) * (right.card : ℚ)
  rw [← Nat.cast_mul, ← card_ordered_cut_pairs v side]
  have count : (across.card : ℚ) = ∑ _ ∈ across, (1 : ℚ) := by simp
  rw [count]
  change _ = ∑ _ ∈ endpoints.filter (fun p => side p.1 ≠ side p.2), (1 : ℚ)
  rw [Finset.sum_filter (s := endpoints)]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨ordered, away1, away2⟩ := (Finset.mem_filter.mp hp).2
  let walks := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
  change ((walks.filter fun w => v ∈ w.support).card : ℚ) / (walks.card : ℚ) =
    if side p.1 ≠ side p.2 then 1 else 0
  by_cases cross : side p.1 ≠ side p.2
  · have all : walks.filter (fun w => v ∈ w.support) = walks :=
      Finset.filter_eq_self.mpr fun w hw =>
        (crossing ordered away1 away2 w (mem_finsetWalkLength_iff.mp hw)).mpr cross
    obtain ⟨walk, shortest⟩ := connected.exists_walk_length_eq_dist p.1 p.2
    have nonzero : (walks.card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨walk, mem_finsetWalkLength_iff.mpr shortest⟩)
    rw [all, div_self nonzero, ite_eq_left cross]
  · have empty : walks.filter (fun w => v ∈ w.support) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨shortest, visits⟩ := Finset.mem_filter.mp hw
      exact cross ((crossing ordered away1 away2 w (mem_finsetWalkLength_iff.mp shortest)).mp visits)
    simp [empty, cross]

/-- Count the pairs whose shortest walks are forced through the vertex by the cut. -/
theorem score_ge_geodesic_cut {n : ℕ} (G : SimpleGraph (Fin n))
    (connected : G.Connected) (v : Fin n) (side : Fin n → Bool)
    (crossing : ∀ {a b : Fin n}, a < b → a ≠ v → b ≠ v →
      ∀ w : G.Walk a b, w.length = G.dist a b →
        (side a ≠ side b → v ∈ w.support)) :
    ((Finset.univ.filter fun x => x ≠ v ∧ side x = false).card : ℚ) *
      ((Finset.univ.filter fun x => x ≠ v ∧ side x = true).card : ℚ) ≤
      mostafaProblemTwoBetweenness G v := by
  classical
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  let endpoints : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
  let across := endpoints.filter fun p => side p.1 ≠ side p.2
  rw [← Nat.cast_mul, ← card_ordered_cut_pairs v side]
  have count : (across.card : ℚ) = ∑ _ ∈ across, (1 : ℚ) := by simp
  rw [count]
  change (∑ _ ∈ endpoints.filter (fun p => side p.1 ≠ side p.2), (1 : ℚ)) ≤
    ∑ p ∈ endpoints,
      (let geodesics := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
       ((geodesics.filter fun w => v ∈ w.support).card : ℚ) / (geodesics.card : ℚ))
  rw [Finset.sum_filter (s := endpoints)]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨ordered, away1, away2⟩ := (Finset.mem_filter.mp hp).2
  let walks := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
  by_cases cross : side p.1 ≠ side p.2
  · have all : walks.filter (fun w => v ∈ w.support) = walks :=
      Finset.filter_eq_self.mpr fun w hw =>
        crossing ordered away1 away2 w (mem_finsetWalkLength_iff.mp hw) cross
    obtain ⟨walk, shortest⟩ := connected.exists_walk_length_eq_dist p.1 p.2
    have nonzero : (walks.card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨walk, mem_finsetWalkLength_iff.mpr shortest⟩)
    change (if side p.1 ≠ side p.2 then (1 : ℚ) else 0) ≤
      ((walks.filter fun w => v ∈ w.support).card : ℚ) / (walks.card : ℚ)
    rw [all, div_self nonzero, ite_eq_left cross]
  · rw [ite_eq_right cross]
    exact div_nonneg (by positivity) (by positivity)


end MostafaUnicyclic

#print axioms MostafaUnicyclic.score_of_geodesic_cut

#print axioms MostafaUnicyclic.score_ge_geodesic_cut
