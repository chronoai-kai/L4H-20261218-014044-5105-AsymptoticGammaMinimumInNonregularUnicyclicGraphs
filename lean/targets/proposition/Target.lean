import Mathlib

open scoped BigOperators

/-- Unnormalized geodesic betweenness from Section 2.1, with one representative
    of each unordered pair of distinct endpoints away from v. -/
noncomputable def mostafaProblemTwoBetweenness {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) : ℚ := by
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  let endpoints : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
  exact ∑ p ∈ endpoints,
    let geodesics := G.finsetWalkLength (G.dist p.1 p.2) p.1 p.2
    ((geodesics.filter fun w => v ∈ w.support).card : ℚ) / (geodesics.card : ℚ)

/-- The two natural-number cardinalities C and D from Definition 2.1. -/
noncomputable def mostafaProblemTwoPairCounts {n : ℕ} (G : SimpleGraph (Fin n)) :
    ℕ × ℕ := by
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let score := mostafaProblemTwoBetweenness G
  let product : Fin n × Fin n → ℚ := fun p =>
    ((G.degree p.1 : ℚ) - (G.degree p.2 : ℚ)) * (score p.1 - score p.2)
  exact ((pairs.filter fun p => 0 < product p).card,
    (pairs.filter fun p => product p < 0).card)

def mostafaProblemTwoEligible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  4 ≤ n ∧ G.Connected ∧ Nat.card G.edgeSet = n ∧ ∃ u v, G.degree u ≠ G.degree v

/-- At each order n at least four the admissible range is finite and nonempty.
    Theorem 1.1 gives the positive denominator on the whole graph class. -/
noncomputable def mostafaProblemTwoMinimum (n : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ G : SimpleGraph (Fin n), mostafaProblemTwoEligible G ∧
    (let counts := mostafaProblemTwoPairCounts G
     let c : ℚ := counts.1
     let d : ℚ := counts.2
     0 < counts.1 + counts.2 ∧ x = (((c - d) / (c + d) : ℚ) : ℝ))}

/-- Section 6, Problem 2, with k + 4 running through all eligible orders. -/
def wishpool_target_prop : Prop :=
  Filter.liminf
    (fun k : ℕ => ((k + 4 : ℕ) : ℝ) * mostafaProblemTwoMinimum (k + 4))
    Filter.atTop = 2
