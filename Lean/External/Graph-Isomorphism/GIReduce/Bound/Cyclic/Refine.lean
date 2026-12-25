module

public import GIReduce.Bound.Cyclic.Graph
public import GIReduce.Bound.Cyclic.Answer

@[expose] public section

/-!
# Filtering a pair coset already matched modulo the cyclic subgroup

Every test has a square of the small cyclic image at its q positions.
Each output list is compressed using the original pair of permutation
domains, independently of the size of the already matched quotient.
-/

namespace GI.Faithful.TopQuestion

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {d : ℕ} (t : TopQuestion d)

structure Matched (t : TopQuestion d) where
  data : t.Pairs
  valid : answers data.answer ⊆ t.matching

variable (j : ℕ) (hj : 0 < j) (p : GeneratorCoset (t.Source × t.Source))
    (hp : p.solutions ⊆ t.matching)

def reducePair : t.Pairs :=
  letI := t.J.eqVisible j
  letI := t.J.visibleEnum j hj
  CompareGraph.run p hp (t.affineDomain j hj) (Positions.numbers t.q) t.diagonal

theorem reducePair_iff (y : t.Source × t.Source) :
    y ∈ answers (t.reducePair j hj p hp).answer ↔
      y ∈ p.solutions ∧ t.powerTarget j y.1 = t.powerTarget j y.2 := by
  let _ := t.J.eqVisible j
  let _ := t.J.visibleEnum j hj
  rw [reducePair,CompareGraph.run_exact]
  constructor
  · rintro ⟨hy,z,rfl,he⟩
    exact ⟨hy,(t.affine_equal j z).mp he⟩
  rintro ⟨hy,he⟩
  exact ⟨hy,⟨y,hp hy⟩,rfl,(t.affine_equal j ⟨y,hp hy⟩).mpr he⟩

theorem reducePair_visits : (t.reducePair j hj p hp).visits ≤ 2^(6*d) := by
  let _ := t.J.eqVisible j
  let _ := t.J.visibleEnum j hj
  exact (CompareGraph.run_visits p hp (t.affineDomain j hj) (Positions.numbers t.q)
    t.diagonal).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ ((Fintype.card_fin _).le.trans t.short)))

theorem reducePair_length {b : GeneratorCoset (t.Source × t.Source)}
    (hb : (t.reducePair j hj p hp).answer = some b) :
    b.generators.length ≤ (4 * t.points)^2 := by
  let _ := t.J.eqVisible j
  let _ := t.J.visibleEnum j hj
  have h := CompareGraph.run_length p hp (t.affineDomain j hj) (Positions.numbers t.q)
    t.diagonal t.pairPerm t.pairPerm_injective hb
  rw [PairPoints,Nat.card_sum,Nat.card_fin] at h
  rwa [show 4*t.points = t.points + t.points + (t.points + t.points) by omega]

variable {t}

namespace Matched

variable (m : Matched t)

def step : Matched t :=
  match h : m.data.answer with
  | none => ⟨⟨none,m.data.visits⟩,fun _ he => he.elim⟩
  | some a =>
    let hsub : a.solutions ⊆ t.matching := by
      have hu := m.valid
      rw [h] at hu
      exact hu
    let z := t.reducePair j hj a hsub
    ⟨⟨z.answer,m.data.visits + z.visits⟩,fun y he =>
      hsub ((t.reducePair_iff j hj a hsub y).mp he).1⟩

theorem step_exact (y : t.Source × t.Source) :
    y ∈ answers (m.step j hj).data.answer ↔
      y ∈ answers m.data.answer ∧ t.powerTarget j y.1 = t.powerTarget j y.2 := by
  unfold step
  split
  · rw [‹m.data.answer = none›]
    exact iff_of_false id (fun h => h.1)
  · rename_i a he
    conv_rhs => rw [he]
    exact t.reducePair_iff _ _ _ _ _

theorem step_visits :
    (m.step j hj).data.visits ≤ m.data.visits + 2^(6*d) := by
  unfold step
  split
  · exact Nat.le_add_right _ _
  exact Nat.add_le_add_left (t.reducePair_visits _ _ _ _) _

theorem step_length {b : GeneratorCoset (t.Source × t.Source)}
    (hb : (m.step j hj).data.answer = some b) :
    b.generators.length ≤ (4 * t.points)^2 := by
  unfold step at hb
  split at hb
  · contradiction
  exact t.reducePair_length _ _ _ _ hb

end Matched
end GI.Faithful.TopQuestion
