module

public import GIReduce.LogSquared.Positions.TreePassiveSolvableReply

@[expose] public section

/-!
# Prime dimension and list bounds for the conjugation reduction
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y]
    {E : Envelope Y} {d : ℕ} {α : Type} (q : Cyclic (ZMod p) E.image d α)
    {e n m : ℕ} (f : Basis (Fin e) (ZMod p) q.F)
    (b : Basis (Fin n) q.F q.V) (a : Basis (Fin m) q.F q.C)

omit [Fintype Y] in
include f b in
theorem Cyclic.primeSize : e*n = d := by
  simpa only [finrank_eq_card_basis f,finrank_eq_card_basis b,Fintype.card_fin] using q.size

theorem Cyclic.letterBound : q.seeds.entries.length ≤ (Fintype.card Y)^2 := by
  have h := q.seeds.short.trans (card_le_degree_pow q.letters.ρ q.letters.faithful)
  rw [Nat.card_eq_fintype_card,← pow_two] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

variable [Group.IsSolvable E.image]

include f in
theorem Cyclic.linearLeaf_size :
    let r := q.linearLeaf b a
    r.generators.length ≤ (Fintype.card Y)^2 ∧
    e*r.dimension ≤ d^2 ∧
    e*r.source.length = m*d ∧ e*r.target.length = m*d := by
  have he := q.primeSize f b
  have _ : FiniteDimensional (ZMod p) q.F := Module.Finite.of_finite
  have h : 0 < e := by
    simpa only [finrank_eq_card_basis f,Fintype.card_fin] using
      (Module.finrank_pos (R := ZMod p) (M := q.F))
  refine ⟨q.letterBound,?_,?_,?_⟩
  · change e*(n*n) ≤ d^2
    rw [← Nat.mul_assoc,he,pow_two]
    exact Nat.mul_le_mul_left _ (he ▸ Nat.le_mul_of_pos_left n h : n ≤ d)
  all_goals
    simp only [linearLeaf,ProjectiveRight.endRows_length,cyclicRows_length,← he]
    exact Nat.mul_left_comm _ _ _

end Passive

end Mixed
end GI.LogSquared.Positions
end

