module

public import GIReduce.LogSquared.Positions.TreeDualClassical

@[expose] public section

/-!
# Outer classes in a regular orthogonal presentation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Module GI.Simple GI.LogSquared.Models GI.Height.OuterBudget Matrix
open scoped MatrixGroups
variable {T F : Type} [Group T] [Field F] [Finite F]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {n : ℕ}

open GI.Orthogonal

omit [Group.IsPerfect T] in
theorem orthogonal_outer {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    (Q : QuadraticForm F V) (hQ : Q.radical = ⊥) (hb : Q.polarBilin.Nondegenerate)
    (e : (omegaGroup Q ⧸ center (omegaGroup Q)) ≃* T) (hm : 20 ≤ finrank F V) :
    Nat.card (Outer T) ≤ Nat.card F ^ 40 := by
  obtain ⟨Z,_,_,_,R,q,hr,he,hq,hk⟩ := Quad.cover Q hQ (by omega) hb e
  have hreg : Quad.Regular R := ⟨hr,by omega,Or.inr (by omega),by omega⟩
  refine (Quad.outer_count_of_semilinear hreg q hq hk.le
    (Quad.semilinear_large hreg q hq hk.le (by omega))).trans ?_
  rw [show 40=2+38 by decide, pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left Finite.one_lt_card _))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

