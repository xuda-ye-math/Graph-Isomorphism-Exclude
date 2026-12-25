module

public import GIReduce.LogSquared.Positions.TreeCutStripFixed

@[expose] public section

/-!
# Detect the exceptional branch on generators by testing the leading offsets
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))
variable (ho : OrbitLaws A u)

include ho in
theorem front_mul (g h : G) : u (g*h) = leading A (u g) h + u h := by
  have he := origin_unique A u ho (g*h) (ho.mul (row_hit A u 0 g)
    (row_hit A u (rowMove A u 0 g) h))
  rw [row_origin,row_origin] at he
  exact congrArg Prod.fst he.symm

include ho in
theorem front_one : u 1 = 0 := by
  have he := origin_one A u ho
  rw [row_origin] at he
  exact congrArg Prod.fst he

def frontKernel : Subgroup G where
  carrier := {g | u g = 0}
  one_mem' := front_one A u ho
  mul_mem' := by
    intro g h hg hh
    change u (g*h) = 0
    rw [front_mul A u ho,show u g = 0 from hg,show u h = 0 from hh,
      leading,LinearMap.comp_zero,zero_add]
  inv_mem' := by
    intro g hg
    have he := front_mul A u ho g g⁻¹
    rw [mul_inv_cancel,front_one A u ho,show u g = 0 from hg,
      leading,LinearMap.comp_zero,zero_add] at he
    exact he.symm

variable [DecidableEq F] {n : ℕ} (a : Basis (Fin n) F (R →ₗ[F] V))
    (s : Passive.Seeds G)

def checkFront := s.entries.all fun g => Passive.zeroTest a (u g)

include ho in
theorem check_front_iff : checkFront u a s ↔ ∀ g, u g = 0 := by
  simp only [checkFront,List.all_eq_true,Passive.zeroTest_iff]
  refine ⟨fun h => ?_,fun h g _ => h g⟩
  have le : listGroup s.entries ≤ frontKernel A u ho :=
    (Subgroup.closure_le _).mpr (fun g hg => h g hg)
  rw [s.top] at le
  exact fun g => le (Subgroup.mem_top g)

end Cut

end Mixed
end GI.LogSquared.Positions
end

