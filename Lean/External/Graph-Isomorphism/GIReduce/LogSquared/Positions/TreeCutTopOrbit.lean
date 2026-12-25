module

public import GIReduce.LogSquared.Positions.TreeCutTopTriangle

@[expose] public section

/-!
# Equality of the column orbit and the unit orbit in a block
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
open MulOpposite

def columnEffect (c : columnRing F R W) (m : Arrays F R W V) : Arrays F R W V :=
  let x := (m.1.coprod m.2).comp c.unop
  (x.comp (LinearMap.inl F R W),x.comp (LinearMap.inr F R W))

theorem triangle_effect (a : (End F R)ˣ) (d : W →ₗ[F] R) (m : Arrays F R W V) :
    columnEffect (op (triangle a.val d)) m = pureMove m a d := by
  apply Prod.ext
  · apply LinearMap.ext
    intro v
    change m.1 (a.val v + d 0) + m.2 0 = m.1 (a.val v)
    rw [map_zero,add_zero,map_zero,add_zero]
  · apply LinearMap.ext
    intro v
    change m.1 (a.val 0 + d v) + m.2 v = m.2 v + m.1 (d v)
    rw [map_zero,zero_add,add_comm]

variable [FiniteDimensional F R] [FiniteDimensional F W]

theorem unit_triangle (a : (End F R)ˣ) (d : W →ₗ[F] R) :
    ∃ c : (columnRing F R W)ˣ, c.val - 1 ∈ cornerIdeal F R W ∧
      c.val.unop = triangle a.val d := by
  have he := (LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr (triangle_injective a d))
  obtain ⟨u,hu⟩ := he
  refine ⟨Units.opEquiv.symm (op u),(corner_iff _).mpr ?_,hu⟩
  intro z
  change (u.val z).2 = z.2
  rw [hu]
  rfl

theorem column_orbit (m n : Arrays F R W V) :
    n ∈ pureOrbit m ↔ ∃ c : (columnRing F R W)ˣ,
      c.val - 1 ∈ cornerIdeal F R W ∧ columnEffect c.val m = n := by
  constructor
  · rintro ⟨a,d,rfl⟩
    obtain ⟨c,hc,he⟩ := unit_triangle a d
    exact ⟨c,hc,by rw [show c.val = op (triangle a.val d) from congrArg op he,triangle_effect]⟩
  rintro ⟨c,hc,rfl⟩
  obtain ⟨a,d,he⟩ := triangle_of_corner c hc
  exact ⟨a,d,by rw [show c.val = op (triangle a.val d) from congrArg op he,triangle_effect]⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

