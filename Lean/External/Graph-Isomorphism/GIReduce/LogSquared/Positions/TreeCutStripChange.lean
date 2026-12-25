module

public import GIReduce.LogSquared.Positions.TreeCutStripFull

@[expose] public section

/-!
# Changing the chosen triangular correction does not affect its orbit
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]

variable (m n : Arrays F R W V) (a c : (End F R)ˣ) (d e : W →ₗ[F] R)

def pureOrbit (m : Arrays F R W V) := {n | ∃ a d, pureMove m a d = n}

theorem pure_comp :
    pureMove (pureMove m a d) c e = pureMove m (a*c) (d + a.val.comp e) := by
  apply Prod.ext
  · rfl
  · change m.2 + m.1.comp d + (m.1.comp a.val).comp e = m.2 + m.1.comp (d + a.val.comp e)
    rw [add_assoc,LinearMap.comp_add,LinearMap.comp_assoc]

theorem pure_undo : pureMove (pureMove m a d) a⁻¹ (-((a⁻¹).val.comp d)) = m := by
  rw [pure_comp,mul_inv_cancel,LinearMap.comp_neg,← LinearMap.comp_assoc]
  have he : a.val.comp (a⁻¹).val = LinearMap.id := Units.mul_inv a
  rw [he,LinearMap.id_comp,add_neg_cancel,pure_one]

theorem pure_inclusion : pureOrbit (pureMove m a d) ⊆ pureOrbit m := by
  rintro _ ⟨c,e,rfl⟩
  exact ⟨_,_,(pure_comp m a c d e).symm⟩

theorem pure_orbit_eq : pureOrbit (pureMove m a d) = pureOrbit m := by
  refine Set.Subset.antisymm (pure_inclusion m a d) ?_
  have h := pure_inclusion (pureMove m a d) a⁻¹ (-((a⁻¹).val.comp d))
  rwa [pure_undo] at h

end Cut

end Mixed
end GI.LogSquared.Positions
end

