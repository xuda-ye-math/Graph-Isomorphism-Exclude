module

public import GIReduce.LogSquared.Positions.TreeDualGraded
public import GIReduce.LogSquared.Positions.TreePassiveRoundFixedSpace

@[expose] public section

/-!
# Normal primary subgroups act trivially on every completely reducible module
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

open Module Function
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {p : ℕ}
section
variable [Fact p.Prime] [CharP F p] [Finite V]
    {U : Submodule F V} (h : StableSpace σ U)

variable [Finite G] [Finite F]

theorem no_primary [IsSemisimpleModule (Family.algebra σ) V]
    (N : Subgroup G) [N.Normal] (hp : IsPGroup p N) : N ≤ σ.ker := by
  have he : σ.comp N.subtype = 1 := by
    by_contra hn
    obtain ⟨W,ha,hw⟩ := detected_atom σ (A := fun _ : Unit => N) (fun _ => N.subtype) () hn
    have hi := simple_part σ W ha
    let _ : Module.Finite F ↥(W.restrictScalars F) := Module.Finite.of_finite
    have hh := primary_all (onPart σ W) N hp (fun U hu => hi.invariant U hu)
    exact hw (MonoidHom.ext fun g => LinearEquiv.ext (hh _ g.property))
  intro x hx
  exact DFunLike.congr_fun he ⟨x,hx⟩

end

variable (a : Graded σ p)

theorem Graded.primary_image : IsPGroup p (a.τ.ker.map σ) := by
  rintro ⟨_,x,hx,rfl⟩
  obtain ⟨k,hk⟩ := a.primary x hx
  exact ⟨k,Subtype.ext (by rw [Subgroup.coe_pow,Subgroup.coe_one,← map_pow]; exact hk)⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

