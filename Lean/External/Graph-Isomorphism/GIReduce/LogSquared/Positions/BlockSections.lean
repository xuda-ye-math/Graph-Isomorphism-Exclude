module

public import GIReduce.LogSquared.Positions.BlockQuotients

@[expose] public section

/-!
# Inverting the projection on a submodule with prescribed sum and intersection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

structure Split {V : Type} [AddCommGroup V] [Module A V] (p : Z →ₗ[A] V) where
  lift : V →ₗ[A] Z
  right : ∀ v, p (lift v) = v

theorem Split.unique {V : Type} [AddCommGroup V] [Module A V]
    {p : Z →ₗ[A] V} {s t : Split p} :
    s.lift.range = t.lift.range ↔ s.lift = t.lift := by
  refine ⟨fun e => ?_, congrArg LinearMap.range⟩
  ext v
  obtain ⟨w,hw⟩ := show s.lift v ∈ t.lift.range from e ▸ LinearMap.mem_range_self _ _
  have hw' := congrArg p hw
  rw [t.right, s.right] at hw'
  exact hw' ▸ hw.symm

structure Aligned (C B X : Submodule A Z) : Prop where
  sum : X ⊔ B = ⊤
  meet : X ⊓ B = C

variable (h : C ≤ B) (hx : Aligned C B X)

def identify (h : C ≤ B) (hx : Aligned C B X) : (X.map C.mkQ) ≃ₗ[A] (Z ⧸ B) :=
  LinearEquiv.ofBijective ((project h).domRestrict (X.map C.mkQ))
    ⟨faithful h hx.meet.le, onto h hx.sum⟩

def origin (h : C ≤ B) (hx : Aligned C B X) : Split (project h) where
  lift := (X.map C.mkQ).subtype.comp (identify h hx).symm.toLinearMap
  right v := (identify h hx).apply_symm_apply v

theorem origin_range : (origin h hx).lift.range = X.map C.mkQ := by
  rw [origin, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

theorem same (hy : Aligned C B Y) :
    (origin h hx).lift = (origin h hy).lift ↔ X = Y := by
  rw [← Split.unique, origin_range, origin_range]
  exact recover (hx.meet.ge.trans inf_le_left) (hy.meet.ge.trans inf_le_left)

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

