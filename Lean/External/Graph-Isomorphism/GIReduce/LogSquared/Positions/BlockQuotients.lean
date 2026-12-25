module

public import GIReduce.LogSquared.Positions.BlockRadical

@[expose] public section

/-!
# Projection after aligning the intersection in a radical layer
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

theorem recover (hx : C ≤ X) (hy : C ≤ Y) :
    X.map C.mkQ = Y.map C.mkQ ↔ X = Y := by
  refine ⟨fun he => ?_, fun he => he ▸ rfl⟩
  have h := congrArg (Submodule.comap C.mkQ) he
  rwa [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
    sup_eq_left.mpr hx, sup_eq_left.mpr hy] at h

def project (h : C ≤ B) : (Z ⧸ C) →ₗ[A] (Z ⧸ B) :=
  C.mapQ B LinearMap.id h

@[simp] theorem project_mk (h : C ≤ B) (z : Z) :
    project h (C.mkQ z) = B.mkQ z := rfl

theorem project_kernel (h : C ≤ B) :
    (project h).ker = B.map C.mkQ := by
  ext z
  refine Submodule.Quotient.induction_on C z (fun y => ?_)
  change project h (C.mkQ y) = 0 ↔ y ∈ (B.map C.mkQ).comap C.mkQ
  rw [project_mk, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr h]
  exact Submodule.Quotient.mk_eq_zero B

theorem onto (h : C ≤ B) (hx : X ⊔ B = ⊤) :
    Function.Surjective ((project h).domRestrict (X.map C.mkQ)) := by
  intro y
  have hy : y ∈ X.map B.mkQ := by
    rw [(Submodule.map_mkQ_eq_top B X).mpr ((sup_comm B X).trans hx)]
    exact Submodule.mem_top
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨⟨C.mkQ x, x, hx, rfl⟩, rfl⟩

theorem faithful (h : C ≤ B) (hx : X ⊓ B ≤ C) :
    Function.Injective ((project h).domRestrict (X.map C.mkQ)) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  rintro ⟨_,x,hx',rfl⟩ he
  change B.mkQ x = 0 at he
  exact Subtype.ext ((Submodule.Quotient.mk_eq_zero C).mpr
    (hx ⟨hx', (Submodule.Quotient.mk_eq_zero B).mp he⟩))

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

