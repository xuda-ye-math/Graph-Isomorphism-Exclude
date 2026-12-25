module

public import GIReduce.LogSquared.Positions.BlockSectionTest

@[expose] public section

/-!
# Reading section transport back in the original space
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

theorem saturated {u : Z → Z} (hu : Function.Bijective u)
    (huC : ∀ x y, u x - u y ∈ C ↔ x - y ∈ C)
    (hx : C ≤ X) (hy : C ≤ Y) :
    (C.mkQ '' (u '' (X : Set Z))) = C.mkQ '' (Y : Set Z) ↔ u '' (X : Set Z) = Y := by
  refine ⟨fun he => ?_, congrArg (Set.image C.mkQ)⟩
  ext z
  constructor
  · rintro ⟨x,hx',rfl⟩
    obtain ⟨y,hy',e⟩ := show C.mkQ (u x) ∈ C.mkQ '' (Y : Set Z) from
      he ▸ ⟨_,⟨_,hx',rfl⟩,rfl⟩
    exact (Y.sub_mem_iff_right hy').mp (hy ((Submodule.Quotient.eq C).mp e))
  · intro hz
    obtain ⟨v,rfl⟩ := hu.surjective z
    obtain ⟨_,⟨x,hx',rfl⟩,e⟩ := show C.mkQ (u v) ∈ C.mkQ '' (u '' (X : Set Z)) from
      he.symm ▸ ⟨_,hz,rfl⟩
    exact ⟨v,(X.sub_mem_iff_right hx').mp (hx ((huC x v).mp
      ((Submodule.Quotient.eq C).mp e))),rfl⟩

variable {k G : Type} [Field k] [Group G] [Algebra k A] [Module k Z] [IsScalarTower k A Z]
    (h : C ≤ B) (hx : Aligned C B X) (hy : Aligned C B Y)
    (D : Lifts k G (project h)) (u : G → Z ≃ₗ[k] Z)
    (hd : ∀ g z, D.high g (C.mkQ z) = C.mkQ (u g z))

include hd in
theorem original :
    D.task (origin h hx) (origin h hy) = {g | u g '' (X : Set Z) = Y} := by
  rw [D.task_set, origin_range, origin_range, Submodule.map_coe, Submodule.map_coe]
  ext g
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.image_image]
  simp only [hd]
  rw [← Set.image_image]
  apply saturated (u g).bijective _ (hx.meet.ge.trans inf_le_left) (hy.meet.ge.trans inf_le_left)
  intro x y
  rw [← Submodule.Quotient.eq, ← Submodule.Quotient.eq]
  change C.mkQ (u g x) = C.mkQ (u g y) ↔ _
  rw [← hd, ← hd, (D.high g).injective.eq_iff]
  rfl

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

