module

public import GIReduce.LogSquared.Positions.BlockLineQuery

@[expose] public section

/-!
# A row action modulo units acts on submodules and descends to invariant quotients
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

variable {k G : Type} [Field k] [Group G] [Module k Z]

structure Cover (A k G Z : Type) [Ring A] [Field k] [Group G]
    [AddCommGroup Z] [Module A Z] [Module k Z] where
  act : G → Z ≃ₗ[k] Z
  twist : G → A ≃+* A
  compatible : ∀ g a z, act g (a • z) = twist g a • act g z
  unit : ∀ g h, ∃ a : Aˣ, ∀ z, act (g*h) z = (a : A) • act h (act g z)

namespace Cover
variable (U : Cover A k G Z)

def move (X : Submodule A Z) (g : G) : Submodule A Z where
  carrier := U.act g '' (X : Set Z)
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y, X.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, X.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := (U.twist g).surjective a
    exact ⟨_,X.smul_mem a hx,U.compatible g a x⟩

theorem move_mul (X : Submodule A Z) (g h : G) :
    U.move X (g*h) = U.move (U.move X g) h := by
  obtain ⟨a,ha⟩ := U.unit g h
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [ha]
    exact Submodule.smul_mem _ _ ⟨_,⟨_,hx,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have he := (U.move X (g*h)).smul_mem (↑a⁻¹ : A)
      (show U.act (g*h) x ∈ U.move X (g*h) from ⟨_,hx,rfl⟩)
    rwa [ha, ← mul_smul, Units.inv_mul, one_smul] at he

theorem move_inj (g : G) : Function.Injective (fun X => U.move X g) := by
  intro X Y he
  apply SetLike.coe_injective
  exact Set.image_injective.mpr (U.act g).injective (congrArg SetLike.coe he)

def spaces : RightAction G (Submodule A Z) where
  act := U.move
  act_one X := U.move_inj 1 (by simp only [← U.move_mul, one_mul])
  act_mul := U.move_mul

def Stable (X : Submodule A Z) : Prop := ∀ g, U.move X g = X

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

