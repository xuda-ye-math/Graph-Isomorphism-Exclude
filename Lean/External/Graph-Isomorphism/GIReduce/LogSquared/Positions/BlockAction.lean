module

public import GIReduce.LogSquared.Positions.BlockDifferences

@[expose] public section

/-!
# The linear part of section transport and the translation cocycle
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module GI.FiniteAlgebra
variable {A Z V G k : Type} [Ring A] [Group G] [Field k]
    [AddCommGroup Z] [Module A Z] [Module k Z]
    [AddCommGroup V] [Module A V] [Module k V] {p : Z →ₗ[A] V}

namespace Lifts
variable (D : Lifts k G p)

variable [Algebra k A] [IsScalarTower k A Z]

def linear : LinearRight k G (V →ₗ[A] p.ker) where
  act g :=
    { toFun := D.image g
      map_add' f t := by
        apply LinearMap.ext
        intro v
        obtain ⟨w,rfl⟩ := (D.low g).surjective v
        apply Subtype.ext
        rw [D.image_low, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
          Submodule.coe_add, D.image_low, D.image_low, map_add]
      map_smul' c f := by
        apply LinearMap.ext
        intro v
        obtain ⟨w,rfl⟩ := (D.low g).surjective v
        apply Subtype.ext
        simp only [D.image_low, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
          RingHom.id_apply, map_smul] }
  act_one f := subtype_inj (p := p) (D.move_one (p.ker.subtype.comp f))
  act_mul g h f := subtype_inj (p := p) (D.move_mul g h (p.ker.subtype.comp f))

def delta (s : Split p) (g : G) := shift (D.send g s) s

theorem delta_cocycle (s : Split p) : D.linear.Cocycle (D.delta s) := by
  intro g h
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (D.low h).surjective v
  apply Subtype.ext
  change (shift (D.send (g*h) s) s _ : Z) =
    (D.image h (D.delta s g) (D.low h w) : Z) + (D.delta s h (D.low h w) : Z)
  rw [D.image_low]
  simp only [delta, shift_apply, send, D.move_mul, D.move_low, map_sub, sub_add_sub_cancel]

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

