module

public import GIReduce.LogSquared.Positions.BlockCover

@[expose] public section

/-!
# The module radical and its intersection with an invariant layer are stable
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

namespace Cover
variable (U : Cover A k G Z)

theorem preserves (σ : A ≃+* A) {a : A} (ha : a ∈ Ring.jacobson A) :
    σ a ∈ Ring.jacobson A := by
  have he : Ideal.map σ.toRingHom (Ring.jacobson A) = Ring.jacobson A := by
    rw [← Ideal.jacobson_bot,Ideal.map_jacobson_of_bijective (f := σ.toRingHom) σ.bijective,Ideal.map_bot]
  exact he ▸ Ideal.mem_map_of_mem σ.toRingHom ha

theorem stable_of_le (hc : ∀ g, U.move C g ≤ C) : U.Stable C := by
  intro g
  refine le_antisymm (hc g) ?_
  have he : U.move (U.move C g⁻¹) g = C := U.spaces.inv_act C g
  exact he.ge.trans (show U.move (U.move C g⁻¹) g ≤ U.move C g from
    fun _ h => Set.image_mono (show (U.move C g⁻¹ : Set Z) ⊆ C from hc _) h)

theorem stable_rad (hc : U.Stable C) : U.Stable (Ring.jacobson A • C) := by
  apply U.stable_of_le
  rintro g _ ⟨x,hx,rfl⟩
  refine Submodule.smul_induction_on hx (p := fun y => U.act g y ∈ Ring.jacobson A • C)
    (fun a ha y hy => ?_) (fun x y h₁ h₂ => ?_)
  · rw [U.compatible]
    exact Submodule.smul_mem_smul (preserves _ ha) ((hc g).le ⟨_,hy,rfl⟩)
  · rw [map_add]
    exact Submodule.add_mem _ h₁ h₂

theorem move_inf (X Y : Submodule A Z) (g : G) :
    U.move (X ⊓ Y) g = U.move X g ⊓ U.move Y g :=
  SetLike.coe_injective (Set.image_inter (U.act g).injective)

theorem stable_stage (j : ℕ) : U.Stable (stage A Z j) := by
  induction j with
  | zero =>
    rw [stage_zero]
    exact U.stable_of_le (fun _ => le_top)
  | succ j ih =>
    rw [stage_next]
    exact U.stable_rad ih

theorem stable_cut (hb : U.Stable B) :
    U.Stable ((Ring.jacobson A • (⊤ : Submodule A Z)) ⊓ B) := by
  intro g
  rw [U.move_inf,U.stable_rad (U.stable_of_le (fun _ => le_top)) g,hb g]

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

