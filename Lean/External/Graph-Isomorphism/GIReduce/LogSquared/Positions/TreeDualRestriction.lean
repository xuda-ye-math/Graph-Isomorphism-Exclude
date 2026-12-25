module

public import GIReduce.LogSquared.Positions.TreeDualHom

@[expose] public section

/-!
# Restriction injects maps on a sum into pairs of maps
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

open Module
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Finite V]

theorem finite_maps (R W V : Type) [Ring R] [AddCommGroup W] [Module R W] [Finite W]
    [AddCommGroup V] [Module R V] [Finite V] : Finite (W →ₗ[R] V) :=
  Finite.of_injective (fun f : W →ₗ[R] V => (f : W → V))
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem maps_join (X Y : Submodule R V) :
    Nat.card (↥(X ⊔ Y) →ₗ[R] V) ≤ Nat.card (X →ₗ[R] V) * Nat.card (Y →ₗ[R] V) := by
  let i : X →ₗ[R] ↥(X ⊔ Y) := Submodule.inclusion le_sup_left
  let j : Y →ₗ[R] ↥(X ⊔ Y) := Submodule.inclusion le_sup_right
  let res (f : ↥(X ⊔ Y) →ₗ[R] V) := (f.comp i, f.comp j)
  have hi : Function.Injective res := by
    intro f g h
    apply LinearMap.ext
    rintro ⟨x,hx⟩
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    change f (i ⟨v,hv⟩ + j ⟨w,hw⟩) = g (i ⟨v,hv⟩ + j ⟨w,hw⟩)
    rw [map_add,map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (congrArg Prod.fst h) ⟨v,hv⟩)
      (DFunLike.congr_fun (congrArg Prod.snd h) ⟨w,hw⟩)
  have := finite_maps R X V
  have := finite_maps R Y V
  exact (Nat.card_le_card_of_injective res hi).trans (Nat.card_prod _ _).le

theorem top_maps :
    Nat.card (End R V) ≤ Nat.card (↥(⊤ : Submodule R V) →ₗ[R] V) := by
  have := finite_maps R (⊤ : Submodule R V) V
  exact Nat.card_le_card_of_injective (fun f : End R V => f.comp (⊤ : Submodule R V).subtype)
    fun _ _ h => LinearMap.ext fun x => DFunLike.congr_fun h ⟨x,Submodule.mem_top⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

