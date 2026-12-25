module

public import GIReduce.LogSquared.Positions.TreeDualSelection
public import GIReduce.LogSquared.Positions.TreePassiveOnto
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# The moving action reads a unique element of the central product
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

open Function
variable {G A : Type} [Group G] [Group A] (E : Subgroup G) (f : G →* A)

theorem read_exists (hi : Injective (f.domRestrict E)) :
    ∃ u : (E.map f).comap f →* E, ∀ x, f (u x).val = f x.val := by
  have he (x : (E.map f).comap f) : ∃ y : E, f y.val = f x.val := by
    obtain ⟨y,hy,h⟩ := Subgroup.mem_map.mp (show f x.val ∈ E.map f from x.property)
    exact ⟨⟨y,hy⟩,h⟩
  choose v hv using he
  refine ⟨{ toFun := v, map_one' := ?_, map_mul' := ?_ },hv⟩
  · exact hi (hv 1)
  intro x y
  apply hi
  change f (v (x*y)).val = f ((v x).val * (v y).val)
  rw [hv,Subgroup.coe_mul,map_mul,map_mul,hv,hv]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V)) [E.Normal] [Finite V]
    [IsSemisimpleModule (Family.algebra σ) V]

theorem together (hi : Injective σ) {g h : G} (h₀ : quiet σ E g = quiet σ E h)
    (h₁ : loud σ E g = loud σ E h) : g = h := by
  have := restrict_normal σ E
  apply hi
  apply LinearEquiv.ext
  intro x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ stationary (σ.comp E.subtype) ⊔ moving (σ.comp E.subtype) by
      rw [(split _).sup_eq_top]; exact Submodule.mem_top)
  rw [map_add,map_add]
  congr 1
  · exact (part_val σ _ g ⟨u,hu⟩).symm.trans
      ((congrArg Subtype.val (DFunLike.congr_fun h₀ ⟨u,hu⟩)).trans (part_val σ _ h ⟨u,hu⟩))
  exact (part_val σ _ g ⟨v,hv⟩).symm.trans
    ((congrArg Subtype.val (DFunLike.congr_fun h₁ ⟨v,hv⟩)).trans (part_val σ _ h ⟨v,hv⟩))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

