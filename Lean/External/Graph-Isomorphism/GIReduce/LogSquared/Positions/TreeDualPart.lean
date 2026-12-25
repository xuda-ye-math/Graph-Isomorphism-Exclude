module

public import GIReduce.LogSquared.Positions.TreeDualInvariant

@[expose] public section

/-!
# Restriction of a completely reducible action to an invariant subspace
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

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {U : Submodule F V} (hu : StableSpace σ U)

include hu in
theorem stable_unit : Family.Invariant (G := fun _ : Unit => G) Finset.univ
    (fun _ => σ) U := by
  exact fun _ _ => hu

abbrev part := (stable_unit σ hu).restrict ()

theorem part_val (g : G) (x : U) : (part σ hu g x).val = σ g x.val :=
  (stable_unit σ hu).restrict_apply (Finset.mem_univ ()) g x

theorem part_semisimple [IsSemisimpleModule (Family.algebra σ) V] :
    IsSemisimpleModule (Family.algebra (part σ hu)) U := by
  apply (semisimple_iff _).mpr
  intro X hx
  have hs : StableSpace σ (X.map U.subtype) := by
    rintro g _ ⟨x,hx',rfl⟩
    exact ⟨_,hx g x hx',part_val σ hu g x⟩
  obtain ⟨Y,hy,hd⟩ := (semisimple_iff σ).mp inferInstance _ hs
  refine ⟨Y.comap U.subtype,?_,?_⟩
  · intro g x hx'
    change (part σ hu g x).val ∈ Y
    rw [part_val]
    exact hy g x.val hx'
  constructor
  · exact Submodule.disjoint_def.mpr fun x ha hb => Subtype.ext
      (Submodule.disjoint_def.mp hd.disjoint x.val ⟨x,ha,rfl⟩ hb)
  apply codisjoint_iff.mpr
  apply top_unique
  intro x _
  obtain ⟨_,⟨v,hv,rfl⟩,y,hy',he⟩ := Submodule.mem_sup.mp
    (show x.val ∈ X.map U.subtype ⊔ Y from hd.sup_eq_top.symm ▸ Submodule.mem_top)
  refine Submodule.mem_sup.mpr ⟨v,hv,x-v,?_,add_sub_cancel ..⟩
  change x.val - v.val ∈ Y
  rw [← he]
  simpa using hy'

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

