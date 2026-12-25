module

public import GITheory.LogSquared.Positions.MoveProduct

@[expose] public section

/-!
# The full preimage of the blocks has solvable joint kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Blocks
variable {Q I : Type} [Group Q] {D S : I → Type} [∀ i, Group (D i)] [∀ i, Group (S i)]
    (A : Blocks Q D S) [Fintype I]
variable {G : Type} [Group G] (π : G →* Q)

theorem output_central : A.output.ker ≤ center A.product.range := by
  intro x hx
  refine mem_center_iff.mpr fun y => ?_
  obtain ⟨u,rfl⟩ := A.product.rangeRestrict_surjective x
  obtain ⟨v,rfl⟩ := A.product.rangeRestrict_surjective y
  rw [← map_mul,← map_mul]
  apply congrArg A.product.rangeRestrict
  funext i
  have hi : u i ∈ center (D i) := by
    rw [← A.central,MonoidHom.mem_ker,← A.output_eval]
    exact congrFun (MonoidHom.mem_ker.mp hx) i
  exact mem_center_iff.mp hi (v i)

abbrev upper : Subgroup G := A.product.range.comap π

abbrev joint : A.upper π →* ∀ i, S i := A.output.comp (π.subgroupComap A.product.range)

theorem joint_onto (hp : Surjective π) : Surjective (A.joint π) :=
  A.output_onto.comp (π.subgroupComap_surjective _ hp)

theorem joint_solvable [Group.IsSolvable π.ker] : Group.IsSolvable (A.joint π).ker := by
  let u := π.subgroupComap A.product.range
  have hu : Group.IsSolvable u.ker := by
    let v := (A.upper π).subtype.comp u.ker.subtype
    have hv : Injective v := (A.upper π).subtype_injective.comp u.ker.subtype_injective
    have hk (x : u.ker) : v x ∈ π.ker :=
      MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
    exact Group.isSolvable_of_isSolvable_injective (f := v.codRestrict π.ker hk)
      (fun _ _ he => hv (congrArg (fun a : π.ker => a.val) he))
  have : Group.IsSolvable A.output.ker :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective A.output_central)
  have hl : u.ker ≤ (A.joint π).ker := by
    intro x hx
    change A.output (u x) = 1
    rw [MonoidHom.mem_ker.mp hx,map_one]
  apply Group.isSolvable_of_ker_le_range (inclusion hl) (u.subgroupComap A.output.ker)
  intro x hx
  exact ⟨⟨x.val,MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))⟩,rfl⟩

theorem eval [DecidableEq I] (x : A.upper π) (i : I) (y : D i) (hy : π x.val = A.put i y) :
    A.joint π x = Pi.mulSingle i (A.read i y) := by
  have he : π.subgroupComap A.product.range x = A.product.rangeRestrict (Pi.mulSingle i y) :=
    Subtype.ext (hy.trans (A.single i y).symm)
  change A.output (π.subgroupComap A.product.range x) = _
  rw [he]
  funext j
  rw [A.output_eval]
  by_cases h : j = i
  · subst j; simp
  simp [Pi.mulSingle_eq_of_ne h]

end Blocks
end Movement

end GI.LogSquared.Positions
end

