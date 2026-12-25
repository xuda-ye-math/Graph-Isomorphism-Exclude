module

public import GITheory.LogSquared.Positions.Axis

@[expose] public section

/-!
# Perfect lifts give commuting nonabelian subgroups with a normal join
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Axis
open GI.Simple GI.RadicalFree Subgroup
variable {G Q I S : Type} [Group G] [Group Q] [Group S]
    {M : Subgroup Q} [M.Normal] (e : M ≃* (I → S))

variable [IsSimpleGroup S] [Group.IsPerfect S] {π : G →* Q}
    (hz : π.ker ≤ center G) (D : ∀ i, Lift π (axis e i))
include hz

theorem moving (g : G) (i : I) (x : G) (hx : x ∈ (D i).L) :
    g*x*g⁻¹ ∈ (D (indexPerm e (π g) i)).L := by
  let u := (MulAut.conj g).toMonoidHom
  have hi : Group.IsPerfect ((D i).L.map u) :=
    Group.IsPerfect.ofSurjective (u.subgroupMap_surjective _)
  have h : (D i).L.map u ≤ (D (indexPerm e (π g) i)).L := by
    apply CentralProjection.perfect_le π hz
    rw [(D _).mapped]
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    change π (g*a*g⁻¹) ∈ _
    rw [map_mul,map_mul,map_inv]
    apply conjugate e (π g) i
    rw [← (D i).mapped]
    exact mem_map_of_mem π ha
  exact h (mem_map_of_mem u hx)

omit hz [M.Normal] in
theorem active (i : I) : ¬ IsMulCommutative (D i).L := by
  intro h
  have hs : IsMulCommutative S := by
    apply isMulCommutative_iff.mpr
    intro x y
    obtain ⟨a,rfl⟩ := (D i).onto x
    obtain ⟨b,rfl⟩ := (D i).onto y
    rw [← map_mul,← map_mul,isMulCommutative_iff.mp h a b]
  exact Group.IsPerfect.not_isSolvable S inferInstance

theorem normal_join : (⨆ i, (D i).L).Normal := by
  constructor
  intro x hx g
  let u := (MulAut.conj g).toMonoidHom
  have he : (⨆ i, (D i).L) ≤ (⨆ i, (D i).L).comap u := by
    apply iSup_le
    intro i y hy
    exact (le_iSup (fun j => (D j).L) (indexPerm e (π g) i)) (moving e hz D g i y hy)
  exact he hx

end Axis

end GI.LogSquared.Positions
end

