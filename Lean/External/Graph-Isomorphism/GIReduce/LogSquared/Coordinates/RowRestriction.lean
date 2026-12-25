module

public import GIReduce.LogSquared.Coordinates.PositionCount

@[expose] public section

/-!
# One subgroup for both families of positions
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.Vector.Source

abbrev projection := R.group.subtype.comp R.branch.subtype
abbrev afterAtoms := allowed C c main O R.projection

def limit : Subgroup R.group := (R.afterAtoms c main O).map R.branch.subtype

theorem limit_mem (g : R.group) :
    g ∈ R.limit c main O ↔ ∃ h : g ∈ R.branch, (⟨g,h⟩ : R.branch) ∈ R.afterAtoms c main O := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  rintro ⟨h,hg⟩
  exact ⟨⟨g,h⟩,hg,rfl⟩

theorem limit_kernel :
    (N.action.left.comp R.group.subtype).ker ≤ R.limit c main O := by
  intro g hg
  have h := R.branch_kernel hg
  exact (R.limit_mem c main O g).mpr
    ⟨h,preserves_kernel C c main O R.projection (show (⟨g,h⟩ : R.branch) ∈
      (N.action.left.comp R.projection).ker from hg)⟩

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)

include S hπ in
theorem combined [Fintype (Whole C c main O)] :
    (R.limit c main O).index * 2 ^ (∑ x, R.weight c main O x) ≤
      N.action.weight ^ 458 * Nat.card X ^ sourcePower := by
  have hm := R.branch_bound
  have ha := allowed_cost C c main O R.projection S π hπ
  rw [limit,Subgroup.index_map_subtype,R.total_weight,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul hm ha)
  exact le_of_eq (by ac_rfl)

end Row

end Native
end

end GI.LogSquared.Coordinates

