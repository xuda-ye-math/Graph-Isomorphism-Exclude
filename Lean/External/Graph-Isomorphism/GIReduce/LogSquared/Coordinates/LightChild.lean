module

public import GIReduce.LogSquared.Coordinates.LightTable
public import GIReduce.Vector.Affine.Principal.Restriction
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Coprimality on the actual simple children of a prime-field frame

Use the equivariant quotient map in a restriction path. Restriction of
scalars on a general absolutely simple module need not preserve simplicity.
-/

namespace GI.Vector.Affine.Frame.Restriction
open Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (R : N.Restriction)

theorem image_dvd : Nat.card R.child.action.left.range ∣ Nat.card N.action.left.range := by
  let u := N.action.left.rangeRestrict.comp R.embed
  have h : u.ker ≤ R.child.action.left.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro g hg
    exact R.kernel_inside g (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))
  obtain ⟨f,hf,_⟩ := GI.Simple.descend_range u _ R.child.action.left.rangeRestrict_surjective h
  exact (Subgroup.card_dvd_of_surjective hf).trans u.range.card_subgroup_dvd_card

theorem coprime_image (hp : ¬ p ∣ Nat.card N.action.left.range) :
    ¬ p ∣ Nat.card R.child.action.left.range :=
  fun h => hp (h.trans R.image_dvd)

theorem child_dimension : R.child.dimension ≤ N.dimension := by
  rw [R.child.dimension_eq,N.dimension_eq]
  exact LinearMap.finrank_le_finrank_of_surjective R.onto

theorem child_weight : R.child.action.weight ≤ N.dimension :=
  R.child.action.weight_le.trans (R.child.dimension_eq ▸ R.child_dimension)

end GI.Vector.Affine.Frame.Restriction

