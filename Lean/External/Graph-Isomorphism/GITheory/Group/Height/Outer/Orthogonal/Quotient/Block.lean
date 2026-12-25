module

public import GITheory.Group.Height.Outer.Orthogonal.Quotient.Index
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Faithful
public import GITheory.Group.Height.Outer.Orthogonal.Field.Inner

@[expose] public section

/-!
# Comparing outer classes by the complementary block

Two actions on the affine coordinates differing by a derived isometry of
the complement define the same outer class. The comparison also works
for any element of the coordinate group represented by an inner action.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] [IsSimpleGroup T] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hq hk

theorem coord_ext {a b : pair hr q} (he : ∀ x, coord hr q hk a x = coord hr q hk b x) :
    a = b := by
  apply pair_ext hr q hq hk
  intro x
  rw [on_shift hr q hk,on_shift hr q hk,he]

theorem same_outer_of_block (a b : pair hr q) {g : Z ≃ₗ[F] Z} (hg : g ∈ ⁅group R,group R⁆)
    (he : ∀ x, coord hr q hk a x = g (coord hr q hk b x)) :
    project hr q a = project hr q b := by
  obtain ⟨c,hc,hg'⟩ := block_action hr q hk g hg
  have h : a = c*b := by
    apply coord_ext hr q hq hk
    intro x
    rw [coord_mul,hg',he]
  have hi : project hr q c = 1 := (QuotientGroup.eq_one_iff _).mpr hc
  rw [h,map_mul,hi,one_mul]

end GI.Height.OuterBudget.Quad
