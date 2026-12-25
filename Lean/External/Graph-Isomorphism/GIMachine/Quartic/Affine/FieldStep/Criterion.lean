module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data
public import GIReduce.Vector.Affine.Principal.FieldStep

@[expose] public section

/-!
# Equality of regular images in a normalized field

Two group elements have the same image exactly when their difference
fixes every supplied spanning element of the field. Check this by
comparing the full endomorphism rows of the two products. There is
no enumeration of the field or of the automorphism group.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal.FieldStep

open GI.FiniteAlgebra GI.Vector.Affine GI.RAM.Quartic

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}
    {B : Subalgebra (ZMod p) (Module.End (ZMod p) M.V)}
    (hd : M.action.Normalizes B) (c : Coordinates (ZMod p) B)

theorem fixed (g : M.G) :
    g ∈ (M.action.fieldAction hd).ker ↔
      ∀ T ∈ c.gens.map Subtype.val, M.action.act g * T = T * M.action.act g := by
  rw [M.action.fieldAction_ker hd]
  constructor
  · intro h T hT
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hT
    exact (M.action.conjugate_fixed _ _).mp (h _ z.property)
  intro h T hT
  let f := (M.action.onEnd.act g).comp B.val.toLinearMap - B.val.toLinearMap
  apply sub_eq_zero.mp
  apply c.zero_of_gens f _ ⟨T,hT⟩
  intro z hz
  exact sub_eq_zero.mpr ((M.action.conjugate_fixed g z.val).mpr
    (h z.val (List.mem_map_of_mem hz)))

theorem regular (g y : M.G) :
    (SmallImage.regular (M.action.fieldAction hd)).act 1 g =
      (SmallImage.regular (M.action.fieldAction hd)).act 1 y ↔
        g * y⁻¹ ∈ (M.action.fieldAction hd).ker := by
  let q := M.action.fieldAction hd
  change (1 : q.range) * q.rangeRestrict g = 1 * q.rangeRestrict y ↔ _
  rw [one_mul, one_mul, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem criterion (g y : M.G) :
    (SmallImage.regular (M.action.fieldAction hd)).act 1 g =
      (SmallImage.regular (M.action.fieldAction hd)).act 1 y ↔
        ∀ j : Fin (c.gens.map Subtype.val).length,
          let T := (c.gens.map Subtype.val).get j
          let S := M.action.act (g * y⁻¹)
          Elimination.row M.coords.endomorphisms.tests (S*T) =
            Elimination.row M.coords.endomorphisms.tests (T*S) := by
  have hi : Function.Injective (Elimination.row M.coords.endomorphisms.tests) :=
    Codec.nat.list.injective.comp (values_injective M.coords.endomorphisms)
  rw [regular hd, fixed hd c]
  simp only [hi.eq_iff]
  constructor
  · exact fun h j => h _ (List.get_mem _ j)
  intro h T hT
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hT
  exact h j

end GI.RAM.First.Quartic.Inflation.Affine.Principal.FieldStep
