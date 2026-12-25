module

public import GIReduce.LogSquared.Positions.TreeDualResidual

@[expose] public section

/-!
# Primitive small linear groups have a linear order exponent over the field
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

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {u c : ℕ}

def primitiveRate (c u : ℕ) := 11 + ((2*c+2*u)+2)

theorem primitive_bound (bound : Simple.OuterOrder.{0} c) (hp : Linear.Primitive H)
    (hs : Small (u^2) H) : Nat.card H ≤ Nat.card V ^ primitiveRate c u := by
  obtain ⟨A,E,hA,_,_,h⟩ := Core.exists_for H
  let C := centralizer (E : Set H)
  let Z := A.subgroupOf C
  let p := QuotientGroup.mk' Z
  have hz : p.ker ≤ center C := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    exact mem_center_iff.mpr fun x => Subtype.ext (mem_centralizer_iff.mp x.property _ (h.le ha)).symm
  have hmove : ∀ g : H, ∃ e : MulAut (C ⧸ Z), ∀ x : C, p (MulAut.conjNormal g x) = e (p x) := by
    intro g
    let u : MulAut C := MulAut.conjNormal g
    have he : Z.map u.toMonoidHom = Z := by
      ext x
      rw [mem_map_equiv]
      constructor
      · intro hx
        have hn : u (u.symm x) ∈ Z := hA.conj_mem _ hx g
        rwa [MulEquiv.apply_symm_apply] at hn
      intro hx
      exact hA.conj_mem _ hx g⁻¹
    exact ⟨QuotientGroup.congr Z Z u he,fun _ => rfl⟩
  have hq := residual_bound bound hp C p (QuotientGroup.mk'_surjective Z) hz
    h.radicalFree hmove (hs.subgroup C)
  rw [primitiveRate,pow_add]
  exact (class_two_order h hp).trans (Nat.mul_le_mul_left _ hq)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

