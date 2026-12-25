module

public import GIReduce.LogSquared.Positions.TreeCutTopPure

@[expose] public section

/-!
# Lift pure units through any explicit presentation of the semisimple quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)
variable {B : Type} [Ring B] (π : A →+* B) (onto : Function.Surjective π)
    (rad : RingHom.ker π ≤ Ring.jacobson A)

include onto rad F in
theorem unit_above [Module.Finite F A] {a : A} (h : IsUnit (π a)) : IsUnit a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,hb⟩ := onto (u⁻¹).val
  have h₁ : a*b - 1 ∈ Ring.jacobson A := by
    apply rad
    rw [RingHom.mem_ker,map_sub,map_one,map_mul,← hu,hb,Units.mul_inv,sub_self]
  have h₂ : b*a - 1 ∈ Ring.jacobson A := by
    apply rad
    rw [RingHom.mem_ker,map_sub,map_one,map_mul,← hu,hb,Units.inv_mul,sub_self]
  let q := Ideal.Quotient.mk (Ring.jacobson A)
  apply unit_of_residue F
  refine ⟨⟨q a,q b,?_,?_⟩,rfl⟩
  · rw [← map_mul,← sub_eq_zero,← map_one q,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h₁
  · rw [← map_mul,← sub_eq_zero,← map_one q,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h₂

include onto rad in
theorem allowed_lift [Module.Finite F A] (u : Bˣ) :
    u.val - 1 ∈ Ideal.map π (allowed M) ↔
      ∃ a : Aˣ, a.val - 1 ∈ allowed M ∧ π a.val = u.val := by
  rw [Ideal.mem_map_iff_of_surjective π onto]
  constructor
  · rintro ⟨x,hx,he⟩
    have hv : π (x+1) = u.val := by rw [map_add,he,map_one,sub_add_cancel]
    obtain ⟨a,ha⟩ := unit_above (F := F) π onto rad (a := x+1)
      (hv.symm ▸ u.isUnit)
    exact ⟨a,by rwa [ha,add_sub_cancel_right],by rw [ha,hv]⟩
  rintro ⟨a,ha,he⟩
  exact ⟨_,ha,by rw [map_sub,he,map_one]⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

