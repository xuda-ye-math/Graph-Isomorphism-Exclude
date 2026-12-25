module

public import GIReduce.LogSquared.Positions.TreeOrdered

@[expose] public section

/-!
# Two lifts over one complementary label differ by a unit of the row algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {R : Context F S V C} {U : Submodule F V}
    (E : R.Corrections ⊤ U) (Y : Subgroup S)
    {I : Type} (W : RightAction (R.batchGroup ⊤ U) I)

variable (i : I) {T : Type} [Group T] (π : S →* T) (hπ : π.ker = Y)

include hπ in
theorem same_image (g h : W.stabilizer i) (he : projection W i π g = projection W i π h) :
    ∃ u : (localAlgebra E Y W i)ˣ, (E.lift g.val).val = (E.lift h.val).val * u.val.val := by
  apply E.lift_coset
  refine ⟨(W.stabilizer i).mul_mem ((W.stabilizer i).inv_mem h.property) g.property,?_⟩
  change h.val.val⁻¹ * g.val.val ∈ Y
  change π g.val.val = π h.val.val at he
  rw [← hπ,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]

theorem conjugation_inner {P : Type} [Ring P] {F : Type} [Field F] [Algebra F P]
    (A : Subalgebra F P) (c g : Pˣ) (u : Aˣ)
    (he : g.val = c.val * u.val.val) (hc : ∀ a ∈ A, Commute c.val a)
    (a : A) :
    (↑g⁻¹ : P) * a.val * g.val = ((↑u⁻¹ : A)*a*u.val).val := by
  have hi := hc a.val a.property
  rw [he,mul_assoc,← mul_assoc a.val,← hi.eq,← mul_assoc,← mul_assoc]
  have hu : (↑g⁻¹ : P) * c.val = (↑u⁻¹ : A).val := by
    have hs := g.inv_mul
    rw [he] at hs
    calc
      _ = ((↑g⁻¹ : P) * (c.val * u.val.val)) * (↑u⁻¹ : A).val := by
        rw [mul_assoc,mul_assoc,show u.val.val * (↑u⁻¹ : A).val = 1 from
          congrArg Subtype.val u.mul_inv,mul_one]
      _ = _ := by rw [hs,one_mul]
  rw [hu]
  rfl

end Batch

end Mixed
end GI.LogSquared.Positions
end

