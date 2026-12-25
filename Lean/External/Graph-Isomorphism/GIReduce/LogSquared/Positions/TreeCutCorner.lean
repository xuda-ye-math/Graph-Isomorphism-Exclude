module

public import GIReduce.LogSquared.Positions.TreeCutTopGrade
public import GITheory.Algebra.Finite.Blocks

@[expose] public section

/-!
# The image subspace of a left ideal in an opposite endomorphism ring
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

theorem ideal_retraction {A : Type} [Ring A] [IsSemisimpleRing A] (I : Ideal A) :
    ∃ e : A, ∀ x, x ∈ I ↔ x * e = x := by
  obtain ⟨J,h⟩ := exists_isCompl I
  let P := I.projectionOnto J h
  refine ⟨(P 1).val, fun x => ?_⟩
  have hx : (P x).val = x * (P 1).val := by
    have q := congrArg Subtype.val (P.map_smul x (1 : A))
    rw [smul_eq_mul,mul_one] at q
    exact q
  rw [← hx]
  exact ⟨fun hi => congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left h hi),
    fun he => he ▸ (P x).property⟩

theorem ideal_image [FiniteDimensional E V] (I : Ideal (End E V)ᵐᵒᵖ) :
    ∃ U : Submodule E V, ∀ a, a ∈ I ↔ ∀ x, a.unop x ∈ U := by
  let _ : IsSemisimpleRing (End E V) := IsSemisimpleRing.moduleEnd E V
  obtain ⟨e,he⟩ := ideal_retraction I
  refine ⟨LinearMap.ker (e.unop - 1), fun a => ?_⟩
  rw [he]
  constructor
  · intro ha x
    exact sub_eq_zero.mpr (congrArg (fun z : (End E V)ᵐᵒᵖ => z.unop x) ha)
  intro ha
  apply unop_injective
  exact LinearMap.ext fun x => sub_eq_zero.mp (ha x)

end Cut

end Mixed
end GI.LogSquared.Positions
end

