module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedDefect

@[expose] public section

/-!
# Conjugation on the span of the actual image has exactly the center as its kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Module GI.Linear
variable {T E V : Type} [Group T] [Field E] [AddCommGroup V] [Module E V]
    (J : Subgroup (V ≃ₗ[E] V))

def imageSpan := Submodule.span E (Set.range (op J))

theorem preserves_span (x : J) {f : Module.End E V} (hf : f ∈ imageSpan J) :
    x.val.conj f ∈ imageSpan J := by
  induction hf using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨y,rfl⟩ := ht
    rw [Core.conj_op]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

def conjugateSpan (x : J) : imageSpan J ≃ₗ[E] imageSpan J where
  toFun f := ⟨x.val.conj f.val,preserves_span J x f.property⟩
  invFun f := ⟨x.val.symm.conj f.val,preserves_span J x⁻¹ f.property⟩
  left_inv f := Subtype.ext (x.val.conj.symm_apply_apply f.val)
  right_inv f := Subtype.ext (x.val.conj.apply_symm_apply f.val)
  map_add' a b := Subtype.ext (map_add x.val.conj a.val b.val)
  map_smul' a b := Subtype.ext (map_smul x.val.conj a b.val)

def spanAction : J →* (imageSpan J ≃ₗ[E] imageSpan J) where
  toFun := conjugateSpan J
  map_one' := LinearEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => Subtype.ext rfl

theorem span_kernel : (spanAction J).ker = center J := by
  ext x
  rw [MonoidHom.mem_ker,mem_center_iff]
  constructor
  · intro he y
    let z : imageSpan J := ⟨op J y,Submodule.subset_span ⟨y,rfl⟩⟩
    have hy : x.val.conj (op J y) = op J y := congrArg (fun a => (a z).val) he
    rw [Core.conj_op] at hy
    exact (mul_inv_eq_iff_eq_mul.mp (op_injective hy)).symm
  intro h
  apply LinearEquiv.ext
  rintro ⟨f,hf⟩
  apply Subtype.ext
  change x.val.conj f = f
  induction hf using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨y,rfl⟩ := ht
    rw [Core.conj_op,← h,mul_inv_cancel_right]
  | zero => rw [map_zero]
  | add _ _ _ _ ih ik => rw [map_add,ih,ik]
  | smul _ _ _ ih => rw [map_smul,ih]

end Passive

end Mixed
end GI.LogSquared.Positions
end

