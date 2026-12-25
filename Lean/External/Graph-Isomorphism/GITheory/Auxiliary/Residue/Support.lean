module

public import GITheory.Auxiliary.Residue.Center

@[expose] public section

/-!
# The support of a finite semisimple module

A nonzero fixed vector for a primitive central idempotent can be
separated by a map into the regular module. When the same label
acts nontrivially on a second module, some map from the first
module to the second is nonzero.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Parts

open GI.FiniteAlgebra Module

variable {R : Type*} [Ring R] [IsSemisimpleRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem separate {x : M} (hx : x ≠ 0) : ∃ f : M →ₗ[R] R, f x ≠ 0 := by
  let q := LinearMap.toSpanSingleton R M x
  have := Module.projective_of_isSemisimpleRing R q.range
  obtain ⟨v,hv⟩ := LinearMap.exists_rightInverse_of_surjective q.rangeRestrict
    q.range_rangeRestrict
  obtain ⟨W,hW⟩ := exists_isCompl q.range
  have hm : x ∈ q.range := ⟨1,one_smul R x⟩
  refine ⟨v.comp (q.range.projectionOnto W hW),fun he => hx ?_⟩
  rw [LinearMap.comp_apply,Submodule.projectionOnto_apply_of_mem_left hW hm] at he
  have h := LinearMap.congr_fun hv ⟨x,hm⟩
  rw [LinearMap.comp_apply,he,map_zero,LinearMap.id_apply] at h
  exact congrArg Subtype.val h.symm

theorem same_label (e : Label R) {x : M} {y : N} (hx : x ≠ 0) (he : e.val • x = x)
    (hy : y ≠ 0) (hf : e.val • y = y) : ∃ f : M →ₗ[R] N, f x ≠ 0 := by
  obtain ⟨u,hu⟩ := separate (R := R) hx
  have hc : e.val * u x = u x := (u.map_smul _ _).symm.trans (congrArg u he)
  obtain ⟨v,hv⟩ := visible e hy hf hu hc
  exact ⟨(LinearMap.toSpanSingleton R N v).comp u,hv⟩

omit [IsSemisimpleRing R] in
theorem supported [Finite R] {x : M} (hx : x ≠ 0) :
    ∃ e : Label R, ∃ y : M, y ≠ 0 ∧ e.val • y = y := by
  have h : ∃ e : Label R, e.val • x ≠ 0 := by
    by_contra! hn
    obtain ⟨xs,he⟩ := label_sum (1 : R) IsIdempotentElem.one fun z => by rw [one_mul,mul_one]
    have hh (ts : List (Label R)) : (ts.map Subtype.val).sum • x = 0 := by
      induction ts with
      | nil => simp
      | cons e ts ih => rw [List.map_cons,List.sum_cons,add_smul,hn,ih,add_zero]
    exact hx (by simpa only [he,one_smul] using hh xs)
  obtain ⟨e,he⟩ := h
  exact ⟨e,_,he,by rw [← mul_smul,e.property.1.eq]⟩

end GI.Auxiliary.Residue.Parts
