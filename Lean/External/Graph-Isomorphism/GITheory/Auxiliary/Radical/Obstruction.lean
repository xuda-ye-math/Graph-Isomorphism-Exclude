module

public import GITheory.Auxiliary.Residue.NormalSpan

@[expose] public section

/-!
# A nonzero radical gives a forced descent

For a subalgebra C with nonzero radical in a semisimple ring M, the
left ideal M rad(C) cannot be a right ideal. An inner inverse would
put this ideal in its product with the radical, violating nilpotence.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Obstruction

variable (C : Subalgebra F M)

def radical := ((Ring.jacobson C).restrictScalars F).map C.val.toLinearMap

def space := (⊤ : Submodule F M) * radical C

theorem contains {x : C} (hx : x ∈ Ring.jacobson C) : x.val ∈ space C := by
  have h : (1 : M)*x.val ∈ space C :=
    Submodule.mul_mem_mul Submodule.mem_top ⟨x,hx,rfl⟩
  rwa [one_mul] at h

theorem nilpotent [Finite M] : IsNilpotent (radical C) := by
  refine ⟨finrank F C+1,?_⟩
  have h : (Ring.jacobson C)^(finrank F C+1) = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans (jacobson_pow F C).le)
  rw [radical,← Submodule.map_pow,← Submodule.restrictScalars_pow (Nat.succ_ne_zero _),h,
    Submodule.restrictScalars_bot,Submodule.map_bot]
  rfl

theorem absorbs [IsSemisimpleRing M]
    (h : ∀ x ∈ space C, ∀ y, x*y ∈ space C) : space C ≤ space C * radical C := by
  intro x hx
  obtain ⟨y,he⟩ := inner_inverse x
  have ht : x*y*x ∈ space C * radical C := by
    refine Submodule.mul_induction_on (C := fun z => x*y*z ∈ space C * radical C)
      (show x ∈ (⊤ : Submodule F M) * radical C from hx) ?_ ?_
    · intro u _ v hv
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (h _ (h _ hx y) u) hv
    · intro u v hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv
  rwa [he] at ht

theorem not_right [Finite M] [IsSemisimpleRing M] (hr : Ring.jacobson C ≠ ⊥) :
    ∃ x ∈ space C, ∃ y, x*y ∉ space C := by
  by_contra! h
  have hh (k : ℕ) : space C ≤ space C * radical C ^ k := by
    induction k with
    | zero => rw [pow_zero,mul_one]
    | succ k ih =>
      rw [pow_succ,← mul_assoc]
      exact (absorbs C h).trans (mul_le_mul' ih le_rfl)
  obtain ⟨j,hj⟩ := nilpotent C
  have e := hh j
  rw [hj,mul_zero] at e
  apply hr
  apply eq_bot_iff.mpr
  intro x hx
  exact show x = 0 from Subtype.ext (show x.val = 0 from e (contains C hx))

end Obstruction

end GI.Auxiliary.Radical
