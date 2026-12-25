module

public import GITheory.Auxiliary.Radical.Layer

@[expose] public section

/-!
# Products and lift choices in the two normalizers
-/

noncomputable section

namespace GI.Auxiliary.Residue

open GI.Auxiliary.Projection

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G]

namespace Normalizes

variable {C : Subalgebra F M} {a b : Mˣ}

theorem one (C : Subalgebra F M) : Normalizes C 1 := by
  constructor <;> intro x hx <;> simpa only [inv_one,Units.val_one,one_mul,mul_one]

theorem mul (h : Normalizes C a) (k : Normalizes C b) : Normalizes C (a*b) := by
  constructor
  · intro x hx
    simpa only [mul_inv_rev,Units.val_mul,mul_assoc] using h.forward _ (k.forward _ hx)
  · intro x hx
    simpa only [mul_inv_rev,Units.val_mul,mul_assoc] using k.backward _ (h.backward _ hx)

theorem member [Finite M] (h : a.val ∈ C) : Normalizes C a :=
  ⟨fun _ hx => C.mul_mem (C.mul_mem h hx) (inverse_mem C h),
    fun _ hx => C.mul_mem (C.mul_mem (inverse_mem C h) hx) h⟩

end Normalizes

theorem Family.normalizes [Finite M] (E : Family F G M) {g : G} {a : Mˣ}
    (h : E.allows g a) : Normalizes E.coeff a := by
  obtain ⟨b,hb,rfl⟩ := (E.iff_unit g a).mp h
  exact (Normalizes.member hb).mul (E.normal _)

end GI.Auxiliary.Residue
