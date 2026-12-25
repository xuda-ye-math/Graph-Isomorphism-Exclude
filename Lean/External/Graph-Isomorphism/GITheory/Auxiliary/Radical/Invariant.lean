module

public import GITheory.Auxiliary.Radical.Obstruction

@[expose] public section

/-!
# Invariance of the forced ideal under each normalizing unit
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Obstruction

variable {C : Subalgebra F M} {p : Mˣ}

theorem stable (hp : Normalizes C p) {x : M} (hx : x ∈ space C) : x*p.val ∈ space C := by
  refine Submodule.mul_induction_on (C := fun z => z*p.val ∈ space C)
    (show x ∈ (⊤ : Submodule F M) * radical C from hx) ?_ ?_
  · rintro a _ _ ⟨c,hc,rfl⟩
    have hh : (hp.inverse.change c).val ∈ radical C :=
      ⟨_,radical_image hp.inverse.change hc,rfl⟩
    have he : a*c.val*p.val = a*p.val*(hp.inverse.change c).val := by
      change a*c.val*p.val = a*p.val*((p⁻¹).val*c.val*p.val)
      simp only [mul_assoc,Units.mul_inv_cancel_left]
    rw [AlgHom.toLinearMap_apply,Subalgebra.val_apply,he]
    exact Submodule.mul_mem_mul Submodule.mem_top hh
  · intro a b ha hb
    rw [add_mul]
    exact (space C).add_mem ha hb

theorem forced (hp : Normalizes C p) :
    (space C).map (LinearMap.mulRight F p.val) = space C := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact stable hp hx
  · intro x hx
    exact ⟨_,stable hp.inverse hx,show x*(p⁻¹).val*p.val = x by
      rw [mul_assoc,Units.inv_mul,mul_one]⟩

end Obstruction

end GI.Auxiliary.Radical
