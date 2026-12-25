module

public import GITheory.Auxiliary.Residue.Normalizer

@[expose] public section

/-!
# Semisimplicity from the normalizer span

Work directly in the semisimple quotient. If the (k+1)-st power
of the coefficient radical vanishes, sandwiching any translated
coefficient between two copies of a kth-power element gives zero.
The translates span, so an inner inverse forces the element to
vanish. Descending induction eliminates the coefficient radical.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable (C : Subalgebra F M)

def translates : Set M := {x | ∃ (a : C) (u : Mˣ), Normalizes C u ∧ a.val * u.val = x}

def Spanning := Submodule.span F (translates C) = ⊤

namespace Spanning

variable {C} (h : Spanning C)

theorem sandwich {j : ℕ} (hp : (Ring.jacobson C)^(j+2) = ⊥)
    {x : C} (hx : x ∈ (Ring.jacobson C)^(j+1)) {y : M} (hy : y ∈ translates C) :
    x.val*y*x.val = 0 := by
  obtain ⟨a,u,hn,rfl⟩ := hy
  have h₁ := radical_image hn.change ((Ideal.pow_le_self (Nat.succ_ne_zero j)) hx)
  have h₂ := (Ring.jacobson C).mul_mem_left a h₁
  have h₃ : x * (a * hn.change x) ∈ (Ring.jacobson C)^(j+2) := by
    rw [show j + 2 = (j+1)+1 from rfl,Submodule.pow_succ]
    exact Ideal.mul_mem_mul hx h₂
  rw [hp] at h₃
  have hz : x.val * (a.val * (hn.change x).val) = 0 :=
    congrArg Subtype.val (show x * (a * hn.change x) = 0 from h₃)
  rw [mul_assoc,mul_assoc,hn.commute,← mul_assoc a.val,← mul_assoc x.val,hz,zero_mul]

include h

theorem lower [IsSemisimpleRing M] {j : ℕ} (hp : (Ring.jacobson C)^(j+2) = ⊥) :
    (Ring.jacobson C)^(j+1) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨y,he⟩ := inner_inverse x.val
  let f := LinearMap.mulLeftRight F (x.val,x.val)
  have ht : Submodule.span F (translates C) ≤ f.ker :=
    Submodule.span_le.mpr fun _ hy => sandwich hp hx hy
  have hz : x.val * y * x.val = 0 := ht (h.ge Submodule.mem_top)
  exact show x = 0 from Subtype.ext (he.symm.trans hz)

theorem semisimple [IsSemisimpleRing M] [Finite C] : IsSemisimpleRing C := by
  have := IsArtinianRing.of_finite F C
  have down (k : ℕ) (h₁ : (Ring.jacobson C)^(k+1) = ⊥) : Ring.jacobson C = ⊥ := by
    induction k with
    | zero => rwa [Nat.zero_add,Submodule.pow_one] at h₁
    | succ k ih => exact ih (h.lower h₁)
  apply semisimple_of_zero
  apply down (finrank F C)
  exact eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans (jacobson_pow F C).le)

end Spanning

end GI.Auxiliary.Residue
