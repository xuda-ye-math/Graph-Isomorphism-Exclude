module

public import GITheory.Auxiliary.Common.Descent

@[expose] public section

/-!
# The target after intersecting the spans

The two actual identity lifts belong to their old spans. Their two
coset equations then put the new target in both spans. This argument
uses both conditions before changing either origin.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} (s : R.Supports A) (w : R.flip.Supports B)
    [Finite M] (C : Subalgebra F M)

variable {u a b : Mˣ}

theorem moved (hu : u.val ∈ C) (ha : R.Label A 1 a) (hb : R.flip.Label B 1 (turn b))
    (hc : (a*u⁻¹).val ∈ other w C) (hd : (u⁻¹*b).val ∈ s.span C) :
    (b⁻¹*u*a⁻¹).val ∈ meetSpans s w C := by
  have h₁ : a.val ∈ C := by
    simpa only [← Units.val_mul,inv_mul_cancel_right] using C.mul_mem (other_le w C hc) hu
  have h₂ : b.val ∈ C := by
    simpa only [← Units.val_mul,mul_inv_cancel_left] using C.mul_mem hu (s.span_le C hd)
  have hp := s.unit C ha h₁
  have hq := in_other w C hb h₂
  have hk := inverse_mem _ (t := a*u⁻¹) hc
  have hj := inverse_mem _ (t := u⁻¹*b) hd
  rw [mul_inv_rev,inv_inv] at hk hj
  refine ⟨(s.span C).mul_mem hj (inverse_mem _ hp),?_⟩
  rw [mul_assoc]
  exact (other w C).mul_mem (inverse_mem _ hq) hk

theorem restore (hu : u.val ∈ C) (ha : R.Label A 1 a) (hb : R.flip.Label B 1 (turn b))
    (hc : (a*u⁻¹).val ∈ other w C) (hd : (u⁻¹*b).val ∈ s.span C) :
    R.within A B C u = R.within A B (meetSpans s w C) (b⁻¹*u*a⁻¹) ∧
    (b⁻¹*u*a⁻¹).val ∈ meetSpans s w C := by
  rw [necessary s w C hu,recenter s w ha hb hc hd,intersection]
  exact ⟨rfl,moved s w C hu ha hb hc hd⟩

end Regular

end GI.Auxiliary.Common
