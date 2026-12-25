module

public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Projector

@[expose] public section

/-!
# A single linear test for the preserving algebra

A projector generates the entire one-sided ideal. Hence a multiplier
preserves the ideal if and only if it sends this generator into it.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

def Hand.other : Hand → Hand
  | .left => .right
  | .right => .left

variable (d : Hand) (I : Submodule F A) (s : stable d I)

include s in
theorem test {e : A} (he : e ∈ I) (h : ∀ x ∈ I, act d e x = x) (a : A) :
    a ∈ preserve d I ↔ action F d.other e a ∈ I := by
  rw [mem_preserve]
  constructor
  · intro k
    cases d <;> exact k _ he
  · intro k x hx
    have t := s _ k x
    have r := h x hx
    cases d
    · change a * e * x ∈ I at t
      rwa [mul_assoc,show e * x = x from r] at t
    · change x * (e * a) ∈ I at t
      rwa [← mul_assoc,show x * e = x from r] at t

variable [DecidableEq F] [Finite A] [IsSemisimpleRing A] {n : ℕ} (b : Basis (Fin n) F I)

theorem preserving :
    (preserve d I).toSubmodule =
      (LinearMap.range I.subtype).comap (action F d.other (projection d I s b).val) := by
  rw [Submodule.range_subtype]
  exact Submodule.ext fun a => test d I s (projection d I s b).property
    (fun _ hx => projected d I s b hx) a

end GI.Auxiliary.SingleExponential.Components.Ideals
