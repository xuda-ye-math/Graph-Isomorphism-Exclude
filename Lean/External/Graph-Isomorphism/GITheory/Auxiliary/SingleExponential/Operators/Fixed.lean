module

public import GITheory.Auxiliary.SingleExponential.Operators.Requests

@[expose] public section

/-!
# Moving a specified label into the target

The remaining test uses the fixed coefficient side and ordinary
linear equations over the displayed field. Only the first unit
is needed to recover the requested witness.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

variable (k : Type*) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
variable [Algebra k C] [IsScalarTower k K C]

namespace Anchor

def overUnits {x : V} (hx : P.read x = 1) : Cˣ ≃* (actionOver k P.post).rangeˣ :=
  (P.down k (bot_le : (⊥ : Subgroup G) ≤ B.σ.ker)).postUnits (x := x) hx

theorem recover_over {x : V} (hx : P.read x = 1) (u : (actionOver k P.post).rangeˣ) :
    ((P.overUnits k hx).symm u).val = P.read (push x (extend u)) :=
  (P.down k (bot_le : (⊥ : Subgroup G) ≤ B.σ.ker)).recover (x := x) hx u

end Anchor

namespace Probe

variable {P} (T : Probe P)

theorem fixed_cross :
    Cross (Side.fixed (actionOver k P.post).range).operators (algebraOver k T.E) := by
  intro a ha
  have h : a ∈ (actionOver k P.post).range := by
    rcases ha with h | ⟨⟨g,u⟩,rfl⟩
    · exact h
    rw [Subsingleton.elim g 1,Side.correction]
    exact extend_mem u
  obtain ⟨b,rfl⟩ := h
  rintro _ ⟨c,hc,rfl⟩
  exact congrArg (rowOver k) (T.commute b c hc)

omit [Algebra k C] [IsScalarTower k K C] in
theorem shifted [Finite C] (x y : V) (g : G) (s : Cˣ) :
    T.question.test x y g s ↔
      space (algebraOver k T.E) (P.right x s.val) =
      space (algebraOver k T.E) (P.ρ.act g⁻¹ y) := by
  have h := T.question.tail x y 1 g s
  rw [one_mul] at h
  rw [h]
  change space T.E (P.byRight 1 s x) = space T.E (P.ρ.act g⁻¹ y) ↔ _
  rw [Anchor.byRight,P.ρ.act_one,SetLike.ext_iff,SetLike.ext_iff]
  simp only [space_over]

end Probe
end GI.Auxiliary.SingleExponential.Operators
