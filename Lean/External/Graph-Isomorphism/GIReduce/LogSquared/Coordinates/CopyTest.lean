module

public import GIReduce.LogSquared.Coordinates.SelectedPair

@[expose] public section

/-! # Fourth-power line matching is invariant under scalar changes of transport -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
namespace Physical
variable {E V W Z : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]

variable [FiniteDimensional E V] [DecidableEq E] {J : Type} [Group J]
  {Q : ProjectiveRight E J V} {r : List (Fourth E (Dual E V))}
  (hr : FourthLines Q r) {w : List (Fourth E V)} (hw : Spans E w)

theorem copyTest (i : W ≃ₗ[E] V) (k : Z ≃ₗ[E] V) (e : W ≃ₗ[E] Z)
    (j : J) (c : E) (hc : ∀ x, k (e x) = c • Q.act j (i x)) (m n : ℕ) :
    related (LineTable.copy i hr hw) (LineTable.copy k hr hw) (fourth E e) m n ↔
      related (LineTable.refined hr hw) (LineTable.refined hr hw) ((projectiveFour Q).act j) m n := by
  apply related_along _ (fourth E i) (fourth E k) _ _ (LineTable.refined_move hr hw j)
    ((c*c)*(c*c))
  exact LineTable.double_copy _ _ _ _ _ (LineTable.double_copy i k e (Q.act j) c hc)

end Physical

end GI.LogSquared.Coordinates.Native
end
