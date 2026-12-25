module

public import GIReduce.LogSquared.Coordinates.Count

@[expose] public section

/-!
# Original slot transitions sufficient for simultaneous refinement
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {W : Type} [AddCommGroup W] [Module E W]

/-- The matrices in the middle are evaluated on the common representative
of the two slots. The scalar is unconstrained by normalization choices. -/
inductive Aligned (e : V ≃ₗ[E] W) :
    Option (LineTable E (Fourth E V)) → Option (LineTable E (Fourth E W)) → Prop where
  | keep : Aligned e none none
  | refine {U J : Type} [AddCommGroup U] [Module E U] [FiniteDimensional E U]
      [Group J] {Q : ProjectiveRight E J U} {r : List (Fourth E (Dual E U))}
      {w : List (Fourth E U)} (hr : FourthLines Q r) (hw : Spans E w)
      (i : V ≃ₗ[E] U) (k : W ≃ₗ[E] U) (j : J) (c : Eˣ)
      (hc : ∀ x, k (e x) = (c : E) • Q.act j (i x)) :
      Aligned e (some (LineTable.copy i hr hw)) (some (LineTable.copy k hr hw))

variable {e : V ≃ₗ[E] W} {a : Option (LineTable E (Fourth E V))}
    {b : Option (LineTable E (Fourth E W))}

theorem Aligned.follows (h : Aligned e a b) : Follows (fourth E e) a b := by
  cases h with
  | keep => exact True.intro
  | refine hr hw i k j c hc => exact LineTable.copy_compatible i k e hr hw j c hc

abbrev widthPower := 772 + 8*GI.CFSG.Scale.outerPower

theorem Aligned.width [DecidableEq E] (h : Aligned e a b) (hw : 0 < finrank E W) :
    Fintype.card (choice b).I ≤ (finrank E W)^widthPower := by
  cases h with
  | keep =>
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ hw
  | refine hr hv i k j c hc =>
    change Fintype.card (Fin (LineTable.copy k hr hv).forms.length) ≤ _
    rw [Fintype.card_fin]
    exact LineTable.copy_size k hr hv

end

end GI.LogSquared.Coordinates

