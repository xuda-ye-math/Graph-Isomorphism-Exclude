module

public import GITheory.LogSquared.Classical.FourthPairing
public import GITheory.FPT.Scale

@[expose] public section

/-!
# A common rational fourth-power output for all four series
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {J : Type*} [Group J] (Q : ProjectiveRight E J V)

noncomputable def dualProducts (s : List (Dual E V)) : List (Fourth E (Dual E V)) :=
  products E (products E s)

theorem dualProducts_length (s : List (Dual E V)) : (dualProducts s).length = s.length ^ 4 := by
  rw [dualProducts,products_length,products_length,← pow_mul]

def FourthLines (s : List (Fourth E (Dual E V))) : Prop :=
  FullList (squareRight (squareRight (dualAction Q)))
    ((finrank E V)^(772 + 8*GI.CFSG.Scale.outerPower)) s

variable [FiniteDimensional E V]

noncomputable def unpair (s : List (Dual E (Fourth E V))) : List (Fourth E (Dual E V)) :=
  s.map (pairing E V).symm

theorem unpair_acts (j : J) (f : Dual E (Fourth E V)) :
    (pairing E V).symm ((dualAction (squareRight (squareRight Q))).act j f) =
      (squareRight (squareRight (dualAction Q))).act j ((pairing E V).symm f) := by
  apply (pairing E V).injective
  rw [LinearEquiv.apply_symm_apply,pairing_acts,LinearEquiv.apply_symm_apply]

theorem from_fixed {s : List (Dual E (Fourth E V))}
    (h : FullList (dualAction (squareRight (squareRight Q)))
      ((finrank E V)^(772 + 8*GI.CFSG.Scale.outerPower)) s) :
    FourthLines Q (unpair s) :=
  FullList.transport (pairing E V).symm h (unpair_acts Q)

omit [FiniteDimensional E V] in
theorem from_dual {s : List (Dual E V)} {a : ℕ} (hd : 0 < finrank E V)
    (ha : a ≤ 48 + 2*GI.CFSG.Scale.outerPower)
    (h : FullList (dualAction Q) ((finrank E V)^a) s) :
    FourthLines Q (dualProducts s) := by
  apply FullList.weaken _ h.fourth
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hd (by omega)

theorem FourthLines.paired {s : List (Fourth E (Dual E V))} (h : FourthLines Q s) :
    FullList (dualAction (squareRight (squareRight Q)))
      ((finrank E V)^(772 + 8*GI.CFSG.Scale.outerPower)) (s.map (pairing E V)) :=
  FullList.transport (pairing E V) h (pairing_acts Q)

end GI.LogSquared.Classical.Twist.Data

