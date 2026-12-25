module

public import GITheory.Group.Ree.Order

@[expose] public section

/-!
# Twist identities for the small Ree action

The shorter Frobenius iterate is denoted by `π`. After composition
with cubing it becomes its own inverse twist, in the sense that
`(π (π x))³ = x`.
-/

namespace GI.Ree

variable {F : Type*} [Field F]

def Twist (π : F ≃+* F) : Prop := ∀ x : F, π (π x) ^ 3 = x

variable {π : F ≃+* F}


theorem Twist.cube (hπ : Twist π) (x : F) : π (π x ^ 3) = x := by
  rw [map_pow,hπ x]

theorem iterate_twist [CharP F 3] [Finite F] (m : ℕ) (hq : Nat.card F = 3 ^ (2*m+1)) :
    Twist (iterateFrobeniusEquiv F 3 m) := by
  let := Fintype.ofFinite F
  intro x
  simp only [iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add]
  rw [← pow_succ, ← two_mul, ← hq, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

end GI.Ree
