module

public import GITheory.Group.Suzuki.Root

@[expose] public section

/-!
# Explicit twists over fields of odd extension degree

Iterating Frobenius `m+1` times on a field of order `p^(2m+1)`
gives a square root of Frobenius.
-/

namespace GI.Suzuki

variable {F : Type*} [Field F] [Finite F] {p m : ℕ} [Fact p.Prime] [CharP F p]

theorem twist (hc : Nat.card F = p^(2*m+1)) (x : F) :
    iterateFrobeniusEquiv F p (m+1) (iterateFrobeniusEquiv F p (m+1) x) = x^p := by
  let _ := Fintype.ofFinite F
  rw [iterateFrobeniusEquiv_def,iterateFrobeniusEquiv_def,← pow_mul,← pow_add,
    show m+1+(m+1) = 2*m+1+1 by omega,pow_succ,← hc,Nat.card_eq_fintype_card,
    pow_mul,FiniteField.pow_card]

/-- The degree-four model for every odd degree binary field. -/
noncomputable def standard (m : ℕ) :=
  group (iterateFrobeniusEquiv (GaloisField 2 (2*m+1)) 2 (m+1))

theorem standard_root (m : ℕ) :
    PowerScalars (standard m) (GaloisField 2 (2*m+1)) 2 :=
  power (twist (GaloisField.card 2 (2*m+1) (by omega)))

theorem standard_bound (m : ℕ) : Simple.BoundedRoot.{0,0} (standard m) 16 :=
  .of_field (standard_root m) (order _)

end GI.Suzuki
