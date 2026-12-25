module

public import GIMachine.Quartic.Affine.Norm.Prefix
public import GIMachine.Quartic.Affine.Norm.Find
public import GIMachine.Quartic.Binary.Group

@[expose] public section

/-!
# Binary logarithms by prime digits

Only the radix and the number of digits are unary inputs. In each
iteration the group comparisons use binary powering and a search
through the radix. The loop register holds a canonical binary integer
whose width is bounded by that of the radix to the full digit count.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative.Data

open Formula GI.FiniteAlgebra GI.RAM.Quartic GI.RAM.Quartic.Norm

variable {α : Type} {Γ : Context α} {H : α → Type}
    [∀ a, CommGroup (H a)] [∀ a, DecidableEq (H a)]
    {encode : ∀ a, H a → Bits} (D : Data Γ H encode) {r k : α → ℕ}

include D

theorem quotientDigit (g x y : ∀ a, H a) (hg : Word Γ (fun a => encode a (g a)))
    (hx : Word Γ (fun a => encode a (x a))) (hy : Word Γ (fun a => encode a (y a)))
    (hr : Num Γ r) (hk : Num Γ k) :
    Num Γ (fun a => digit (r a) (k a) (g a) (x a / y a)) := by
  let u := fun a => r a ^ k a
  have hu := Binary.pow (Binary.ofNum hr) hk
  have base := D.powerBinary g hg hu
  have rhs := D.powerBinary x hx hu
  have den := D.powerBinary y hy hu
  have mul := (D.liftFin r).power (fun z => g z.1 ^ u z.1) (base.liftFin r) (Num.finIndex Γ r)
  let t := fun z : Σ a, Fin (r a) => (g z.1 ^ u z.1) ^ z.2.val
  have lhs := (D.liftFin r).product t (fun z => y z.1 ^ u z.1) mul (den.liftFin r)
  have test := (D.liftFin r).compare (fun z => t z * y z.1 ^ u z.1)
    (fun z => x z.1 ^ u z.1) lhs (rhs.liftFin r)
  let q := fun a (j : ℕ) => decide ((g a ^ u a) ^ j * y a ^ u a = x a ^ u a)
  have hit := searchRange q hr (test.congr fun z => by simp only [q,t,decide_eq_true_eq])
  exact hit.congr fun a => (digit_test (r a) (k a) (g a) (x a) (y a)).symm

theorem digitLogBinary (g x : ∀ a, H a) (hg : Word Γ (fun a => encode a (g a)))
    (hx : Word Γ (fun a => encode a (x a))) (hr : Num Γ r) (hk : Num Γ k)
    (pos : ∀ a, 0 < r a) :
    Word Γ (fun a => Binary.code (digitLog (r a) (k a) (g a) (x a))) := by
  let u := fun a => partialLog (r a) (k a) (g a) (x a)
  let v := fun a i => Binary.code (u a i)
  have hb := Binary.width (Binary.pow (Binary.ofNum hr) hk)
  have small (a : α) (i : ℕ) (hi : i ≤ k a) :
      (v a i).length ≤ (r a ^ k a).size := by
    unfold v
    rw [Binary.length]
    exact Nat.size_le_size ((partial_lt (pos a) (k a) (g a) (x a) i).le.trans
      (Nat.pow_le_pow_right (pos a) hi))
  have init : Word Γ (fun a => v a 0) := Word.const Γ (Binary.code 0)
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have step : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have prev : Word Δ (fun z => Binary.code (u z.1 z.2.val)) := Word.input Δ none
    have i := (Num.finIndex Γ k).pull (Δ := Δ) id some (fun _ _ => rfl)
    have place := Binary.pow (Binary.ofNum (hr.weaken inc)) i
    have left := ((hk.weaken inc).sub i).sub (Num.const Δ 1)
    have E := D.weaken inc
    have base := E.powerBinary (fun z => g z.1) (hg.weaken inc) place
    have done := E.powerBinary (fun z => g z.1) (hg.weaken inc) prev
    have d := E.quotientDigit (fun z => g z.1 ^ (r z.1 ^ z.2.val)) (fun z => x z.1)
      (fun z => g z.1 ^ u z.1 z.2.val) base (hx.weaken inc) done (hr.weaken inc) left
    exact Binary.add prev (Binary.mul place (Binary.ofNum d))
  exact (Word.iterateFin (v := v) init hk step hb small).congr fun a =>
    congrArg Binary.code (partial_last (r a) (k a) (g a) (x a))

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative.Data
