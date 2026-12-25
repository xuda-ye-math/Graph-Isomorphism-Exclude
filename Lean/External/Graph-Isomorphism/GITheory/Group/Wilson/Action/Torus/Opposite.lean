module

public import GITheory.Group.Wilson.Action.Torus.Pair

@[expose] public section

/-!
# Multiplicativity and opposite characters

An opposite root has the inverse character. Simultaneous prescription
of two positive multipliers therefore also works on two distinct
negative root groups.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] (τ : F ≃+* F)

theorem shifted_mul (n : ℕ) (a b c d : Fˣ) :
    shifted τ n (a*c) (b*d) = shifted τ n a b * shifted τ n c d := by
  induction n generalizing a b c d with
  | zero => rfl
  | succ n ih =>
    rw [shifted,shifted,shifted,image_mul,mul_div_mul_comm,ih]

theorem shortChar_mul (a b c d : Fˣ) :
    shortChar τ (a*c) (b*d) = shortChar τ a b * shortChar τ c d := by
  rw [shortChar,shortChar,shortChar,image_mul,image_mul,mul_pow,
    mul_div_mul_comm,mul_div_mul_comm]
  ac_rfl

theorem charAt_mul (i : Fin 16) (a b c d : Fˣ) :
    charAt τ i (a*c) (b*d) = charAt τ i a b * charAt τ i c d := by
  unfold charAt
  rw [shifted_mul]
  split
  · exact shortChar_mul τ _ _ _ _
  exact mul_div_mul_comm _ _ _ _

theorem charAt_one (i : Fin 16) : charAt τ i 1 1 = 1 := by
  have h := charAt_mul τ i 1 1 1 1
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

open Exponent

theorem Exponent.row_opposite : ∀ i : Fin 16, row (i+8) = -row i := by decide

variable {τ}

theorem charAt_opposite (hτ : Twist τ) (i : Fin 16) (a b : Fˣ) :
    charAt τ (i+8) a b = (charAt τ i a b)⁻¹ := by
  rw [charAt_eq hτ,charAt_eq hτ,row_opposite]
  simp only [value,Prod.fst_neg,Prod.snd_neg,act_neg,mul_inv_rev]
  exact mul_comm _ _

theorem charAt_pair_same [Finite F] (hτ : Twist τ) (i j : Fin 16)
    (hi : i.val < 8 ↔ j.val < 8) (hne : i ≠ j) (u v : Fˣ) :
    ∃ a b, charAt τ i a b = u ∧ charAt τ j a b = v := by
  by_cases hp : i.val < 8
  · exact charAt_pair hτ i j hp (hi.mp hp) hne u v
  have hn : ¬ j.val < 8 := mt hi.mpr hp
  have hn' (k : Fin 16) (hk : ¬ k.val < 8) : (k+8).val < 8 := by
    change (k.val + 8) % 16 < 8
    omega
  obtain ⟨a,b,hu,hv⟩ := charAt_pair hτ (i+8) (j+8) (hn' i hp) (hn' j hn)
    (fun he => hne (add_right_cancel he)) u⁻¹ v⁻¹
  rw [charAt_opposite hτ,inv_inj] at hu hv
  exact ⟨a,b,hu,hv⟩

end GI.Wilson
