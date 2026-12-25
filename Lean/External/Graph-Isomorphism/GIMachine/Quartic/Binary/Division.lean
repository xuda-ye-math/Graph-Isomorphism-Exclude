module

public import GIMachine.Quartic.Binary.Search

@[expose] public section

/-!
# Natural subtraction, quotient and remainder

The dividend width bounds both possible answers. Threshold tests use
one addition or one multiplication on binary words. The same formulas
cover truncated subtraction and the conventions for a zero divisor.
-/

namespace GI.RAM.Quartic.Binary

open Formula First.Image

variable {α : Type} {Γ : Context α} {x y : α → ℕ}

theorem sub (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Word Γ (fun a => code (x a - y a)) := by
  apply search _ (width hx) (fun _ => Nat.size_le_size (Nat.sub_le _ _))
  intro β Δ e inc u hu
  have h := le (add hu (hy.weaken inc)) (hx.weaken inc)
  apply ((width hu).iteEq (Num.const _ 0) (Num.const _ 1) h).congr
  intro b
  simp only [Nat.size_eq_zero]
  split
  · exact (bit_true (by omega)).symm
  · exact congrArg bit (propext (by omega))

theorem div (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Word Γ (fun a => code (x a / y a)) := by
  apply search _ (width hx) (fun _ => Nat.size_le_size (Nat.div_le_self _ _))
  intro β Δ e inc u hu
  have h := le (mul hu (hy.weaken inc)) (hx.weaken inc)
  have z := le (y := fun _ => 0) hu (Word.const _ (code 0))
  apply ((width (hy.weaken inc)).iteEq (Num.const _ 0) z h).congr
  intro b
  simp only [Nat.size_eq_zero]
  split
  · rename_i h0
    rw [h0,Nat.div_zero]
  · rename_i h0
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0)]

theorem mod (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Word Γ (fun a => code (x a % y a)) :=
  (sub hx (mul hy (div hx hy))).congr fun _ => congrArg code Nat.mod_eq_sub_mul_div.symm

theorem dvd (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Num Γ (fun a => bit (x a ∣ y a)) := by
  apply (le (y := fun _ => 0) (mod hy hx) (Word.const _ (code 0))).congr
  intro a
  simp only [Nat.le_zero,Nat.dvd_iff_mod_eq_zero]

end GI.RAM.Quartic.Binary
