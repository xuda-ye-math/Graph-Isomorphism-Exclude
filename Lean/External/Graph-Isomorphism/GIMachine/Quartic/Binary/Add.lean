module

public import GIMachine.Quartic.Binary.Increment

@[expose] public section

/-!
# Addition by a high-to-low digit scan

Each pass doubles the sum of the high parts and inserts the next
two bits. The intermediate values need at most one extra bit beyond
a common width of the inputs.
-/

namespace GI.RAM.Quartic.Binary

open Formula

def high (x w i : ℕ) := x / 2^(w-i)

theorem high_zero {x w : ℕ} (h : x.size ≤ w) : high x w 0 = 0 :=
  Nat.div_eq_of_lt (Nat.size_le.mp h)

theorem high_last (x w : ℕ) : high x w w = x := by
  rw [high,Nat.sub_self,Nat.pow_zero,Nat.div_one]

theorem high_succ (x : ℕ) {w i : ℕ} (hi : i < w) :
    high x w (i+1) = 2 * high x w i + x / 2^(w-(i+1)) % 2 := by
  rw [high,high,show w-i = w-(i+1)+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul,
    Nat.add_comm (2 * _),Nat.mod_add_div]

variable {α : Type} {Γ : Context α} {x y b : α → ℕ}

theorem addBit (hx : Word Γ (fun a => code (x a))) (hb : Num Γ b)
    (h : ∀ a, b a ≤ 1) : Word Γ (fun a => code (x a + b a)) := by
  apply (Word.iteEq hb (Num.const _ 0) hx (succ hx)).congr
  intro a
  have := h a
  split
  · rw [show b a = 0 by omega,Nat.add_zero]
  · rw [show b a = 1 by omega]

theorem add (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Word Γ (fun a => code (x a + y a)) := by
  let n := fun a => (x a).size + (y a).size
  have hn : Num Γ n := (width hx).add (width hy)
  let v := fun a i => code (high (x a) (n a) i + high (y a) (n a) i)
  have left (a : α) : (x a).size ≤ n a := Nat.le_add_right _ _
  have right (a : α) : (y a).size ≤ n a := Nat.le_add_left _ _
  have h : Word Γ (fun a => v a (n a)) := by
    refine Word.iterateFin (v := v) ?_ hn ?_ (hn.add (Num.const _ 1)) ?_
    · apply (Word.const Γ (code 0)).congr
      intro a
      simp only [v,high_zero (left a),high_zero (right a),Nat.add_zero]
    · let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
      have b : Word Δ (fun z =>
          code (high (x z.1) (n z.1) z.2.val + high (y z.1) (n z.1) z.2.val)) :=
        Word.input Δ none
      have i := (hn.liftFin n).sub ((Num.finIndex Γ n).add (Num.const _ 1))
      have l := (digit (hx.liftFin n) i).pull (Δ := Δ) id some (fun _ _ => rfl)
      have r := (digit (hy.liftFin n) i).pull (Δ := Δ) id some (fun _ _ => rfl)
      have u := addBit (double b) l (fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))
      apply (addBit u r (fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))).congr
      intro z
      dsimp only [v,id_eq]
      rw [high_succ _ z.2.isLt,high_succ _ z.2.isLt]
      exact congrArg code (by omega)
    · intro a i _
      unfold v high
      rw [length,Nat.size_le,Nat.pow_succ]
      have lx := (Nat.div_le_self (x a) (2 ^ (n a-i))).trans_lt (Nat.size_le.mp (left a))
      have ly := (Nat.div_le_self (y a) (2 ^ (n a-i))).trans_lt (Nat.size_le.mp (right a))
      omega
  exact h.congr fun a => by simp only [v,high_last]

end GI.RAM.Quartic.Binary
