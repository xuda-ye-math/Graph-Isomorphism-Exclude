module

public import GIMachine.Quartic.Binary.Add

@[expose] public section

/-!
# Multiplication on binary registers

Process one bit of the first argument at a time. Doubling the current
product and adding either zero or the second argument maintains the
product of the processed high part and the second argument. The sum
of the input widths bounds every intermediate product.
-/

namespace GI.RAM.Quartic.Binary

open Formula

variable {α : Type} {Γ : Context α} {x y b : α → ℕ}

theorem mulBit (hb : Num Γ b) (hy : Word Γ (fun a => code (y a))) (h : ∀ a, b a ≤ 1) :
    Word Γ (fun a => code (b a * y a)) := by
  apply (Word.iteEq hb (Num.const _ 0) (Word.const Γ (code 0)) hy).congr
  intro a
  have := h a
  split
  · rw [show b a = 0 by omega,Nat.zero_mul]
  · rw [show b a = 1 by omega,Nat.one_mul]

theorem mul (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Word Γ (fun a => code (x a * y a)) := by
  let n := fun a => (x a).size
  have hn : Num Γ n := width hx
  let v := fun a i => code (high (x a) (n a) i * y a)
  have h : Word Γ (fun a => v a (n a)) := by
    refine Word.iterateFin (v := v) ?_ hn ?_ (hn.add (width hy)) ?_
    · apply (Word.const Γ (code 0)).congr
      intro a
      unfold v
      rw [high_zero (show (x a).size ≤ n a from le_rfl),Nat.zero_mul]
    · let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
      have prev : Word Δ (fun z => code (high (x z.1) (n z.1) z.2.val * y z.1)) :=
        Word.input Δ none
      have i := (hn.liftFin n).sub ((Num.finIndex Γ n).add (Num.const _ 1))
      have b := (digit (hx.liftFin n) i).pull (Δ := Δ) id some (fun _ _ => rfl)
      have arg := (hy.liftFin n).pull (Δ := Δ) id some (fun _ _ => rfl)
      have m := mulBit b arg (fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))
      apply (add (double prev) m).congr
      intro z
      dsimp only [v,id_eq]
      rw [high_succ _ z.2.isLt,Nat.add_mul,Nat.mul_assoc]
    · intro a i _
      unfold v high
      rw [length]
      exact (size_mul _ _).trans (Nat.add_le_add_right
        (Nat.size_le_size (Nat.div_le_self _ _)) _)
  exact h.congr fun a => by simp only [v,high_last]

theorem scale (hx : Num Γ x) (hy : Word Γ (fun a => code (y a))) :
    Word Γ (fun a => code (x a * y a)) :=
  mul (ofNum hx) hy

end GI.RAM.Quartic.Binary
