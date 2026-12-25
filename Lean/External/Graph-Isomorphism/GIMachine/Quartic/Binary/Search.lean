module

public import GIMachine.Quartic.Binary.Product
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Recovering a binary integer from threshold tests

At a known width the next high bit is determined by one comparison.
The tested candidate is shifted by the number of remaining bits, so
the comparison refers to the full integer. The working word is always
a high part of the answer.
-/

namespace GI.RAM.Quartic.Binary

open Formula First.Image

theorem trial (x : ℕ) {w i : ℕ} (hi : i < w) :
    high x w (i+1) =
      if 2^(w-(i+1)) * (2 * high x w i + 1) ≤ x
      then 2 * high x w i + 1 else 2 * high x w i := by
  have e := high_succ x hi
  have h := Nat.mod_lt (x / 2^(w-(i+1))) (by decide : 0 < 2)
  split
  · rename_i ht
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at ht
    change 2 * high x w i + 1 ≤ high x w (i+1) at ht
    omega
  · rename_i ht
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at ht
    change ¬2 * high x w i + 1 ≤ high x w (i+1) at ht
    omega

variable {α : Type} {Γ : Context α} {x w : α → ℕ}

theorem search (x : α → ℕ) (hw : Num Γ w) (h : ∀ a, (x a).size ≤ w a)
    (test : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ y : β → ℕ, Word Δ (fun b => code (y b)) →
        Num Δ (fun b => bit (y b ≤ x (e b)))) :
    Word Γ (fun a => code (x a)) := by
  let v := fun a i => code (high (x a) (w a) i)
  have out : Word Γ (fun a => v a (w a)) := by
    refine Word.iterateFin (v := v) ?_ hw ?_ hw ?_
    · exact (Word.const Γ (code 0)).congr fun a => congrArg code (high_zero (h a)).symm
    · let Δ := (Γ.bindFin w).adjoin (fun z => v z.1 z.2.val)
      have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
      have prev : Word Δ (fun z => code (high (x z.1) (w z.1) z.2.val)) :=
        Word.input Δ none
      have i := (Num.finIndex Γ w).pull (Δ := Δ) id some (fun _ _ => rfl)
      have k := (hw.weaken inc).sub (i.add (Num.const _ 1))
      have lo := double prev
      have hi := succ lo
      have ok := test inc _ (shift k hi)
      apply (Word.iteEq ok (Num.const _ 1) hi lo).congr
      intro z
      simp only [v,id_eq,bit_eq,trial _ z.2.isLt,apply_ite code]
    · intro a i _
      unfold v high
      rw [length]
      exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (h a)
  exact out.congr fun a => congrArg code (high_last _ _)

end GI.RAM.Quartic.Binary
