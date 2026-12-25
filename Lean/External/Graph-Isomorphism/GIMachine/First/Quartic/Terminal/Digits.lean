module

public import GIMachine.First.Quartic.Terminal.Mask
public import GIMachine.First.Atom.Prime.Arithmetic
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Unary formulas for reading and clearing one mask bit

Exponentiation is done only with an explicit upper bound in the context.
The resulting program is polynomial in the size of this bound.
-/

namespace GI.RAM.First.Quartic.Terminal

open Formula

variable {α : Type} {Γ : Context α} {m W : α → ℕ}

theorem twoPow (hm : Num Γ m) (hW : Num Γ W) (hw : ∀ a, 2 ^ m a ≤ W a) :
    Num Γ (fun a => 2 ^ m a) := by
  let v := fun (_ : α) (j : ℕ) => ones (2 ^ j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have b : Num Δ (fun z => 2 ^ z.2) := Word.input Δ none
  apply Word.iterate (v := v) (Word.const _ _) hm _ hW
  · intro a j hj
    rw [show v a j = ones _ from rfl,ones_length]
    exact (Nat.pow_le_pow_right (by decide) hj).trans (hw a)
  · exact (b.mul (Num.const _ 2)).congr (fun z => (pow_succ 2 z.2).symm)

variable {Y : ∀ a, Finset (Fin (m a))} {i : ∀ a, Fin (m a)}

theorem bitPlace (hm : Num Γ m) (h : Num Γ (fun a => 2 ^ m a))
    (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => 2^(m a - 1 - (i a).val)) :=
  twoPow ((hm.sub (Num.const _ 1)).sub hi) h
    (fun _ => Nat.pow_le_pow_right (by decide) (by omega))

theorem memberWord (hm : Num Γ m) (h : Num Γ (fun a => 2 ^ m a))
    (hY : Num Γ (fun a => (address (Y a)).val))
    (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => [decide (i a ∈ Y a)]) := by
  let div := fun a => (address (Y a)).val / 2^(m a - 1 - (i a).val)
  have hd : Num Γ div := Atom.Prime.divide hY (bitPlace hm h (i := i) hi)
  have q : Num Γ (fun a => div a % 2) :=
    (hd.sub ((Num.const _ 2).mul (Atom.Prime.divide hd (Num.const _ 2)))).congr
      (fun _ => Nat.mod_eq_sub_mul_div.symm)
  apply (Word.iteEq q (Num.const _ 1) (Word.bit _ true) (Word.bit _ false)).congr
  intro a
  rw [← member, Nat.testBit_eq_decide_div_mod_eq]
  change (if div a % 2 = 1 then [true] else [false]) = [decide (div a % 2 = 1)]
  split
  · rw [decide_eq_true ‹_›]
  · rw [decide_eq_false ‹_›]

theorem eraseNum (hm : Num Γ m) (h : Num Γ (fun a => 2 ^ m a))
    (hY : Num Γ (fun a => (address (Y a)).val))
    (hi : Num Γ (fun a => (i a).val)) (hy : ∀ a, i a ∈ Y a) :
    Num Γ (fun a => (address (Y a \ {i a})).val) :=
  (hY.sub (bitPlace hm h (i := i) hi)).congr fun a => (previous (hy a)).symm

end GI.RAM.First.Quartic.Terminal
