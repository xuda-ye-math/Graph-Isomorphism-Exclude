module

public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.Graph.Rooted.Formula.Field
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Binary natural numbers on the word RAM

A register stores the canonical binary expansion with the least
significant bit first. Zero is the empty register. Reading past the
most significant bit returns zero. Only indices and widths use unary
arithmetic in the bit access routine.
-/

namespace GI.RAM.Quartic.Binary

open Formula

def code (x : ℕ) : Bits := x.bits

theorem length (x : ℕ) : (code x).length = x.size := Nat.size_eq_bits_len x

theorem empty (x : ℕ) : code x = [] ↔ x = 0 := by
  rw [← List.length_eq_zero_iff,length,Nat.size_eq_zero]

theorem size_le (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_mul (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le,Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem suffix (x i : ℕ) : (code x).drop i = code (x / 2^i) := by
  induction i with
  | zero => rw [List.drop_zero,Nat.pow_zero,Nat.div_one]
  | succ i ih =>
    rw [← List.drop_drop (i := 1) (j := i),ih,List.drop_one,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    exact (Nat.div2_bits_eq_tail _).symm

theorem head (x i : ℕ) : ((code x).drop i).headD false = x.testBit i := by
  rw [suffix]
  have e : x.testBit i = (x / 2^i).bodd := by
    simpa only [Nat.zero_add,Nat.bodd] using Nat.testBit_add x 0 i
  rw [e,Nat.bodd_eq_bits_head]
  unfold code
  cases (x / 2^i).bits <;> rfl

theorem injective : Function.Injective code := by
  intro x y h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← head,← head,h]

variable {α : Type} {Γ : Context α} {x i : α → ℕ}

theorem width (h : Word Γ (fun a => code (x a))) : Num Γ (fun a => (x a).size) :=
  h.length.congr fun a => length (x a)

theorem digit (h : Word Γ (fun a => code (x a))) (hi : Num Γ i) :
    Num Γ (fun a => x a / 2^(i a) % 2) := by
  apply (((h.drop hi).iteTop (Word.bit Γ true) (Word.const Γ [])).length).congr
  intro a
  rw [head,← Nat.toNat_testBit]
  cases (x a).testBit (i a) <;> rfl

theorem zeros (hi : Num Γ i) : Word Γ (fun a => List.replicate (i a) false) := by
  let v := fun (_ : α) (j : ℕ) => List.replicate j false
  refine Word.iterate (v := v) (Word.const _ []) hi ?_ hi ?_
  · apply ((Word.bit _ false).append (Word.input _ none)).congr
    exact fun _ => (List.replicate_succ ..).symm
  · intro a j hj
    exact (List.length_replicate ..).le.trans hj

end GI.RAM.Quartic.Binary
