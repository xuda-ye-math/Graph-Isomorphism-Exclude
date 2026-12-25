module

public import GIMachine.Quartic.Binary.Basic

@[expose] public section

/-!
# Increment and shifts on canonical bit strings

A carry changes the initial run of ones to zeros and writes a single
one before the untouched suffix. The same rule handles a word of all
ones. Doubling zero preserves its empty representation.
-/

namespace GI.RAM.Quartic.Binary

open Formula

def bump (w : Bits) : Bits :=
  List.replicate (w.length - (marker w).length) false ++ true :: (marker w).tail

theorem bump_cons (w : Bits) : bump (true :: w) = false :: bump w := by
  rw [bump,bump,marker,List.length_cons,Nat.succ_sub (marker_length _)]
  rfl

theorem bump_code (x : ℕ) : bump (code x) = code (x+1) := by
  unfold code
  induction x using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits,Nat.one_bits]; rfl
  | bit b x h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b with
    | false =>
      rw [bump,marker,Nat.sub_self]
      exact (Nat.bit1_bits _).symm
    | true =>
      rw [bump_cons,ih,show Nat.bit true x + 1 = 2 * (x+1) by simp [Nat.bit]; omega,
        Nat.bit0_bits _ (Nat.succ_ne_zero _)]

variable {α : Type} {Γ : Context α} {x k : α → ℕ}

theorem succ (hx : Word Γ (fun a => code (x a))) :
    Word Γ (fun a => code (x a + 1)) := by
  have tail := hx.marker
  have front := zeros (hx.length.sub tail.length)
  apply (front.append ((Word.bit Γ true).append (tail.drop (Num.const Γ 1)))).congr
  intro a
  rw [List.drop_one]
  exact bump_code _

theorem ofNum (hx : Num Γ x) : Word Γ (fun a => code (x a)) := by
  let v := fun (_ : α) (i : ℕ) => code i
  refine Word.iterate (v := v) (Word.const Γ (code 0)) hx ?_ hx ?_
  · let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
    exact succ (x := fun z : α × ℕ => z.2) (Word.input Δ none)
  · intro a i hi
    exact (length i).le.trans ((size_le i).trans hi)

theorem double (hx : Word Γ (fun a => code (x a))) :
    Word Γ (fun a => code (2 * x a)) := by
  apply (hx.iteEmpty (Word.const Γ []) ((Word.bit Γ false).append hx)).congr
  intro a
  simp only [empty]
  split
  · rename_i h
    rw [h,Nat.mul_zero]
    exact Nat.zero_bits.symm
  · exact (Nat.bit0_bits _ ‹_›).symm

theorem shift (hk : Num Γ k) (hx : Word Γ (fun a => code (x a))) :
    Word Γ (fun a => code (2 ^ k a * x a)) := by
  let v := fun a i => code (2 ^ i * x a)
  refine Word.iterate (v := v) (hx.congr fun a => by simp [v]) hk ?_
    (hk.add (width hx)) ?_
  · let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
    have prev : Word Δ (fun z => code (2 ^ z.2 * x z.1)) := Word.input Δ none
    exact (double prev).congr fun z => by unfold v; rw [Nat.pow_succ',Nat.mul_assoc]
  · intro a i hi
    unfold v
    rw [length,Nat.mul_comm,← Nat.shiftLeft_eq]
    by_cases h : x a = 0
    · simp [h]
    · rw [Nat.size_shiftLeft h]
      omega

theorem twoPow (hk : Num Γ k) : Word Γ (fun a => code (2 ^ k a)) :=
  (shift (x := fun _ => 1) hk (Word.const Γ (code 1))).congr fun _ => by rw [Nat.mul_one]

end GI.RAM.Quartic.Binary
