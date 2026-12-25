module

public import GIMachine.Quartic.Binary.Basic
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Comparison by a one-bit scan

Scan from the least significant end. The previous comparison survives
when the next two digits agree. Otherwise the larger high digit settles
the comparison. The invariant is the order of the two low remainders.
-/

noncomputable section

namespace GI.RAM.Quartic.Binary

open Formula First.Image

theorem low_succ (x i : ℕ) :
    x % 2^(i+1) = x % 2^i + 2^i * (x / 2^i % 2) := by
  have h := Nat.mod_add_div (x % (2^i * 2)) (2^i)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  rw [Nat.pow_succ,h]

def state (x y i : ℕ) := bit (x % 2^i ≤ y % 2^i)

theorem state_step (x y i : ℕ) :
    state x y (i+1) = if x / 2^i % 2 = y / 2^i % 2 then state x y i else y / 2^i % 2 := by
  unfold state
  rw [low_succ,low_succ]
  split
  · rename_i e
    rw [e,Nat.add_le_add_iff_right]
  · have hx := Nat.mod_lt x (Nat.two_pow_pos i)
    have hy := Nat.mod_lt y (Nat.two_pow_pos i)
    have bx := Nat.mod_two_eq_zero_or_one (x / 2^i)
    have by' := Nat.mod_two_eq_zero_or_one (y / 2^i)
    rcases bx with ex | ex <;> rcases by' with ey | ey <;> try omega
    · rw [ex,ey,Nat.mul_zero,Nat.mul_one]
      exact bit_true (by omega)
    · rw [ex,ey,Nat.mul_one,Nat.mul_zero]
      exact bit_false (by omega)

variable {α : Type} {Γ : Context α} {x y : α → ℕ}

theorem le (hx : Word Γ (fun a => code (x a))) (hy : Word Γ (fun a => code (y a))) :
    Num Γ (fun a => bit (x a ≤ y a)) := by
  let n := fun a => (x a).size + (y a).size
  have hn : Num Γ n := (width hx).add (width hy)
  let v := fun a i => ones (state (x a) (y a) i)
  have h : Word Γ (fun a => v a (n a)) := by
    refine Word.iterateFin (v := v) ?_ hn ?_ (Num.const Γ 1) ?_
    · apply (Num.const Γ 1).ones.congr
      intro a
      simp [v,state,bit,Nat.mod_one]
    · let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
      have b : Num Δ (fun z => state (x z.1) (y z.1) z.2.val) := Word.input Δ none
      have i := Num.finIndex Γ n
      have l := digit (hx.liftFin n) i
      have r := digit (hy.liftFin n) i
      have l' := l.pull (Δ := Δ) id some (fun _ _ => rfl)
      have r' := r.pull (Δ := Δ) id some (fun _ _ => rfl)
      exact (l'.iteEq r' b r').congr (fun z => (state_step _ _ _).symm)
    · intro a i _
      unfold v state
      rw [ones_length]
      unfold bit
      split <;> decide
  apply Num.congr h
  intro a
  have lx : x a < 2 ^ n a := Nat.size_le.mp (Nat.le_add_right _ _)
  have ly : y a < 2 ^ n a := Nat.size_le.mp (Nat.le_add_left _ _)
  rw [state,Nat.mod_eq_of_lt lx,Nat.mod_eq_of_lt ly]

end GI.RAM.Quartic.Binary
