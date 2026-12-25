module

public import GIMachine.First.Quartic.LabelStack.Control

@[expose] public section

/-!
# Charging the interpreter by its local transitions

An instruction is allowed to make several oracle requests. The trace
records all occurrences in execution order. Costs depend on the number
of executed instructions and on the largest individual word, with no
factor measuring the contents of the older stack.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Affine.Control Sweep Listed

abbrev Step (Q : Type) := Bits → Jump → List Q → Prop

variable {Q : Type} {E : Step Q} {u : ℕ}

/-- The last index is an upper bound on the number of local transitions. -/
inductive Trace (E : Step Q) (u : ℕ) : Bits → Bits → List Q → ℕ → Prop where
  | done {x z l} (hx : x.length ≤ u) (step : E x (.done z) l) :
      Trace E u x z l 1
  | tail {x y z l r n} (hx : x.length ≤ u) (step : E x (.tail y) l)
      (child : Trace E u y z r n) : Trace E u x z (l ++ r) (1 + n)
  | call {x k y w z l q r n m} (hx : x.length ≤ u) (hk : (save k).length ≤ u)
      (step : E x (.call k y) l) (child : Trace E u y w q n)
      (rest : Trace E u (Labels.pair k w) z r m) :
      Trace E u x z (l ++ q ++ r) (1 + n + m)
  | raise {x z l n m} (h : Trace E u x z l n) (le : n ≤ m) : Trace E u x z l m

variable {x z : Bits} {l : List Q} {n : ℕ}

theorem Trace.mono (h : Trace E u x z l n) {v m : ℕ} (hu : u ≤ v) (hn : n ≤ m) :
    Trace E v x z l m := by
  refine Trace.raise ?_ hn
  clear hn
  induction h with
  | done hx step => exact .done (hx.trans hu) step
  | tail hx step _ ih => exact .tail (hx.trans hu) step ih
  | call hx hk step _ _ ih ir => exact .call (hx.trans hu) (hk.trans hu) step ih ir
  | raise _ le ih => exact .raise ih le

theorem Trace.include {F : Step Q} (h : Trace E u x z l n)
    (hEF : ∀ x a l, E x a l → F x a l) : Trace F u x z l n := by
  induction h with
  | done hx step => exact .done hx (hEF _ _ _ step)
  | tail hx step _ ih => exact .tail hx (hEF _ _ _ step) ih
  | call hx hk step _ _ ih ir => exact .call hx hk (hEF _ _ _ step) ih ir
  | raise _ le ih => exact .raise ih le

def unitCost (fee u : ℕ) := fee + 59 * u + 53

variable {P : Q → State → State → Prop} {deg : ℕ} {p : Block}
    {s : State} {fee : ℕ} (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (run : ∀ x a l, E x a l → x.length ≤ u → ∀ xs,
      LocalRun P p ((bank deg s xs).set 0 x) ((bank deg s xs).set 0 a.word) l fee)

include h₁ h₂ run in
theorem Trace.segment (h : Trace E u x z l n) (xs : Bits) :
    Moves deg (control deg p) P ((bank deg s xs).set 0 (lower x))
      ((bank deg s xs).set 0 (back z)) l (unitCost fee u * n) := by
  induction h generalizing xs with
  | done hx step =>
    exact fun r => Segment.mono (LabelStack.done (deg := deg) (run _ _ _ step hx xs))
      (by rw [Nat.mul_one,unitCost]; omega) r
  | tail hx step _ ih =>
    exact fun r => Segment.mono
      (Segment.append (LabelStack.tail (deg := deg) (run _ _ _ step hx xs)) (ih xs))
      (by rw [Nat.mul_add,Nat.mul_one]; unfold unitCost; omega) r
  | @call x k y w z l q r n m hx hk step _ _ ih ir =>
    have second : Moves deg (control deg p) P
        ((bank deg s (Driver.frame (save k) ++ xs)).set 0 (lower y))
        ((bank deg s xs).set 0 (save k ++ w)) q
        (unitCost fee u * n + (21 + 26 * (save k).length)) :=
      fun next => Affine.Control.child h₁ h₂ (ih _) next
    rw [restored] at second
    intro _ _ _ rr
    exact Segment.mono (m := unitCost fee u * (1+n+m)) (Segment.append
      (Segment.append (LabelStack.call h₁ h₂ (run _ _ _ step hx xs)) second) (ir xs))
      (by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; unfold unitCost; omega) rr
  | raise _ le ih =>
    exact fun r => Segment.mono (ih xs) (Nat.mul_le_mul_left _ le) r

include h₁ h₂ run in
theorem Trace.execute (h : Trace E u x z l n) (hs : s.reg (stack deg) = []) :
    LocalRun P (compile deg p) (s.set 0 x) (s.set 0 z) l (unitCost fee u * n + 20) := by
  have t : Moves deg (control deg p) P ((bank deg s []).set 0 (lower x))
      ((bank deg s []).set 0 (back z)) l (unitCost fee u * n) :=
    fun r => h.segment h₁ h₂ run [] r
  rw [bank,State.set_eq _ hs] at t
  exact (LocalRun.after (front_run s x) (finish hs t)).mono (by omega)

end GI.RAM.First.Quartic.LabelStack
