module

public import GIMachine.First.Affine.Upper.Stacks
public import GIMachine.First.Sweep.Bounded

@[expose] public section

/-!
# Running one solver on each pending record

The trace follows the forward enumeration order. The stack returned to
the conjunction solver contains answers in reverse enumeration order.
-/

namespace GI.RAM.First.Affine.Upper

open Sweep

variable (b : ℕ) (body : Block)

def stage := Block.seq (.basic (read b)) (.seq body (.basic (write b)))

def loop := Block.loop (test b) (stage b body)

def frames {I : Type} (f : I → Bits) (l : List I) :=
  l.flatMap fun i => Driver.frame (f i)

def sweepFee (fee N k : ℕ) := (fee + 33*N + 30)*k + 1

theorem loop_run {I Q : Type} {P : Q → State → State → Prop}
    (input output : I → Bits) (trace : I → List Q) (N fee : ℕ) (s : State)
    (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])
    (each : ∀ i xs ys, LocalRun P body
      ((queued b s xs ys).set 0 (input i)) ((queued b s xs ys).set 0 (output i))
      (trace i) fee)
    (bounds : ∀ i, (input i).length ≤ N ∧ (output i).length ≤ N) (l : List I) (init : Bits) :
    LocalRun P (loop b body) (queued b s (frames input l) init)
      (queued b s [] (frames output l.reverse ++ init)) (l.flatMap trace)
      (sweepFee fee N l.length) := by
  induction l generalizing init with
  | nil =>
    simp only [frames, List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil,
      sweepFee, Nat.mul_zero, Nat.zero_add]
    exact LocalRun.stop (done b s init)
  | cons i l ih =>
    have one := LocalRun.after (read_run b s h₀ h₁ (input i) (frames input l) init)
      ((each i _ _).before (write_run b s h₀ h₁ (output i) _ _))
    have tail := ih (Driver.frame (output i) ++ init)
    have both := LocalRun.step (more b s (input i) (frames input l) init) one tail
    simp only [frames, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, List.length_cons] at both ⊢
    obtain ⟨hi,ho⟩ := bounds i
    exact both.mono (by unfold sweepFee; rw [Nat.mul_succ]; omega)

end GI.RAM.First.Affine.Upper
