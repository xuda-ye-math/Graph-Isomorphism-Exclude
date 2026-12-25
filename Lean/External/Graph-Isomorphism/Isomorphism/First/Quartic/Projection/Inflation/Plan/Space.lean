module

public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Cursor
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Space of the generator stack

Every endpoint has at most the square of the degree many generators.
A row stores two endpoints and its tag. Its length is independent of
the order of the ambient group and of the factor listing threshold.
-/

namespace GI.RAM.QuarticProjection.Inflation.Plan.Cursor

open GI.Faithful GI.Faithful.Layer Formula First

def room (n : ℕ) := Atom.Probe.space n (n^2)

def budget (n : ℕ) := 2*room n+1 + (n^2+1)*(6*room n+7)

variable {d : ℕ} {J : TopBase d}

theorem endpoint (B : Slice J) : (slice B).length ≤ room J.degree := by
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact B.length

theorem row_space {cap : ℕ} (B U : Slice J) (m : Inflated.Mode cap B U) :
    (Driver.frame (row B U m)).length ≤ 6*room J.degree+7 := by
  rw [Driver.frame_length, row, List.length_append, tag_length, List.length_append,
    Driver.frame_length]
  have := endpoint B
  have := endpoint U
  omega

theorem push_space (cap : ℕ) (p : Cursor J) :
    (advance cap p).stack.length ≤ p.stack.length + (6*room J.degree+7) := by
  unfold advance
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · rw [push, List.length_append, Nat.add_comm]
    exact Nat.add_le_add_left (row_space _ _ _) _

theorem stack_space (J : TopBase d) (cap n : ℕ) :
    ((advance cap)^[n] (initial J)).stack.length ≤ n*(6*room J.degree+7) := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    exact (push_space _ _).trans (Nat.add_le_add_right ih _)

theorem wire_space (J : TopBase d) (cap n : ℕ) (hn : n ≤ J.degree^2+1) :
    ((advance cap)^[n] (initial J)).wire.length ≤ budget J.degree := by
  rw [wire, List.length_append, Driver.frame_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (endpoint _)) _)
    ((stack_space _ _ _).trans (Nat.mul_le_mul_right _ hn))

theorem budget_num {α : Type} {Γ : Context α} {n : α → ℕ} (hn : Num Γ n) :
    Num Γ (fun a => budget (n a)) := by
  have sq := Cap.fixed_power hn 2
  have r := Atom.Probe.space_num hn sq
  exact (((Num.const Γ 2).mul r).add (Num.const Γ 1)).add
    ((sq.add (Num.const Γ 1)).mul (((Num.const Γ 6).mul r).add (Num.const Γ 7)))

end GI.RAM.QuarticProjection.Inflation.Plan.Cursor
