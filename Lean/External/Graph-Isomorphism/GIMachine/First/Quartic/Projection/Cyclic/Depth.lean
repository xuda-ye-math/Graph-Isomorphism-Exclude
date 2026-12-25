module

public import GIMachine.First.Quartic.Projection.Listed.Wire

@[expose] public section

/-!
# Bounds on the control records of the equality stack

A new batch is created only below the current test depth. At most one
batch is pushed in any step. No properties of the leaf are used.
-/

namespace GI.RAM.QuarticProjection.Cyclic.Space

open Listed

variable (M : Model)

def depth : M.Task → ℕ
  | .test n _ _ => n
  | .scan b => b.depth
  | .value _ => 0

def bounded : M.Stack → Prop
  | [] => True
  | (_,b)::s => b.depth ≤ M.q ∧ bounded s

def Control (x : M.State) (i : ℕ) :=
  depth M x.1 ≤ M.q ∧ bounded M x.2 ∧ x.2.length ≤ i

variable (L : M.Leaf)

theorem start_depth (n : ℕ) (I : M.SetOfSlots) (p : M.Pair) :
    depth M (M.start L n I p) ≤ n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [Model.start]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    exact Nat.le_succ _

theorem move_control {x : M.State} {i : ℕ} (h : Control M x i) :
    Control M (M.move L x) (i+1) := by
  obtain ⟨t,s⟩ := x
  obtain ⟨hd,hs,hl⟩ := h
  cases t with
  | test n I p => exact ⟨(start_depth M L n I p).trans hd,hs,Nat.le_succ_of_le hl⟩
  | scan b =>
    obtain ⟨n,I,J,l,a⟩ := b
    cases l with
    | nil => exact ⟨Nat.zero_le _,hs,Nat.le_succ_of_le hl⟩
    | cons p ps => exact ⟨hd,⟨hd,hs⟩,Nat.succ_le_succ hl⟩
  | value z =>
    cases s with
    | nil => exact ⟨hd,hs,Nat.le_succ_of_le hl⟩
    | cons f s =>
      obtain ⟨k,b⟩ := f
      change b.depth ≤ M.q ∧ bounded M s at hs
      have ht : s.length ≤ i+1 := (Nat.le_succ _).trans (Nat.le_succ_of_le hl)
      cases k <;> cases z
      · exact ⟨hs.1,hs.2,ht⟩
      · exact ⟨hs.1,hs.2,ht⟩
      · exact ⟨hs.1,hs.2,ht⟩
      · exact ⟨hs.1,hs,Nat.le_succ_of_le hl⟩

theorem control (p : M.Pair) (i : ℕ) :
    Control M ((M.move L)^[i] (M.initial p)) i := by
  induction i with
  | zero => exact ⟨le_rfl,trivial,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact move_control M L ih

end GI.RAM.QuarticProjection.Cyclic.Space
