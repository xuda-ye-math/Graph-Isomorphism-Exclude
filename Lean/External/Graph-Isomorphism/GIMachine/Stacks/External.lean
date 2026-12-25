module

public import GIMachine.Stacks.Ports

@[expose] public section

/-!
# A single bit program for all successful runs of a stack machine

The displayed bound includes both encoded words. The machine does not
take a step limit as input. A separate stack alphabet is allowed at
each address, including the return stack of a recursive program.
-/

noncomputable section

namespace GI.RAM.Stacks

open Turing

variable (M : FinTM2) (B : ∀ k, Book (M.Γ k))

def external : Ports := ⟨0,1,2,by decide,by decide,by decide⟩

theorem external_ready : external.ready (State.initial []) := by
  simp [external,Ports.ready,State.initial]

theorem initial_word (w : Bits) : (State.initial []).set 0 w = State.initial w := by
  simp [State.initial,State.set]

def program := (external.layout M B).code M

def factor := (external.layout M B).overhead M + (B M.k₀).width + (B M.k₁).width

theorem execution (he : M.k₀ ≠ M.k₁)
    {x : List (M.Γ M.k₀)} {y : List (M.Γ M.k₁)}
    {n : ℕ} (r : TM2OutputsInTime M x (some y) n) :
    RunsIn (program M B) ((B M.k₀).pack x) ((B M.k₁).pack y)
      (((B M.k₀).pack x).length + (external.layout M B).overhead M * (n+1) +
        ((B M.k₁).pack y).length) := by
  have h := external.run M B external_ready he r
  change RunsTo (program M B) ((State.initial []).set 0 _)
    ((State.initial []).set 1 _) _ at h
  rw [initial_word] at h
  exact h.application (State.set_here _ _ _) le_rfl

theorem linear (he : M.k₀ ≠ M.k₁)
    {x : List (M.Γ M.k₀)} {y : List (M.Γ M.k₁)}
    {n : ℕ} (r : TM2OutputsInTime M x (some y) n) :
    RunsIn (program M B) ((B M.k₀).pack x) ((B M.k₁).pack y)
      (factor M B * (n+1+x.length+y.length)) := by
  apply (execution M B he r).mono
  have hx := ((B M.k₀).limit x).trans (Nat.mul_le_mul_left _
    (show x.length ≤ n+1+x.length+y.length by omega))
  have hy := ((B M.k₁).limit y).trans (Nat.mul_le_mul_left _
    (show y.length ≤ n+1+x.length+y.length by omega))
  have hz := Nat.mul_le_mul_left ((external.layout M B).overhead M)
    (show n+1 ≤ n+1+x.length+y.length by omega)
  rw [factor,Nat.add_mul,Nat.add_mul]
  omega

end GI.RAM.Stacks
