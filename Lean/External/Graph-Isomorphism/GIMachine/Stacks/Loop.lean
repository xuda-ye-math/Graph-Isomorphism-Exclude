module

public import GIMachine.Stacks.Step

@[expose] public section

/-!
# Simulating a terminating run on the bit machine

Each active step executes one test and one fixed instruction tree.
The empty program-counter register performs one last test. The
simulation is linear in the number of TM2 steps, with constants
depending only on the compiled program and layout.
-/

noncomputable section

namespace GI.RAM.Stacks

open Turing

variable {K Λ σ : Type} {Γ : K → Type}

namespace Layout

variable (A : Layout Γ Λ σ) (s : State)

variable [DecidableEq K]

variable (m : Λ → TM2.Stmt Γ Λ σ)

def simulate : Program := .loop (.nonempty A.pc) (A.tick m)

def rate : ℕ := 1 + nodes (A.tick m)

omit [DecidableEq K] in
theorem active (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    Test.eval (A.state s ⟨some l,v,S⟩) (.nonempty A.pc) = true := by
  have h := A.ctrl.letter_ne (l,v) []
  rw [List.append_nil] at h
  simp only [Test.eval,A.at_pc,label,List.isEmpty_eq_false_iff.mpr h,Bool.not_false]

omit [DecidableEq K] in
theorem stopped (v : σ) (S : ∀ k, List (Γ k)) :
    Test.eval (A.state s ⟨none,v,S⟩) (.nonempty A.pc) = false := by
  rw [Test.eval,A.at_pc]
  rfl

theorem simulate_run (free : s.reg A.pc = []) (n : ℕ)
    {x y : TM2.Cfg Γ Λ σ} (hy : y.l = none)
    (h : (flip bind (TM2.step m))^[n] (some x) = some y) :
    RunsTo (A.simulate m) (A.state s x) (A.state s y) (A.rate m * n + 1) := by
  induction n generalizing x with
  | zero =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    obtain ⟨_,v,S⟩ := x
    simp only at hy
    subst_vars
    rw [Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (A.stopped s v S)).within
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l,v,S⟩ := x
    cases l with
    | none =>
      have hn : (flip bind (TM2.step m))^[n] (none : Option (TM2.Cfg Γ Λ σ)) = none :=
        Function.iterate_fixed (f := flip bind (TM2.step m)) rfl n
      have ha : none = some y := hn.symm.trans h
      cases ha
    | some l =>
      have ht := ih (x := TM2.stepAux (m l) v S) h
      have hb := A.tick_run s free m l v S
      have hu := RunsTo.loop_step (A.active s l v S) hb ht
      rw [Nat.mul_succ]
      unfold rate
      exact hu.mono (by unfold rate; omega)

end Layout

end GI.RAM.Stacks
