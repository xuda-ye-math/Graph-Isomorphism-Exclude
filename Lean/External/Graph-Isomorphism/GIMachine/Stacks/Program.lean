module

public import GIMachine.Stacks.Loop

@[expose] public section

/-!
# From finite stack machines to bit programs

The layout supplies a finite code for every stack alphabet. Mathlib's
`FinTM2` only requires this for the input alphabet. The theorem keeps
the remaining registers and all bit memory in an arbitrary frame.
-/

noncomputable section

namespace GI.RAM.Stacks

open Turing

variable (M : FinTM2)

namespace Layout

variable (A : Layout M.Γ M.Λ M.σ) (s : State)

variable {M}

def clean : Prop := s.reg A.pc = [] ∧ ∀ k, s.reg (A.addr k) = []

def port (k : M.K) (x : List (M.Γ k)) :=
  s.set (A.addr k) ((A.alphabet k).pack x)

theorem init_bare (h : A.clean s) (x : List (M.Γ M.k₀)) :
    A.bare s (initList M x).stk = A.port s M.k₀ x := by
  have he : (initList M x).stk = Function.update (fun _ => []) M.k₀ x := by
    funext k
    by_cases hk : k = M.k₀
    · subst k
      simp [initList]
    · simp [initList,hk]
  rw [he,← A.update,A.frame s (S := fun _ => []) h.2]
  rfl

theorem final_bare (h : A.clean s) (y : List (M.Γ M.k₁)) :
    A.bare s (haltList M y).stk = A.port s M.k₁ y := by
  have he : (haltList M y).stk = Function.update (fun _ => []) M.k₁ y := by
    funext k
    by_cases hk : k = M.k₁
    · subst k
      simp [haltList]
    · simp [haltList,hk]
  rw [he,← A.update,A.frame s (S := fun _ => []) h.2]
  rfl

variable (M) (A : Layout M.Γ M.Λ M.σ)

def start : Program := prepend A.pc (A.ctrl.letter (M.main,M.initialState))

def code : Program := .seq (A.start M) (A.simulate M.m)

def overhead := 2 + nodes (A.start M) + A.rate M.m

theorem start_run (h : A.clean s) (x : List (M.Γ M.k₀)) :
    Straight (A.start M) (A.port s M.k₀ x) (A.state s (initList M x)) := by
  have hh := prepend_run A.pc (A.ctrl.letter (M.main,M.initialState))
    (A.bare s (initList M x).stk)
  rw [A.outside s _ A.apart,h.1,List.append_nil] at hh
  rw [← A.init_bare s h]
  exact hh

theorem run (h : A.clean s) {x : List (M.Γ M.k₀)} {y : List (M.Γ M.k₁)}
    {n : ℕ} (r : TM2OutputsInTime M x (some y) n) :
    RunsTo (A.code M) (A.port s M.k₀ x) (A.port s M.k₁ y) (A.overhead M * (n+1)) := by
  have he := A.simulate_run s M.m h.1 r.steps (x := initList M x) (y := haltList M y) rfl
    r.evals_in_steps
  have hy : A.state s (haltList M y) = A.port s M.k₁ y := by
    exact (A.halt s (S := (haltList M y).stk) (v := M.initialState) h.1).trans (A.final_bare s h y)
  rw [hy] at he
  apply (RunsTo.seq (A.start_run M s h x) he).mono
  have ht := Nat.mul_le_mul_left (A.rate M.m) r.steps_le_m
  rw [overhead,Nat.mul_succ,Nat.add_mul]
  omega

end Layout

end GI.RAM.Stacks
