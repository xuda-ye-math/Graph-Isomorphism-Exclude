module

public import GIMachine.Stacks.Alphabet
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# Assigning finite stack alphabets to distinct bit registers

One extra register holds both the current label and the finite local
state. Its empty word means halt. All memory and unused registers are
copied from a single surrounding frame.
-/

noncomputable section

namespace GI.RAM.Stacks

open Turing

structure Layout {K : Type} (Γ : K → Type) (Λ σ : Type) where
  addr : K ↪ ℕ
  pc : ℕ
  apart : ∀ k, addr k ≠ pc
  alphabet : ∀ k, Book (Γ k)
  ctrl : Book (Λ × σ)

variable {K Λ σ : Type} {Γ : K → Type}

namespace Layout

variable (A : Layout Γ Λ σ) (s : State)

def bare (S : ∀ k, List (Γ k)) : State :=
  ⟨Function.extend A.addr (fun k => (A.alphabet k).pack (S k)) s.reg,s.mem⟩

theorem stack (S : ∀ k, List (Γ k)) (k : K) :
    (A.bare s S).reg (A.addr k) = (A.alphabet k).pack (S k) :=
  A.addr.injective.extend_apply (fun j => (A.alphabet j).pack (S j)) s.reg k

theorem outside (S : ∀ k, List (Γ k)) {i : ℕ} (hi : ∀ k, A.addr k ≠ i) :
    (A.bare s S).reg i = s.reg i :=
  Function.extend_apply' (fun j => (A.alphabet j).pack (S j)) s.reg i (not_exists.mpr hi)

theorem frame {S : ∀ k, List (Γ k)} (h : ∀ k, s.reg (A.addr k) = (A.alphabet k).pack (S k)) :
    A.bare s S = s := by
  suffices e : (A.bare s S).reg = s.reg from congrArg (fun r => State.mk r s.mem) e
  funext i
  by_cases he : ∃ k, A.addr k = i
  · obtain ⟨k,rfl⟩ := he
    rw [A.stack,h]
  · exact A.outside s _ (not_exists.mp he)

theorem update [DecidableEq K] (S : ∀ k, List (Γ k)) (k : K) (w : List (Γ k)) :
    (A.bare s S).set (A.addr k) ((A.alphabet k).pack w) =
      A.bare s (Function.update S k w) := by
  suffices e : ((A.bare s S).set (A.addr k) ((A.alphabet k).pack w)).reg =
      (A.bare s (Function.update S k w)).reg from congrArg (fun r => State.mk r s.mem) e
  funext i
  by_cases he : ∃ j, A.addr j = i
  · obtain ⟨j,rfl⟩ := he
    rw [A.stack]
    by_cases hj : j = k
    · subst j
      rw [Function.update_self,State.set_here]
    · rw [Function.update_of_ne hj,State.set_other _ (A.addr.injective.ne hj),A.stack]
  · have hi := not_exists.mp he
    rw [State.set_other _ (Ne.symm (hi k)),A.outside s _ hi,A.outside s _ hi]

def label : Option Λ → σ → Bits
  | none, _ => []
  | some l, v => A.ctrl.letter (l,v)

def state (c : TM2.Cfg Γ Λ σ) : State :=
  (A.bare s c.stk).set A.pc (A.label c.l c.var)

theorem at_pc (c : TM2.Cfg Γ Λ σ) : (A.state s c).reg A.pc = A.label c.l c.var :=
  State.set_here _ _ _

theorem at_stack (c : TM2.Cfg Γ Λ σ) (k : K) :
    (A.state s c).reg (A.addr k) = (A.alphabet k).pack (c.stk k) := by
  rw [state,State.set_other _ (A.apart k),A.stack]

theorem halt {v : σ} {S : ∀ k, List (Γ k)} (h : s.reg A.pc = []) :
    A.state s ⟨none,v,S⟩ = A.bare s S :=
  State.set_eq _ ((A.outside s _ A.apart).trans h)

end Layout

end GI.RAM.Stacks
