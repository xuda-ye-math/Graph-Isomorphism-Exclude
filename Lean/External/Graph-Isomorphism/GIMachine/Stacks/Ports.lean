module

public import GIMachine.Stacks.Program

@[expose] public section

/-!
# Choosing input, output and scratch registers

The two interface registers lie below all the private registers.
Unused registers in this interval can store data of the caller.
-/

noncomputable section

namespace GI.RAM.Stacks

open Turing

structure Ports where
  input : ℕ
  output : ℕ
  first : ℕ
  apart : input ≠ output
  reserve : input < first
  reserveOut : output < first

namespace Ports

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (P : Ports) (M : FinTM2)

def number (k : M.K) : ℕ :=
  if k = M.k₀ then P.input else if k = M.k₁ then P.output
  else P.first + 1 + (Fintype.equivFin M.K k).val

theorem fresh (k : M.K) : P.number M k ≠ P.first := by
  have := P.reserve
  have := P.reserveOut
  unfold number
  split
  · omega
  split <;> omega

theorem distinct : Function.Injective (P.number M) := by
  intro x y h
  have h₁ := P.reserve
  have h₂ := P.reserveOut
  have h₃ := P.apart
  unfold number at h
  split_ifs at h
  all_goals try omega
  all_goals try exact Eq.trans (by assumption) (Eq.symm (by assumption))
  exact (Fintype.equivFin M.K).injective (Fin.ext (Nat.add_left_cancel h))

variable (B : ∀ k, Book (M.Γ k))

def layout : Layout M.Γ M.Λ M.σ where
  addr := ⟨P.number M,P.distinct M⟩
  pc := P.first
  apart := P.fresh M
  alphabet := B
  ctrl := Book.ofFinite (M.Λ × M.σ)

theorem in_reg : (P.layout M B).addr M.k₀ = P.input := by
  change P.number M _ = _
  rw [number,ite_eq_left rfl]

theorem out_reg (h : M.k₀ ≠ M.k₁) : (P.layout M B).addr M.k₁ = P.output := by
  change P.number M _ = _
  rw [number,ite_eq_right h.symm,ite_eq_left rfl]

def ready (s : State) : Prop :=
  s.reg P.input = [] ∧ s.reg P.output = [] ∧ ∀ i, P.first ≤ i → s.reg i = []

theorem clean {s : State} (h : P.ready s) : (P.layout M B).clean s := by
  refine ⟨h.2.2 P.first le_rfl,?_⟩
  intro k
  change s.reg (P.number M k) = []
  rw [number]
  split
  · exact h.1
  split
  · exact h.2.1
  · apply h.2.2
    omega

theorem run {s : State} (h : P.ready s) (he : M.k₀ ≠ M.k₁)
    {x : List (M.Γ M.k₀)} {y : List (M.Γ M.k₁)}
    {n : ℕ} (r : TM2OutputsInTime M x (some y) n) :
    RunsTo ((P.layout M B).code M)
      (s.set P.input ((B M.k₀).pack x)) (s.set P.output ((B M.k₁).pack y))
      ((P.layout M B).overhead M * (n+1)) := by
  have ht := (P.layout M B).run M s (P.clean M B h) r
  rw [Layout.port,Layout.port,in_reg,out_reg _ _ _ he] at ht
  exact ht

end Ports

end GI.RAM.Stacks
