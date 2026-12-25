module

public import Isomorphism.LogSquared.FrameRAM.FrameBudget

@[expose] public section

/-! # Compute the eighth-root threshold and reuse one exponential allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions

variable {p ℓ C r : ℕ} [Fact p.Prime]

theorem below_eighth (r i : ℕ) : i^8 < r ↔ i < Passive.eighth r := by
  constructor
  · intro h
    by_contra! bad
    exact h.not_ge ((eighth_spec r).trans (Nat.pow_le_pow_left bad 8))
  intro h
  exact lt_of_not_ge (Nat.find_min (eighth_exists r) h)

theorem eighth_count (r : ℕ) :
    (∑ i ∈ Finset.range r, if i^8 < r then 1 else 0) = Passive.eighth r := by
  rw [← Finset.sum_filter]
  have bound : Passive.eighth r ≤ r := Nat.find_min' (eighth_exists r) (Nat.le_self_pow (by decide) _)
  have h : {i ∈ Finset.range r | i^8 < r} = Finset.range (Passive.eighth r) := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,below_eighth]
    omega
  rw [h]
  simp

theorem readEighth {s : α → ℕ} (h : Num Γ s) :
    Num Γ (fun i => Passive.eighth (s i)) :=
  (Num.sum' h ((Cap.fixed_power (Num.index Γ) 8).iteLt h.lift
    (Num.const _ 1) (Num.const _ 0))).congr (fun _ => eighth_count _)

theorem Scale.of_rate {a : α → Node} {d b : α → ℕ} (k : ℕ)
    (u : Num Γ (fun i => (a i).z.t))
    (lease : Num Γ b) (bound : ∀ i, 2^d i ≤ b i)
    (fit : ∀ i, scanBits (a i).z ≤ k*d i) : Scale Γ a := by
  refine Or.inr ⟨u,_,Cap.fixed_power lease k,?_⟩
  intro i
  apply (Nat.pow_le_pow_right (by decide) (fit i)).trans
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (bound i) k

end Node

end GI.LogSquared.FrameRAM
end
