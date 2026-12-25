module

public import Isomorphism.LogSquared.DualRAM.Input

@[expose] public section

/-! # Uniform construction of the cheapest short alternating dual line -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

open GI.FiniteAlgebra.Transport
open Cut

namespace SlotInput

variable (z : SlotInput) (s : Fin (z.j+1))

def reply (φ : Dual z.F z.V) :=
  Codec.nat.put s.val ++ Elimination.row z.c.tests φ

def Correct (φ : Dual z.F z.V) : Prop :=
  (s.val = z.j ∨ s.val + 5 ≤ z.j) ∧ φ ≠ 0 ∧ Line z.ρ (unused (B s)) φ ∧
    2 ^ s.val * z.j.choose s.val ≤ z.dim ^ 32 ∧
    s.val ≤ Nat.log 2 (z.dim ^ 32) ∧
    ∀ D : Finset (Fin z.j), (D.card = z.j ∨ D.card + 5 ≤ z.j) →
      ∀ ψ : Dual z.F z.V, ψ ≠ 0 → Line z.ρ (unused D) ψ →
        2 ^ s.val * z.j.choose s.val ≤ 2 ^ D.card * z.j.choose D.card

def answer :=
  Codec.nat.put z.chosen.val ++
    (Elimination.result z.c.tests (z.witness z.chosen)).drop 1

theorem answer_spec : ∃ φ, z.Correct z.chosen φ ∧ z.answer = z.reply z.chosen φ := by
  obtain ⟨φ,e,nz,line⟩ := z.returned z.chosen z.optimal.1
  have positive := Nat.choose_pos (Nat.le_of_lt_succ z.chosen.isLt)
  have u : 2^z.chosen.val ≤ z.dim^32 :=
    (Nat.le_mul_of_pos_right _ positive).trans z.small
  exact ⟨φ,⟨z.optimal.1.1,nz,line,z.small,Nat.le_log_of_pow_le (by decide) u,
    z.minimum⟩,by rw [answer,e]; rfl⟩

theorem cost : CoreRAM.Polynomial request answer := by
  apply CoreRAM.polynomial
  intro α Γ e w
  have h := read e w
  exact h.choose.put.append ((h.solution (fun i => (e i).chosen) h.choose).drop (Num.const Γ 1))

end SlotInput

/-- One program constructs a shortest-price alternating dual line from
the given permutation generators and their dual lifts. No precomputed
equations, group tables or successful widths are part of the input. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ z : SlotInput,
      z.request.length ≤ z.measure^14 ∧
      ∃ (s : Fin (z.j+1)) (φ : Dual z.F z.V), z.Correct s φ ∧
        RunsIn p z.request (z.reply s φ) ((z.request.length+2)^b) := by
  obtain ⟨p,b,go⟩ := SlotInput.cost
  refine ⟨p,b,fun z => ?_⟩
  obtain ⟨φ,h,e⟩ := z.answer_spec
  exact ⟨z.short,z.chosen,φ,h,by rw [← e]; exact go z⟩

end GI.LogSquared.ShortDual
end
