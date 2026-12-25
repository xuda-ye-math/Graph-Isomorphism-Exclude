module

public import Isomorphism.LogSquared.FrameRAM.SweepShift

@[expose] public section

/-! # A single batch on the current subgroup implements one screen -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.FiniteAlgebra.Dispatch
variable (v : Node) (B : Finset v.v.P.I)

structure Filtered where
  answer : v.Answer
  retains : v.solutions ⊆ answers answer
  checks : v.Restricts B (answers answer)
  size : v.sweepShort answer

variable (f : ∀ c : GeneratorCoset v.H, (v.current c).Filtered B)

def refineAt : v.Answer → v.Answer
  | none => none
  | some c => Result.shift (v.ambient c).subtype c.rep (f c).answer

def screen : v.Screen B where
  advance := v.refineAt B f
  narrows r := by
    cases r with
    | none => exact Set.Subset.rfl
    | some c =>
      erw [refineAt,Result.shift_exact]
      rintro _ ⟨g,_,rfl⟩
      exact (mul_mem_rightSet _ _ _).mpr g.property
  retains r h := by
    cases r with
    | none => exact h
    | some c =>
      erw [refineAt,Result.shift_exact]
      intro g hg
      let w : v.ambient c := ⟨g*c.rep⁻¹,h hg⟩
      have e : w.val*c.rep = g := inv_mul_cancel_right _ _
      exact ⟨w,(f c).retains ((v.current_iff c w).mpr (e.symm ▸ hg)),e⟩
  checks r := by
    cases r with
    | none => exact fun _ _ _ _ hx => False.elim hx
    | some c =>
      erw [refineAt,Result.shift_exact]
      exact v.shiftRestricts c B _ (f c).checks
  bound r := by
    cases r with
    | none => exact Nat.zero_le _
    | some c =>
      have t := (f c).size
      change (Solvable.generators (f c).answer).length ≤ v.degree*v.degree at t
      rw [refineAt]
      unfold sweepShort
      cases e : (f c).answer with
      | none => exact Nat.zero_le _
      | some d =>
        rw [e] at t
        change (d.generators.map (v.ambient c).subtype).length ≤ _
        erw [List.length_map]
        exact t

end Node

end GI.LogSquared.FrameRAM
end
