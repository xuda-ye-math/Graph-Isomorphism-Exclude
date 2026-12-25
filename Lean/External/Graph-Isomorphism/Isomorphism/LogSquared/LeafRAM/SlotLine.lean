module

public import Isomorphism.LogSquared.LeafRAM.SlotTranspose

@[expose] public section

/-! # From a selected survey row to its short dual line

The row number and the original root presentation are the only input.
The resulting covector is in the dual of the actual simple factor, with
coordinates in the same prime-field tower used for the root output.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Module GI.Vector.Coordinates.Alternating GI.LogSquared.Alphabet
open scoped Root

namespace AlternatingRow
variable (u : AlternatingRow)
open GI.RAM.First.Atom GI.LogSquared.QuotientChief

variable {z : α → AlternatingRow}

theorem Access.dualInput (h : Access Γ z) :
    Word Γ (fun i => (z i).dual.request) := by
  let b := fun i => ExtensionRows.tower (z i).root.basis (z i).axes.dualBasis
  have n := h.dim.mul h.base.size
  have rows := Nonunit.basis_rows b h.base.prime n
  have size := Nonunit.basis_width b n
  exact h.base.prime.put.append (h.size.put.append (size.put.append
    ((Fields.frame_word h.labels).append ((Fields.frame_word rows).append h.encodedList))))

theorem uniformCost : CoreRAM.Polynomial packet (fun x => x.dual.answer) := by
  apply CoreRAM.polynomial
  intro α Γ e w
  have r := (access (z := e) w).dualInput
  have h := ShortDual.SlotInput.read (fun i => (e i).dual) r
  exact h.choose.put.append ((h.solution (fun i => (e i).dual.chosen) h.choose).drop (Num.const Γ 1))

/-- The same program works at every degree and in every characteristic.
The selected length minimizes the combinatorial price over admissible
supports. The numerical bound uses the original slot width. -/
theorem uniform :
    ∃ (p : Program) (b : ℕ), ∀ u : AlternatingRow,
      ∃ (j : Fin (u.model.count+1)) (φ : Dual u.K u.X),
        u.dual.Correct j φ ∧
        2 ^ j.val * Nat.choose u.model.count j.val ≤ u.root.width u.a ^ 32 ∧
        RunsIn p u.packet (u.dual.reply j φ) ((u.packet.length+2)^b) := by
  obtain ⟨P,b,go⟩ := uniformCost
  refine ⟨P,b,fun u => ?_⟩
  obtain ⟨φ,h,eq⟩ := u.dual.answer_spec
  have price := h.2.2.2.1
  rw [u.dimension] at price
  exact ⟨u.dual.chosen,φ,h,price,by rw [← eq]; exact go u⟩

end AlternatingRow

end GI.LogSquared.Wide.Wire.LeafPlay
end
