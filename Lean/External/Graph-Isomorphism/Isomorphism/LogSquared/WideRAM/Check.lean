module

public import Isomorphism.LogSquared.WideRAM.Endpoint

@[expose] public section

/-! # Test both inequalities even when the top action is nontrivial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace FrameScan
open GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
variable {y : α → Job} (hy : Job.Reads Γ y)

theorem atMost {a b : α → ℕ} (i : Num Γ a) (j : Num Γ b) :
    Num Γ (fun z => bit (a z ≤ b z)) := by
  apply (j.iteLt i (Num.const Γ 0) (Num.const Γ 1)).congr
  intro z
  split
  · exact (bit_false (Nat.not_le_of_gt ‹_›)).symm
  · exact (bit_true (Nat.le_of_not_gt ‹_›)).symm

include hy
theorem test (c : Rules) : Num Γ (fun i => bit (Stair.Fits (y i).F (y i).hd c)) := by
  have n := hy.degree.add (Num.const Γ 2)
  have l := Cap.log_num hy.scan.measure
  have z := Num.const Γ 1
  have a := (Cap.fixed_power n c.ambient.param).mul (Cap.fixed_power (l.add z) c.ambient.size)
  have b := ((hy.quotient.add hy.mean).add z).mul a
  have q := upper hy
  have second := atMost q (Cap.fixed_power (n.add l) c.index)
  refine bit_and (atMost q b) ?_
  apply (bit_not (bit_and (bit_isZero hy.quotient) (bit_not second))).congr
  intro i
  exact congrArg bit (propext (by tauto))
end FrameScan

end GI.LogSquared.Wide.Wire
end
