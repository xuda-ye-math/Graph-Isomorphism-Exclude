module

public import Isomorphism.LogSquared.DualRAM.Eliminate
public import Isomorphism.LogSquared.DualRAM.Least
public import GIMachine.First.Quartic.LabelScheme.Roster
public import Isomorphism.LogSquared.CoordinateRAM.Binomial

@[expose] public section

/-! # Testing success and comparing prices entirely in binary -/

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

open Cut

namespace Given

variable {α : Type} {Γ : Context α} {z : α → SlotInput}
    (h : Given Γ z) (s : ∀ i, Fin ((z i).j + 1))
    (hs : Num Γ (fun i => (s i).val))
include h hs

open GI.RAM.First.Quartic.LabelScheme

theorem solution : Word Γ (fun i => Elimination.result (z i).c.tests
    ((z i).witness (s i))) :=
  GI.RAM.Quartic.Nonunit.witness (fun i => (z i).c) (fun i => (z i).rows (s i))
    h.display.width (h.eliminated s hs)

theorem success : Num Γ (fun i => bit ((z i).good (s i))) := by
  have eq := bit_eq_num hs h.letters
  have le : Num Γ (fun i => bit ((s i).val + 5 ≤ (z i).j)) :=
    (bit_isZero ((hs.add (Num.const Γ 5)).sub h.letters)).congr
      fun _ => congrArg bit (propext Nat.sub_eq_zero_iff_le)
  have size : Num Γ (fun i => bit ((s i).val = (z i).j ∨ (s i).val + 5 ≤ (z i).j)) := by
    apply (bit_not (bit_and (bit_not eq) (bit_not le))).congr
    intro i
    exact congrArg bit (propext (by tauto))
  have fail : Num Γ (fun i => bit ((z i).witness (s i) = none)) := by
    apply Word.congr ((h.solution s hs).iteTop (Num.const Γ 0).ones (Num.const Γ 1).ones)
    intro i
    dsimp only
    cases (z i).witness (s i) with
    | none => rw [bit_true rfl]; rfl
    | some x => rw [bit_false (Option.some_ne_none _)]; rfl
  exact bit_and size (bit_not fail)

theorem price :
    Word Γ (fun i => Binary.code (SlotInput.price (s i))) :=
  Binary.shift hs (GI.LogSquared.Wide.Wire.CoordinatePlay.binomial h.letters hs
    (fun i => Nat.le_of_lt_succ (s i).isLt))

end Given

end GI.LogSquared.ShortDual
end
