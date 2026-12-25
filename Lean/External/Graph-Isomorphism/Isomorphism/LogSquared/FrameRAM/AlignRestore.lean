module

public import Isomorphism.LogSquared.FrameRAM.AlignMatch
public import Isomorphism.LogSquared.FrameRAM.BarrierStep
public import Isomorphism.LogSquared.FrameRAM.SweepPack

@[expose] public section

/-! # Translate the complete family answer into the current batch filter -/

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

namespace Sheet
variable (b : Sheet)

abbrev marks := Batch.Focus.marksAt b.node.axes b.group.subtype b.B b.node.z.t
  GI.LogSquared.Positions.Test.familyCap

abbrev Hit.tests {b : Sheet} (w : b.Hit) :=
  w.success.tests b.lifts (b.node.inside b.B) b.marks

structure TestResult {b : Sheet} (w : b.Hit) where
  answer : Option (GeneratorCoset b.group)
  correct : answers answer = w.tests

variable {b} {w : b.Hit} (r : TestResult w)

abbrev TestResult.translated := Dispatch.Result.shift b.group.subtype w.success.tail r.answer

theorem TestResult.sound : answers r.translated =
    b.node.rowTarget b.B b.K b.lifts (.accept w.success) := by
  rw [TestResult.translated,Dispatch.Result.shift_exact,r.correct]
  rfl

theorem TestResult.necessary : b.node.solutions ⊆ answers r.translated :=
  (b.node.rowNecessary b.B b.K b.lifts (.accept w.success)).trans r.sound.ge

theorem TestResult.checked (main : CFSG) : b.node.Restricts b.B (answers r.translated) :=
  (b.node.rowRestricts b.B b.K b.lifts (.accept w.success) main
    (Passive.commutes _ _ _ b.node.detects _ _)).mono r.sound.le

def TestResult.filtered (main : CFSG) : b.node.Filtered b.B :=
  b.node.pack b.B r.translated r.necessary (r.checked main)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
