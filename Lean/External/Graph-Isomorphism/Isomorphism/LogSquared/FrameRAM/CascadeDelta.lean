module

public import Isomorphism.LogSquared.FrameRAM.CascadeAt

@[expose] public section

/-! # Price of the optional affine child in each branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Sheet
open GI.RAM.Auxiliary.SingleExponential.Double
variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
variable {x : ∀ i, (b i).Mark} {a : ∀ i, Sheet.Anchor (x i) (p i)}

variable {b : Sheet} {x : b.Mark} {p : b.node.Model} (a : Anchor x p)
    (y : Stack.Reply (Bands.Record.labels (M := a.layer)))
open Blocks

abbrev deltas := (a.z.differenceCalls a.host y).map (fun v => v.v.d)

theorem noAnswer (h : y.answer = none) : deltas a y = [] := by
  unfold deltas Bands.Record.differenceCalls
  split
  · rfl
  · next c e => rw [h] at e; contradiction

variable (c : GeneratorCoset a.G) (hc : y.answer = some c)
include hc

theorem noDelta (h : Sections.height b.node.Z (Bands.Data.factor a.layer) = 0) :
    deltas a y = [] := by
  have t : Sections.Presentation.fee a.layer = 0 := h
  unfold deltas Bands.Record.differenceCalls
  split
  · next e => rw [hc] at e; contradiction
  · rw [ite_eq_left t]; rfl

theorem oneDelta (h : 0 < Sections.height b.node.Z (Bands.Data.factor a.layer)) :
    deltas a y = [(a.affine c (Bands.Data.match_of_some c y hc)).node.v.d] := by
  have t : Sections.Presentation.fee a.layer ≠ 0 := Nat.ne_of_gt h
  unfold deltas Bands.Record.differenceCalls
  split
  · next e => rw [hc] at e; contradiction
  · next d e =>
    have eq := Option.some.inj (hc.symm.trans e)
    subst d
    rw [ite_eq_right t]
    rfl
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
