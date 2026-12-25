module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowSource.Projection
public import Isomorphism.First.Alternative.Register.Frame
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Numbered actions required by an ordinary row call

An atom is represented either on its natural letters or on its full
list of elements. The latter list is bounded by the enumeration scale
already supplied by the controller. The position and mark numbers
are required in the frame's own order.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure Marks : Prop where
  positionCount {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F) :
    Num Γ (fun i => (x i).F.positionCount b)
  markCount {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F) :
    Num Γ (fun i => (x i).F.markCount b)
  position {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F)
      (g : ∀ i, (x i).source.D)
      (hg : Scan.Table Γ (fun i => (x i).act (g i))) :
    Scan.Table Γ (fun i => (x i).F.numberedPositions b (g i).val)
  mark {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F)
      (g : ∀ i, (x i).source.D)
      (hg : Scan.Table Γ (fun i => (x i).act (g i))) :
    Scan.Table Γ (fun i => ((x i).source.projection b).points (g i))
  markPosition {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F)
      (k : ∀ i, Fin ((x i).F.markCount b))
      (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((x i).F.positionNumber b (((x i).F.markNumber b).symm (k i)).1).val)

end GI.Quartic.OrdinaryRAM.Regular.Rows
