module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowSource.Projection
public import Isomorphism.First.Alternative.Register.Frame
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Row data on a measured stage

Rows are the kernel orbits of the simple positions. Their action
factors through the top. An owner index is the number of the orbit
containing the position to which a mark belongs.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure LayerOps : Prop where
  rowCount {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F) :
    Num Γ (fun i => ((x i).source.layer b).count)
  row {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F)
      (q : ∀ i, (x i).source.Q)
      (hq : Scan.Table Γ (fun i => (x i).source.Q.subtype (q i))) :
    Scan.Table Γ (fun i => ((x i).source.projection b).rows (q i))
  owner {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
      (h : Data Γ x) (t : Layers.TopData Γ (fun i => (x i).F))
      (hw : Num Γ (fun i => Timing.work (x i).d))
      (hp : ∀ i, FrameTable.Pointwise (x i).F)
      (y : ∀ i, Fin ((x i).F.markCount b))
      (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => (((x i).source.projection b).owner (y i)).val)

end GI.Quartic.OrdinaryRAM.Regular.Rows
