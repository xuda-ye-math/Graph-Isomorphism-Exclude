module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Measured
public import Isomorphism.First.Quartic.Ordinary.RowSource.Result

@[expose] public section

/-!
# Access to a measured instance from the visible root word
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

namespace Measured

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

theorem read (hd : Num Γ (fun i => (x i).d)) (hw : Num Γ (fun i => Timing.work (x i).d))
    (h : Word Γ (fun i => (x i).visible))
    (hm : ∀ i, 0 < (x i).F.m) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations) : Measured Γ x := by
  obtain ⟨r,t⟩ := Data.read hd h hm hp o
  exact ⟨r,t,hw,hp⟩

end Measured

end GI.Quartic.OrdinaryRAM.Regular.Rows

