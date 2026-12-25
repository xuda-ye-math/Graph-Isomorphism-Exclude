module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Visible
public import Isomorphism.First.Quartic.Ordinary.RowSource.Projection
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Slices

@[expose] public section

/-!
# The complete ordinary row reader

The stage is a fixed choice of the structural controller. The early
arm computes its selected part of the witness. The late arm uses the
full witness. Both arms then apply the same decoder to the raw answer.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

theorem Data.read (hd : Num Γ (fun i => (x i).d))
    (h : Word Γ (fun i => (x i).visible))
    (hm : ∀ i, 0 < (x i).F.m) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations) :
    Data Γ x ∧ Layers.TopData Γ (fun i => (x i).F) := by
  obtain ⟨r,t⟩ := parseVisible hd h
  exact ⟨r.build (Layers.Visible.slice r.given hm hp o b),t⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows
