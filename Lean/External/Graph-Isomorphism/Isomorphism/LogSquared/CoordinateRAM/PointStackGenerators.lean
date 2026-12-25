module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackMove

@[expose] public section

/-! # Compute both uncompressed complementary lists in the specified order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
open GI.Tables
namespace StackGroups
open CutRow
variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, BranchPlan.Reached (d i)}


structure Lists (Γ : Formula.Context α) (l : ∀ i, BranchPlan.Reached (d i)) : Prop where
  left : PermList Γ (fun i => (StackRead.leftGens (l i)).map (x i).fullAction)
  right : PermList Γ (fun i => (StackRead.rightGens (l i)).map (x i).fullAction)

set_option maxHeartbeats 650000 in
theorem generators (v : BranchPlan.Visible l Γ) (h : Names Γ x) (m : JobTape.HasRoom Γ x)
    (t : CoverTests Γ x) (c : Colors Γ x) (s : SameColors Γ x) : Lists Γ l := by
  let src := fun i => RosterRead.cut (l i)
  let dst : α → CutRow := fun i => ⟨x i,r i,(d i).layout.slots,(l i).j⟩
  let L := fun i => (d i).layout
  have f : Display Γ src := ⟨h,h.lightPower m,v.gens,v.left⟩
  have z : Display Γ dst := ⟨h,h.lightPower m,v.gens,v.right⟩
  have a := RosterRead.ambient L t c s
  have r := moveMask t.toLengths (fun i => (x i).D.lifted.kept (dst i).field)
    (z.maskKept c) (fun i => (l i).t.val) v.move
  constructor
  · exact supportList L t a _ (f.maskKept c)
  · apply Word.congr (supportList L t a _ r)
    intro i
    unfold StackRead.rightGens Layout.independent
    dsimp only
    rw [Layout.move_kept]

end StackGroups
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
