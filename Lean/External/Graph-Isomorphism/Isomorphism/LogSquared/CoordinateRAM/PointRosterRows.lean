module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterAmbient

@[expose] public section

/-! # Compute both compressed lists and the raw span list on each reached row -/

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
namespace RosterRead

open CutRow
variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, BranchPlan.Reached (d i)}

abbrev cut {a : PointBoard} [Fintype a.I] {w : ℕ} {p : a.BranchPlan w}
    (q : BranchPlan.Reached p) : CutRow := ⟨a,w,p.layout.slots,q.k⟩

structure Generators (Γ : Formula.Context α) (l : ∀ i, BranchPlan.Reached (d i)) : Prop where
  actual : PermList Γ (fun i =>
    ((cut (l i)).keptData (d i).layout).compress.actual.map (cut (l i)).lightAct)
  ambient : PermList Γ (fun i =>
    ((cut (l i)).keptData (d i).layout).compress.ambient.map (cut (l i)).keptAct)
  batch : PermList Γ (fun i =>
    (onSupport (x i).D (d i).layout (x i).s (l i).k).map (cut (l i)).rawAct)

theorem generators (v : BranchPlan.Visible l Γ) (h : Names Γ x) (m : JobTape.HasRoom Γ x)
    (t : CoverTests Γ x) (c : Colors Γ x) (s : SameColors Γ x) : Generators Γ l := by
  let rows := fun i => cut (l i)
  let L := fun i => (d i).layout
  have f : Display Γ rows := ⟨h,h.lightPower m,v.gens,v.left⟩
  have g := ambient L t c s
  have q := Display.scanCut (b := rows) f c m
  constructor
  · with_reducible_and_instances exact ScanCut.compressedActual (b := rows) q L
  · with_reducible_and_instances exact Display.compressedAmbient (b := rows) L f c t g
  · with_reducible_and_instances exact Display.rawBatchList (b := rows) L f t g

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
