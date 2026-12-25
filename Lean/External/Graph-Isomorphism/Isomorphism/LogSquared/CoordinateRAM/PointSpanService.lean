module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanActions

@[expose] public section

/-! # Record the heavy product solver used by the stored source -/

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

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

attribute [local instance] Atlas.rightModule Atlas.rightTower

structure ProductWork {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    (u : Stored d) where
  solver : ProductSolver a.D u.model u.left r
  via : ∀ l : Reached d, l.Via u solver

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

variable {u : ∀ i, Stored (d i)} (w : ∀ i, ProductWork (u i))

def ProductWords (l : ∀ i, Reached (d i)) (Γ : Formula.Context α) : Prop :=
  SpanJoin.Reads (fun i => (l i).batchAct) (fun i => (l i).fromCore)
    (fun i => (l i).coreTails) (fun i g =>
      ((l i).restored (u i) (w i).solver (g.val * (l i).spanMove)).answer) Γ

theorem fromProducts (h : Names Γ x) (p : Num Γ (fun i => rowCap (x i).u (r i)))
    (s : PermList Γ (fun i => (l i).coreInput.map (l i).batchAct))
    (hr : ProductWords w l Γ) :
    Word Γ (fun i => Solvable.reply (l i).batchAct ((l i).spanAnswer (u i))) := by
  have k := assembleRead (l := l) h p s (fun i g =>
    ((l i).restored (u i) (w i).solver (g.val * (l i).spanMove)).answer) hr
  exact k.congr fun i => congrArg (Solvable.reply (l i).batchAct)
    ((l i).via_eq (u i) (w i).solver ((w i).via (l i))).symm

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
