module

public import Isomorphism.LogSquared.CoordinateRAM.Search

@[expose] public section

/-! # A reachable pair uses one fixed solver, one shift and one compression -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.Vector.Affine.Frame.Coordinate
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i j : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

variable (f : FixedVisible) (q : ∀ b, (y b).N.VectorPair)
    (hl : Word Γ (fun b => (y b).row (q b).source))
    (hr : Word Γ (fun b => (y b).row (q b).target))

include h l hi hj f hl hr


theorem hit (g : ∀ b, (y b).N.G)
    (he : ∀ b, mover (y b) (i b) (j b) = some (g b)) :
    Word Γ (fun b => Solvable.reply (y b).act ((grid (y b) (q b)).cell (i b) (j b))) := by
  have hg := transport h l i j hi hj g he
  let t := fun b => Chart.back (q b) (g b)
  have raw := f y h l t hl (backwards h q hr g hg) i hi
  have hw : Word Γ (fun b => Solvable.reply (y b).act (moved (y b) (q b) (i b) (g b))) :=
    Solvable.shift (fun b => (y b).act) (fun b => restriction (y b) (i b)) g
      (fun b => fixed (y b) (t b) (i b)) h.data.degree hg raw
  apply (Affine.Scalar.shorten (fun b => (y b).view) h.data.degree
    (fun b => moved (y b) (q b) (i b) (g b)) hw).congr
  intro b
  apply congrArg (Solvable.reply (y b).act)
  exact ((cell (y b) (q b) (i b) (j b)).trans
    (congrArg (fun u => Option.bind u (fun a =>
      (compress (y b).N (moved (y b) (q b) (i b) a)).data)) (he b))).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
