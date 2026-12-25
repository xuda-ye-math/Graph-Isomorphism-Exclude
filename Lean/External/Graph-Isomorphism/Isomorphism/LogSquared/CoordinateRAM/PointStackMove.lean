module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackActions

@[expose] public section

/-! # Move the retained mask by the outer permutation of the target -/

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

theorem moved_mem (a : PointBoard) (I : Finset a.X) (g : a.D.lifted.ambient)
    (j : a.Place) :
    j ∈ (deck a).image ((GI.Position.Batches.subsets a.D.lifted.action).act I g) ↔
      a.visibleOuter g j ∈ (deck a).image I := by
  erw [Cover.Board.member,Cover.Board.member]
  refine (subsets_mem a.D.lifted.action I g _).trans ?_
  erw [show (deck a).slot (a.visibleOuter g j) = _ from
    Ordered.outer_apply a.D.lifted.action a.places g j]
  rfl

theorem moveMask (h : Lengths Γ x) (I : ∀ i, Finset (x i).X) (hi : Shown Γ x I)
    (g : ∀ i, (x i).D.lifted.ambient) (hg : Scan.Table Γ (fun i => (x i).fullAction (g i))) :
    Shown Γ x (fun i => (GI.Position.Batches.subsets (x i).D.lifted.action).act (I i) (g i)) := by
  let n := fun i => Fintype.card (x i).X
  have q := h.outerTable g hg
  apply Listed.Spread.encode h.places
  apply SetWord.make h.places
  have r := (q.liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n)
  have m := ((Cover.Shown.slots hi).liftFin n).mem
    (fun z => (x z.1).visibleOuter (g z.1) z.2) r
  exact m.congr fun z => congrArg bit (propext (moved_mem _ _ _ _).symm)

end StackGroups
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
