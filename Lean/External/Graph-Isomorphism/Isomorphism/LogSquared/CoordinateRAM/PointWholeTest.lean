module

public import Isomorphism.LogSquared.CoordinateRAM.PointPlainProduct

@[expose] public section

/-! # Compute a stationary product at a retained slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
open RowPoints

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i))
    (z : ∀ i, Whole (y i).D (y i).covers (y i).main (orbits (y i).D))
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) (fun i => (z i).val))
    (t : ∀ i, (rankedRow r i).atBlock (y i).covers (y i).main (orbits (y i).D) (.inr (z i)))
    (ht : Scan.Table Γ (fun i => (y i).act (t i).val.val.val))

include h ha ht in
theorem retained (k l : ∀ i, Fin (localValues (rankedRow r i)
    (y i).covers (y i).main (orbits (y i).D) (.inr (z i))).length)
    (hk : Num Γ (fun i => (k i).val)) (hl : Num Γ (fun i => (l i).val)) :
    Num Γ (fun i => bit (checks (rankedRow r i) (y i).covers (y i).main (orbits (y i).D)
      (.inr (z i)) (t i) (k i) (l i))) := by
  let a := fun i => (z i).val
  let b := fun i => Physical.first (y i).D (a i)
  have hb := (orbitData (layers h) a ha).1
  let g := fun i => (t i).val.val.val
  let j := fun i => plainRank (rankedRow r i) (y i).covers (y i).main (orbits (y i).D) (z i)
  have plain := fun i => Physical.firstPlain (y i).D (a i) (z i).property.1
  have rank (i) (v) : (j i v).val = v.val := by
    dsimp only [j,plainRank,Fin.val_cast]
  with_reducible_and_instances
    have q := compareRatio (layers h) b hb (fun i => (y i).main) h.scale plain
      (fun i => Physical.stepAt (y i).D (g i) (a i)) (loopTable h g ht a ha)
      (fun i => (y i).covers) (fun i => j i (k i)) (fun i => j i (l i))
      (hk.congr fun i => (rank i (k i)).symm) (hl.congr fun i => (rank i (l i)).symm)
    apply q.congr
    intro i
    exact congrArg bit (propext (plain_product (rankedRow r i) (y i).covers
      (y i).main (orbits (y i).D) (z i) (t i) (k i) (l i)).symm)


end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
