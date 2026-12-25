module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightRanks

@[expose] public section

/-! # Compute the stationary row test for every compressed block -/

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
open GI.Vector.Coordinates RowPoints
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (z : ∀ i, (frame (y i) (r i)).R.Light)
    (hz : Spectral.At Γ (fun i => (y i).D.activeRows) (fun i => (z i).val.val))
    (t : ∀ i, (rankedRow r i).atBlock (y i).covers (y i).main (orbits (y i).D) (.inl (z i)))
    (ht : Scan.Table Γ (fun i => (y i).act (t i).val.val.val))

include h hr hz ht in
theorem signed (k l : ∀ i, Fin (localValues (rankedRow r i)
    (y i).covers (y i).main (orbits (y i).D) (.inl (z i))).length)
    (hk : Num Γ (fun i => (k i).val)) (hl : Num Γ (fun i => (l i).val)) :
    Num Γ (fun i => bit (checks (rankedRow r i) (y i).covers (y i).main (orbits (y i).D)
      (.inl (z i)) (t i) (k i) (l i))) := by
  let a := fun i => (z i).val.val
  have c := fun i => (z i).property
  let u := fun i => letterStep (rankedRow r i) (y i).covers (y i).main (orbits (y i).D)
    (z i) (t i)
  let g := fun i => SlotOrbit.up (y i).D.activePerm (rankedRow r i).group (a i)
    ((rankedRow r i).lightFix (y i).covers (y i).main (orbits (y i).D) (z i) (t i))
  let n := fun i => Physical.count (y i).D (a i) (c i)
  have f : Scan.Table Γ (k := n) (fun i => (u i).val) := fixedLetter h a hz c g ht
  let j := fun i => lightRank (rankedRow r i) (y i).covers (y i).main (orbits (y i).D) (z i)
  have p := Support.compare (n := n)
    (fun i => (rankedRow r i).sets (a i) (c i))
    (fun i => Native.Row.ambient (C := (y i).D) (a i) (c i))
    (fun i => (rankedRow r i).alphabetGens (z i))
    (fun i => (rankedRow r i).alphabet_top (z i))
    (letterCount (layers h) a hz h.degree c) (seenLetters h a hz c r hr)
    (lightRows h r hr z hz) u f (fun i => j i (k i)) (fun i => j i (l i)) hk hl
  apply p.congr
  intro i
  with_reducible_and_instances
    exact congrArg bit (propext (signed_product (rankedRow r i) (y i).covers
      (y i).main (orbits (y i).D) (z i) (t i) (k i) (l i)).symm)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
