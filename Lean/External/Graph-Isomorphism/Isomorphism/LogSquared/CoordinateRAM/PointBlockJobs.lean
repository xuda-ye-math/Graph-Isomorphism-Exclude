module

public import Isomorphism.LogSquared.CoordinateRAM.PointLawsAt

@[expose] public section

/-! # Access the multiplication law on both kinds of block -/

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


variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
variable (a : ∀ i, Block (y i) (r i))
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => baseSlot (y i) (r i) (a i)))

include h ha in
theorem plainLaw (plain : ∀ i, ¬compress (y i).D (baseSlot (y i) (r i) (a i)))
    {j k m : α → ℕ} (hj : Num Γ j) (hk : Num Γ k) (hm : Num Γ m) :
    Num Γ (fun i => bit ((branch (y i) (r i)).localLaw (a i) (j i) (k i) (m i))) := by
  let b := fun i => baseSlot (y i) (r i) (a i)
  have hb := (orbitData (layers h) b ha).1
  have hc := fun i => Physical.firstPlain (y i).D (b i) (plain i)
  have t := readOutcomeLaw (layers h) _ hb (fun i => (y i).main) h.scale hc
    (fun i => (y i).covers) hj hk hm
  apply Num.congr t
  intro i
  have eq := RowPoints.plain_law
    (Native.original (y i).D (y i).covers (y i).main (atRow (y i) (r i)))
    (y i).covers (y i).main (orbits (y i).D) (a i) (plain i)
  dsimp only [Branch.localLaw,branch,Tape.chosenBranch,Branch.scan,Tape.input,
    b,baseSlot,Native.sourceSlot]
  have g := congrArg (fun t : PointBoard.Law => bit (t (j i) (k i) (m i))) eq.symm
  with_reducible_and_instances exact g

open RowPoints
variable (z : ∀ i, (frame (y i) (r i)).R.Light)
    (hz : Spectral.At Γ (fun i => (y i).D.activeRows) (fun i => (z i).val.val))

include h hr hz in
theorem lightLaw {j k m : α → ℕ} (hj : Num Γ j) (hk : Num Γ k) (hm : Num Γ m) :
    Num Γ (fun i => bit ((branch (y i) (r i)).localLaw (.inl (z i)) (j i) (k i) (m i))) := by
  let a := fun i => (z i).val.val
  let c := fun i => (z i).property
  let n := fun i => Physical.count (y i).D (a i) (c i)
  have p := Support.supportLaw (n := n)
    (fun i => (rankedRow r i).sets (a i) (c i))
    (fun i => Native.Row.ambient (C := (y i).D) (a i) (c i))
    (fun i => (rankedRow r i).alphabetGens (z i))
    (fun i => (rankedRow r i).alphabet_top (z i))
    (letterCount (layers h) a hz h.degree c) (seenLetters h a hz c r hr)
    (lightRows h r hr z hz) hj hk hm
  apply Num.congr p
  intro i
  have eq := signed_law (rankedRow r i) (y i).covers (y i).main (orbits (y i).D) (z i)
  have g := congrArg (fun t : PointBoard.Law => bit (t (j i) (k i) (m i))) eq.symm
  dsimp only [Branch.localLaw,branch,Tape.chosenBranch,Branch.scan,Tape.input]
  with_reducible_and_instances exact g

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
