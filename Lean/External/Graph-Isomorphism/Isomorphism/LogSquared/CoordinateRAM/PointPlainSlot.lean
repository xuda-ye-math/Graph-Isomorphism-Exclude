module

public import Isomorphism.LogSquared.CoordinateRAM.PointPlain
public import Isomorphism.LogSquared.CoordinateRAM.PointRoute

@[expose] public section

/-! # Read the length of an uncompressed block using the full active orbit -/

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
theorem plainLength (plain : ∀ i, ¬compress (y i).D (baseSlot (y i) (r i) (a i))) :
    Num Γ (fun i => (branch (y i) (r i)).localLength (a i)) := by
  let b := fun i => baseSlot (y i) (r i) (a i)
  have hb := (orbitData (layers h) b ha).1
  have hc := fun i => Physical.firstPlain (y i).D (b i) (plain i)
  have t := readOutcomeLength (layers h) _ hb (fun i => (y i).main) h.scale hc
    (fun i => (y i).covers)
  apply Num.congr t
  intro i
  have eq := RowPoints.plain_length
    (Native.original (y i).D (y i).covers (y i).main (atRow (y i) (r i)))
    (y i).covers (y i).main (orbits (y i).D) (a i) (plain i)
  dsimp only [Branch.localLength,branch,Tape.chosenBranch,Branch.scan,Tape.input,
    b,baseSlot,Native.sourceSlot]
  with_reducible_and_instances exact eq.symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
