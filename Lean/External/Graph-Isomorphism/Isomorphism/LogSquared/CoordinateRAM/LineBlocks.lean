module

public import Isomorphism.LogSquared.CoordinateRAM.ExtraCovector

@[expose] public section

/-! # Compute a one-dimensional block using only the represented single-slot units -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

open TensorIndex

theorem lineBlocks (read : ReadsFirstUnits) : ReadsLineBlocks := by
  intro α Γ y h i hi a ha _ hf
  obtain ⟨x,hx,hn,ok⟩ := extraCovector h i hi a ha hf
  have c := h.data.scalarBasis (fun b => (y b).D)
  let n := fun b => axisCount (y b) (a b)
  have num : Num Γ n := axisCount_num h a ha
  obtain ⟨j,hj,ne⟩ := TensorPlay.nonzeroAxis (b := fun b => baseAt (y b) (a b))
    (x := x) c num (@hx) hn
  let T := fun b => rankRow (baseAt (y b) (a b)) (x b) (j b)
  refine ⟨fun b => Physical.bringBack (y b).D (a b) (T b),
    fun b => ok b (T b) (rank_preserves (baseAt (y b) (a b)) (x b) (j b) (ne b)),?_⟩
  have u : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have units := fourthUnits (h.pull _ u) (fun z => a z.1) (ha.weaken u) read
    (fun z => j z.1) Sigma.snd (hj.liftFin n) (Num.finIndex Γ n)
  have result := TensorPlay.rankTable (n := n) (Γ := Γ) (b := fun b => baseAt (y b) (a b)) (x := x)
    (rs := fun b => (y b).N.fourthRows) c (layers h).fourthLength num
    (fun b => Physical.imageMap (y b).D (a b)) (@hx) j hj units
  apply Word.congr result
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Physical.imageMap_apply (y b).D (a b) (T b))

theorem render_units (lines : ReadsLines) (read : ReadsFirstUnits) : Renders :=
  render_extra lines (lineBlocks read)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
