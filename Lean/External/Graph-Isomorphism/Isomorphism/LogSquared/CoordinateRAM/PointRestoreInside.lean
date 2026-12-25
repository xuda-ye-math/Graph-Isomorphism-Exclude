module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAnchors
public import GIMachine.First.Atom.Pointwise.Fast

@[expose] public section

/-! # Compute the pointwise stabilizer outside each displayed light support -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Positions.Mixed (limit level)


open GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer

variable (d : Names Γ x)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map
      (fun k => ((x i).ordered.symm ((x i).D.lifted.identityPoint k)).val))))
include d U

abbrev supportRows (a : PointBoard) [Fintype a.I] (z : GeneratorCoset a.fixedGroup) (I : Finset a.LightSite) :=
  insideList a.lights (points a z).ρ (anchor a.D) (internal z.generators)
    (points a z).points I

theorem insideRows (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    {I : ∀ i, Finset (x i).LightSite} (s : LightMask Γ x I) :
    PermList Γ (fun i => (supportRows (x i) (z i) (I i)).map (perm z i)) := by
  have hg : PermList Γ (fun i => (internal (z i).generators).map (perm z i)) :=
    Word.congr (Pullback.parts (fun i => (x i).stabilizerAction) z d.total hz).1 fun i =>
      congrArg (Codec.permutation _).list.put (ordered (x i) (z i)).symm
  let v := fun i => SelectionRAM.view (points (x i) (z i)).ρ
    (points (x i) (z i)).faithful (x i).ordered.symm
  have hp := SelectionRAM.numbered_points (fun i => (x i).ordered.symm)
    (fun i => (x i).coverDomain) d.total (fun i => pointRanks (x i))
  exact Atom.Pointwise.fastPointwise (Γ := Γ) v (fun i => internal (z i).generators)
    (fun i => fixedLights (x i) (I i)) (fun i => (points (x i) (z i)).points)
    d.total hg (outsideMarks d U s) hp

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
