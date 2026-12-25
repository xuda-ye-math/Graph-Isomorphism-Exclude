module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreSelection
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreJoin

@[expose] public section

/-! # Select the exact solvable generators inside a measured trial -/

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


abbrev inclusion (a : PointBoard) (z : GeneratorCoset a.fixedGroup) :=
  inside a.D (sectionMap a) z

theorem mono (a : PointBoard) (z : GeneratorCoset a.fixedGroup) :
    Function.Injective (inclusion a z) :=
  (section_injective a).comp (branch z).subtype_injective

variable (d : Lengths Γ x)
    (B : ∃ n, Num Γ n ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ n i)
    (W : ∃ m, Num Γ m ∧ ∀ i, 2 ^ (r i ^ 2) ≤ m i)
    (r0 : Num Γ r)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map
      (fun k => ((x i).ordered.symm ((x i).D.lifted.identityPoint k)).val))))
include d B W r0 U

theorem solvable (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i))) :
    PermList Γ (fun i => (selected (x i) (h i) (main i) (z i)).generators.map
      (act (x i).stabilizerAction (z i))) := by
  have hg : PermList Γ (fun i => (internal (z i).generators).map
      (act (x i).stabilizerAction (z i))) :=
    Word.congr (Pullback.parts (fun i => (x i).stabilizerAction) z d.total hz).1 fun i =>
      congrArg (Codec.permutation _).list.put (ordered (x i) (z i)).symm
  exact descend h (fun i => inclusion (x i) (z i)) (fun i => mono (x i) (z i))
    d B W r0 U (fun i => internal (z i).generators) hg

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
