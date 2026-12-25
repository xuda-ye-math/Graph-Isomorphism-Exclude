module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreSolvable
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreTails

@[expose] public section

/-! # All restoration lists from the measured join and the successful trial -/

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


variable (d : Lengths Γ x)
    (B : ∃ n, Num Γ n ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ n i)
    (W : ∃ m, Num Γ m ∧ ∀ i, 2 ^ (r i ^ 2) ≤ m i)
    (r0 : Num Γ r)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map
      (fun k => ((x i).ordered.symm ((x i).D.lifted.identityPoint k)).val))))
include d B W r0 U

theorem listsFromKernel (hb : Allowance Γ x)
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hk : PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (perm z i))) :
    Lists h main z Γ :=
  lists h main z d.total hb hz hk (solvable h main z d B W r0 U hz)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
