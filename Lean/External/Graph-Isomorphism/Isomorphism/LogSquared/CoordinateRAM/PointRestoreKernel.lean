module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreMenu
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreLists

@[expose] public section

/-! # Compute the join from the ordered cut stabilizers -/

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
variable (d : Lengths Γ x)

include d

theorem pieceList (p : ∀ i, Input (x i) (z i))
    (hp : PermList Γ (fun i => (filtered (x i) (z i) (p i)).map (perm z i))) :
    PermList Γ (fun i => (piece (x i) (z i) (p i)).map (perm z i)) :=
  terminal (fun i => points (x i) (z i)) (perm z) (fun i => faithful (x i) (z i))
    d.total (d.total.congr fun i => (Fintype.card_fin _).symm.trans
      (Fintype.card_congr (x i).ordered))
    (fun i => test (x i) (z i) (p i)) (fun i => filtered (x i) (z i) (p i))
    (fun i => test_correct (x i) (z i) (p i)) hp

theorem kernel (count : Num Γ (fun i => (menu (x i) (z i) (r i)).length))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (menu (x (e i)) (z (e i)) (r (e i))).length,
        Num Δ (fun i => (j i).val) →
        PermList Δ (fun i => (filtered (x (e i)) (z (e i))
          ((menu (x (e i)) (z (e i)) (r (e i))).get (j i))).map (perm z (e i)))) :
    PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (perm z i)) := by
  have card : Num Γ (fun i => Fintype.card (x i).D.lifted.Point) :=
    d.total.congr fun i => (Fintype.card_fin _).symm.trans (Fintype.card_congr (x i).ordered)
  refine gather (fun i => points (x i) (z i)) (perm z)
    (fun i => faithful (x i) (z i)) d.total card (fun i => piece (x i) (z i))
    (fun i => menu (x i) (z i) (r i)) count ?_
  intro β Δ e inc j hj
  exact pieceList (x := fun i => x (e i)) (fun i => z (e i)) (d.pull inc)
    (fun i => (menu (x (e i)) (z (e i)) (r (e i))).get (j i)) (one e inc j hj)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
