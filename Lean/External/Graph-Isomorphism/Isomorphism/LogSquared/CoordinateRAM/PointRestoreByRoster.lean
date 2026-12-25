module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreRow

@[expose] public section

/-! # Read each mixed support test in the order of the two alphabets -/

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


attribute [local instance] vectorEq heavyVectors formEq forms

abbrev roll (a : PointBoard) (z : GeneratorCoset a.fixedGroup) :=
  roster a.D (inclusion a z) (tags a z)

abbrev byRoster (a : PointBoard) [Fintype a.I] (z : GeneratorCoset a.fixedGroup)
    (p : Input a z) :=
  (regular a z).rowList (points a z)
    ((regular a z).listedDual (roll a z) p.2) (supportRows a z p.1)

open GI.Position.WreathAction
theorem sameTest (a : PointBoard) [Fintype a.I] (z : GeneratorCoset a.fixedGroup)
    (p : Input a z) : listGroup (byRoster a z p) = test a z p := by
  rw [byRoster,GI.LogSquared.Positions.Named.rowList_eq,
    GI.LogSquared.Positions.Named.listed_row,supportRows,
    insideList_correct _ _ _ _ _ (slots (lightMap a z))
      (anchor_eq a.D (inclusion a z) (mono a z)) (suborder_full a.D _)
      (points a z).faithful (internal_generated _) (points a z).covers]
  rfl

variable (v : ∀ i, (regular (x i) (z i)).Vectors → Bits)
    (f : ∀ i, (regular (x i) (z i)).Forms → Bits)

theorem byRosterRead (d : Names Γ x)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map (anchorRank (x i)))))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    {I : ∀ i, Finset (x i).LightSite} (s : LightMask Γ x I)
    (y : ∀ i, (regular (x i) (z i)).Frame)
    (allV : Archive.Visible Γ v (fun i => (roll (x i) (z i)).vectors))
    (allF : Archive.Visible Γ f (fun i => (roll (x i) (z i)).forms))
    (pair : ReadsPairing (fun i => regular (x i) (z i)) v f Γ)
    (vec : VectorReads (perm z) (fun i => regular (x i) (z i)) v Γ)
    (form : FormReads (perm z) (fun i => regular (x i) (z i)) f Γ)
    (shown : ShownFrame (fun i => regular (x i) (z i)) v f y Γ) :
    PermList Γ (fun i => (byRoster (x i) (z i) (I i,y i)).map (perm z i)) :=
  rowScan (fun i => points (x i) (z i)) (perm z) (fun i => faithful (x i) (z i))
    d.total (d.total.congr fun i => (Fintype.card_fin _).symm.trans
      (Fintype.card_congr (x i).ordered))
    (fun i => regular (x i) (z i)) v f _ (fun i => supportRows (x i) (z i) (I i))
    (insideRows z d U hz s)
    (listedFrame _ (fun i => roll (x i) (z i)) v f y allV allF pair shown) vec form

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
