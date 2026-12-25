module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeMeasured
public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeAction
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepRegions

@[expose] public section

/-! # Identify the inner row at the original representative -/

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


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open GI.Vector.Coordinates RowPoints

abbrev wholeRow (v : ChiefJob) (i : Index v) (z : WholeAt v)
    (k : Fin (cellCount v i (.inr z))) :=
  (Tape.blockListAt v.D v.covers v.main (atRow v i) (.inr z)).get k

abbrev representativeRow (v : ChiefJob) (i : Index v) (z : WholeAt v)
    (k : Fin (cellCount v i (.inr z))) : groupAt v.D (Physical.first v.D z.val) :=
  (wholeRow v i z k).val

abbrev representativeIndex (v : ChiefJob) (i : Index v) (z : WholeAt v)
    (k : Fin (cellCount v i (.inr z))) :=
  plainRank (Native.original v.D v.covers v.main (atRow v i)) v.covers v.main (orbits v.D) z k

theorem innerOfProjection {T : Type} [Group T] {J : Subgroup (MulAut T)}
    (hj : GI.Simple.inner T ≤ J) {U : Subgroup J} (x : U) (a : T)
    (ha : (J.subtype.comp U.subtype) x = MulAut.conj a) :
    innerAction hj a = x.val := Subtype.ext ha.symm

theorem representative_eq (v : ChiefJob) (i : Index v) (z : WholeAt v)
    (k : Fin (cellCount v i (.inr z))) :
    innerAction (v.D.movingAut_full (Physical.first v.D z.val))
      ((factorRows v.covers v.main (Physical.first v.D z.val)).get
        (representativeIndex v i z k)) = representativeRow v i z k := by
  have p := plain_projection (Native.original v.D v.covers v.main (atRow v i))
    v.covers v.main (orbits v.D) z k
  dsimp only [Native.Row.Local, Sum.elim, Native.Row.WholeGroup, localLimit, localKind,
    primary, forgetLocal, groupAt, Physical.first, representativeIndex, representativeRow,
    wholeRow, Tape.blockListAt] at p ⊢
  with_reducible_and_instances
    exact innerOfProjection _ (U := Native.restriction v.D (Physical.first v.D z.val) (orbits v.D))
      _ _ p

variable {y : α → ChiefJob} (h : ChartData Γ y)

include h in
theorem liftByIndex (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (plain : ∀ i, ¬compress (y i).D (a i))
    (j : ∀ i, Fin (factorRows (y i).covers (y i).main (Physical.first (y i).D (a i))).length)
    (hj : Num Γ (fun i => (j i).val))
    (t : ∀ i, groupAt (y i).D (Physical.first (y i).D (a i)))
    (ht : ∀ i, innerAction ((y i).D.movingAut_full (Physical.first (y i).D (a i)))
      ((factorRows (y i).covers (y i).main (Physical.first (y i).D (a i))).get (j i)) = t i) :
    ∃ g : ∀ i, (y i).D.slotFix (Physical.first (y i).D (a i)),
      Scan.Table Γ (fun i => (y i).act (g i).val) ∧
      ∀ i, ((y i).D.movingAut (Physical.first (y i).D (a i))).rangeRestrict (g i) = t i := by
  have hp := fun i => Physical.firstPlain (y i).D (a i) (plain i)
  obtain ⟨g,hg,eq⟩ := plainPreimage (layers h) (fun i => Physical.first (y i).D (a i))
    (orbitData (layers h) a ha).1 (fun i => (y i).main) h.scale hp
    (fun i => (y i).covers) j hj
  exact ⟨g,hg,fun i => (eq i).trans (ht i)⟩

theorem representativeIndex_val (v : ChiefJob) (i : Index v) (z : WholeAt v)
    (k : Fin (cellCount v i (.inr z))) : (representativeIndex v i z k).val = k.val := by
  dsimp only [representativeIndex,plainRank,Fin.val_cast]

variable (r : ∀ i, Index (y i))
    (z : ∀ i, WholeAt (y i))
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) (fun i => (z i).val))
    (k : ∀ i, Fin (cellCount (y i) (r i) (.inr (z i))))
    (hk : Num Γ (fun i => (k i).val))

set_option maxHeartbeats 950000 in
include h ha hk in
theorem wholeLift :
    ∃ g : ∀ i, (y i).D.slotFix (Physical.first (y i).D (z i).val),
      Scan.Table Γ (fun i => (y i).act (g i).val) ∧
      ∀ i, ((y i).D.movingAut (Physical.first (y i).D (z i).val)).rangeRestrict (g i) =
        representativeRow (y i) (r i) (z i) (k i) := by
  with_reducible_and_instances
    exact liftByIndex h (fun i => (z i).val) ha (fun i => (z i).property.1)
      (fun i => representativeIndex (y i) (r i) (z i) (k i))
      (hk.congr fun i => (representativeIndex_val (y i) (r i) (z i) (k i)).symm)
      (fun i => representativeRow (y i) (r i) (z i) (k i))
      (fun i => representative_eq (y i) (r i) (z i) (k i))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
