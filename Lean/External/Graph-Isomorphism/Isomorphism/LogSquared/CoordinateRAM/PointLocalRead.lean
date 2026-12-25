module

public import Isomorphism.LogSquared.CoordinateRAM.PointPlainSlot
public import Isomorphism.LogSquared.CoordinateRAM.PointAssemble

@[expose] public section

/-! # Only the compressed block order remains in local length lookup -/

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


def ReadsLocalLengths : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ a : ∀ b, Block (y b) (i b), Spectral.At Γ (fun b => (y b).D.activeRows)
      (fun b => baseSlot (y b) (i b) (a b)) →
       Num Γ (fun b => (branch (y b) (i b)).localLength (a b))

def ReadsLightOrders : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (frame (y b) (i b)).R.Light,
      Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (a b).val.val) →
      Num Γ (fun b => Nat.card ((frame (y b) (i b)).R.LightGroup (a b)))

theorem localLengths (lit : ReadsLightOrders) : ReadsLocalLengths := by
  intro α Γ y h l r hr _ a ha
  let b := fun i => baseSlot (y i) (r i) (a i)
  let P := fun i => compress (y i).D (b i)
  apply cases_word (P := P) (compression (layers h) b ha)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    choose z eq hz using fun i : Subtype P =>
      RowPoints.compressed_block (frame (y (e i)) (r (e i))).R (y (e i)).covers (y (e i)).main
        (orbits (y (e i)).D) (a (e i)) i.property
    obtain ⟨j,hj,hv⟩ := ha.weaken inc
    apply Num.congr (lit _ (h.pull e inc) (l.pull e inc) _ (hr.weaken inc) z
      ⟨j,hj,fun i => (hv i).trans (eq i).symm⟩)
    intro i
    with_reducible_and_instances exact (hz i).symm
  · let e := @Subtype.val α (fun i => ¬ P i)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact plainLength (h.pull e inc) (fun i => r (e i)) (fun i => a (e i))
      (ha.weaken inc) (fun i => i.property)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
