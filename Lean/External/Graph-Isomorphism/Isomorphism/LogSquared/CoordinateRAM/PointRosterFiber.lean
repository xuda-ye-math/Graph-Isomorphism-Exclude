module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterOuter

@[expose] public section

/-! # List the ranks of a color fiber in presentation order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

abbrev fiber (a : PointBoard) (z : a.X) :=
  a.D.lifted.listedFiber (a.A.color z) a.positions

abbrev tag (a : PointBoard) (z : a.X) := ones (a.numberAt z).val

abbrev Fiber (Γ : Formula.Context α) (x : α → PointBoard) (z : ∀ i, (x i).X) :=
  Archive.Visible Γ (fun i p => tag (x i) p.val) (fun i => fiber (x i) (z i))

theorem fullRanks (x : α → PointBoard) :
    Known (Γ.bindFin fun i => (x i).positions.length) (fun z => x z.1)
      (fun z => (x z.1).positions.get z.2) :=
  (Num.finIndex Γ (fun i => (x i).positions.length)).congr
    fun z => (axis_rank (x z.1) z.2).symm

theorem sameShade (s : CutRow.SameColors Γ x) (a b : ∀ i, (x i).X)
    (ha : Known Γ x a) (hb : Known Γ x b) :
    Num Γ (fun i => bit ((x i).A.color (a i) = (x i).A.color (b i))) := by
  apply (s (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (x i).numberAt (a i))
    (fun i => (x i).numberAt (b i)) ha hb).congr
  intro i
  exact congrArg bit (congrArg₂ Eq (congrArg (x i).A.color ((x i).axis_siteOf (a i)))
    (congrArg (x i).A.color ((x i).axis_siteOf (b i))))

theorem fiber_order (a : PointBoard) (z : a.X) :
    (fiber a z).map (fun p => tag a p.val) =
      (a.positions.filter fun y => decide (a.A.color y = a.A.color z)).map (tag a) := by
  unfold fiber Layout.listedFiber
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := tag a) _

theorem listed (h : Lengths Γ x) :
    Archive.Visible Γ (fun i => tag (x i)) (fun i => (x i).positions) :=
  @Archive.visible α Γ (fun i => (x i).X) (fun i => tag (x i))
    (fun i => (x i).positions) h.count (fullRanks (Γ := Γ) x).ones

theorem colorsAt (s : CutRow.SameColors Γ x) (z : ∀ i, (x i).X) (hz : Known Γ x z) :
    Num (Γ.bindFin fun i => (x i).positions.length) (fun i =>
      bit (decide ((x i.1).A.color ((x i.1).positions.get i.2) = (x i.1).A.color (z i.1)) = true)) := by
  let n := fun i => (x i).positions.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := fullRanks (Γ := Γ) x
  have a : Known (Γ.bindFin n) (fun i => x i.1) (fun i => z i.1) := hz.weaken inc
  have v := sameShade (x := fun i : Σ j, Fin (n j) => x i.1) (Γ := Γ.bindFin n)
    (CutRow.SameColors.pull s inc) _ _ t a
  exact v.congr fun _ => congrArg bit (propext decide_eq_true_iff.symm)

theorem readFiber (h : Lengths Γ x) (s : CutRow.SameColors Γ x)
    (z : ∀ i, (x i).X) (hz : Known Γ x z) : Fiber Γ x z := by
  have r := (listed h).filter (fun i y => decide ((x i).A.color y = (x i).A.color (z i)))
    (colorsAt s z hz)
  unfold Fiber Archive.Visible
  unfold Archive.Visible at r
  exact Archive.Records.congr r fun i => (fiber_order (x i) (z i)).symm

end RosterRead
end PointBoard
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
