module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightBadges

@[expose] public section

/-! # Take the local logarithmic width before encoding each retained position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

theorem span_eq (j : Fin c.node.degree) :
    c.a.span (c.site j) = Nat.card (c.node.A.locals (c.node.A.color (c.root.board.slot j))) := by
  rw [c.a.coverLength,c.axis_eq]
  let x := (c.root.board.slot j).val
  let _ := Fintype.ofList (c.a.coverAt x) (c.a.D.color_full _)
  change (c.a.coverAt x).length = Nat.card (c.a.D.lifted.locals (c.a.A.color x))
  rw [Nat.card_eq_fintype_card]
  exact (List.toFinset_card_of_nodup (CutRow.distinct_at c.a x)).symm.trans
    (by rw [show (c.a.coverAt x).toFinset = Finset.univ from
      Finset.eq_univ_of_forall (fun g => List.mem_toFinset.mpr (c.a.D.color_full _ g)),
        Finset.card_univ])

theorem sizes (s : Slots Γ (fun i => (q i).embed)) (h : Lengths Γ (fun i => (q i).a)) :
    Selector.Values Γ (fun i => (q i).root.board) (fun i => (q i).root.widths) := by
  let n := fun i => (q i).node.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have p := (s.liftFin n).image (j := Sigma.snd) (Num.finIndex Γ n)
  have a := h.spans inc (fun z => (q z.1).site z.2) p
  apply Selector.Values.make s.count
  exact Atom.General.max_num (Num.const _ 1)
    (Cap.log_num (a.congr fun z => (q z.1).span_eq z.2))

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
