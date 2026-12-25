module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightLists

@[expose] public section

/-! # Read identity anchors and the retained letter flags -/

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

abbrev site (j : Fin c.node.degree) := c.a.siteAt (c.embed j)

theorem axis_eq (j : Fin c.node.degree) :
    c.a.positions.get (c.site j) = (c.root.board.slot j).val := c.slot j

theorem badge (j : Fin c.node.degree) :
    (c.a.cellIndex (c.a.unitCell (c.site j))).val =
      c.root.atMark (c.root.board.slot j) := by
  rw [← CutRow.mark_eq,c.axis_eq]
  rfl

theorem letter_iff (j : Fin c.node.degree) :
    c.root.board.slot j ∈ c.root.letters ↔
      c.a.A.letter (c.a.A.color (Ordered.slot c.a.places (c.embed j))) := by
  rw [LightRAM.Root.letters,Finset.mem_filter,and_iff_right (Finset.mem_univ _),c.slot]
  exact c.a.D.lifted.shrink_status c.cut.field _

variable (s : Slots Γ (fun i => (q i).embed))
include s

theorem marks (h : CoverTests Γ (fun i => (q i).a)) :
    Selector.Values Γ (fun i => (q i).root.board) (fun i => (q i).root.atMark) := by
  let n := fun i => (q i).node.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v := h.pull inc
  have p := (s.liftFin n).image (j := Sigma.snd) (Num.finIndex Γ n)
  apply Selector.Values.make s.count
  exact (v.toLengths.indexCell _ (v.unit (fun z => (q z.1).site z.2) p)).congr
    fun z => (q z.1).badge z.2

theorem flags (u : CutRow.Colors Γ (fun i => (q i).a)) :
    Cover.Shown Γ (fun i => (q i).root.board) (fun i => (q i).root.letters) := by
  let n := fun i => (q i).node.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have p := (s.liftFin n).image (j := Sigma.snd) (Num.finIndex Γ n)
  apply Cover.Shown.make s.count
  exact (u.marked inc (fun z => (q z.1).embed z.2) p).congr
    fun z => congrArg bit (propext ((q z.1).letter_iff z.2).symm)

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
