module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankSchedule
public import Isomorphism.LogSquared.CoordinateRAM.PointOrderReply

@[expose] public section

/-! # An arbitrary complete solution of the positive query suffices for its normalized form -/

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

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport

abbrev wanted (a : Query) := rowSolutions a.a.D a.model a.left a.right

def view (t : Query) : Atom.View where
  G := HeavyProduct t.a.D
  X := t.a.D.lifted.Point
  D := GI.LogSquared.Positions.Mixed.Chart.productDomain t.a.D
  n := t.a.points.length
  e := t.a.ordered.symm
  order := by
    change t.a.coverDomain.map t.a.ordered.symm = _
    rw [← PointBoard.CutRow.domain_eq t.a t.layout]
    exact PointBoard.CutRow.domain_ordered t.a t.layout

theorem view_act (t : Query) : t.view.act = action t.a := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  intro i
  change t.a.ordered.symm
    (t.a.D.lifted.mixedAction.act (t.a.ordered i) (assignment t.a.D g⁻¹)) =
    t.a.ordered.symm
      (t.a.D.lifted.mixedAction.act (t.a.ordered i) (assignment t.a.D g)⁻¹)
  exact congrArg (fun z => t.a.ordered.symm
    (t.a.D.lifted.mixedAction.act (t.a.ordered i) z)) (map_inv (assignment t.a.D) g)

def Solves : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (t : β → Query), Displayed Δ t →
    (∀ i, 0 < (t i).k) →
    ∃ r : ∀ i, Option (GeneratorCoset (HeavyProduct (t i).a.D)),
      Word Δ (fun i => Solvable.reply (action (t i).a) (r i)) ∧
      ∀ i, answers (r i) = (t i).wanted

theorem normalForm (h : Displayed Γ q)
    (r : ∀ i, Option (GeneratorCoset (HeavyProduct (q i).a.D)))
    (hr : Word Γ (fun i => Solvable.reply (action (q i).a) (r i)))
    (ok : ∀ i, answers (r i) = (q i).wanted) :
    Word Γ (fun i => Solvable.reply (action (q i).a)
      ((q i).reply.answer.map (GI.Service.Domain.Ordered.normal
        (GI.LogSquared.Positions.Mixed.Chart.productDomain (q i).a.D)))) := by
  let b := fun i => (q i).view
  have w : Word Γ (fun i => Solvable.reply (b i).act (r i)) :=
    hr.congr fun i => by simp only [b,view_act]; rfl
  have hn : Num Γ (fun i => (b i).n) := h.board.names.total
  apply (Presentation.normalize b r hn w).congr
  intro i
  dsimp only [b]
  rw [view_act]
  exact congrArg (Solvable.reply (action (q i).a))
    (GI.Service.Domain.Ordered.map_eq _ ((ok i).trans (q i).reply.sound.symm))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
