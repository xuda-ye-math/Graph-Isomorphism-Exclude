module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankQuery
public import Isomorphism.LogSquared.CoordinateRAM.PointLocalCharts

@[expose] public section

/-! # Expose only the chart information available at the equal-rank call -/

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

structure Displayed (Γ : Formula.Context α) (q : α → Query) : Prop where
  board : LightBoard Γ (fun i => (q i).a)
  charts : LocalCharts Γ (fun i => (q i).a)
  sizes : PointBoard.Sizes Γ (fun i => (q i).a)
  radius : Num Γ (fun i => (q i).r)
  allowance : JobTape.Room Γ (fun i => (q i).r)
  field : Nonunit.Visible Γ (p := fun i => (q i).a.p) (fun i => (q i).c)
  n : Num Γ (fun i => (q i).n)
  rank : Num Γ (fun i => (q i).k)
  left : Word Γ (fun i => (q i).frame (q i).left)
  right : Word Γ (fun i => (q i).frame (q i).right)
  move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, HeavyProduct (q (e i)).a.D,
    Scan.Table Δ (fun i => action (q (e i)).a (g i)) →
    ∀ v : ∀ i, (q (e i)).V, Word Δ (fun i => (q (e i)).vector (v i)) →
    Word Δ (fun i => (q (e i)).vector
      ((GI.LogSquared.Positions.Mixed.Chart.productAction (q (e i)).a.D
        (q (e i)).model).act (g i) (v i)))

namespace Displayed
variable (h : Displayed Γ q)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Displayed Δ (q ∘ e) := by
  refine ⟨h.board.pull inc,h.charts.pull inc,h.sizes.pull inc,h.radius.weaken inc,h.allowance.pull inc,
    h.field.weaken inc,h.n.weaken inc,h.rank.weaken inc,
    h.left.weaken inc,h.right.weaken inc,?_⟩
  intro γ Ω f k
  exact h.move (e := e ∘ f) ⟨k.port ∘ inc.port,fun j i =>
    (k.value (inc.port j) i).trans (inc.value j (f i))⟩

theorem trivial (e : ∀ i, (q i).k = 0) : Word Γ (fun i => (q i).output) :=
  (whole h.board.names h.board.tests).congr fun i => ((q i).zeroAnswer (e i)).symm

end Displayed

def Positive : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (t : β → Query), Displayed Δ t →
    (∀ i, 0 < (t i).k) → Word Δ (fun i => (t i).output)

theorem resolve (h : Displayed Γ q) (p : Positive) : Word Γ (fun i => (q i).output) := by
  apply cases_word (bit_isZero h.rank)
  · exact (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩).trivial fun i => i.property
  exact p _ (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
    (fun i => Nat.pos_of_ne_zero i.property)

end Query

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
