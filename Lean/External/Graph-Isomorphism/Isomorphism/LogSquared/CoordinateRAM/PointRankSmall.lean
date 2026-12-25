module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankScan

@[expose] public section

/-! # Return the complete coset on an affordable product including empty frames and failures -/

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
def Computed (Γ : Formula.Context α) (q : α → Query) : Prop :=
  ∃ r : ∀ i, Option (GeneratorCoset (HeavyProduct (q i).a.D)),
    Word Γ (fun i => Solvable.reply (action (q i).a) (r i)) ∧
    ∀ i, answers (r i) = (q i).wanted

theorem scan (h : Displayed Γ q) {m : α → ℕ} (hm : Num Γ m)
    (small : ∀ i, Nat.card (HeavyProduct (q i).a.D) ≤ m i) : Computed Γ q := by
  let l := fun i => (q i).accepted (m i)
  have hn : Num Γ (fun i => (q i).view.n) := h.board.names.total
  refine ⟨fun i => Presentation.digest (l i),?_,?_⟩
  · apply (Presentation.digest_read (fun i => (q i).view) l hn (filterList h hm small)).congr
    intro i
    simp only [view_act]
    rfl
  intro i
  refine Eq.trans (Presentation.digest_exact (r := (q i).reply.answer) (l i) ?_) (q i).reply.sound
  intro g
  rw [(q i).reply.sound]
  exact accepted_iff (q i) (m i) (small i) g

theorem computed_iff : Solves ↔ ∀ {β : Type} {Δ : Formula.Context β} (t : β → Query),
    Displayed Δ t → (∀ i, 0 < (t i).k) → Computed Δ t := Iff.rfl

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
