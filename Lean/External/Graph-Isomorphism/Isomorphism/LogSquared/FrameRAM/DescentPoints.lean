module

public import Isomorphism.LogSquared.FrameRAM.DescentLift
public import Isomorphism.LogSquared.FrameRAM.DescentPositions

@[expose] public section

/-! # Passive points and individual label tests through the computed parent lift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} (c : ∀ i, Descent (x i))
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

variable (board : Board Γ b l ys)
    (view : Projected Γ D w x t (fun i => numbering (p i) (x i)))
include board view

theorem points : PointsRead Γ (fun i => (c i).child (p i)) ys := by
  refine ⟨board.points.full,board.points.count,?_⟩
  intro β Δ e inc j hj g hg
  have a := (view.pull inc).lift (fun i => (c (e i)).inside (g i)) hg
  apply (board.points.tests inc j hj
    (fun i => ((c (e i)).raise (D (e i)) (w (e i)) (p (e i)) (g i)).val.val) a).congr
  intro i
  exact congrArg bit (propext ((c (e i)).fixes_iff (D (e i)) (w (e i)) (p (e i)) (g i) _))

theorem sites : Sites Γ (fun i => (c i).child (p i))
    (fun i => positions (b := b i) (l i)) := by
  have s := Survive.listed (B := fun i => (b i).B) board.entry.toWeights board.mask
  refine ⟨fun i => Survive.full _ _ (board.entry.full i),Survive.size s,?_⟩
  intro β Δ e inc g j hg hj
  have a := (view.pull inc).lift (fun i => (c (e i)).inside (g i)) hg
  apply (board.entry.idle inc
    (fun i => ((c (e i)).raise (D (e i)) (w (e i)) (p (e i)) (g i)).val.val)
    (fun i => Survive.old (l (e i)) (b (e i)).B (j i)) a (Survive.old_at s inc j hj)).congr
  intro i
  erw [← Survive.index (l (e i)) (b (e i)).B (j i)]
  exact congrArg bit (propext ((c (e i)).quiet_iff (D (e i)) (w (e i)) (p (e i)) (g i) _))

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
