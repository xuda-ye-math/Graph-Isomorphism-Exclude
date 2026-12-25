module

public import Isomorphism.First.Quartic.Ordinary.RowReturn.Scatter
public import GIReduce.Bound.Height.Joined.Answer
public import GIMachine.Quartic.Aligned.Joined.Control

@[expose] public section

/-!
# Final decoding for both measured row stages

The early state uses pairs with equal top coordinates. The late state
uses the larger direct product. Their visible joint images agree with
the same pair of block actions. Thus the identical pullback and scatter
formulas apply after forgetting the respective subgroup tags.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Measured

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked GI.Faithful.Linked.Presented
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Measured Γ x) (o : First.Quartic.Inflation.Affine.Height.Operations)

include h o

theorem early (z : ∀ i, Answer (((x i).s.left (x i).w).Pairs ((x i).s.right (x i).w)))
    (hz : Word Γ (fun i => QuarticJoined.reply
      (((x i).s.left (x i).w).pairNumbered ((x i).s.right (x i).w)) (z i))) :
    Word Γ (fun i => reply (x i).s (x i).w
      (((x i).s.left (x i).w).recover ((x i).s.right (x i).w) (z i))) := by
  let A := fun i => (x i).s.left (x i).w
  let B := fun i => (x i).s.right (x i).w
  have hp := Paired.project (fun i => (x i).square) (fun i => (A i).forget (B i))
    (fun i => ((A i).pairNumbered (B i)).action) z (fun _ => rfl) hz
  exact h.scatter _ (h.pull o _ hp)

theorem late (z : ∀ i, Answer (((x i).s.left (x i).w).Product ((x i).s.right (x i).w)))
    (hz : Word Γ (fun i => QuarticJoined.reply
      (((x i).s.left (x i).w).covers ((x i).s.right (x i).w)) (z i))) :
    Word Γ (fun i => reply (x i).s (x i).w
      (((x i).s.left (x i).w).returnPairs ((x i).s.right (x i).w) (z i))) := by
  let A := fun i => (x i).s.left (x i).w
  let B := fun i => (x i).s.right (x i).w
  have hp := Paired.project (fun i => (x i).square) (fun i => (A i).projectPair (B i))
    (fun i => ((A i).covers (B i)).action) z (fun _ => rfl) hz
  exact h.scatter _ (h.pull o _ hp)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Measured

