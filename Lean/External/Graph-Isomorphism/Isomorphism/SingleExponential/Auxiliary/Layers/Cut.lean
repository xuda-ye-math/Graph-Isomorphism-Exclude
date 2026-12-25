module

public import GIReduce.Auxiliary.SingleExponential.Layers.Barrier
public import Isomorphism.SingleExponential.Auxiliary.Radical.Obstruction
public import Isomorphism.SingleExponential.Auxiliary.Basis.Translate
public import Isomorphism.SingleExponential.Auxiliary.History.Obstacle

@[expose] public section

/-!
# A strict cut from a nonsemisimple matched algebra

Each source row is multiplied on the right by the residue of the
identity lift. Both lists stay in the same basis, including in the
presence of zero or dependent rows.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Layers

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev Anchor := (k.leftFamily r).Origin (k.rightFamily r) (k.targetUnit r)
  (k.stage r j).before

def cutAt (z : k.Anchor r j) (o : k.ObstacleRows r j) : k.Obstacle (k.asCurrent r) where
  W := k.residueRing r
  π := k.reduction r
  onto := bar_surjective
  b := k.residueBasis r
  l := o.list
  s := o.list.map (LinearMap.mulRight k.F (k.reduction r z.left.val))
  proper := o.proper
  necessary := by
    intro i l p q hi hl hp hq he
    obtain ⟨hx,hy,eq⟩ := r.2.val.pair k.d hi hl hp hq he
    rw [Coordinates.rowSpan_image]
    exact barrier (a := (i,l)) z o hx hy eq

end Equation

namespace RecordView

variable {α : Type} {Γ : Formula.Context α} {k : α → Equation}
    {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

theorem expose {j : α → ℕ} (hj : Num Γ j)
    (z : ∀ i, (k i).Anchor (r i) (j i))
    (hz : Word Γ (fun i => vector ((k i).residueBasis (r i)).2
      ((k i).reduction (r i) (z i).left.val)))
    (o : ∀ i, (k i).ObstacleRows (r i) (j i))
    (ho : ∀ i, (k i).obstruction (r i) (j i) = .bad (o i)) :
    Exposed Γ k (fun i => (k i).asCurrent (r i))
      (fun i => (k i).cutAt (r i) (j i) (z i) (o i)) := by
  have v := h.semisimple
  have q := h.obstacle hj o ho
  refine ⟨h.residue,q,?_⟩
  exact movedRows v (fun i => (o i).list) (fun i => (k i).reduction (r i) (z i).left.val) q hz

end RecordView
end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
