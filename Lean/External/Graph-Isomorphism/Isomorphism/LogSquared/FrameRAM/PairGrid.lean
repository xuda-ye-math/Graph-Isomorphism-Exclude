module

public import Isomorphism.LogSquared.FrameRAM.PairMeasure
public import Isomorphism.LogSquared.FrameRAM.MarkBranch

@[expose] public section

/-! # Count every displayed occurrence even when two rows coincide -/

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

variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group}

structure Grid (D : b.node.Book l) (w : b.Hit) where
  run : ∀ x (j : w.Column D x), PairRun D w x (w.turn D x j)

namespace Grid
variable (g : Grid D w)

def matrix := w.solutions D (fun x j => (g.run x j).result)

abbrev places (D : b.node.Book l) (w : b.Hit) : List (Σ x, w.Column D x) :=
  (roster (b := b) D).flatMap fun x =>
    (List.finRange (w.turns D x).length).map (Sigma.mk x)

theorem places_requests (D : b.node.Book l) (w : b.Hit) :
    (places D w).map (fun q => (q.1, w.turn D q.1 q.2)) = requests D w := by
  unfold places requests
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro x _
  rw [List.map_map]
  change (List.finRange (w.turns D x).length).map
    ((fun t => (x,t)) ∘ (w.turns D x).get) = _
  rw [← List.map_map,← List.ofFn_eq_map,List.ofFn_get]

def bill (q : Σ x, w.Column D x) : FrameTree.Ticket b.node.axes × List ℕ :=
  ((b.B, q.1.val, (b.marks.act q.1 (w.turn D q.1 q.2)).val), (g.run q.1 q.2).dims)

def bills := (places D w).map g.bill

theorem length : g.bills.length ≤ (roster (b := b) D).length^2 := by
  have h := congrArg List.length (places_requests D w)
  rw [List.length_map] at h
  rw [bills,List.length_map,h]
  exact requests_length D w

end Grid

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
