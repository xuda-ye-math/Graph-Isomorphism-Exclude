module

public import Isomorphism.LogSquared.FrameRAM.CascadeSweep
public import Isomorphism.LogSquared.FrameRAM.SweepReserve

@[expose] public section

/-! # The potential pays for each stored call at its actual batch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}
variable {v : Node} {z : Root} {L : List v.v.P.I} {n : ℕ}
  {s : Cursor v L n → List Ticket} {g : v.Filters L n}

theorem pricePositive (pos : 0 < v.v.d) : 1 ≤ Filters.price v 0 :=
  Nat.mul_pos (pow_pos pos 2) (pow_pos (by decide : 0 < 2) _)

theorem budgetPositive (pos : 0 < v.v.d) : 1 ≤ v.v.budget 0 :=
  Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (pricePositive pos)

variable (paid : ∀ q, Paid z (s q) (priceAt v L n q (g q.1 q.2)))
include paid

theorem rowCost (j : At v L n) :
    Paid z (atCalls s g j) (((Filters.tickets g j).map (Filters.cost v 0)).sum) := by
  rw [Filters.tickets,List.map_map,Filters.reported,atCalls]
  cases hh : sweep (screens g) j.val
  · exact ⟨by simp,le_rfl⟩
  next c => exact paid (j,c)

theorem listCost (U : List (At v L n)) :
    Paid z (U.flatMap (atCalls s g)) (((U.flatMap (Filters.tickets g)).map (Filters.cost v 0)).sum) := by
  induction U with
  | nil => exact ⟨by simp,le_rfl⟩
  | cons j U ih =>
    have r := rowCost paid j
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.sum_append]
    constructor
    · intro t ht
      exact (List.mem_append.mp ht).elim (r.1 t) (ih.1 t)
    · simp only [debit,List.map_append,List.sum_append]
      exact Nat.add_le_add r.2 ih.2

theorem total (pos : 0 < v.v.d) (acc : Filters.Accounted g) :
    (∀ t ∈ actual s g, Valid z t) ∧ 1 + debit (actual s g) ≤ v.v.budget 0 := by
  have u := listCost paid (List.finRange (words L.length n).length)
  exact ⟨u.1,(Nat.add_le_add (pricePositive pos) u.2).trans (acc.total 0)⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
