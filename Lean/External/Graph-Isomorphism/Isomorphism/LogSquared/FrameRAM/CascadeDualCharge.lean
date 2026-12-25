module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualPrice

@[expose] public section

/-! # Complementary occurrences and the final surviving coset share one price -/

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

open DualAxis FrameTree FrameTree.Levels
namespace Dual
namespace Rate
variable (x : Rate) (h : Bits)
abbrev stamp := Shell.mk h x.factor

theorem positive : 0 < x.factor :=
  Nat.mul_pos (Nat.add_pos_left (by decide) _) (Nat.pow_pos (by decide))

theorem minimum {v : Node} (pos : 0 < v.v.d) : 1 ≤ x.price v :=
  (budgetPositive pos).trans (Nat.le_mul_of_pos_left _ x.positive)

theorem finish {v : Node} (pos : 0 < v.v.d)
    {s d : List Ticket} {n : ℕ}
    (hs : debit s ≤ n)
    (hbudget : Filters.price v 0 + n ≤ v.v.budget 0)
    (hd : debit d ≤ x.balance v) :
    1 + debit (s.map (x.stamp h).stamp ++ d) ≤ x.price v := by
  have eq : debit (s.map (x.stamp h).stamp ++ d) = x.factor * debit s + debit d := by
    have m := (x.stamp h).bill s
    unfold debit at m ⊢
    rw [List.map_append,List.sum_append,m]
  rw [eq, Nat.add_left_comm, Nat.add_comm _ (1+_)]
  apply (Nat.add_le_add ((Nat.add_le_add_left hd 1).trans (x.strict v pos))
    (Nat.mul_le_mul_left x.factor hs)).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ hbudget

theorem enough {v : Node} {L : List v.v.P.I} {n : ℕ}
    {s : Cursor v L n → List Ticket} {g : v.Filters L n} {r : Root}
    (paid : ∀ q, Paid r (s q) (priceAt v L n q (g q.1 q.2)))
    (pos : 0 < v.v.d) (acc : Filters.Accounted g)
    {d : List Ticket} (hd : debit d ≤ x.balance v) :
    (∀ t ∈ actual s g, Valid r t) ∧
      1 + debit ((actual s g).map (x.stamp h).stamp ++ d) ≤ x.price v := by
  have u := listCost paid (List.finRange (Support.words L.length n).length)
  exact ⟨u.1,x.finish h pos u.2 (acc.total 0) hd⟩

end Rate
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
