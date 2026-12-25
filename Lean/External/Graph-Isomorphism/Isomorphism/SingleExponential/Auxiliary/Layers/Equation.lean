module

public import GIReduce.Auxiliary.SingleExponential.Layers.Tower
public import GIReduce.Auxiliary.Residue.Coefficients
public import Isomorphism.SingleExponential.Auxiliary.History.Equation

@[expose] public section

/-!
# The radical tower for a balanced record

We use the dimension of the original common algebra as the public
clock. A smaller current algebra has smaller nilpotence index as well.
The scan tests the residue and then at most that many radical layers.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM.Equation

open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.Common.Regular Module

variable (k : Equation) (r : k.Ready)

abbrev leftFamily := r.2.val.source k.d
abbrev rightFamily := r.2.val.opposite k.d
abbrev targetUnit := r.2.val.unit
abbrev claim := Covered (k.leftFamily r) (k.rightFamily r) (k.targetUnit r)
abbrev stage := layer (k.leftFamily r) (k.rightFamily r)

theorem final_claim (h : k.claim r (k.t+1)) : k.T = Set.univ := by
  let _ := Module.Finite.of_basis r.2.val.current.2
  have bound : finrank k.F r.1 ≤ k.t+1 := by
    rw [finrank_eq_card_basis r.2.val.current.2,Fintype.card_fin]
    exact r.2.val.width.trans (Nat.le_succ _)
  have all := complete (k.leftFamily r) (k.rightFamily r) (k.targetUnit r) bound h
  exact Set.eq_univ_of_forall fun g => (r.2.val.translates k.d g).mpr (all g)

theorem every_claim (h : k.T = Set.univ) (i : ℕ) : k.claim r i :=
  necessary _ _ _ (fun g => (r.2.val.translates k.d g).mp (h.symm ▸ Set.mem_univ g)) i

abbrev BaseTest (Z : Type*) :=
  Trial Z (∀ g, (k.leftFamily r).congruent (k.rightFamily r) (bar k.F) (k.targetUnit r) g)

abbrev HigherTest (Z : Type*) (i : ℕ) :=
  Trial Z (∀ g, (k.leftFamily r).congruent (k.rightFamily r)
    (k.stage r i).after (k.targetUnit r) g)

abbrev tests {Z : Type*} (base : k.BaseTest r Z)
    (higher : ∀ i, i < k.t → k.claim r (i+1) → k.HigherTest r Z i) :
    Scan Z (k.t+1) (k.claim r) :=
  tower (k.leftFamily r) (k.rightFamily r) (k.targetUnit r) base higher

variable (i : ℕ) (h : k.claim r (i+1))

abbrev adjusted := target (k.leftFamily r) (k.rightFamily r) (k.targetUnit r)
  k.d r.2.val.current.2 (r.2.val.firstBasis k.d).2 (r.2.val.secondBasis k.d).2 i h

abbrev matched := lifts (k.leftFamily r) (k.rightFamily r) (k.targetUnit r)
  k.d r.2.val.current.2 (r.2.val.firstBasis k.d).2 (r.2.val.secondBasis k.d).2 i h

theorem next_iff (a : k.G × k.H) :
    (k.leftFamily r).congruent (k.rightFamily r) (k.stage r i).after (k.targetUnit r) a ↔
      (k.matched r i h).exact (k.adjusted r i h) a :=
  advance (k.leftFamily r) (k.rightFamily r) (k.targetUnit r)
    k.d r.2.val.current.2 (r.2.val.firstBasis k.d).2 (r.2.val.secondBasis k.d).2 i h a

theorem required (a : k.G × k.H) (ha : a ∈ k.T) :
    (k.matched r i h).exact (k.adjusted r i h) a :=
  (k.next_iff r i h a).mp ((k.leftFamily r).necessary _ _ ((r.2.val.translates k.d a).mp ha))

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM.Equation
