module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCount

@[expose] public section

/-!
# Instantiate all integer cutoffs for the new positions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree

def limitsAt (r t e A : ℕ) : Limits where
  r := r
  t := t
  a := e
  M := cutoff A (r*(t+1)) e
  pos := cutoff_pos _ _ _
  fits := cutoff_cap _ _ _

def pairMass := ∑ i, Nat.clog 2 (Nat.card (D i).position)

def nextLimits (z : Limits) (k b A : ℕ) :=
  limitsAt (nextRadius z.r) z.t (pairRate k * b) A

local notation "newBudget" => nextLimits z k b (pairMass P ι D)

omit [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include q hq P ι hi D main gap in
theorem next_width (i : I) : w i ≤ nextRadius z.r :=
  ((retained_width v q hq P ι hi D main gap).1 i).trans (by unfold nextRadius; omega)

def nextPanel : Panel newBudget :=
  pairedPanel D h newBudget (paired_cap v q hq P ι D h hs)
    (next_width v q hq P ι hi D main gap) (retained_count v q hq P ι hi D main gap)

def nextPrice : Projection v (nextPanel v q hq P ι hi D h main gap hs) (pairRate k) :=
  selectedPrice v q hq P ι hi D h newBudget (paired_cap v q hq P ι D h hs)
    (next_width v q hq P ι hi D main gap) (retained_count v q hq P ι hi D main gap)

end Passive

end Mixed
end GI.LogSquared.Positions
end

