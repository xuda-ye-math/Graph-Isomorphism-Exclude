module

public import GIReduce.LogSquared.Positions.TreePassiveRoundParameters

@[expose] public section

/-!
# Lift a comparison on the actual subgroup to the next tuned frame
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

local notation "newBudget" => nextLimits z k b (pairMass P ι D)
local notation "matrixData" => nextPanel v q hq P ι hi D h main gap hs

variable {Z : Type} [Fintype Z] [DecidableEq Z] {d : ℕ} {α : Type}
    (u : Cyclic (ZMod p) (Full (fun i => (D i).position) Z) d α)
    (sol : Group.IsSolvable (perm u.incl).toPerm.range)

abbrev pairedChild : Instance p Z newBudget := ⟨matrixData,d,α,u⟩

local notation "target" => pairedChild v q hq P ι hi D h main gap hs u

omit [Fintype Z] [DecidableEq Z] in
theorem paired_tuned : (target).Tuned :=
  (target).tuned_of_cut (by change 1 ≤ nextRadius z.r; unfold nextRadius; omega) rfl

omit [Fintype Z] [DecidableEq Z] in
theorem next_small (i : (matrixData).I) : Small b ((matrixData).T i) :=
  paired_small v q hq P ι D hs i

omit [Fintype Z] [DecidableEq Z] in
include sol in
theorem child_small : Small b (target).q.H := by
  let _ : Group.IsSolvable (perm (target).q.incl).toPerm.range := sol
  exact (target).smallGroup (next_small v q hq P ι hi D h main gap hs) Small.of_solvable

variable {R : Encoding p}

def enterFrame {x : Limits} (c : Instance p Z x) (he : x.t = z.t)
    (ha : Group.IsSolvable (perm c.q.incl).toPerm.range)
    (change : Projection v c.P (pairRate k)) (coords : Bases c)
    (data : 0 < c.d → R c) : Landing R v (pairRate k) :=
  let _ := ha
  ⟨Z,x,c,he,change,coords,data⟩

def pairedLanding (U : Bases target)
    (code : Small b (target).q.H → (target).Tuned → 0 < d → R target) : Landing R v (pairRate k) := by
  refine enterFrame (R := @R) (k := k) (Z := Z) (x := newBudget) v target ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact sol
  · exact nextPrice v q hq P ι hi D h main gap hs
  · with_reducible exact U
  · exact code (child_small v q hq P ι hi D h main gap hs u sol)
      (paired_tuned v q hq P ι hi D h main gap hs u)

end Passive

end Mixed
end GI.LogSquared.Positions
end

