module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTerminal

@[expose] public section

/-!
# Charge actual child weights on the adaptive product-change trace
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y]

open FrameTree.Levels
variable (main : CFSG) (ht : 0 < t) (go : RoundSolver R C t W (j+1))
    (v : Instance p Y z) (h : Gap (named v.P.L v.q.incl) ⊤ z.t)
    (r : InRound t C W j v.P) (s : Switch R v C)

def Switch.calls := s.plan.requests (s.call main ht go v h r)

theorem Switch.dimensions :
    let l := s.calls main ht go v h r
    let d := fun i => (s.next i).child.d
    (l.map d).sum ≤ 2^s.bound * v.d ∧
    (∀ i ∈ l, d i ≤ v.d) ∧
    (l.map fun i => d i ^ 2).sum ≤ 2^(2*s.bound) * v.d^2 := by
  intro l d
  have hd := s.total (s.call main ht go v h r)
  refine ⟨hd,s.small _,(sum_squares l d).trans ((Nat.pow_le_pow_left hd 2).trans_eq ?_)⟩
  rw [mul_pow,← pow_mul,Nat.mul_comm s.bound 2]

theorem Switch.weights (a : ℕ) (bill : s.Job → Bill)
    (hb : ∀ i ∈ s.calls main ht go v h r, (bill i).weight ≤ (s.next i).child.d ^ 2 * 2^a) :
    (((s.calls main ht go v h r).map bill).map Bill.weight).sum ≤
      2^(2*s.bound) * (v.d^2 * 2^a) :=
  transfer _ bill (fun i => (s.next i).child.d) _ _ _ (s.dimensions main ht go v h r).1 hb

end Passive

end Mixed
end GI.LogSquared.Positions
end

