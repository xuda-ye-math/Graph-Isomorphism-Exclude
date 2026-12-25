module

public import GITheory.LogSquared.Positions.MoveCFSG
public import GITheory.LogSquared.Positions.Widths

@[expose] public section

/-!
# Paying for a simple product across all fixed matrix positions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement Module
variable {G I J : Type} [Group G] [Fintype I] (A : Named G I)
    {T : J → Type} [∀ j, Group (T j)] (π : G →* ∀ j, T j)

def Gap {Q : Type} [Group Q] (q : G →* Q) (k : ℕ) : Prop :=
  ∀ H : Subgroup G, Group.IsPerfect H → ¬ H ≤ q.ker → k ≤ A.movement H

def linearCost := ∑ i, Nat.clog 2 (finrank (A.E i) (A.V i)) * finrank (A.E i) (A.V i)
def squareCost := ∑ i, finrank (A.E i) (A.V i) * A.width i

def countRate := 2*Family.cap*RankLayer.exponent
def orderRate := Family.cap*(2*Family.cap*((2*RankLayer.exponent)^2*4*RankLayer.scale))

variable [Fintype J] [∀ i, Finite (A.E i)] [Finite G]
    [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)]

theorem gap_price (main : CFSG) (hp : Surjective π) {k : ℕ} (h : A.Gap π k) :
    k * Fintype.card J ≤ countRate * A.linearCost ∧
    k * (∑ j, Nat.clog 2 (Nat.card (T j))) ≤ orderRate * A.squareCost := by
  obtain ⟨B,_,hn,hu⟩ := simultaneous main π hp
  have hd (j : J) : k ≤ A.movement (B j) :=
    h _ (hu.perfect j) (fun he => hn j (fun x hx =>
      congrFun (MonoidHom.mem_ker.mp (he hx)) j))
  let _ : ∀ i, Finite (A.V i) := fun i => Module.finite_of_finite (A.E i)
  constructor
  · have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd j)
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_comm] at h₁
    refine h₁.trans ?_
    simp only [movement,linearCost,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    refine (hu.sums (A.action i)).1.trans_eq ?_
    unfold countRate
    ring
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hd j)).trans ?_
  simp only [movement,squareCost,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [mul_comm (amount (A.action i) _)]
  refine (hu.sums (A.action i)).2.trans_eq ?_
  unfold orderRate width
  ring

end Named

end GI.LogSquared.Positions
end

