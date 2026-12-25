module

public import GITheory.LogSquared.Positions.MixedFamily
public import GITheory.LogSquared.Positions.UpperFixed

@[expose] public section

/-!
# Comparing the two movement bills on the original modules
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement Module
variable {G I J D : Type} [Group G] [Fintype I] (A : Named G I)
    {T : J → Type} [∀ j, Group (T j)] {π : G →* ∀ j, T j}
    {s r : ℕ}

/-- Each action factors through a small permutation domain.
The domains may differ and their kernels need not be trivial. -/
def Observed (s : ℕ) : Prop :=
  ∀ i, ∃ (X : Type) (_ : Finite X) (u : G →* Equiv.Perm X),
    Nat.card X ≤ 2^s ∧ u.ker ≤ (A.action i).vectors.toPerm.ker

def SplitGap [Fintype D] (L : Named G D) (r s : ℕ) : Prop :=
  ∀ H : Subgroup G, Group.IsPerfect H → H ≠ ⊥ →
    r ≤ A.movement H ∨ r*s^2 ≤ L.movement H

variable [Fintype J] [∀ i, Finite (A.E i)] {B : J → Subgroup G} {W : J → ℕ}
    {R : J → Subgroup (∀ j, T j)}
    (h : Uniform π R W Family.cap Family.cap B)

include h in
theorem totals : (∑ j, A.movement (B j)) ≤ countRate * A.linearCost ∧
    (∑ j, W j * A.movement (B j)) ≤ orderRate * A.squareCost := by
  let _ : ∀ i, Finite (A.V i) := fun i => Module.finite_of_finite (A.E i)
  constructor
  · simp only [movement,linearCost,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    refine (h.sums (A.action i)).1.trans_eq ?_
    unfold countRate
    ring
  simp only [movement,squareCost,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  refine (h.sums (A.action i)).2.trans_eq ?_
  unfold orderRate width
  ring

theorem light_total (ho : A.Observed s) (hv : Visible B W Family.cap Family.cap r) :
    (∑ j, W j * A.movement (B j)) ≤ Family.cap*s*r*countRate * A.linearCost := by
  let _ : ∀ i, Finite (A.V i) := fun i => Module.finite_of_finite (A.E i)
  simp only [movement,linearCost,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨X,hX,u,hx,hu⟩ := ho i
  refine (hv u hx (A.action i) hu).trans_eq ?_
  unfold countRate
  ring

end Named

end GI.LogSquared.Positions
end

