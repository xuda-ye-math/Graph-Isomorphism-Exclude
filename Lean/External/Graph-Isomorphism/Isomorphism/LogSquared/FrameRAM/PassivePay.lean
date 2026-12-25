module

public import Isomorphism.LogSquared.FrameRAM.PassiveAllowance

@[expose] public section

/-! # Bound every new scan by a fixed power of the initial allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions GI.LogSquared.Models
variable {s w : Profile} {t W j : ℕ} {v : Node}

theorem Budgeted.next {B : ℕ} {u : Node} (main : CFSG)
    (q : Budgeted t W B j v.profile) (h : v.StrictInput) (d : Arrival v u t) :
    Budgeted t W B (j+1) u.profile := by
  rw [d.exact_profile]
  refine ⟨q.toRound.next _ _ _ _ h main d.positive,?_,?_⟩
  · rw [roundSize,mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ q.size)
    have w := d.switch.width d.index
    have r := Nat.pow_le_pow_left (d.switch.radius d.index) 2
    rw [mul_pow] at r
    refine (Nat.add_le_add w r).trans ?_
    rw [add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  rw [roundScan,mul_assoc]
  exact (change_cost d.switch d.index d.positive).trans (Nat.mul_le_mul_left _ q.size)

theorem Budgeted.scales {v : α → Node} {t W B n : α → ℕ}
    (q : ∀ i, Budgeted (t i) (W i) (B i) j (v i).profile)
    (ht : Num Γ t) (lease : Num Γ n) (pay : ∀ i, 2^B i ≤ n i) : Scale Γ v :=
  Scale.of_rate (roundScan j) (ht.congr fun i => (q i).score.1.symm)
    lease pay (fun i => (q i).price)

end Node

end GI.LogSquared.FrameRAM
end
