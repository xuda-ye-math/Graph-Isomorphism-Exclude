module

public import Isomorphism.First.Enumeration.Mixed.Policy

@[expose] public section

/-!
# The three counters charged to a mixed frame

Only the order of the actual supported group is needed to stop
the regular orbit enumeration. Using the product of the maximum
local order across all positions would lose the width estimate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local.Policy

open GI.Position.Batches.Mixed GI.Primitive GI.Position.BudgetTest

variable {ι P G F : Type} {s ℓ : ℕ} [Group G] [DecidableEq ι] [Field F]
    (p : Policy ι P s ℓ) (N : Node.{0} G ι P F (ℓ+height s))

private theorem cube (hl : 0 < ℓ) (c : ℕ) (hc : c ≤ 2*localScale+245) :
    c * (ℓ+height s)^3 ≤ ((2*localScale+245)*4097)*(s+ℓ^3) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul hc ((Nat.le_add_left _ _).trans (local_cube _ hl))

variable [DecidableEq P] [Finite G] (hl : 0 < ℓ) (hg : Valid p N)
    (hn : N.degree ≤ 2^(ℓ+height s)) (B : Finset N.X) (hb : B ∈ (rule p N).p.points)

include hl hg hn hb in
theorem rows : Nat.card (N.A.batch B) ≤ bound p ∧ 48^B.card ≤ bound p ∧
    2^charge B.card (ℓ+height s) ≤ bound p := by
  cases p with
  | some A =>
    obtain ⟨h₁,h₂,h₃⟩ := A.rows hg B hb
    exact ⟨h₁.trans A.room_le,h₂.trans A.room_le,h₃.trans A.room_le⟩
  | none =>
    let t := ℓ+height s
    have ht : 0 < t := Nat.add_pos_left hl _
    have hm : B.card ≤ t^2+t := (N.local_size ht B hb).2.1
    have hk := (Finset.card_le_univ B).trans hn
    have h : t ≤ t^2 := Nat.le_self_pow (by decide) _
    have he : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
    refine ⟨(N.A.batch_size B t N.R.sizes).trans
      ((cap_le hm hk).trans (Nat.pow_le_pow_right (by decide) ?_)),?_,?_⟩
    · refine le_trans ?_ (cube hl 4 (by omega))
      change 2*t*(t^2+t) ≤ 4*t^3
      nlinarith only [he]
    · refine (Nat.pow_le_pow_left (by decide : 48 ≤ 2^6) _).trans ?_
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left _ hm).trans (le_trans ?_ (cube hl 12 (by omega))))
      change 6 * (t^2+t) ≤ 12 * t^3
      omega
    · exact Nat.pow_le_pow_right (by decide) ((local_price ht hm).trans
        ((Nat.mul_le_mul_left _ he).trans (cube hl localConstant (by unfold localScale; omega))))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local.Policy
