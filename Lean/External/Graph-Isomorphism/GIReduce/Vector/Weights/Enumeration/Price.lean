module

public import GIReduce.Vector.Weights.Enumeration.Accounting

@[expose] public section

/-!
# A common clock for the ordinary mixed machine

The clock covers both the total number of executed requests and
the largest enumeration, cut and row test at every visited frame.
Only the permutation scan adds a factor involving d times its logarithm.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector.Enumeration

open GI.Selection GI.Primitive BudgetTest

def factor := State.totalFactor + 24 * letterFactor

def price (w : ℕ) (s : Scales) := 2^(factor * (w + s.d*s.r))

theorem frame_le {D t w : ℕ} (s : Scales) (hd : 2 ≤ s.d) (hn : D ≤ w)
    (ht : t ≤ 100000*s.r^2) :
    frameLog D s t ≤ workFactor vectorConstant * (w+s.d) + extra s := by
  refine le_trans ?_ (Nat.add_le_add_right (work_exponent s hd hn ht vectorConstant) _)
  unfold frameLog workLog test
  omega

namespace Guide

variable {P ι : Type} {t : ℕ} (A : Guide ι P t)

theorem degree_le : A.W.D ≤ A.weight := A.size.ge.trans (omega_lower _)

theorem clock_le : A.clock ≤ price A.weight A.W.s := by
  unfold clock price
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_left
    (frame_le _ (le_trans (by decide) A.W.hd) A.degree_le A.W.scale) _).trans ?_
  rw [← add_assoc,← add_mul,factor,add_mul State.totalFactor,extra]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ A.W.s.r_pos) _))
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem room_le : A.room ≤ A.clock :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

theorem threshold : 2^t ≤ A.room :=
  Nat.pow_le_pow_right (by decide) (by unfold frameLog workLog; omega)

variable {G F : Type} [Group G] [DecidableEq ι] [Field F] [DecidableEq P]
    {N : Node.{0} G ι P F t} (g : A.Good N)

include g

theorem rows [Finite G] (B : Finset N.X) (hb : B ∈ (A.rule N).p.points) :
    Nat.card (N.A.batch B) ≤ A.room ∧
      48^B.card ≤ A.room ∧ 2^charge B.card t ≤ A.room := by
  obtain ⟨T,hT⟩ := g.tracked
  let z : State.{0} G P F A.W := ⟨N,T,g.size,g.widths⟩
  change B ∈ (A.rule z.N).p.points at hb
  rw [A.rule_eq z hT] at hb
  refine ⟨(batch z B hb).trans (Nat.pow_le_pow_right (by decide) ?_),
    (cut z B).trans (Nat.pow_le_pow_right (by decide) ?_),Nat.pow_le_pow_right (by decide)
      ((tests z B hb).trans ?_)⟩ <;> unfold frameLog workLog
  · unfold volumeLog
    omega
  all_goals omega

end Guide

end GI.Position.Batches.Mixed.Vector.Enumeration
