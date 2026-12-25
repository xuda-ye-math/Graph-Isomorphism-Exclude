module

public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Options

@[expose] public section

/-!
# All marks as a single panel row

The doubled mark count fits the sum of the simple block weights.
The sum is at most twice the maximum local order logarithm, by
the supporting slot estimate at the initial vector entry.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Quartic

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d s n e m : ℕ}
    {D : Window Q 1 n} (P : Panel D G) (B : Panel D H)
    (M : Numbered d (s+n) G) (N : Numbered d (s+n) H) (U : Numbered d s Q)
    {j : Internal d} {R : Frame j} {t : Raised.Plan}

theorem aggregate_priced (hd : 5 ≤ d) (ha : 126 ≤ t.a)
    (budget : Mixed.Budget t e) (allotted : Raised.Late.Available t (lateTable t) j)
    (hs : s ≤ (OrbitSolver.domain t).eval (Scales.mk d).P j.measure)
    (hm : m ≤ 2 * R.maxLog) (hw : 2*n ≤ m * (Scales.mk d).P^(33+t.a))
    (ht : Nat.clog 2 (Nat.card Q) ≤ R.topLog + CurrentTop.parameter d j.measure ^ t.depth) :
    (P.paired B M N U).FocusOptions R t.rules t.rates
      (Raised.width t.a (OrbitSolver.domain t)) n ∧
    (Paired.work t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).F
      j.measure ≤ work t j / 6 ∧
    (Input.linkedCalls t.rates (Raised.width t.a (OrbitSolver.domain t))).eval (Scales.mk d).P
      j.measure ≤ calls t j / 6 := by
  have hL := j.min_measure.trans (budget.self_raised R).measure
  have hk := ((by decide : 1 ≤ 16).trans hL).trans
    (Nat.le_self_pow (by decide : 13*12 ≠ 0) _)
  have hh := hw.trans (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_assoc] at hh
  have hn := (Nat.le_of_mul_le_mul_left hh (by decide : 0 < 2)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine P.reached_priced B M N U hd ha budget allotted hs hk hn ht (one_mul n).symm ?_
  intro i
  exact (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun z => D.owner z = i))).trans
    (Nat.card_fin _).le

end GI.Faithful.Linked.Panel
