module

public import GIReduce.Bound.LogSquared.SmallCover

@[expose] public section

/-!
# The residual projection obligation

The comparison of two explicit generator lists is charged even when
it fails. If the marked wreath action is small, compress the two cosets
and recover the answer after a single direct query. This removes all
instances formerly handled by order enumeration.
-/

namespace GI.LogSquared.Project
open GI.Faithful
open GI.LogSquaredBudget (sum)

variable {d k a b : ℕ}

def Large (k n : ℕ) (t : TopQuestion d) :=
  SmallIndex k n t ∧ t.quick = none ∧ d < points t

theorem Large.needs {n : ℕ} {t : TopQuestion d} (h : Large k n t) : NeedsLayers k n t :=
  ⟨h.1,h.2.1,fun ha => h.2.2.not_ge (affordable_points t ha)⟩

structure Residual (d k : ℕ) where
  run (n : ℕ) (t : TopQuestion d) : Large k n t → t.Reply × ℕ

namespace Residual
variable (R : Residual d k) (D : Direct 1) (e : ℕ)

def Correct := ∀ n (t : TopQuestion d) h, t.Good (R.run n t h).1

def Priced (a b : ℕ) := ∀ n t h, (R.run n t h).2 ≤ LogSquaredBudget a b n d

def remaining (n : ℕ) (t : TopQuestion d) (h : SmallIndex k n t) : t.Reply × ℕ :=
  match he : t.quick with
  | some r => (r,0)
  | none =>
    if hs : points t ≤ d then (answer t D hs,scale d^D.fee + (n+2)^e)
    else R.run n t ⟨h,he,Nat.lt_of_not_ge hs⟩

def extend : Project d k where
  run n t h :=
    let z := R.remaining D e n t h
    (z.1,Quick.charge t.left t.right + z.2)

theorem correct (hr : R.Correct) : (R.extend D e).Correct := by
  intro n t h
  change t.Good (R.remaining D e n t h).1
  unfold remaining
  split
  · exact t.quick_good ‹_›
  split
  · exact good t D _
  · exact hr _ _ _

theorem priced (hp : R.Priced a b) :
    (R.extend D e).Priced (0+((D.fee+0)+a)) (5+((0+e+1)+b+1)+1) := by
  intro n t h
  have hq := t.quick_charge.trans (Nat.pow_le_pow_left (h.1.trans (Nat.le_add_right n 2)) 5)
  have hd : scale d ^ D.fee ≤ LogSquaredBudget D.fee 0 n d := by
    rw [LogSquaredBudget.scale,pow_zero,mul_one]
  have hb := sum hd (Exact.ordinary n d e)
  refine sum (hq.trans (Exact.ordinary n d 5)) ?_
  apply le_trans _ (sum hb (le_refl (LogSquaredBudget a b n d)))
  unfold remaining
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_add_right _ _
  · exact (hp _ _ _).trans (Nat.le_add_left _ _)

end Residual
end GI.LogSquared.Project
