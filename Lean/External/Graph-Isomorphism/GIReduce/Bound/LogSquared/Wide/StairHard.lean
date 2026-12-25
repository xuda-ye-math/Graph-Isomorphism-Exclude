module

public import GIReduce.Bound.LogSquared.Wide.StairQuery

@[expose] public section

/-!
# What remains after the cheap comparison layers

The unsuccessful test witnesses a large section with nonsolvable
action. A nontrivial top also forces many local slots. These facts
do not use a class bound on the presenting denominator.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Stair
open GI.Faithful GI.Bound GI.Faithful.Ordinary GI.Faithful.Layer
variable {d w p e : ℕ} {j : Internal d} {c : Rules} (F : Frame j) (hd : 5 ≤ d)

structure Hard (c : Rules) : Prop where
  residual : Origin.Residual F c hd
  missed : ¬ Fits F hd c

namespace Hard
variable {F hd} (r : Hard F hd c)

include r

theorem unfinished : (route F hd).last.group ≠ F.kernel :=
  fun h => r.missed (fits_of_reached F hd h)

theorem action : ¬ SolvableSection j.cover.denominator F.kernel :=
  fun h => r.unfinished ((route F hd).reached_of_solvable h)

theorem large : cap j hd < Nat.card F.project.range := by
  by_contra! h
  apply r.unfinished
  apply (route F hd).reached_of_small
  rw [F.width]
  exact h

theorem narrow (hm : F.m ≤ c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)) :
    F.topLog = 0 ∧ (d+2+Nat.clog 2 j.measure)^c.index < upper F hd := by
  have h : upper F hd ≤ (F.topCount hd + F.meanCount hd + 1) *
      c.ambient.eval (d+2) (Nat.clog 2 j.measure+1) := by
    rw [F.topCount_eq,F.meanCount_eq,Nat.add_assoc,Nat.add_mul]
    apply (upper_le F hd).trans
    apply F.logOrder_bound.trans
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _
      (c.ambient.pos (by omega) (Nat.succ_pos _))) ?_
    rw [Nat.mul_comm (F.mean+1)]
    exact F.kernelLog_mean.trans (Nat.mul_le_mul_right _ hm)
  have q : ¬ (F.topCount hd = 0 → upper F hd ≤ (d+2+Nat.clog 2 j.measure)^c.index) :=
    fun hq => r.missed ⟨h,hq⟩
  rw [F.topCount_eq] at q
  exact ⟨by by_contra hn; exact q (fun h₀ => (hn h₀).elim),lt_of_not_ge (fun hi => q (fun _ => hi))⟩

theorem many (ht : F.topLog ≠ 0) : c.ambient.eval (d+2) (Nat.clog 2 j.measure+1) < F.m :=
  lt_of_not_ge fun hm => ht (r.narrow hm).1

end Hard

def obstacle (r : Hard F hd c) :
    {z : (route F hd).last.Found (F.goal hd) //
      cap j hd < (route F hd).last.width z.upper ∧ (route F hd).last.NoSolvable z.upper} :=
  (route F hd).obstruction r.unfinished

end GI.LogSquared.Wide.Stair
