module

public import GIReduce.Bound.Ordinary.Linear.Fits

@[expose] public section

/-!
# The residual ordinary problem

An unresolved input has failed two independent tests. The ordinary
intersection on the entire denoted group has a large resistant
section. In the specified kernel there is another such obstruction,
and the quotient left above the processed levels fails a numerical
test for direct submission.
-/

namespace GI.Faithful.Ordinary

open GI.Bound GI.Faithful.Layer

namespace Frame

variable {d : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {c : Rules}

structure Hard (F : Frame j) (hd : 5 ≤ d) (c : Rules) : Prop where
  blocked : j.Obstructed hd
  tooLarge : ¬ F.Fits hd c

namespace Hard

variable (h : F.Hard hd c)

include h

theorem nonsolvable : ¬ Group.IsSolvable j.cover.denote := h.blocked.nonsolvable

theorem unfinished : ¬ F.Reached hd := fun he => h.tooLarge (F.fits_of_reached hd c he)

theorem large : allowance (j := j) hd < Nat.card F.project.range :=
  lt_of_not_ge fun hs => h.unfinished (F.reached_of_small hd hs)

theorem noncyclic : ¬ IsCyclic F.project.range := fun _ => h.unfinished (F.reached_of_cyclic hd)

theorem action : ¬ SolvableSection j.cover.denominator F.kernel :=
  fun hs => h.unfinished (F.reached_of_solvable hd hs)

theorem many (ht : F.topLog ≠ 0) :
    c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) < F.m :=
  lt_of_not_ge fun hs => h.tooLarge (F.fits_of_few hd c ht hs)

theorem index (hm : F.m ≤ c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    (d+2+Nat.clog 2 j.measure)^c.index < (F.question hd).pureTop.topLog :=
  lt_of_not_ge fun hi => h.tooLarge (F.fits_of_small_index hd c hm hi)

def obstruction (h : F.Hard hd c) :
    {z : (F.route hd).last.Found (F.goal hd) //
      allowance (j := j) hd < (F.route hd).last.width z.upper ∧
      (F.route hd).last.NoSolvable z.upper} :=
  (F.route hd).obstruction h.unfinished

end Hard

end Frame

structure Residual (c : Rules) (d : ℕ) (hd : 5 ≤ d) where
  expand (j : Internal d) (F : Frame j) :
    F.Hard hd c → Query (fun z : F.Request c => z.val.Reply) j.Reply

namespace Residual

variable {c : Rules} {d : ℕ} {hd : 5 ≤ d} (A : Residual c d hd)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (h : F.Hard hd c) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F h).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (h : F.Hard hd c) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F h)
      (c.prices.limits (Scales.mk d) j.measure)

end Residual

end GI.Faithful.Ordinary
