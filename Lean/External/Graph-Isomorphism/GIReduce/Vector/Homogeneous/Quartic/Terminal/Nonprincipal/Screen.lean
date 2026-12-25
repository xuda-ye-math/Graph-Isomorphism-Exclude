module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Price
public import GIReduce.Bound.Ordinary.Elementary.Ledger
public import GIReduce.Bound.Ordinary.TopPrincipal.Request
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Tables

@[expose] public section

/-!
# Pricing the screen on an arbitrary affine frame

The orbit cap uses the old local scale so the original cell and
classification routines keep their precise domains. The work account
uses the quartic scale. Request counts are separate.
-/

namespace GI.Vector.Homogeneous.Terminal.Nonprincipal

open GI.Faithful GI.Tables GI.Bound GI.Quartic
open GI.Vector.Affine.Job.Seed

def scanPrice : Monomial := ⟨30,30⟩

def tailWork (a : ℕ) (wp wt : Monomial) : Monomial := wp.plus ((fullTablePrice a).plus wt)

def simpleWork (a : ℕ) (wp wt : Monomial) : Monomial := scanPrice.plus (tailWork a wp wt)

def simpleCalls (cp ct : Monomial) : Monomial := cp.plus ct

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : Affine.Frame.{0,0} p P d} {x : Affine.Job M}

def scanFee (o : x.Screen (projectedCap d n)) :=
  M.orbitFee (projectedCap d n) + M.originFee + (o.rounds + o.sections)

theorem scan_priced (hd : 5 ≤ d) (hz : M.Bounds n) (o : x.Screen (projectedCap d n)) :
    scanFee o ≤ scanPrice.eval (workScale d) n := by
  apply le_trans _ (old_eval_le hd scanPrice n)
  change _ ≤ (Scales.mk d).F ^ 30 * n ^ 30
  rw [← Nat.mul_pow]
  have hx : n ≤ projectedCap d n := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h₂ := ((by decide : 2 ≤ 16).trans hz.large).trans hx
  have hP := Nat.pow_le_pow_left (hz.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hP
  have hr := o.length.trans hP
  have ht := o.bound.trans (Size.mul hr (Size.plus h₂ hP (Size.one (by omega : 1 ≤ projectedCap d n))))
  exact Size.plus h₂ (Size.plus h₂ (Affine.Frame.orbit_fee hz) (Affine.Frame.origin_fee hz))
    (Size.plus h₂ hr ht)

end GI.Vector.Homogeneous.Terminal.Nonprincipal
