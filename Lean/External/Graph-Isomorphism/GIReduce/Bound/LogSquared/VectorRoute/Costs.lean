module

public import GIReduce.Bound.LogSquared.VectorRoute.Service

@[expose] public section

/-!
# Paying for chief descent once per vector transporter
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)

variable (hg : g.measure ≤ Cost.extent j e ^ 10)
    (hb : N.Bounds (g.single hd).measure)

include hg in
theorem single :
    (g.single hd).measure ≤ Cost.extent j e ^ 130 :=
  ((g.single_size hd).trans (Nat.pow_le_pow_left hg 13)).trans_eq (Nat.pow_mul _ 10 13).symm

def setupRate (e : ℕ) := rate e 0 33
def vectorWork (e : ℕ) (r : Tables.Rates) (w b m : ℕ) := setupRate e + topWork r w b m + 1

include hg hb hr hf in
omit [DecidableEq P] in
theorem charge (F : Frame g) (L : GI.Vector.Affine.Frame.Chief.Descent N) :
    L.charge + fee +
      (N.dimension^2*Cost.workFee j m + Cost.workFee j (Hierarchy.exponent r w b)) ≤
      Cost.workFee j (vectorWork e r w b m) := by
  have hs := (scan_charge hb L).trans (reprice hg hd _ _)
  have hm := hb.dimension.trans (within (single hg) (by decide))
  have hx := work_bound (F := F) (m := m) fee r hf hr hg
  have ha := Nat.mul_le_mul_right (Cost.workFee j m) (Nat.pow_le_pow_left hm 2)
  have ht := Nat.add_le_add_left
    ((Nat.add_le_add ha (Nat.le_add_left (Cost.workFee j (Hierarchy.exponent r w b)) fee)).trans
      ((Nat.le_add_left _ (Cost.workFee j m)).trans (Nat.le_add_left _ (scanBound F.degree)))) fee
  rw [Nat.add_assoc]
  exact (LogSquaredBudget.sum hs (ht.trans hx)).trans (Cost.embed (Nat.le_succ _) le_rfl)

include hg hb hr in
omit [DecidableEq P] in
theorem requests :
    N.dimension^2*Cost.limit j t + Cost.limit j (Hierarchy.exponent r w 0) ≤
      Cost.limit j (topCalls r w t) := by
  have hm := hb.dimension.trans (within (single hg) (by decide))
  apply le_trans _ (calls_bound r hr t)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)) _).trans
    (Nat.le_add_left _ _)


end GI.LogSquared.Wide.VectorRoute
end
