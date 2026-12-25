module

public import GIReduce.Bound.LogSquared.OrbitCell.Allowance
public import GIReduce.Bound.LogSquared.OrbitCell.Leaf

@[expose] public section

/-!
# Local survey work and the polynomial number of comparisons
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}


open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)


variable (hn : n ≤ Cost.extent j e ^ 130) (hb : N.Bounds n)
include hn hb hr hf in
omit [DecidableEq P] in
theorem charge (L : GI.Vector.Affine.Frame.Chief.Descent N) :
    L.charge + fee +
      (N.dimension^2*Cost.workFee j m + Cost.workFee j (Hierarchy.exponent r w b)) ≤
      Cost.workFee j (vectorWork e r w b m) := by
  have hs := (scan_charge hb L).trans (rescale hn _ _)
  have hm := hb.dimension.trans (within hn (by decide))
  have hx := work_at (m := m) fee r hf hr (Nat.zero_le _)
  have ha := Nat.mul_le_mul_right (Cost.workFee j m) (Nat.pow_le_pow_left hm 2)
  have ht := Nat.add_le_add_left
    ((Nat.add_le_add ha (Nat.le_add_left (Cost.workFee j (Hierarchy.exponent r w b)) fee)).trans
      ((Nat.le_add_left _ (Cost.workFee j m)).trans (Nat.le_add_left _ (scanBound 0)))) fee
  rw [Nat.add_assoc]
  exact (LogSquaredBudget.sum hs (ht.trans hx)).trans (Cost.embed (Nat.le_succ _) le_rfl)

include hn hb hr in
omit [DecidableEq P] in
theorem requests :
    N.dimension^2*Cost.limit j t + Cost.limit j (Hierarchy.exponent r w 0) ≤
      Cost.limit j (topCalls r w t) := by
  have hm := hb.dimension.trans (within hn (by decide))
  apply le_trans _ (calls_bound r hr t)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)) _).trans
    (Nat.le_add_left _ _)


end GI.LogSquared.Wide.OrbitCell
end
