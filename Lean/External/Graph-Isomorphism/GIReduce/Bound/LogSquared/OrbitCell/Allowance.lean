module

public import GIReduce.Bound.LogSquared.OrbitCell.Bounds
public import GIReduce.Bound.LogSquared.OrbitCell.Match

@[expose] public section

/-!
# Cost bounds for an arbitrary local degree and polynomial frame size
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


variable (hn : n ≤ Cost.extent j e ^ 130)
include hn in
theorem padded : n+2 ≤ Cost.workFee j (amount e) := by
  have h₂ := (by decide : 2 ≤ 16).trans (j.min_measure.trans (Cost.room j e))
  have hb := Size.add h₂ hn (Size.up h₂ (Size.one h₂) (by decide : 1 ≤ 130))
  exact hb.trans (LogSquaredBudget.power (Cost.extent_paid j e) 131)

include hn in
theorem rescale (a b : ℕ) :
    LogSquaredBudget a b n d ≤ Cost.workFee j (rate e a b) := by
  rw [LogSquaredBudget.scale]
  have hs : (Scales.mk d).P^a ≤ LogSquaredBudget a a j.measure d := by
    rw [LogSquaredBudget.scale]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  exact LogSquaredBudget.product hs (LogSquaredBudget.power (padded hn) b)


include hf hr in
theorem work_at (hs : s ≤ rowsBound j e) :
    fee + (scanBound s + total (rowsBound j e) (Cost.workFee j m)
      (Cost.workFee j (Hierarchy.exponent r w b)) fee) ≤ Cost.workFee j (topWork r w b m) := by
  let a := Hierarchy.exponent r w b
  have hb : b ≤ a := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have ht : a ≤ ceiling w m a := (le_max_right _ _).trans (le_max_right _ _)
  have hm : m ≤ ceiling w m a := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := room_at_limit j hr m a
  have h₃ := Early.below j (ceiling w m a)
  exact (work_power (h₁.trans h₃) (hs.trans (h₂.trans h₃))
    (h₂.trans h₃) (hf.trans (Cost.embed (hb.trans ht) (hb.trans ht)))
    (Cost.embed hm hm) (Cost.embed ht ht)).trans (LogSquaredBudget.power le_rfl 8)


end GI.LogSquared.Wide.OrbitCell
end
