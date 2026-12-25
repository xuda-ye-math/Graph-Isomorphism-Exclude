module

public import GIReduce.Bound.LogSquared.Active.First

@[expose] public section

/-!
# A polynomial number of orbit cells in either entry frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open Focused
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (ht : F.Exact) (hs : Mixed.Source y.frame F)
    (hg : g.measure ≤ Cost.extent j e ^ 10)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : Equations.tablePower e ≤ w)
    {t : ℕ}

set_option exponentiation.threshold 2048 in
include hn hg in
theorem area_le : area q z ≤ (Equations.rowsBound j e)^2 := by
  rw [area,GI.Vector.Affine.Job.Seed.orbitPairs,List.length_product,List.length_finRange,← sq]
  have hs := (z.orbit_count (q.task.gamma F) q.task.leaf.simple hn).trans
    (q.task.leaf.size.dimension.trans (Nat.pow_le_pow_left
      ((g.single_size hd).trans (Nat.pow_le_pow_left hg 13)) 6))
  rw [← Nat.pow_mul,← Nat.pow_mul] at hs
  exact Nat.pow_le_pow_left (hs.trans (Nat.pow_le_pow_right
    ((by decide : 0 < 16).trans_le (j.min_measure.trans (Cost.room j e)))
    (by unfold Equations.rowPower; omega))) _

def First.charge {v l : ℕ} (D : First q z R c w u work calls) (fee : ℕ)
    (hp : fee+work ≤ v) (hc : calls ≤ l) : First q z R c w u v l where
  body := .charge fee D.body
  valid := D.valid
  prices f := ⟨(Nat.add_le_add_left (D.prices f).1 _).trans hp,(D.prices f).2.trans hc⟩

theorem budget (h : a ≤ k^2) (fee extra localWork topWork : ℕ) :
    fee + (a * localWork + topWork) ≤
      fee + (extra + Equations.total k localWork topWork fee) := by
  apply Nat.add_le_add_left
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.le_add_left _ fee)).trans
    ((Nat.le_add_left _ localWork).trans (Nat.le_add_left _ extra))


end GI.LogSquared.Wide.Active
end
