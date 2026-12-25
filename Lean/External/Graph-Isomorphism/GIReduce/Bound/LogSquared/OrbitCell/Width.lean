module

public import GIReduce.Bound.LogSquared.OrbitCell.Properties
public import GIReduce.Bound.LogSquared.Active.Install

@[expose] public section

/-!
# Both the local width and the polynomial envelope hold on each marked cell
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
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

open Focused GI.LogSquared.Affine.Marker
variable (hs : Mixed.Source y.frame F) (hwid : ShortClass.degreePower+1 ≤ e)
    (z : q.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (O : q.task.OrbitRows F z) (r : Affine.Marker z (z.orbitRep (q.task.gamma F) O))

include hs hn ha in
theorem local_size :
    Affine.Marker.width (q.task.gamma F) O r ≤ Early.letters R := by
  rw [Affine.Marker.width,mul_comm]
  exact Nat.mul_le_mul (r.size_le.trans
    ((Nat.pow_le_pow_left (Nat.le_add_right d 2) _).trans
      (Nat.pow_le_pow_right (by omega) (by unfold Marks.exponent; omega))))
    ((q.task.orbit_positions F z hn ha O q.inside).trans (hs.order.trans y.reached.localOrder))

include hwid in
theorem letters (R : Frame j) : Early.letters R ≤ Cost.extent j e ^ 3 := by
  have h : Marks.exponent ≤ Track.Child.sizePower e := by
    unfold Marks.exponent Track.Child.sizePower Track.exponent
    change ShortClass.degreePower + 3 ≤ (2 + (2*e + 5*(Mixed.power e).size))*5
    omega
  have hm := (by decide : 0 < 16).trans_le j.min_measure
  have hd : (d+2)^Marks.exponent ≤ Cost.extent j e :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hm) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hm) h)
  rw [pow_succ',Early.letters]
  exact Nat.mul_le_mul hd (R.maxLog_measure.trans (Nat.pow_le_pow_left (Cost.room j e) _))

include hs hn ha hwid in
theorem domain_size :
    Affine.Marker.width (q.task.gamma F) O r ≤ Cost.extent j e ^ 130 :=
  (local_size q ha hs z hn O r).trans ((letters hwid R).trans
    (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le
      (j.min_measure.trans (Cost.room j e))) (by decide)))


end GI.LogSquared.Wide.OrbitCell
end
