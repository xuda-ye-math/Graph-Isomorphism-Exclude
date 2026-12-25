module

public import GIReduce.Bound.LogSquared.Stages.Family

@[expose] public section

/-!
# Terminal packet bounds at any reached compact ordinary node
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

open GI.Tables
namespace Return
variable {v : Internal d} {H : Frame v}
    (main : GI.CFSG) (h : Track.Reaches R e (ordinary H)) (hc : v.Compact)

include main h hc
theorem size :
    v.measure ≤ ((d+2)*j.measure)^Child.sizePower e := by
  have hm := (by decide : 2 ≤ 16).trans j.min_measure
  have hn : 0 < (d+2)*j.measure := Nat.mul_pos (by omega) (by omega)
  rw [Child.sizePower,pow_mul]
  exact (v.compressed_size hc).trans (Nat.pow_le_pow_left
    ((full_degree main h).trans ((Child.power_bound e d j.measure hm).trans
      (Nat.pow_le_pow_right hn (Nat.le_add_left _ _)))) _)

theorem size_compact (hj : j.Compact) :
    v.measure ≤ (d+2+j.degree)^Child.sizePower e := by
  rw [Child.sizePower,pow_mul]
  exact (v.compressed_size hc).trans (Nat.pow_le_pow_left
    (((ordinary H).size_le _).trans ((Track.compact main h hj).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))) _)

omit hc in
theorem top_bound :
    H.topLog ≤ R.topLog + CurrentTop.parameter d j.measure ^ Raised.index (Mixed.power e) :=
  (Nat.le_add_right _ _).trans (Track.order main h)

theorem source (hj : j.Compact) :
    d+2+(v.measure^packetExponent)^3 ≤ (d+2+j.degree)^Child.sourcePower e := by
  rw [← pow_mul,Child.sourcePower]
  refine Tables.Size.plus (by omega) (Tables.Size.one (by omega)) ?_
  rw [pow_mul (d+2+j.degree) (Child.sizePower e)]
  exact Nat.pow_le_pow_left (size_compact main h hc hj) (packetExponent * 3)

omit hc in
theorem ambient :
    H.topLog ≤ R.scale * (Raised.increase (Raised.index (power e))).eval (d+2)
      (Nat.clog 2 j.measure+1) := by
  let r := Raised.index (power e)
  have hp : CurrentTop.parameter d j.measure ≤ (d+2)*(Nat.clog 2 j.measure+1) := by
    rw [CurrentTop.parameter,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  apply le_trans _ (Nat.mul_le_mul_left _
    (Monomial.plus_eval ⟨0,0⟩ ⟨r,r⟩ (by omega : 0 < d+2) (Frame.log_pos j)))
  rw [Nat.mul_add,Monomial.eval,Monomial.eval,pow_zero,pow_zero,one_mul,mul_one,← mul_pow]
  exact (top_bound main h).trans (Nat.add_le_add
    (by unfold Frame.scale; omega)
    ((Nat.pow_le_pow_left hp r).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

end Return

end GI.LogSquared.Wide.Stages
end
