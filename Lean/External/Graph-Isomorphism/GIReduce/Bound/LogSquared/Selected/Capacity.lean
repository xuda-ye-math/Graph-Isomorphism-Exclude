module

public import GIReduce.Bound.LogSquared.Selected.Panel

@[expose] public section

/-!
# Room for a common top subgroup on a reached preliminary chart
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open Track GI.Faithful.Ordinary.Frame.Mixed
variable {d w u N e a t work calls : ℕ} {j : Internal d} {c : Rules}
    {R : Frame j} {Y : Mixed.State} (main : GI.CFSG) (path : Reaches R e Y)

include main path

theorem order :
    Y.topLog ≤ R.topLog + CurrentTop.parameter d j.measure ^ Raised.index (Mixed.power e) :=
  (Nat.le_add_right _ _).trans (Track.order main path)

theorem ambient :
    Y.topLog ≤ R.scale * (Raised.increase (Raised.index (power e))).eval (d+2)
      (Nat.clog 2 j.measure+1) := by
  let r := Raised.index (power e)
  have hp : CurrentTop.parameter d j.measure ≤ (d+2)*(Nat.clog 2 j.measure+1) := by
    rw [CurrentTop.parameter,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  apply le_trans _ (Nat.mul_le_mul_left _
    (Monomial.plus_eval ⟨0,0⟩ ⟨r,r⟩ (by omega : 0 < d+2) (Frame.log_pos j)))
  rw [Nat.mul_add,Monomial.eval,Monomial.eval,pow_zero,pow_zero,one_mul,mul_one,← mul_pow]
  exact (order main path).trans (Nat.add_le_add
    (by unfold Frame.scale; omega)
    ((Nat.pow_le_pow_left hp r).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))


variable {Q : Type} (U : Early.Space R c w u N e)
include U in
theorem capacity (h : Nat.clog 2 (Nat.card Q) ≤ Y.topLog) :
    Capacity R c w u N (Early.letters R) Q where
  width := U.width
  square := U.square
  bits := U.bits
  cap := U.cap
  base := U.base
  top := h.trans ((ambient main path).trans (Nat.mul_le_mul_left _ U.reserve.ambient))
  index he := by
    have hh := order main path
    rw [he,Nat.zero_add] at hh
    exact h.trans (hh.trans
      (Nat.pow_le_pow_right (by unfold CurrentTop.parameter; omega) U.reserve.index))

end GI.LogSquared.Wide.Selected
end
