module

public import GIReduce.Bound.LogSquared.Focused.Diagonal
public import GIReduce.Bound.LogSquared.Wide.Envelope
public import GIReduce.Bound.LogSquared.Wide.RowWidth

@[expose] public section

/-!
# A uniform budget for all first comparisons

The same original degree controls the polynomial width at every
ordinary address. The top estimate uses the increment already
reserved for the next terminal call.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Early
open Track
variable {e work calls : ℕ} (main : GI.CFSG) (y : Track.Ticket F e)

def degree (j : Internal d) (e : ℕ) := ((d+2)*Cost.extent j e)^(Rows.lengthPower*3)
def letters (F : Frame j) := (d+2)^Marks.exponent*F.maxLog

variable (z : GeneratorCoset (y.job.cover.group × y.job.cover.group))
include main

theorem length :
    (Rows.diagonal (y.frame.earlyStage y.exact) z).width^3 ≤ degree j e := by
  rw [degree,pow_mul]
  exact Nat.pow_le_pow_left ((Rows.length (y.frame.earlyStage y.exact) z main).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Cost.extent_size main y)) _)) 3

theorem rows (i : ((y.frame.earlyStage y.exact).source z).Row false) :
    Nat.card ((Rows.diagonal (y.frame.earlyStage y.exact) z).B.fiber i) ≤ letters F :=
  (Rows.fiber _ _ main i).trans (Nat.mul_le_mul_left _ y.reached.localOrder)

theorem top : y.frame.topLog ≤ F.topLog + CurrentTop.parameter d j.measure ^
    Raised.index (power e) :=
  (Nat.le_add_right _ _).trans (Track.order main y.reached)

theorem ambient :
    y.frame.topLog ≤ F.scale * (Raised.increase (Raised.index (power e))).eval (d+2)
      (Nat.clog 2 j.measure+1) := by
  let r := Raised.index (power e)
  have hp : CurrentTop.parameter d j.measure ≤ (d+2)*(Nat.clog 2 j.measure+1) := by
    rw [CurrentTop.parameter,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  apply le_trans _ (Nat.mul_le_mul_left _
    (Monomial.plus_eval ⟨0,0⟩ ⟨r,r⟩ (by omega : 0 < d+2) (Frame.log_pos j)))
  rw [Nat.mul_add,Monomial.eval,Monomial.eval,pow_zero,pow_zero,one_mul,mul_one,← mul_pow]
  exact (top main y).trans (Nat.add_le_add (by unfold Frame.scale; omega)
    ((Nat.pow_le_pow_left hp r).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

end Early
end GI.LogSquared.Wide.Focused
end
