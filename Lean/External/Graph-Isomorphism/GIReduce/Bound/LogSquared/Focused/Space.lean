module

public import GIReduce.Bound.LogSquared.Focused.Limits

@[expose] public section

/-!
# Providing the early numerical reserve

Choose the same exponent on both arguments of the packet budget.
Reserve two columns of natural labels in addition to the row action.
The other two prices are not used by the split-table reduction.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Early
open Track

open Track.Child
variable {e p b m : ℕ}

def rules (e w : ℕ) (work calls : Monomial) : Rules :=
  ⟨⟨work,calls,Origin.bits w (w+1)⟩,Raised.increase (Raised.index (power e)),
    (Monomial.mk (Marks.exponent+2) 0).plus (Labels.power w),Raised.index (power e)⟩

private theorem four {x y z : ℕ} (hp : 0 < x) (hz : 4 ≤ z) :
    4*(x*y)+1 ≤ (y+1)*(x*z) := by
  rw [Nat.succ_mul y,← Nat.mul_assoc y,Nat.mul_comm y]
  have hl := Nat.mul_le_mul_left (x*y) hz
  rw [Nat.mul_comm 4]
  exact Nat.add_le_add hl (Nat.mul_pos hp (by omega))

theorem base (F : Frame j) (e w : ℕ) (work calls : Monomial) :
    4*letters F+1+Labels.allowance d (Origin.size j w w) ≤ (F.maxLog+1)*(rules e w work calls).base.eval (d+2)
      (Nat.clog 2 j.measure+1) := by
  refine add_orders (p := ⟨Marks.exponent+2,0⟩) (q := Labels.power w) (j := j) ?_
    ((Labels.local_bound j w).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  change 4*((d+2)^Marks.exponent * F.maxLog)+1 ≤
    (F.maxLog+1)*((d+2)^(Marks.exponent+2)*(Nat.clog 2 j.measure+1)^0)
  rw [pow_zero,mul_one,pow_add]
  exact four (Nat.pow_pos (by omega)) (Nat.pow_le_pow_left (by omega : 2 ≤ d+2) 2)

theorem ready (F : Frame j) (work calls : Monomial) (hw : required e ≤ w)
    (hu : sources e w ≤ u) :
    Space F (rules e w work calls) w u (Origin.size j w w) e where
  reserve := ⟨terminal j hw,le_rfl,le_rfl,(le_max_left _ _).trans hu⟩
  width := (Origin.lower w w j).2.2
  packets := packets j hw
  square := Labels.square j (by
    have hp : 0 < initial e := by
      unfold initial Rows.lengthPower Marks.exponent
      positivity
    have := (le_max_left _ _).trans hw
    omega)
  bits := (Nat.pow_le_pow_left (Labels.double j w) 42).trans (Origin.transmit w (w+1) j)
  cap := source j hu
  base := base F e w work calls

end Early
end GI.LogSquared.Wide.Focused
end
