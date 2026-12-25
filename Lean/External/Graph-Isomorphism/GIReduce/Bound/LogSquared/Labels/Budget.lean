module

public import GIReduce.Bound.LogSquared.Labels.Square

@[expose] public section

/-!
# The extra degree is only logarithmic in the original measure

One extra size exponent absorbs a second copy of the input budget.
The number of label points is paid for separately from that budget.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

def power (w : ℕ) : Monomial := ⟨4+(w+2+(w+2)+1),1⟩

theorem local_bound (j : Internal d) (w : ℕ) :
    allowance d (Origin.size j w w) ≤ (power w).eval (d+2) (Nat.clog 2 j.measure+1) := by
  have hm : Origin.size j w w ≤ (Monomial.mk (w+2) (w+2)).eval (scale d) j.measure :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _)
  have hl := log_record _ hm
  have hd : 6*d ≤ (d+2)^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _))
      (Nat.le_add_right _ _)
  rw [allowance,power,Monomial.eval,pow_one,pow_add, Nat.mul_assoc ((d+2)^4)]
  exact Nat.mul_le_mul hd hl

theorem double (j : Internal d) (w : ℕ) :
    2*Origin.size j w w ≤ Origin.size j w (w+1) := by
  have h := Nat.mul_le_mul_right (Origin.size j w w) ((by decide : 2 ≤ 16).trans j.min_measure)
  apply h.trans
  rw [Origin.size,Origin.size,show w+1+2 = w+2+1 by omega,pow_succ j.measure (w+2),
    Nat.mul_left_comm,Nat.mul_comm j.measure]

end GI.LogSquared.Wide.Labels
end
