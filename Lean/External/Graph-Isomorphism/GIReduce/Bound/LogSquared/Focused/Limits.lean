module

public import GIReduce.Bound.LogSquared.Labels.Budget
public import GIReduce.Bound.LogSquared.Focused.First
public import GIReduce.Bound.LogSquared.Wide.OrdinaryCount

@[expose] public section

/-!
# Fixed exponents for the first comparison

Use the original packet allowance even for the auxiliary tables.
The degree and measure tests are both established before any
replies, with no restriction on the actual group orders of the rows.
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

def initial (e : ℕ) := (1+sizePower e)*(Rows.lengthPower*3)

def required (e : ℕ) := max (initial e*42) (sizePower e*packetExponent)

def sources (e w : ℕ) := max (sourcePower e) (Origin.Action.exponent w (w+1))

theorem degree_bound (j : Internal d) (e : ℕ) :
    degree j e ≤ ((d+2)*j.measure)^initial e := by
  have hp : d+2 ≤ (d+2)*j.measure :=
    Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le j.min_measure)
  rw [degree,initial,pow_mul _ (1+sizePower e)]
  exact Nat.pow_le_pow_left (Tables.Size.mul (Tables.Size.one hp) (le_refl (((d+2)*j.measure)^sizePower e))) (Rows.lengthPower*3)

theorem packets (j : Internal d) (hw : required e ≤ w) :
    degree j e ^ 42 ≤ Origin.size j w w := by
  rw [Origin.size,← mul_pow]
  apply (Nat.pow_le_pow_left (degree_bound j e) _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure))
    ((le_max_left _ _).trans (hw.trans (Nat.le_add_right _ 2)))

theorem source (j : Internal d) (hu : sources e w ≤ u) :
    Gate.Cap j (2*Origin.size j w w) u := by
  intro hj
  have h := (Nat.pow_le_pow_left ((Labels.double j w).trans (Origin.degree w (w+1) hj)) 3).trans_eq (pow_mul _ _ _).symm
  exact (Tables.Size.plus (by omega : 2 ≤ d+2+j.degree)
    (Tables.Size.one (Nat.le_add_right _ _)) h).trans
      (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans hu))

theorem terminal (j : Internal d) (hw : required e ≤ w) :
    (Cost.extent j e)^packetExponent ≤ (Origin.bits w (w+1)).eval (scale d) j.measure := by
  apply le_trans _ (Origin.transmit w (w+1) j)
  apply le_trans _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)).trans (Labels.double j w)) 42)
  rw [Cost.extent,Origin.size,← mul_pow,← pow_mul,← pow_mul]
  have hg := (le_max_right _ _).trans hw
  apply Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure))
  exact hg.trans ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by decide)))

end Early
end GI.LogSquared.Wide.Focused
end
