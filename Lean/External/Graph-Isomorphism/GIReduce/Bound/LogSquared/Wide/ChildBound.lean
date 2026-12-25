module

public import GIReduce.Bound.LogSquared.Wide.RequestChild

@[expose] public section

/-!
# Uniform size of every pending ordinary job

Both controls include zero-mass terminal jobs. The compact estimate
is a polynomial in the original permutation degree and d.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}

namespace Child
def sizePower (e : ℕ) := (2+exponent e)*5
def sourcePower (e : ℕ) := max 1 (sizePower e * (packetExponent * 3)) + 1

private theorem compare {n t m : ℕ} (hn : 2 ≤ n) (ht : t ≤ n^m)
    (hc : v.degree+2 ≤ 4*t) (hv : v.Compact) : v.measure ≤ n^((2+m)*5) := by
  rw [pow_mul]
  exact (v.compressed_size hv).trans (Nat.pow_le_pow_left (hc.trans
    (Tables.Size.mul ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hn _)) ht)) _)

theorem power_bound (e : ℕ) (d n : ℕ) (hn : 2 ≤ n) :
    (power e).eval (d+2) n ≤ ((d+2)*n)^exponent e := by
  have hd : d+2 ≤ (d+2)*n := Nat.le_mul_of_pos_right _ (by omega)
  have hj : n ≤ (d+2)*n := Nat.le_mul_of_pos_left _ (by omega)
  rw [exponent,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _)
    (Nat.pow_le_pow_left (hj.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)) _)

variable (main : GI.CFSG) (h : Child y H)
include main h

theorem size : v.measure ≤ ((d+2)*j.measure)^sizePower e := by
  have hm := (by decide : 2 ≤ 16).trans j.min_measure
  exact compare (m := exponent e) (hm.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)))
    ((full_cost main y.reached).trans (power_bound e d j.measure hm)) h.degree h.compact

theorem size_compact (hj : j.Compact) :
    v.measure ≤ (d+2+j.degree)^sizePower e :=
  compare (n := d+2+j.degree) (m := exponent e) (by omega) (Track.compact main y.reached hj) h.degree h.compact

theorem top_bound :
    H.topLog ≤ R.topLog + CurrentTop.parameter d j.measure ^ Raised.index (power e) :=
  h.top.trans ((Nat.le_add_right _ _).trans (order main y.reached))

theorem source (hj : j.Compact) :
    d+2+(v.measure^packetExponent)^3 ≤ (d+2+j.degree)^sourcePower e := by
  rw [← pow_mul,sourcePower]
  refine Tables.Size.plus (by omega) (Tables.Size.one (by omega)) ?_
  rw [pow_mul (d+2+j.degree) (sizePower e)]
  exact Nat.pow_le_pow_left (size_compact main h hj) (packetExponent * 3)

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

end Child
end Track
end GI.LogSquared.Wide
end
