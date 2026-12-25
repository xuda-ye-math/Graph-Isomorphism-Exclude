module

public import GIReduce.Bound.LogSquared.Cut

@[expose] public section

/-!
# The first ambient group at the smaller scale

A long list of generators is harmless for this calculation. Its length
enters only through the logarithm in the factorial bound for the local
permutation group. The actual action degree needs the stronger estimate.
-/

namespace GI.LogSquared
open GI.Bound GI.Faithful GI.Faithful.Ordinary

variable {d M N : ℕ}

theorem log_record (p : Monomial) (h : M ≤ p.eval (scale d) N) :
    Nat.clog 2 M ≤ (d+2)^(p.param+p.size+1)*(Nat.clog 2 N+1) := by
  let L := Nat.clog 2 N+1
  have hr : (Scales.mk d).r ≤ d+2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hx : (Scales.mk d).r^2 ≤ (d+2)^2*L :=
    (Nat.pow_le_pow_left hr 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hy : Nat.clog 2 N ≤ (d+2)^2*L :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc (k : ℕ) : (d+2)^2*k ≤ (d+2)^(k+1) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [show k.succ+1 = 2+k by omega,pow_add]
      exact Nat.mul_le_mul_left _ ((Binary.succ_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))
  have h₁ := (Nat.clog_mono_right 2 h).trans (p.log_eval (Scales.mk d) N)
  exact (h₁.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hx)
    (Nat.mul_le_mul_right _ hy))).trans (le_trans (le_of_eq (by
      show _ = (d+2)^2*(p.param+p.size)*L
      ring)) (Nat.mul_le_mul_right _ (hc _)))

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Short d}

structure Tight (F : Frame j) (c : Rules) (r : Short d) : Prop where
  top : r.topLog ≤ F.scale * c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  degree : r.B.degree+1 ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)

theorem add_orders {x y k : ℕ} {p q : Monomial}
    (h : x ≤ k * p.eval (d+2) (Nat.clog 2 j.measure+1))
    (h' : y ≤ k * q.eval (d+2) (Nat.clog 2 j.measure+1)) :
    x+y ≤ k * (p.plus q).eval (d+2) (Nat.clog 2 j.measure+1) := by
  apply (Nat.add_le_add h h').trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Monomial.plus_eval _ _ (by omega) (Frame.log_pos j))

theorem Tight.combined (h : Tight F c r) (ok : F.Allowed c r) :
    r.internal.logOrder + 1 ≤ F.scale * c.order.eval (d+2) (Nat.clog 2 j.measure+1) := by
  have hb : Nat.clog 2 r.measure ≤ c.logs.eval (d+2) (Nat.clog 2 j.measure+1) := by
    rw [Rules.logs,Monomial.eval,pow_one]
    exact log_record _ ok.bits
  have localOrder : r.baseLog ≤ F.scale*c.localOrder.eval (d+2) (Nat.clog 2 j.measure+1) := by
    rw [Rules.localOrder,Monomial.product_eval,← Nat.mul_assoc]
    exact r.base_log_le.trans (Nat.mul_le_mul ((Nat.le_succ _).trans
      (h.degree.trans (Nat.mul_le_mul_right _ (by unfold Frame.scale; omega)))) hb)
  have hq : r.q ≤ d+2 := r.short.trans (Nat.le_add_right _ _)
  have packet : r.topLog+r.baseLog+r.q ≤ F.scale*c.packet.eval (d+2) (Nat.clog 2 j.measure+1) := by
    apply add_orders (add_orders h.top localOrder)
    simp only [Monomial.eval,pow_one,pow_zero,Nat.mul_one]
    exact hq.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  apply add_orders
  · apply r.internal_log_le.trans
    rw [Monomial.product_eval,
      show (Monomial.mk 1 0).eval (d+2) (Nat.clog 2 j.measure+1) =
        d+2 from by simp [Monomial.eval], Nat.mul_left_comm F.scale]
    exact Nat.mul_le_mul hq packet
  · simp only [Monomial.eval,pow_zero,Nat.mul_one]
    exact Nat.succ_pos _

end GI.LogSquared
