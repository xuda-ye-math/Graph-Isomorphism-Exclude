module

public import GIReduce.Bound.LogSquared.Wide.Rules

@[expose] public section

/-!
# Fresh bounds at the cut and whole frames
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}
open GI.Bound GI.Faithful.Ordinary
variable {w e : ℕ} {c : Rules} {j : Internal d} {F : Frame j}

variable {x : Faithful.Input d} (t : Terminal x cutMonomial)

theorem cut_shape (e : ℕ) (ht : Sharp t) (hs : 1 ≤ x.degree) (z : Packet t.frame c w) :
    First (params c w e).domains d x.degree (first z.val z.property.classOK).measure
      (first z.val z.property.classOK).logOrder := by
  constructor
  · change _ ≤ ((c.expanded e).bits.substitute Rules.anchor).eval _ _
    rw [Monomial.substitute_eval,Rules.expanded,← Prices.bits_substitute]
    simp only [Rules.conversion,Monomial.eval,Nat.pow_zero,Nat.one_mul]
    exact (first_size z.val z.property.classOK).trans (Nat.pow_le_pow_left
      (z.property.bits.trans (c.prices.bits.mono_size _ (anchor_le t _))) _)
  change _ ≤ x.degree * ((initialOrder c w).eval (d+2) (logSize x.degree+1))^2
  rw [initialOrder,Monomial.product_eval,Monomial.substitute_eval]
  apply (Nat.pow_le_pow_left (combined_order z) 2).trans
  rw [mul_pow,mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul (ht.frame_scale hs)
    (Nat.pow_le_pow_left ((combined c w).mono_size _ (Exact.anchor t)) _)

variable (z : Packet (whole j) c w)

def localSize := max j.measure z.val.measure

theorem projection_allowed :
    SmallIndex c.index (localSize z) z.val.topQuestion := by
  refine ⟨z.val.top_le.trans (le_max_right _ _),(z.property.index (whole_top j)).trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_right (width_lower d w) _)
    (Nat.clog_mono_right 2 (le_max_left _ _))) _

theorem whole_shape (e : ℕ) :
    Second (params c w e).domains d j.measure j.logOrder z.val.squareDegree := by
  let L := Nat.clog 2 j.measure+1
  have hq : 2*z.val.q ≤ (d+2)^(w+2) := by
    rw [pow_succ _ (w+1),Nat.mul_comm]
    exact Nat.mul_le_mul z.val.short (by omega)
  have he : (params c w e).domains.domain.eval (d+2) L =
      c.base.eval (d+2) L * (d+2)^(w+2) := by
    change (d+2)^(c.base.param+w+2)*L^c.base.size = _
    rw [Nat.add_assoc,pow_add,Monomial.eval,Nat.mul_right_comm]
  have hb := z.property.degree
  rw [whole_max] at hb
  rw [Second,z.val.squareDegree_eq,he,← mul_assoc,mul_comm (2*_)]
  exact Nat.mul_le_mul hb hq

theorem local_bound : localSize z ≤ (Exact.box c).eval (scale d) (j.measure+2) := by
  have ht := Monomial.plus_eval c.prices.bits ⟨0,1⟩ (Scales.mk d).P_pos
    (by omega : 2 ≤ j.measure+2)
  rw [show (Monomial.mk 0 1).eval (Scales.mk d).P (j.measure+2) = j.measure+2 by
    simp [Monomial.eval]] at ht
  apply le_trans _ ht
  exact max_le (by omega) ((z.property.bits.trans
    (c.prices.bits.mono_size _ (Nat.le_add_right _ 2))).trans (Nat.le_add_right _ _))

end GI.LogSquared.Wide
