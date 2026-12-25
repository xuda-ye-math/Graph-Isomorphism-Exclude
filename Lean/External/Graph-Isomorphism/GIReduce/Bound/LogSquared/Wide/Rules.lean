module

public import GIReduce.Bound.LogSquared.Wide.Projection
public import GIReduce.Bound.LogSquared.Whole

@[expose] public section

/-!
# Polynomial row bounds in a structural pass

The exact frame controls the order estimate. Its initial cover degree
controls the number of calls and the degree of every new cover.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}
open GI.Bound GI.Faithful.Ordinary
variable {w e : ℕ} {c : Rules} {j : Internal d} {F : Frame j}

def width (d w : ℕ) := (d+2)^(w+1)

theorem width_lower (d w : ℕ) : d ≤ width d w :=
  (Nat.le_add_right d 2).trans (Nat.le_self_pow (Nat.succ_ne_zero w) _)

structure Allowed (F : Frame j) (c : Rules) (w : ℕ) (r : Short (width d w)) : Prop where
  classOK : Admissible r d
  bits : r.measure ≤ c.prices.bits.eval (scale d) j.measure
  top : r.topLog ≤ F.scale * c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  degree : r.B.degree+1 ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → r.J.logIndex ≤ (d+2+Nat.clog 2 j.measure)^c.index

abbrev Packet (F : Frame j) (c : Rules) (w : ℕ) :=
  {r : Short (width d w) // Allowed F c w r}

def widthFactor (w : ℕ) : Monomial := ⟨w+1,0⟩
def packetOrder (c : Rules) (w : ℕ) :=
  (c.ambient.plus c.localOrder).plus (widthFactor w)
def combined (c : Rules) (w : ℕ) :=
  ((widthFactor w).product (packetOrder c w)).plus ⟨0,0⟩
def initialOrder (c : Rules) (w : ℕ) :=
  (cutMonomial.plus ⟨0,1⟩).product ((combined c w).substitute Rules.logFactor)

def params (c : Rules) (w e : ℕ) : Parameters :=
  { c.parameters e with
    order := initialOrder c w
    base := ⟨c.base.param+w,c.base.size⟩ }

theorem combined_order (z : Packet F c w) :
    (first z.val z.property.classOK).logOrder + 1 ≤
      F.scale * (combined c w).eval (d+2) (Nat.clog 2 j.measure+1) := by
  have hb : Nat.clog 2 z.val.measure ≤ c.logs.eval (d+2) (Nat.clog 2 j.measure+1) := by
    rw [Rules.logs,Monomial.eval,pow_one]
    exact log_record _ z.property.bits
  have hl : z.val.baseLog ≤ F.scale*c.localOrder.eval (d+2) (Nat.clog 2 j.measure+1) := by
    rw [Rules.localOrder,Monomial.product_eval,← Nat.mul_assoc]
    exact z.val.base_log_le.trans (Nat.mul_le_mul ((Nat.le_succ _).trans
      (z.property.degree.trans (Nat.mul_le_mul_right _ (by unfold Frame.scale; omega)))) hb)
  have hq : z.val.q ≤ (widthFactor w).eval (d+2) (Nat.clog 2 j.measure+1) := by
    rw [widthFactor,Monomial.eval,pow_zero,mul_one]
    exact z.val.short
  have hp : z.val.topLog+z.val.baseLog+z.val.q ≤
      F.scale*(packetOrder c w).eval (d+2) (Nat.clog 2 j.measure+1) :=
    add_orders (add_orders z.property.top hl)
      (hq.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply add_orders
  · apply (first_order _ _).trans
    rw [Monomial.product_eval,Nat.mul_left_comm F.scale]
    exact Nat.mul_le_mul hq hp
  · simp only [Monomial.eval,pow_zero,Nat.mul_one]
    exact Nat.succ_pos _

end GI.LogSquared.Wide
