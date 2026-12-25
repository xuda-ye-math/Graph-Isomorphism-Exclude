module

public import GIReduce.Bound.Quartic.Inflation.Listed
public import GIReduce.Bound.Quartic.Window.Price

@[expose] public section

/-!
# A direct question on two copies of the factor domain

The only extra size factor is polynomial in the logarithm of the
current packet length. The window solver therefore charges its
quartic cost at the original parameter.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B U : Slice t.J}
    (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (w : PerfectStep B U) (z : GeneratorCoset (t.Source × t.Source))

theorem log_base (hd : 5 ≤ d) :
    d + 2 + Nat.clog 2 N ≤ requestScale d * (Nat.clog 2 N + 1) := by
  have hh := Nat.le_mul_of_pos_left (Nat.clog 2 N) (request_pos d)
  rw [Nat.mul_add,Nat.mul_one]
  have := degree_le_request hd
  omega

include hd h he

theorem request_degree :
    (request t w z).degree ≤ (requestScale d * (Nat.clog 2 N + 1)) ^ (k+4) := by
  have hp : requestScale d ≤ requestScale d * (Nat.clog 2 N + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h₂ := (two_le_request hd).trans hp
  have hq := t.short.trans ((Nat.le_add_right _ 2).trans ((degree_le_request hd).trans hp))
  have hi := h.2.trans (Nat.pow_le_pow_left (log_base hd) k)
  have hn := (action_degree w he).trans (Size.mul hi (Size.one hp))
  have hx := Size.plus h₂ (Size.one hq) (Size.mul (Size.one hq) hn)
  rw [request,Inflated.test_degree]
  exact Size.up h₂ (Size.add h₂ hx hx) (by omega)

theorem window_price (e : ℕ) :
    (Window.solve e (request t w z)).2 ≤
      workScale d ^ (luksExponent ((k+4)*2) ((k+4)*2) * Window.costPower e) *
        N ^ (2 * Window.costPower e) := by
  apply Window.small_priced _ _ hd (t.min_measure.trans h.1)
  rw [← Nat.mul_pow]
  exact request_degree hd h he w z

end GI.Quartic.Inflation
