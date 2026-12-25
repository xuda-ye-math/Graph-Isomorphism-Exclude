module

public import GIReduce.Table.Primitive.Dispatch

@[expose] public section

/-!
# A common polynomial bound for all primitive branches

Use a common monomial in P and the original packet size. It dominates
the image cap, the per-operation price, and all three quantities of the
remaining primitive service. Every later exponent is an absolute power
of this same monomial.
-/

namespace GI.Tables.PrimitiveCost

open GI.Faithful GI.Bound

def scale (r : Rates) (k : ℕ) : Monomial :=
  let p := r.localPrice
  ⟨k + 1 + p.work.param + p.calls.param + p.bits.param,
   k + 1 + r.operation + p.work.size + p.calls.size + p.bits.size⟩

def power (p : Monomial) (e : ℕ) : Monomial := ⟨p.param * e, p.size * e⟩

theorem power_eval (p : Monomial) (e P N : ℕ) :
    (power p e).eval P N = p.eval P N ^ e := by
  simp only [power, Monomial.eval, Nat.pow_mul, Nat.mul_pow]

def prices (r : Rates) (k : ℕ) : Prices :=
  ⟨power (scale r k) 29, power (scale r k) 7, power (scale r k) 13⟩

def rates (r : Rates) (k : ℕ) : Rates := {r with localPrice := prices r k}

variable {G : Type} [Group G] {d s : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (r : Rates) (k : ℕ)

def B := (scale r k).eval (Scales.mk d).P (t.measure R)

theorem le_scale (p : Monomial) (hp : p.param ≤ (scale r k).param)
    (hs : p.size ≤ (scale r k).size) :
    p.eval (Scales.mk d).P (t.measure R) ≤ B R t r k := by
  have hn := t.min_measure R
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos hp)
    (Nat.pow_le_pow_right (by omega) hs)

theorem packet : t.measure R ≤ B R t r k := by
  have h := le_scale R t r k ⟨0, 1⟩ (Nat.zero_le _) (by simp only [scale]; omega)
  simpa only [Monomial.eval, Nat.pow_zero, Nat.pow_one, Nat.one_mul] using h

theorem lower : 16 ≤ B R t r k := le_trans (t.min_measure R) (packet R t r k)

theorem two : 2 ≤ B R t r k := le_trans (by decide) (lower R t r k)

theorem op : t.measure R ^ r.operation ≤ B R t r k := by
  have h := le_scale R t r k ⟨0, r.operation⟩ (Nat.zero_le _) (by simp only [scale]; omega)
  simpa only [Monomial.eval, Nat.pow_zero, Nat.one_mul] using h

theorem bound (e : ℕ) : t.measure R ^ (e + r.operation) ≤ B R t r k ^ (e + 1) := by
  rw [Nat.pow_add, Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (packet _ _ _ _) _) (op _ _ _ _)

theorem cap : limit R t k ≤ B R t r k :=
  le_scale _ _ _ _ _ (by simp only [imageCap, scale]; omega) (by simp only [imageCap, scale]; omega)

theorem work : r.localPrice.work.eval (Scales.mk d).P (t.measure R) ≤ B R t r k :=
  le_scale _ _ _ _ _ (by simp only [scale]; omega) (by simp only [scale]; omega)

theorem calls : r.localPrice.calls.eval (Scales.mk d).P (t.measure R) ≤ B R t r k :=
  le_scale _ _ _ _ _ (by simp only [scale]; omega) (by simp only [scale]; omega)

theorem bits : r.localPrice.bits.eval (Scales.mk d).P (t.measure R) ≤ B R t r k :=
  le_scale _ _ _ _ _ (by simp only [scale]; omega) (by simp only [scale]; omega)

theorem final_limits : (rates r k).limits (Scales.mk d) (t.measure R) =
    ⟨B R t r k ^ 29, B R t r k ^ 7, B R t r k ^ 13⟩ := by
  simp only [rates, prices, Rates.limits, power_eval, B]

theorem reserve {N cap len : ℕ} (hN : 2 ≤ N) (hc : cap ≤ N) (hl : len ≤ N ^ 3) :
    Bounded.reserve cap len ≤ N ^ 16 := by
  have h₁ := Size.one (show 1 ≤ N by omega)
  have h₂ := Size.plus hN h₁ (Size.mul (Size.one hN) hl)
  have h₃ : cap * (1 + 2 * len) + 1 ≤ N ^ 7 :=
    Size.plus hN (Size.mul (Size.one hc) h₂) h₁
  have h₄ : Bounded.scan cap len ≤ N ^ 14 := by
    rw [show 14 = 7 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left h₃ _
  exact Size.mul (Size.add hN (Size.one hc) h₁) h₄

end GI.Tables.PrimitiveCost
