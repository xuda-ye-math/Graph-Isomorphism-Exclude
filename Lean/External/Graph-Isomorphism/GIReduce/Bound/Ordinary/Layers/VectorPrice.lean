module

public import GIReduce.Bound.Ordinary.Layers.Run

@[expose] public section

/-!
# Work of a bounded affine pass

The affine service is priced on the original question, never on
a new representation from a preceding layer. The visit count
includes the actual service charges.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound GI.Faithful.Layer GI.Tables

variable {d b : ℕ} (t : TopQuestion d) (e : ℕ)

def vectorFee (visits : ℕ) :=
  (visits+1) * SmallWork.full ((allowance d t.measure)^2) e (t.measure^108+1) * t.perCoordinate

def vectorExponent (b e : ℕ) :=
  (6 + (max 1 b + 1) + 1) + 2 * SmallWork.exponent e + 1

def vectorPrice (b e : ℕ) := Perfect.raise ⟨1,13*26⟩ (vectorExponent b e)

theorem vector_bound {visits : ℕ}
    (h : visits ≤ 2^(6*t.q)*(1+(projectedCap d t.measure)^b)) :
    vectorFee t e visits ≤ (allowance d t.measure)^(vectorExponent b e) := by
  let M := allowance d t.measure
  have hm : 16 ≤ M := Layer.min t le_rfl
  have h₂ : 2 ≤ M := by omega
  have h₁ := Size.one (by omega : 1 ≤ M)
  have ho : 2^(6*t.q) ≤ M^6 := by
    rw [Nat.mul_comm 6 t.q,pow_mul]
    exact Nat.pow_le_pow_left (stages_count t le_rfl) _
  have ht : projectedCap d t.measure ≤ M :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hv := h.trans (Size.mul ho (Size.plus h₂ h₁ (Nat.pow_le_pow_left ht b)))
  have hu := Size.plus h₂ hv h₁
  have he := SmallWork.full_bound (hm.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    e (show t.measure^108+1 ≤ (M^2)^6 from by
      rw [← pow_mul]
      exact Size.up h₂ (Size.plus h₂
        (Layer.grow t le_rfl (le_refl (t.measure^108)) (show 108 ≤ 26*5 by decide)) h₁)
        (by decide))
  rw [← pow_mul] at he
  refine Size.up h₂ (Size.mul (Size.mul hu he)
    (Size.one (t.coordinate_allowance le_rfl))) ?_
  unfold vectorExponent
  omega

variable {j : Internal d} (hd : 5 ≤ d)

theorem allowance_bound :
    allowance d (j.single hd).measure ≤ (Monomial.mk 1 (13*26)).eval (Scales.mk d).F j.measure := by
  rw [Monomial.eval,pow_one,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (j.single_size hd) _)

theorem vector_price {visits : ℕ}
    (h : visits ≤ 2^(6*(j.single hd).q)*(1+(projectedCap d (j.single hd).measure)^b)) :
    vectorFee (j.single hd) e visits ≤ (vectorPrice b e).eval (Scales.mk d).F j.measure := by
  rw [vectorPrice,Perfect.raise_eval]
  exact (vector_bound _ e h).trans (Nat.pow_le_pow_left (allowance_bound hd) _)

end GI.Faithful.Ordinary.Layers
