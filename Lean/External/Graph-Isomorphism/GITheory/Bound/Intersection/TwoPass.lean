module

public import GITheory.Bound.Cost.Polynomial
public import GITheory.Bound.Intersection.Candidate

@[expose] public section

/-!
# I4. From a logarithmic order bound to a candidate degree

The first pass supplies separate estimates for the presentation length and
the logarithm of the order of its full ambient group. The second pass takes
that group as its own input. Only a logarithm of the new length appears in
its degree estimate.
-/

namespace GI.Faithful

open GI.Bound

/-- Fixed exponents for the three numerical outputs of the two reductions. -/
structure DomainBounds where
  length : Monomial
  order : Monomial
  domain : Monomial

namespace DomainBounds

def candidate (p : DomainBounds) : Monomial :=
  p.order.product (p.domain.substitute ⟨p.length.param + p.length.size + 1, 1⟩)

/-- `l` is an integer upper bound on the log order. -/
def First (p : DomainBounds) (sc : Scales) (s N l : ℕ) : Prop :=
  N ≤ p.length.eval sc.P (s + 2) ∧
    (l + 1) ^ 2 ≤ s * (p.order.eval sc.P (logSize s + 1)) ^ 2

def Second (p : DomainBounds) (sc : Scales) (N l v : ℕ) : Prop :=
  v ≤ (l + 1) * p.domain.eval sc.P (Nat.clog 2 N + 1)

theorem combine {p : DomainBounds} {sc : Scales} {s N l v : ℕ}
    (h₁ : p.First sc s N l) (h₂ : p.Second sc N l v) :
    Candidate sc p.candidate.param p.candidate.size s v := by
  let q : Monomial := ⟨p.length.param + p.length.size + 1, 1⟩
  let x := logSize s + 1
  have hx : Nat.clog 2 N + 1 ≤ q.eval sc.P x := by
    simpa only [q, Monomial.eval, Nat.pow_one, x, logSize] using p.length.log_substitute sc h₁.1
  have hv : v ≤ (l + 1) * (p.domain.substitute q).eval sc.P x := by
    rw [Monomial.substitute_eval]
    exact le_trans h₂ (Nat.mul_le_mul_left _ (p.domain.mono_size _ hx))
  change v ^ 2 ≤ s * (p.candidate.eval sc.P x) ^ 2
  calc
    _ ≤ ((l + 1) * (p.domain.substitute q).eval sc.P x) ^ 2 := Nat.pow_le_pow_left hv _
    _ = (l + 1) ^ 2 * ((p.domain.substitute q).eval sc.P x) ^ 2 := Nat.mul_pow _ _ _
    _ ≤ s * (p.order.eval sc.P x) ^ 2 * ((p.domain.substitute q).eval sc.P x) ^ 2 :=
      Nat.mul_le_mul_right _ h₁.2
    _ = _ := by rw [candidate, Monomial.product_eval, Nat.mul_pow, Nat.mul_assoc]

/-- The initial order estimate may be stated without the additive one,
at the cost of one extra power of the parameter scale. -/
theorem order_succ {p : Monomial} {sc : Scales} {s l : ℕ}
    (hs : 1 ≤ s) (h : l ^ 2 ≤ s * (p.eval sc.P (logSize s + 1)) ^ 2) :
    (l + 1) ^ 2 ≤ s * (Monomial.eval ⟨p.param + 1, p.size⟩ sc.P (logSize s + 1)) ^ 2 := by
  let x := logSize s + 1
  have he : Monomial.eval ⟨p.param + 1, p.size⟩ sc.P x = sc.P * p.eval sc.P x := by
    simp only [Monomial.eval, Nat.pow_succ]
    ac_rfl
  rw [he]
  by_cases hl : l = 0
  · subst l
    exact Nat.mul_pos hs (Nat.pow_pos (Nat.mul_pos sc.P_pos (p.pos sc.P_pos (Nat.succ_pos _))))
  have hb : l + 1 ≤ sc.P * l := by
    have hp := Nat.mul_le_mul_right l sc.two_le_P
    omega
  calc
    _ ≤ (sc.P * l) ^ 2 := Nat.pow_le_pow_left hb _
    _ = sc.P ^ 2 * l ^ 2 := Nat.mul_pow _ _ _
    _ ≤ sc.P ^ 2 * (s * (p.eval sc.P x) ^ 2) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_pow, Nat.mul_left_comm]

end DomainBounds

end GI.Faithful
