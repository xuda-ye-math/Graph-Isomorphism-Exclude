module

public import GITheory.Bound.LogSquared.Candidate

@[expose] public section

/-!
# Two degree estimates with a larger intermediate record

The entire record may contain a fixed power of the squared-log allowance.
Only its logarithm occurs in the second degree estimate. In particular,
the presentation length and the covering degree need not coincide.
-/

namespace GI.LogSquared
open GI.Bound GI.Faithful

abbrev scale (d : ℕ) := (Scales.mk d).P

variable {d s v N M l : ℕ}

theorem log_substitution (p : Monomial) (h : M ≤ p.eval (scale d) N) :
    Nat.clog 2 M + 1 ≤ (d+2)^(p.param+p.size+2) * (Nat.clog 2 N+1) := by
  let L := Nat.clog 2 N + 1
  have h₁ := (Nat.clog_mono_right 2 h).trans (p.log_eval (Scales.mk d) N)
  have hr : (Scales.mk d).r ≤ d+2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hp : 0 < (d+2)^2 := by positivity
  have hx : (Scales.mk d).r^2 ≤ (d+2)^2*L :=
    (Nat.pow_le_pow_left hr 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hy : Nat.clog 2 N ≤ (d+2)^2*L :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hp)
  have hc : p.param+p.size+1 ≤ (d+2)^(p.param+p.size) :=
    (Binary.succ_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (d+2)^2*L*p.param + (d+2)^2*L*p.size + (d+2)^2*L :=
      Nat.add_le_add (h₁.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hx)
        (Nat.mul_le_mul_right _ hy))) (Nat.mul_pos hp (Nat.succ_pos _))
    _ = (d+2)^2*L*(p.param+p.size+1) := by ring
    _ ≤ (d+2)^2*L*(d+2)^(p.param+p.size) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [pow_add _ (p.param+p.size)]; unfold L; ac_rfl

def exponent (p : DomainBounds) : Monomial :=
  p.order.product (p.domain.substitute ⟨p.length.param+p.length.size+2,1⟩)

def First (p : DomainBounds) (d s N l : ℕ) : Prop :=
  N ≤ p.length.eval (scale d) (s+2) ∧
    (l+1)^2 ≤ s * (p.order.eval (d+2) (logSize s+1))^2

def Second (p : DomainBounds) (d N l v : ℕ) : Prop :=
  v ≤ (l+1) * p.domain.eval (d+2) (Nat.clog 2 N+1)

theorem combine {p : DomainBounds} (h : First p d s N l) (k : Second p d N l v) :
    Candidate d (exponent p).param (exponent p).size s v := by
  let q : Monomial := ⟨p.length.param+p.length.size+2,1⟩
  let x := logSize s+1
  have hx : Nat.clog 2 N + 1 ≤ q.eval (d+2) x := by
    simpa only [q,Monomial.eval,pow_one,x,logSize] using log_substitution p.length h.1
  have hv : v ≤ (l+1) * (p.domain.substitute q).eval (d+2) x := by
    rw [Monomial.substitute_eval]
    exact k.trans (Nat.mul_le_mul_left _ (p.domain.mono_size _ hx))
  change v^2 ≤ s * ((exponent p).eval (d+2) x)^2
  refine (Nat.pow_le_pow_left hv 2).trans ?_
  rw [mul_pow,exponent,Monomial.product_eval,mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ h.2

end GI.LogSquared
