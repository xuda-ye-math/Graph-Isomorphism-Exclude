module

public import GIReduce.Bound.Enumeration.Ordinary.Descent
public import GIReduce.Bound.Enumeration.Ordinary.Relative.Price
public import GIReduce.Vector.Homogeneous.Enumeration.Lift.Uniform
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Transport
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DirectTable

@[expose] public section

/-!
# Uniform bounds for the table provider

Both visible table interfaces admit the same request bound. The
proof uses the actual short scale for each table size and substitutes
the common upper bound on the number of requests only after descent.
-/

namespace GI.Enumeration

theorem old_eval_le {d : ℕ} (hd : 5 ≤ d) (m : Bound.Monomial) (n : ℕ) :
    m.eval (Scales.mk d).F n ≤ m.eval (workScale d) n :=
  m.monotone (old_work_le hd) le_rfl

end GI.Enumeration

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Vector.Homogeneous.Terminal.Nonprincipal GI.Enumeration

theorem enumeration_cost {d p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    (main : GI.CFSG.Factors) (hz : N.Bounds n) (hs : N.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal N.action x.f) (w : x.Seed) :
    (Rows.build w hs hn).cost ≤ GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration.directPrice.eval (workScale d) n :=
  GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration.priced w main hs hn hz

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Vector.Homogeneous.Terminal.AffineSolve.Enumeration

open GI.Faithful GI.Tables GI.Bound GI.Enumeration

variable {d n : ℕ} {r r₀ : Rates} {w₀ c₀ : Monomial}

structure Uniform (d : ℕ) (r r₀ : Rates) (w₀ c₀ : Monomial) : Prop where
  bits : r.localPrice.bits = r₀.localPrice.bits
  operation : r.operation = r₀.operation
  work : ∀ m ≥ 16, r.mixed.work.eval (Scales.mk d).F m ≤ w₀.eval (workScale d) m
  calls : ∀ m ≥ 16, r.localPrice.calls.eval (Scales.mk d).P m ≤ c₀.eval (requestScale d) m

theorem principal_calls_le {c c₀ : Monomial}
    (h : c.eval (Scales.mk d).P n ≤ c₀.eval (requestScale d) n) :
    (Principal.calls c).eval (Scales.mk d).P n ≤ (Principal.calls c₀).eval (requestScale d) n := by
  rw [Principal.calls,Principal.calls,Monomial.product_eval,Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  exact Nat.mul_le_mul_left _ h

def rates (r₀ : Rates) := Lift.rates r₀ Principal.Enumeration.size
def count (r : Rates) := calls (Lift.calls r Principal.Enumeration.size)
def cap (c₀ : Monomial) := capped (c₀.substitute Principal.Enumeration.size)

set_option exponentiation.threshold 32768 in
theorem count_le (hn : 16 ≤ n) (h : Uniform d r r₀ w₀ c₀) :
    (count r).eval (Scales.mk d).P n ≤ (cap c₀).eval (requestScale d) n := by
  have hm : 16 ≤ Principal.Enumeration.size.eval (Scales.mk d).P n := by
    rw [Principal.Enumeration.size,Monomial.eval,pow_zero,one_mul]
    exact hn.trans (Nat.le_self_pow (by decide) _)
  have hl := Lift.Enumeration.calls_bound hm h.calls
  exact Descent.Enumeration.pairedCalls_le hn (principal_calls_le hl) hl

end GI.Vector.Homogeneous.Terminal.AffineSolve.Enumeration
