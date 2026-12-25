module

public import GITheory.Bound.LogSquared.Arithmetic
public import GITheory.Bound.LogSquared.Domain
public import GIReduce.Bound.Window.Direct

@[expose] public section

/-!
# Direct transport with a squared-log string cost

The functional solver contract reuses the existing inverse-coset convention
for every list of generators, including the empty list and the empty domain.
Its price includes polynomial preprocessing in the explicit presentation.
Realization by a bit program is a separate obligation.
-/

namespace GI.Faithful.Window
open GI.LogSquaredBudget GI.Tables

def Solver.SquarePriced (L : Solver) (c : ℕ) : Prop :=
  ∀ q : Task, (L.run q).2 ≤ q.setup^c * 2^(c * Nat.clog 2 (q.n+2)^2)

variable {L : Solver} {c d N k : ℕ}

theorem square_size (x : Input d) (h : x.degree ≤ domain d N ^ k) :
    (task x).size ≤ LogSquaredBudget (2*k) (4*k+17) N d := by
  have h₁ : (task x).n ≤ domain d N ^ (k*2) := square_domain h
  have h₂ := sum (constant 16 N d) (h₁.trans (power (domain_le d N) (k*2)))
  change 16 + (task x).n ≤ _
  convert h₂ using 2 <;> ring

/-- The fixed exponents depend only on k, the cost of the string solver
and the exponent of the pre-existing packet conversion. -/
theorem square_direct (hc : L.Correct) (hp : L.SquarePriced c) (k e : ℕ) :
    ∃ a b, ∀ d N (x : Input d), x.degree ≤ domain d N ^ k →
      x.Good (Window.apply L e x).1 ∧
      (Window.apply L e x).2 ≤ LogSquaredBudget a b N d := by
  let A := 2*k
  let B := 4*k+17
  let s := coefficient (k*2) c
  let j := 19+e
  refine ⟨A*9*c + s + A*12*j, B*9*c + 128*s + B*12*j + 1, ?_⟩
  intro d N x hx
  refine ⟨Window.correct L e x hc, ?_⟩
  have hs := square_size x hx
  have hq : (task x).n ≤ domain d N ^ (k*2) := square_domain hx
  have hs₁ := power ((setup_bound x).trans (power hs 9)) c
  have search := (hp (task x)).trans (product hs₁ (direct_search hq c))
  have work := SmallWork.scan_bound ((task x).small.trans
    (Nat.le_self_pow (by decide : 12 ≠ 0) _)) e
  exact sum search (work.trans (power (power hs 12) _))

end GI.Faithful.Window
