module

public import GITheory.Auxiliary.SingleExponential.Components.Aggregate.Endpoint
public import GITheory.Auxiliary.SingleExponential.Components.Exact
public import GITheory.Auxiliary.SingleExponential.Components.Side

@[expose] public section

/-!
# A transitive family of necessary endpoint conditions

The same physical correction must meet the constraints at every
occurrence of an endpoint. These tests can discard a label, or
restrict the coefficient algebra on the chosen side while keeping
every genuine source and target comparison.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]

structure Demand (P R : Family F G W) (x y : W) (d : Hand) where
  n : ℕ
  pos : 0 < n
  action : RightAction G (Fin n)
  trans : ∀ i j, ∃ g, action.act i g = j
  c : Fin n → (vertex P R d).Center
  rules : Leaves (vertex P R d).motion action c
  source : ∀ {g p r} (h : Pass P R x x g p r) i,
    (vertex P R d).correction (c i) (allowed d h) ∈ rules.S i g
  target : ∀ {g p r} (h : Pass P R x y g p r) i,
    (vertex P R d).correction (c i) (allowed d h) ∈ rules.T i g

namespace Demand

variable {P R : Family F G W} {x y : W} {d : Hand} (A : Demand P R x y d)

abbrev Index := Fin A.n
def first : A.Index := ⟨0,A.pos⟩
abbrev size := finrank F (Corner (A.c A.first))

theorem common (i : A.Index) : finrank F (Corner (A.c i)) = A.size := by
  obtain ⟨g,h⟩ := A.trans A.first i
  exact ((vertex P R d).motion.pull ((A.rules.step A.first g).trans
    (congrArg A.c h))).toLinearEquiv.finrank_eq

structure Paid (s m : ℕ) : Prop where
  local_cost : A.size ≤ m
  total : A.n * A.size ^ 2 ≤ 2 ^ (3 * s + 1) * m ^ 2

/-- A linear total bound together with the local bound gives the quadratic charge. -/
theorem Paid.of_linear {s m : ℕ} (h : A.size ≤ m) (t : A.n * A.size ≤ 2^(3*s+1) * m) :
    A.Paid s m :=
  ⟨h, calc A.n * A.size ^ 2 = A.n * A.size * A.size := by ring
      _ ≤ 2^(3*s+1) * m * m := Nat.mul_le_mul t h
      _ = 2 ^ (3 * s + 1) * m ^ 2 := by ring⟩

theorem paid {s m : ℕ} (i : A.Index)
    (h : finrank F (Corner (A.c i)) ≤ m)
    (t : A.n * finrank F (Corner (A.c i)) ≤ 2^(3*s+1)*m) : A.Paid s m :=
  Paid.of_linear A ((A.common i).symm.le.trans h)
    ((congrArg (A.n * ·) (A.common i)).symm.le.trans t)

/-- The quadratic charge for an orbit whose squared corner dimensions fit the square. -/
theorem paid_sq {s m : ℕ} (i : A.Index)
    (h : finrank F (Corner (A.c i)) ≤ m)
    (t : A.n * finrank F (Corner (A.c i)) ^ 2 ≤ m ^ 2) : A.Paid s m :=
  ⟨(A.common i).symm.le.trans h, by
    rw [← A.common i]
    exact t.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩

end Demand

end GI.Auxiliary.SingleExponential.Components
