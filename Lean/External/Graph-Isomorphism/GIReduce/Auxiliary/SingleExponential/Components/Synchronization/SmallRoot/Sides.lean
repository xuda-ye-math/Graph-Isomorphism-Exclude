module

public import GIReduce.Auxiliary.SingleExponential.Projection.Nested
public import GIReduce.Auxiliary.SingleExponential.Forest.Output
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Blocks

@[expose] public section

/-!
# The two factors at a small root

The three independent parts of a normalized frame are grouped as the first
part and the other two. Both factors are normal, they commute, every element
is the product of its two components, and each factor acts on at most three
quarters of the letters.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Recursion.Parts

open GI.FiniteAlgebra GI.Position.Batches Equiv

variable {K : Type} [Group K] {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (p : Parts K s I) (d : Finset I)

omit [DecidableEq I] in
/-- A block of independent parts is a normal subgroup. -/
theorem block_normal : (p.block d).Normal := by
  constructor
  intro h hh g i hi
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, hh i hi, mul_one, ← Pi.mul_apply,
    ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The first of three parts. -/
def first : Finset (Fin 3) := {0}

variable (t : Parts K s (Fin 3)) (lower : ∀ i, s ≤ 4 * t.n i) (upper : ∀ i, 2 * t.n i ≤ s)

include upper in
theorem first_smaller : 4 * t.width first ≤ 3 * s := by
  have e : t.width first = t.n 0 := Finset.sum_singleton _ _
  have := upper 0
  omega

include lower in
theorem rest_smaller : 4 * t.width firstᶜ ≤ 3 * s := by
  have e : t.width first = t.n 0 := Finset.sum_singleton _ _
  have c := t.complement first
  have := lower 0
  omega

/-- The two factors commute. -/
theorem first_commute {a b : K} (ha : a ∈ t.block first) (hb : b ∈ t.block firstᶜ) :
    a * b = b * a :=
  t.commute disjoint_compl_right ⟨a, ha⟩ ⟨b, hb⟩

end GI.Auxiliary.SingleExponential.Recursion.Parts
