module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Seed
public import GIReduce.Auxiliary.SingleExponential.Operators.External

@[expose] public section

/-!
# Choosing a nonscalar operator

The search takes place inside the commutant in its canonical prime
basis. The excluded algebra in the surrounding corner consists of the
center scalars and has dimension one over the center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.SingleExponential.Operators GI.FiniteAlgebra GI.Position.Batches
open Module Equiv

variable {p : ℕ} [Fact p.Prime] {C H X : Type} [Ring C] [Algebra (ZMod p) C]
    [Finite C] [IsSimpleRing C] [Group H] [Fintype X] [DecidableEq X]
    {n : ℕ} (b : Basis (Fin n) (ZMod p) C) (E : Subalgebra (ZMod p) C)

omit [Finite C] [IsSimpleRing C] in
theorem finite_operators [Finite C] : Finite (operators E) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- The operator embedding is displayed in the same ambient coordinates as the leaves. -/
abbrev opBasis : IndexedBasis (ZMod p) (operators E) :=
  standardBasis b (operators E).toSubmodule

abbrev scalarBasis : IndexedBasis (ZMod p) (Subalgebra.center (ZMod p) C) :=
  standardBasis b (Subalgebra.center (ZMod p) C).toSubmodule

variable [IsSemisimpleRing E] (lin : Subalgebra.center (ZMod p) C ≤ E)
    (proper : E ≠ ⊤) (d : Tables.Subset.Domain X) (π : H →* Perm X)
    (inj : Function.Injective π)
    (a : H →* operators E ≃ₐ[Subalgebra.center (ZMod p) C] operators E)

local instance : Finite (operators E) := finite_operators E
local instance : Fintype (Label (operators E)) := Fintype.ofFinite _

abbrev sample : operators E := by
  have : IsSemisimpleRing (operators E) := (operator_properties E lin proper).1
  exact Escape.external (embed E) ⊥ d π inj (opBasis b E).2 a
    (operator_properties E lin proper).2

omit [Finite C] [IsSimpleRing C] [IsSemisimpleRing E] in
theorem outside_of_embed (z : operators E)
    (h : embed E z ∉ (⊥ : Subalgebra (Subalgebra.center (ZMod p) C) C)) :
    z.val ∉ Subalgebra.center (ZMod p) C := fun hz => h ((mem_scalars _).mpr hz)

theorem sample_outside :
    (sample b E lin proper d π inj a).val ∉ Subalgebra.center (ZMod p) C := by
  have : IsSemisimpleRing (operators E) := (operator_properties E lin proper).1
  refine outside_of_embed E (sample b E lin proper d π inj a) ?_
  exact Escape.outside (embed E) ⊥ d π inj (opBasis b E).2 a
    (operator_properties E lin proper).2

theorem sample_rank :
    finrank (Subalgebra.center (ZMod p) C) (Escape.test a (sample b E lin proper d π inj a)) ≤
      2 ^ (8003 * Fintype.card X) + 1 := by
  have : IsSemisimpleRing (operators E) := (operator_properties E lin proper).1
  have h := Escape.small (embed E) ⊥ d π inj (opBasis b E).2 a
    (operator_properties E lin proper).2 (fun _ _ h => Subtype.ext h)
  rw [Escape.bound, Subalgebra.finrank_bot, one_pow, mul_one] at h
  exact h

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
