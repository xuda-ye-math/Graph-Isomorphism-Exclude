module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Evaluate

@[expose] public section

/-!
# Reading all operator equations from one comparison

Reindexing the sum by the child permutation removes the argument
motion. One supported argument recovers the original equation at
each child. The remaining coordinate is central, so it creates no
additional constraint on the common unit.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

section Algebra

variable {F C : Type} [Field F] [Ring C] [Algebra F C]

private theorem remove (x y : C) (d v : Cˣ) (e : inner F d y = x) :
    (v⁻¹).val * y * v.val = ((d*v)⁻¹).val * x * (d*v).val := by
  rw [← e, show inner F d y = d.val * y * (d⁻¹).val from rfl]
  simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

private theorem commute_iff (x : C) (a b : Cˣ) :
    x * a.val = a.val * ((b⁻¹).val * x * b.val) ↔
      x * (a * b⁻¹).val = (a * b⁻¹).val * x := by
  rw [← (b⁻¹).mul_left_inj]
  simp only [Units.val_mul, mul_assoc, Units.mul_inv, mul_one]

end Algebra

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

variable [IsSimpleRing (Corner i)] (fix : N ≤ fieldStab (vertex P R d).motion i)
    (g : N) (p : (vertex P R d).labels.act i g.val = i) {u : (Corner i)ˣ}
    (hu : (vertex P R d).motion.pull p = inner F u)

def factors (g : N) (u : (Corner i)ˣ) (V : Fin k → (Corner i)ˣ) (j : Fin k) :=
  conjugator A.rules (T.center j) g.val u * V (T.action.act j g)

include hu in
theorem after (V : Fin k → (Corner i)ˣ) (t : T.Space B) :
    T.evaluate B V ((T.turn B fix).act g t) = T.evaluate B (T.factors g u V) t := by
  rw [evaluate_apply, evaluate_apply]
  refine congrArg (t.1.val + ·) ?_
  rw [← Equiv.sum_comp (T.action.actEquiv g)]
  apply Finset.sum_congr rfl
  intro j _
  apply remove (F := F)
  rw [← T.link_eq (j := j) (g := g) (l := T.action.act j g) rfl p hu]
  exact T.turn_link B fix g t j

theorem single (V : Fin k → (Corner i)ˣ) (j : Fin k) (t : T.block B j) :
    T.evaluate B V (T.input B j t) = ((V j)⁻¹).val * t.val * (V j).val := by
  rw [evaluate_apply, Finset.sum_eq_single j]
  · simp only [input, Subalgebra.coe_zero, Pi.single_eq_same, zero_add]
  · intro l _ hl
    simp only [input, Pi.single_eq_of_ne hl, Submodule.coe_zero, mul_zero, zero_mul]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem evaluate_iff (V : Fin k → (Corner i)ˣ) (a : (Corner i)ˣ) :
    (∀ t, T.evaluate B 1 t * a.val = a.val * T.evaluate B V t) ↔
      ∀ j, ∀ t : T.block B j, t.val * (a * (V j)⁻¹).val = (a * (V j)⁻¹).val * t.val := by
  constructor
  · intro h j t
    apply (commute_iff _ _ _).mp
    rw [← T.input_value B j t, h, T.single, T.input_value]
  · intro h t
    rw [evaluate_one, evaluate_apply, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      t.1.property.comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (commute_iff _ _ _).mpr (h j (t.2 j)))

omit [IsSimpleRing (Corner i)] in
theorem block_iff (j : Fin k) (a : Corner i) :
    eqAlg (F := F) (T.center j).symm a ∈ B.centralizer (T.z j) ↔
      ∀ t : T.block B j, t.val * a = a * t.val := by
  let e : Corner i ≃ₐ[F] Corner (A.c (T.z j)) := eqAlg (F := F) (T.center j).symm
  constructor
  · intro h t
    apply e.injective
    rw [map_mul, map_mul]
    exact (Subalgebra.mem_centralizer_iff F).mp h _ t.property
  · intro h x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    change e y * e a = e a * e y
    rw [← map_mul, ← map_mul]
    exact congrArg e (h ⟨y, hx⟩)

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
