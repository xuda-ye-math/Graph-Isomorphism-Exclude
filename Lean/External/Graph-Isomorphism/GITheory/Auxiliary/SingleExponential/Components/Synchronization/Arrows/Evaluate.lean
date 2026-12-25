module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Turn
public import GITheory.Auxiliary.Residue.Rule

@[expose] public section

/-!
# A unital pair of operator pencils

The left pencil adds the displayed operators in the common corner.
On the right each operator is first conjugated by the correction
at the offset. The extra scalar coordinate is fixed by every label
and maps to the identity in both pencils.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

variable [IsSimpleRing (Corner i)] (fix : N ≤ fieldStab (vertex P R d).motion i)

def joined {L C : Type} [Field L] [Ring C] [Algebra L C] [IsSimpleRing C]
    (S : Fin k → Submodule (Subalgebra.center L C) C) (V : Fin k → Cˣ) :
    (Subalgebra.center L C × (∀ j, S j)) →ₗ[Subalgebra.center L C] C where
  toFun t := t.1.val + ∑ j, (inner (Subalgebra.center L C) (V j)).symm (t.2 j).val
  map_add' t v := by
    simp only [Prod.fst_add, Subalgebra.coe_add, Prod.snd_add, Pi.add_apply,
      Submodule.coe_add, map_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
  map_smul' r t := by
    change (r * t.1).val + ∑ j, (inner (Subalgebra.center L C) (V j)).symm (r • (t.2 j).val) =
      r • (t.1.val + ∑ j, (inner (Subalgebra.center L C) (V j)).symm (t.2 j).val)
    rw [smul_add, Finset.smul_sum]
    simp only [map_smul]
    rfl

def evaluate (V : Fin k → (Corner i)ˣ) : T.Space B →ₗ[K] Corner i :=
  joined (T.block B) V

theorem evaluate_apply (V : Fin k → (Corner i)ˣ) (t : T.Space B) :
    T.evaluate B V t = t.1.val + ∑ j, ((V j)⁻¹).val * (t.2 j).val * (V j).val := rfl

theorem evaluate_one (t : T.Space B) :
    T.evaluate B 1 t = t.1.val + ∑ j, (t.2 j).val := by
  simp only [evaluate_apply, Pi.one_apply, inv_one, Units.val_one, one_mul, mul_one]

def point : T.Space B := (1, 0)

theorem point_value (V : Fin k → (Corner i)ˣ) : T.evaluate B V (T.point B) = 1 := by
  simp only [evaluate_apply, point, Subalgebra.coe_one, Pi.zero_apply, Submodule.coe_zero,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem point_fixed (g : N) : (T.turn B fix).act g (T.point B) = T.point B := by
  refine Prod.ext rfl (funext fun j => Subtype.ext ?_)
  exact map_zero (T.link (g := g⁻¹) (j := j) rfl)

def input (j : Fin k) (t : T.block B j) : T.Space B :=
  (0, Pi.single j t)

theorem input_value (j : Fin k) (t : T.block B j) :
    T.evaluate B 1 (T.input B j t) = t.val := by
  rw [evaluate_one, Finset.sum_eq_single j]
  · simp only [input, Subalgebra.coe_zero, Pi.single_eq_same, zero_add]
  · intro l _ hl
    simp only [input, Pi.single_eq_of_ne hl, Submodule.coe_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

omit [IsSimpleRing (Corner i)] in
def targets (τ : G) : Fin k → (Corner i)ˣ :=
  fun j => offset A.rules (T.center j) τ

omit [IsSimpleRing (Corner i)] in
def sources (τ : G) : Fin k → (Corner i)ˣ :=
  fun j => eqUnit (F := F) (T.center j) (A.rules.U (T.z j) τ)

/-- A separate parameter for the right corrections also allows source tests. -/
def comparison (V : Fin k → (Corner i)ˣ) : Rule K N (T.Space B) (Corner i) (Corner i) where
  action := T.turn B fix
  left := T.evaluate B 1
  right := T.evaluate B V

abbrev rule (τ : G) := T.comparison B fix (T.targets τ)

theorem unital (V : Fin k → (Corner i)ˣ) : (T.comparison B fix V).Unital :=
  ⟨T.point B, T.point_value B 1, T.point_value B V, T.point_fixed B fix⟩

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
