module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Rational averaging on an elementary additive group

Fix a direction g whose line sum kills x. Given v, summing the line
averages in the directions v + i g yields p copies of x. Thus one of
these lines fixes a nonzero rational vector. No roots of unity are
needed in the coefficient field.
-/

namespace GI.LogSquared.Classical
open Multiplicative

variable {p : ℕ} [Fact p.Prime] {U V K : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V))

def act (v : U) (x : V) : V := ρ (ofAdd v) x

theorem add (u v : U) (x : V) : act ρ (u+v) x = act ρ u (act ρ v x) := by
  unfold act
  rw [ofAdd_add,map_mul]
  rfl

theorem zero (x : V) : act ρ (0 : U) x = x := by simp [act]

def avg (p : ℕ) [Fact p.Prime] [Module (ZMod p) U] (v : U) (x : V) : V :=
  ∑ j : ZMod p, act ρ (j • v) x

theorem commute (u v : U) (x : V) : act ρ u (avg ρ p v x) = avg ρ p v (act ρ u x) := by
  unfold avg
  change ρ _ (∑ _ : ZMod p, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (add ρ u (j • v) x).symm.trans
    ((congrArg (fun w => act ρ w x) (add_comm _ _)).trans (add ρ _ _ _))

theorem fixed (v : U) (x : V) : act ρ v (avg ρ p v x) = avg ρ p v x := by
  unfold avg
  change ρ _ (∑ _ : ZMod p, _) = _
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ ?_
  intro j
  change act ρ v (act ρ (j • v) x) = act ρ ((1+j) • v) x
  rw [add_smul,one_smul,add]

theorem pencil (g v : U) (x : V) (h : avg ρ p g x = 0) :
    ∑ i : ZMod p, avg ρ p (v+i • g) x = p • x := by
  unfold avg
  rw [Finset.sum_comm]
  have vanish (j : ZMod p) (hj : j ≠ 0) :
      ∑ i : ZMod p, act ρ (j • (v+i • g)) x = 0 := by
    calc
      _ = ∑ i : ZMod p, act ρ (j • v) (act ρ (i • g) x) := by
        refine Fintype.sum_equiv (Equiv.mulLeft₀ j hj) _ _ ?_
        intro i
        rw [smul_add,← mul_smul,add]
        rfl
      _ = act ρ (j • v) (avg ρ p g x) := (map_sum (ρ (ofAdd (j • v))) _ _).symm
      _ = 0 := by rw [h]; exact map_zero _
  rw [Fintype.sum_eq_single 0 vanish]
  simp [zero,ZMod.card]

end GI.LogSquared.Classical
