module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# I1. Fourth-power estimates for real masses

Masses can involve logarithms of orders. The split estimate works on real
numbers and permits both missing children and unevenly reduced masses.
-/

namespace GI.Tasks

open Finset

theorem sum_fourth_le {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, x i ^ 4 ≤ (∑ i, x i) ^ 4 := by
  calc
    _ ≤ ∑ i, x i * (∑ j, x j) ^ 3 := by
      refine sum_le_sum fun i _ => ?_
      rw [pow_succ' (x i) 3]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i)
        (single_le_sum (fun j _ => hx j) (mem_univ i)) 3) (hx i)
    _ = _ := by rw [← sum_mul, pow_succ' _ 3]

/-- A family of up to `b²` children with `b · child ≤ parent` loses
a factor of `b²` in total charge. This includes the case `b = 1` in
an affine equation. -/
theorem square_family {n b : ℕ} {m : ℝ} {x : Fin n → ℝ}
    (hb : 0 < b) (hn : n ≤ b ^ 2)
    (hx : ∀ i, 0 ≤ x i ∧ (b : ℝ) * x i ≤ m) :
    (b : ℝ) ^ 2 * ∑ i, x i ^ 4 ≤ m ^ 4 := by
  apply (mul_le_mul_iff_right₀ (show 0 < (b : ℝ) ^ 2 by positivity)).mp
  calc
    _ = (b : ℝ) ^ 4 * ∑ i, x i ^ 4 := by ring
    _ = ∑ i, ((b : ℝ) * x i) ^ 4 := by simp only [mul_sum, mul_pow]
    _ ≤ ∑ _i : Fin n, m ^ 4 :=
      sum_le_sum fun i _ => pow_le_pow_left₀
        (mul_nonneg (Nat.cast_nonneg _) (hx i).1) (hx i).2 4
    _ = (n : ℝ) * m ^ 4 := by simp
    _ ≤ (b : ℝ) ^ 2 * m ^ 4 := by
      rw [← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

/-- The contraction used for a homogeneous split. -/
theorem homogeneous_split {n b : ℕ} {m : ℝ} {x : Fin n → ℝ}
    (hb : 2 ≤ b) (hn : n ≤ b ^ 2)
    (hx : ∀ i, 0 ≤ x i ∧ (b : ℝ) * x i ≤ m) :
    4 * ∑ i, x i ^ 4 ≤ m ^ 4 := by
  have hfour : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have ht : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact le_trans (show (4 : ℝ) ≤ 2 ^ 2 by norm_num) (pow_le_pow_left₀ (by norm_num) ht _)
  exact le_trans (mul_le_mul_of_nonneg_right hfour (sum_nonneg fun _ _ => by positivity))
    (square_family (by omega) hn hx)

/-- A V node stores the mass of its optional preliminary attachment,
using zero when no preliminary task is spawned. -/
inductive VectorTree where
  | node (mass attached : ℝ) (arity : ℕ) (children : Fin arity → VectorTree)

namespace VectorTree

def mass : VectorTree → ℝ
  | node m _ _ _ => m

def Valid : VectorTree → Prop
  | node m r n c =>
      1 ≤ m ∧ 0 ≤ r ∧ r ≤ m ∧ (∀ i, (c i).Valid) ∧
      (n = 0 ∨ ∃ b : ℕ, 2 ≤ b ∧ n ≤ b ^ 2 ∧ ∀ i, (b : ℝ) * (c i).mass ≤ m)

def vectorCharge : VectorTree → ℝ
  | node m _ _ c => m ^ 4 + ∑ i, (c i).vectorCharge

def attachedCharge : VectorTree → ℝ
  | node _ r _ c => r ^ 4 + ∑ i, (c i).attachedCharge

def nodes : VectorTree → ℕ
  | node _ _ _ c => 1 + ∑ i, (c i).nodes

variable {t : VectorTree}

theorem one_le_mass (h : t.Valid) : 1 ≤ t.mass := by
  cases t
  rw [Valid] at h
  exact h.1

theorem mass_nonneg (h : t.Valid) : 0 ≤ t.mass := le_trans zero_le_one (one_le_mass h)

theorem attached_le_vector (h : t.Valid) : t.attachedCharge ≤ t.vectorCharge := by
  induction t with
  | node m r n c ih =>
    rw [Valid] at h
    rw [attachedCharge, vectorCharge]
    exact add_le_add (pow_le_pow_left₀ h.2.1 h.2.2.1 _)
      (sum_le_sum fun i _ => ih i (h.2.2.2.1 i))

/-- Each positive V task costs at least one unit of charge. -/
theorem nodes_le_charge (h : t.Valid) : (t.nodes : ℝ) ≤ t.vectorCharge := by
  induction t with
  | node m r n c ih =>
    rw [Valid] at h
    rw [nodes, Nat.cast_add, Nat.cast_one, Nat.cast_sum, vectorCharge]
    exact add_le_add (one_le_pow₀ h.1) (sum_le_sum fun i _ => ih i (h.2.2.2.1 i))

/-- The entire V subtree costs at most four thirds of its root charge. -/
theorem vector_bound (h : t.Valid) : 3 * t.vectorCharge ≤ 4 * t.mass ^ 4 := by
  induction t with
  | node m r n c ih =>
    rw [Valid] at h
    obtain ⟨_, _, _, hc, hsplit⟩ := h
    have hsum : 4 * ∑ i, (c i).mass ^ 4 ≤ m ^ 4 := by
      rcases hsplit with rfl | ⟨b, hb, hn, hm⟩
      · simp
        positivity
      · exact homogeneous_split hb hn fun i => ⟨mass_nonneg (hc i), hm i⟩
    have hi := sum_le_sum (s := univ) fun i _ => ih i (hc i)
    rw [← mul_sum, ← mul_sum] at hi
    rw [vectorCharge, mass]
    linarith only [hi, hsum]

theorem attached_bound (h : t.Valid) : 3 * t.attachedCharge ≤ 4 * t.mass ^ 4 :=
  le_trans (mul_le_mul_of_nonneg_left (attached_le_vector h) (by norm_num)) (vector_bound h)

end VectorTree

/-- The two kinds of output from one affine equation in I1. -/
structure Equation where
  charge : ℝ
  preliminary : ℝ
  count : ℕ
  vectors : Fin count → VectorTree

namespace Equation

def Valid (e : Equation) : Prop :=
  0 ≤ e.preliminary ∧ e.preliminary ≤ e.charge ∧
    (∀ i, (e.vectors i).Valid) ∧ ∃ z : ℕ, 0 < z ∧ e.count ≤ z ^ 2 ∧
      ∀ i, (z : ℝ) * (e.vectors i).mass ≤ e.charge

def vectorsCost (e : Equation) : ℝ := ∑ i, (e.vectors i).vectorCharge

def preliminaryCost (e : Equation) : ℝ :=
  e.preliminary ^ 4 + ∑ i, (e.vectors i).attachedCharge

variable {e : Equation}

theorem charge_nonneg (h : e.Valid) : 0 ≤ e.charge := le_trans h.1 h.2.1

theorem vector_bound (h : e.Valid) : 3 * e.vectorsCost ≤ 4 * e.charge ^ 4 := by
  obtain ⟨_, _, hv, z, hz, hn, hx⟩ := h
  have hs := square_family hz hn
    (x := fun i => (e.vectors i).mass) (fun i => ⟨VectorTree.mass_nonneg (hv i), hx i⟩)
  have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hs' : ∑ i, (e.vectors i).mass ^ 4 ≤ e.charge ^ 4 :=
    le_trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => by positivity)
      (one_le_pow₀ hz')) hs
  unfold vectorsCost
  rw [mul_sum]
  apply le_trans (sum_le_sum fun i _ => VectorTree.vector_bound (hv i))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs' (by norm_num)

theorem total_bound (h : e.Valid) : e.vectorsCost + e.preliminaryCost ≤ 4 * e.charge ^ 4 := by
  have ha : ∑ i, (e.vectors i).attachedCharge ≤ e.vectorsCost :=
    sum_le_sum fun i _ => VectorTree.attached_le_vector (h.2.2.1 i)
  have hp := pow_le_pow_left₀ h.1 h.2.1 4
  unfold preliminaryCost
  linarith only [ha, hp, vector_bound h, show 0 ≤ e.charge ^ 4 by positivity]

end Equation

end GI.Tasks
