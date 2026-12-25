module

public import GITheory.Bound.Tasks.FourthPower
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# I1. One generation of ordinary and preliminary tasks

All intervening V nodes are charged to the current generation. Every nonzero
attached R mass must appear among the next children, with its full multiplicity.
The zero entries represent missing attachments or top-only exits.
-/

namespace GI.Tasks

open Finset

private theorem fourth_flat {α : Type*} (l : List α) (f : α → List ℝ) :
    ((l.flatMap f).map (· ^ 4)).sum = (l.map (fun i => ((f i).map (· ^ 4)).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

namespace VectorTree

def attachments : VectorTree → List ℝ
  | node _ r n c => r :: (List.ofFn (fun i : Fin n => i)).flatMap (fun i => (c i).attachments)

theorem attachments_fourth (t : VectorTree) :
    (t.attachments.map (· ^ 4)).sum = t.attachedCharge := by
  induction t with
  | node m r n c ih =>
    rw [attachments, List.map_cons, List.sum_cons, fourth_flat, List.map_ofFn,
      Fin.sum_ofFn, attachedCharge]
    simp only [Function.comp_apply, ih]

end VectorTree

namespace Equation

def outputs (e : Equation) : List ℝ :=
  e.preliminary :: (List.ofFn e.vectors).flatMap VectorTree.attachments

theorem outputs_fourth (e : Equation) :
    (e.outputs.map (· ^ 4)).sum = e.preliminaryCost := by
  rw [outputs, List.map_cons, List.sum_cons, fourth_flat, List.map_ofFn, Fin.sum_ofFn]
  simp only [Function.comp_apply, VectorTree.attachments_fourth, preliminaryCost]

def vectorCount (e : Equation) : ℕ := ∑ i, (e.vectors i).nodes

theorem count_le_cost {e : Equation} (h : e.Valid) : (e.vectorCount : ℝ) ≤ e.vectorsCost := by
  rw [vectorCount, Nat.cast_sum]
  exact sum_le_sum fun i _ => VectorTree.nodes_le_charge (h.2.2.1 i)

end Equation

/-- A parent produces ordinary children and a family of affine equations. -/
structure Generation where
  count : ℕ
  ordinary : Fin count → ℝ
  numEquations : ℕ
  equations : Fin numEquations → Equation

namespace Generation

def Valid (g : Generation) (m : ℝ) : Prop :=
  (∀ i, 0 ≤ g.ordinary i) ∧ (∀ i, (g.equations i).Valid) ∧
    ∑ i, g.ordinary i ≤ 2 ^ 18 * m ∧ ∑ i, (g.equations i).charge ≤ 2048 * m

def outputs (g : Generation) : List ℝ :=
  List.ofFn g.ordinary ++ (List.ofFn g.equations).flatMap Equation.outputs

/-- A bijection of occurrences up to explicitly discarded zeros. -/
def Links (g : Generation) {n : ℕ} (childMass : Fin n → ℝ) : Prop :=
  ∃ z : ℕ, (List.ofFn childMass ++ List.replicate z 0).Perm g.outputs

def vectorCount (g : Generation) : ℕ := ∑ i, (g.equations i).vectorCount

def vectorCost (g : Generation) : ℝ := ∑ i, (g.equations i).vectorsCost

variable {g : Generation} {m : ℝ} {n : ℕ} {x : Fin n → ℝ}

theorem count_le_cost (h : g.Valid m) : (g.vectorCount : ℝ) ≤ g.vectorCost := by
  rw [vectorCount, Nat.cast_sum]
  exact sum_le_sum fun i _ => Equation.count_le_cost (h.2.1 i)

theorem linked_fourth (hl : g.Links x) :
    ∑ i, x i ^ 4 = ∑ i, g.ordinary i ^ 4 + ∑ i, (g.equations i).preliminaryCost := by
  obtain ⟨z, hp⟩ := hl
  have he := (hp.map (· ^ 4)).sum_eq
  rw [outputs, List.map_append, List.map_append, List.sum_append, List.sum_append,
    fourth_flat] at he
  simpa only [List.map_replicate, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply,
    Equation.outputs_fourth, zero_pow (by decide : 4 ≠ 0), List.sum_replicate,
    smul_zero, add_zero] using he

/-- The smaller constants remain available for a model with the
fourfold projected-call bound. -/
theorem ordinary_bounds_small (hm : 0 ≤ m)
    (ho : ∑ i, g.ordinary i ≤ (3 ^ 2 + (1 + 3) * 3 * 4 : ℝ) * m)
    (he : ∑ i, (g.equations i).charge ≤ (1 + 3) * m) :
    ∑ i, g.ordinary i ≤ 2048 * m ∧ ∑ i, (g.equations i).charge ≤ 2048 * m := by
  constructor <;> linarith only [ho, he, hm]

/-- Separate allowances for ordinary and abelian charges. The two-stage
ordinary schedule has upper multiplicity nine and at most twelve
projected calls per unit of input mass. The classified first-stage
bound only changes the projected calls. -/
theorem ordinary_bounds (hm : 0 ≤ m)
    (ho : ∑ i, g.ordinary i ≤ (3 ^ 2 + (1 + 3) * 3 * 20480 : ℝ) * m)
    (he : ∑ i, (g.equations i).charge ≤ (1 + 3) * m) :
    ∑ i, g.ordinary i ≤ 2 ^ 18 * m ∧ ∑ i, (g.equations i).charge ≤ 2048 * m := by
  constructor <;> linarith only [ho, he, hm]

theorem preliminary_bounds_small (hm : 0 ≤ m)
    (ho : ∑ i, g.ordinary i ≤ 1024 * m)
    (he : ∑ i, (g.equations i).charge ≤ 512 * m) :
    ∑ i, g.ordinary i ≤ 2048 * m ∧ ∑ i, (g.equations i).charge ≤ 2048 * m := by
  constructor <;> linarith only [ho, he, hm]

theorem preliminary_bounds (hm : 0 ≤ m)
    (ho : ∑ i, g.ordinary i ≤ 1024 * m)
    (he : ∑ i, (g.equations i).charge ≤ 512 * m) :
    ∑ i, g.ordinary i ≤ 2 ^ 18 * m ∧ ∑ i, (g.equations i).charge ≤ 2048 * m := by
  obtain ⟨h₁,h₂⟩ := preliminary_bounds_small hm ho he
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) hm),h₂⟩

theorem generation_factor_small : 8 * 2048 ^ 4 < (2 : ℝ) ^ 60 := by norm_num

theorem generation_factor : 8 * (2 ^ 18) ^ 4 = (2 : ℝ) ^ 75 := by norm_num

/-- The charge proof is uniform in the ordinary allowance. Vector
charges always use the separate, smaller abelian allowance. -/
theorem charge_at (h : g.Valid m) (hl : g.Links x) {k : ℝ}
    (hk : 2048 ≤ k) (ho : ∑ i, g.ordinary i ≤ k * m) :
    m ^ 4 + g.vectorCost + ∑ i, x i ^ 4 ≤ 8 * k ^ 4 * m ^ 4 := by
  obtain ⟨hpos, he, _, hme⟩ := h
  have hs := sum_nonneg (s := univ) fun i _ => Equation.charge_nonneg (he i)
  have hm : 0 ≤ m := by linarith only [hs,hme]
  have hordinary : ∑ i, g.ordinary i ^ 4 ≤ (k * m) ^ 4 :=
    le_trans (sum_fourth_le hpos) (pow_le_pow_left₀ (sum_nonneg fun i _ => hpos i) ho 4)
  have hcharge : ∑ i, (g.equations i).charge ^ 4 ≤ (k * m) ^ 4 :=
    le_trans (sum_fourth_le (fun i => Equation.charge_nonneg (he i)))
      (pow_le_pow_left₀ hs (hme.trans (mul_le_mul_of_nonneg_right hk hm)) 4)
  have heq := sum_le_sum (s := univ) fun i _ => Equation.total_bound (he i)
  rw [sum_add_distrib, ← mul_sum] at heq
  rw [linked_fourth hl, vectorCost]
  have hm4 : m ^ 4 ≤ (k * m) ^ 4 :=
    pow_le_pow_left₀ hm (le_mul_of_one_le_left hm (by linarith only [hk])) _
  linarith only [heq,hcharge,hordinary,hm4,show 0 ≤ (k*m)^4 by positivity]

theorem charge_bound_small (h : g.Valid m) (hl : g.Links x)
    (ho : ∑ i, g.ordinary i ≤ 2048 * m) :
    m ^ 4 + g.vectorCost + ∑ i, x i ^ 4 ≤ 2 ^ 60 * m ^ 4 :=
  (charge_at h hl le_rfl ho).trans
    (mul_le_mul_of_nonneg_right generation_factor_small.le (by positivity))

/-- The current parent, its intervening V nodes, and all next roots fit in a
single generation budget. -/
theorem charge_bound (h : g.Valid m) (hl : g.Links x) :
    m ^ 4 + g.vectorCost + ∑ i, x i ^ 4 ≤ 2 ^ 75 * m ^ 4 := by
  rw [← generation_factor]
  exact charge_at h hl (by norm_num) h.2.2.1

end Generation

end GI.Tasks
