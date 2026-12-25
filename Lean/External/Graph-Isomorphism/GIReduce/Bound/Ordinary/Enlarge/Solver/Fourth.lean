module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Allowance
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Fourth powers of callback lists

The bounds apply to lists directly, without deduplication. The
optional preliminary attachment and all the vector tasks each use
one fourth power of the affine charge.
-/

namespace GI.Tasks.Branch

universe v
variable {I : Type v} (l : List I) (f : I → ℝ) {b : ℕ} {m : ℝ}

theorem sum_get : (l.map f).sum = ∑ i, f (l.get i) := by
  rw [← Fin.sum_ofFn]
  change (l.map f).sum = (List.ofFn (f ∘ l.get)).sum
  rw [← List.map_ofFn,List.ofFn_get]

theorem fourth_sum (hf : ∀ i ∈ l, 0 ≤ f i) :
    (l.map (fun i => f i ^ 4)).sum ≤ (l.map f).sum ^ 4 := by
  rw [sum_get,sum_get]
  exact sum_fourth_le (fun i => hf _ (List.get_mem _ i))

theorem fourth_family (hb : 0 < b) (hl : l.length ≤ b ^ 2)
    (hf : ∀ i ∈ l, 0 ≤ f i ∧ (b:ℝ) * f i ≤ m) :
    (l.map (fun i => f i ^ 4)).sum ≤ m ^ 4 := by
  rw [sum_get]
  have hh := square_family hb hl (x := fun i => f (l.get i))
    (fun i => hf _ (List.get_mem _ i))
  have h1 : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  exact (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => by positivity)
    (one_le_pow₀ h1)).trans hh

theorem fourth_split (hb : 2 ≤ b) (hl : l.length ≤ b ^ 2)
    (hf : ∀ i ∈ l, 0 ≤ f i ∧ (b:ℝ) * f i ≤ m) :
    4 * (l.map (fun i => f i ^ 4)).sum ≤ m ^ 4 := by
  rw [sum_get]
  exact homogeneous_split hb hl (fun i => hf _ (List.get_mem _ i))

theorem fourth_equation (r : List I) (hb : 0 < b) (hl : l.length ≤ b ^ 2)
    (hv : ∀ i ∈ l, 0 ≤ f i ∧ (b:ℝ) * f i ≤ m)
    (hr : ∀ i ∈ r, 0 ≤ f i) (hm : (r.map f).sum ≤ m) :
    ((r ++ l).map (fun i => f i ^ 4)).sum ≤ 2 * m ^ 4 := by
  have h0 : 0 ≤ (r.map f).sum := by
    rw [sum_get]
    exact Finset.sum_nonneg fun i _ => hr _ (List.get_mem _ i)
  rw [List.map_append,List.sum_append,two_mul]
  exact add_le_add ((fourth_sum r f hr).trans (pow_le_pow_left₀ h0 hm _))
    (fourth_family l f hb hl hv)

end GI.Tasks.Branch
