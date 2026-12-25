module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Contract
public import GITheory.Auxiliary.SingleExponential.Forest.Series

@[expose] public section

/-!
# Factor data at a normalized comparison

The three coordinates for a component comparison can be chosen independently
of the finer coordinates for the two nested projection tests. The sum of
their degrees includes the fixed letters. A trivial group needs no partition.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

open Equiv

structure Parts (K : Type) [Group K] (s : ℕ) (I : Type) [Fintype I] where
  n : I → ℕ
  positive : ∀ i, 0 < n i
  H : ∀ i, Subgroup (Perm (Fin (n i)))
  split : K ≃* ∀ i, H i
  series : ∀ i, Forest.Series (H i)
  sum : ∑ i, n i = s

theorem Parts.count {K : Type} [Group K] {s : ℕ} {I : Type} [Fintype I] (p : Parts K s I) :
    Fintype.card I ≤ s := by
  calc
    _ = ∑ _ : I, 1 := by simp
    _ ≤ ∑ i, p.n i := Finset.sum_le_sum fun i _ => p.positive i
    _ = _ := p.sum

inductive Normal (K : Type) [Group K] (s : ℕ) where
  | trivial (h : Subsingleton K)
  | product (positive : 0 < s) (k : ℕ)
      (narrow : Parts K s (Fin k))
      (small : ∀ i, 12 * narrow.n i ≤ s)
      (three : Parts K s (Fin 3))
      (lower : ∀ i, s ≤ 4 * three.n i)
      (upper : ∀ i, 2 * three.n i ≤ s)

abbrev Node.normal {C : ℕ} {B : History C} {P : Type*} {read : P → Instance}
    (x : Node B read) := Normal x.frame.K (read x.p).degree

end GI.Auxiliary.SingleExponential.Recursion
