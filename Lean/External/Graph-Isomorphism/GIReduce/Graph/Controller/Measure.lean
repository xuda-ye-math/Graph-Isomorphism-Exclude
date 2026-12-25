module

public import GIReduce.Graph.Controller.Explore
public import GIReduce.Graph.Controller.Peak
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Measuring the first domain from actual rows and mask bits

The numerical score uses directed crossing edges, counted once.
After a component has been exhausted its contribution is just its
order, so additional rounds cannot change the prescribed maximum.
-/

namespace GI.Graph.Search

variable {n : ℕ} {r : Rows n} {G : SimpleGraph (Fin n)}

def tally {α : Type} [Fintype α] (b : α → Bool) : ℕ :=
  ∑ x, if b x then 1 else 0

def crossingBit (r : Rows n) (m : Mask n) (x y : Fin n) :=
  m x && decide (y ∈ r x) && !m y

def flags (r : Rows n) (m : Mask n) : ℕ :=
  ∑ y, tally (fun x => crossingBit r m x y)

def size (r : Rows n) (m : Mask n) := tally m + flags r m

theorem tally_eq {α : Type} [Fintype α] (b : α → Bool) (S : Set α)
    (h : ∀ x, b x = true ↔ x ∈ S) : tally b = S.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change _ = Fintype.card {x // x ∈ S}
  rw [Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ => if_congr (h x) rfl rfl

theorem tally_bound {α : Type} [Fintype α] (b : α → Bool) :
    tally b ≤ Fintype.card α := by
  rw [tally_eq b {x | b x = true} (fun _ => Iff.rfl)]
  exact (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le

theorem flags_eq (hr : Presents r G) (a : Fin n) (k : ℕ) :
    flags r (marks r a k) = (crossing G (explored G {a} k)).ncard := by
  let b : Fin n × Fin n → Bool := fun p => crossingBit r (marks r a k) p.1 p.2
  have h : flags r (marks r a k) = tally b := by
    unfold flags tally
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h]
  apply tally_eq
  rintro ⟨x,y⟩
  simp [b, crossingBit, crossing, marks_iff hr, (hr x).2, ← Bool.not_eq_true, and_assoc]

theorem size_eq (hr : Presents r G) (a : Fin n) (k : ℕ) :
    size r (marks r a k) = flagDegree G {a} k := by
  rw [size,degree_boundary,boundarySize,flags_eq hr]
  exact congrArg (fun t => t + _) (tally_eq _ _ (fun x => marks_iff hr a x k))

theorem size_bound (r : Rows n) (m : Mask n) : size r m ≤ n + n*n := by
  apply Nat.add_le_add (by simpa using tally_bound m)
  unfold flags
  calc
    _ ≤ ∑ _ : Fin n, n := by
      apply Finset.sum_le_sum
      intro y _
      simpa using tally_bound (fun x => crossingBit r m x y)
    _ = _ := by simp

def high (r : Rows n) (a : Fin n) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (size r (marks r a k)) (high r a k)

theorem high_eq (hr : Presents r G) (a : Fin n) (k : ℕ) :
    high r a k = (Finset.range k).sup (flagDegree G {a}) := by
  induction k with
  | zero => simp [high]
  | succ k ih =>
    rw [high,ih,size_eq hr,Finset.range_add_one,Finset.sup_insert]

theorem high_peak (hr : Presents r G) (a : Fin n) : high r a (n+1) = peak G a := by
  rw [peak, high_eq hr]
  simp

theorem high_bound (r : Rows n) (a : Fin n) (k : ℕ) : high r a k ≤ n + n*n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le (size_bound r _) ih

end GI.Graph.Search
