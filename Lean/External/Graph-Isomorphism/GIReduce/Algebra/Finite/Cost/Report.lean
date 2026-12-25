module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Counting visits and local charges in a recursion forest

A report is indexed by the leaf count of the original computation.
The actual depth is the maximum child depth plus one at each visited
node. An unsuccessful first child can leave a unary node. Nonempty
forests therefore use the general bound of depth times leaf count.
Each visited node also records one local charge, with a common ceiling.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

abbrev Fee (k : ℕ) := {x : ℕ // x ≤ k}

def free (k : ℕ) : Fee k := ⟨0,Nat.zero_le _⟩

structure Report (rate leaves height : ℕ) where
  depth : ℕ
  visits : ℕ
  charge : ℕ
  nonempty : 0 < leaves
  shallow : depth ≤ height
  visits_le : visits ≤ leaves * depth
  charge_le : charge ≤ visits * rate

namespace Report

variable {rate a b h k : ℕ}

def leaf (f : Fee rate) : Report rate 1 1 :=
  ⟨1,1,f.val,by decide,le_rfl,le_rfl,by simpa using f.property⟩

def relax (t : Report rate a h) (hk : h ≤ k) : Report rate a k :=
  {t with shallow := t.shallow.trans hk}

def join (r : Report rate a h) (s : Report rate b h) : Report rate (a+b) h where
  depth := max r.depth s.depth
  visits := r.visits + s.visits
  charge := r.charge + s.charge
  nonempty := Nat.add_pos_left r.nonempty _
  shallow := max_le r.shallow s.shallow
  visits_le := by
    rw [add_mul]
    exact Nat.add_le_add (r.visits_le.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (s.visits_le.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  charge_le := by rw [add_mul]; exact Nat.add_le_add r.charge_le s.charge_le

def visit (t : Report rate a h) (f : Fee rate) : Report rate a (h+1) where
  depth := t.depth + 1
  visits := t.visits + 1
  charge := t.charge + f.val
  nonempty := t.nonempty
  shallow := Nat.succ_le_succ t.shallow
  visits_le := by rw [Nat.mul_succ]; exact Nat.add_le_add t.visits_le t.nonempty
  charge_le := by rw [Nat.succ_mul]; exact Nat.add_le_add t.charge_le f.property

def merge {α : Type*} (w : α → ℕ) (t : ∀ x, Report rate (w x) h) :
    ∀ (xs : List α), xs ≠ [] → Report rate (xs.map w).sum h
  | [], hn => False.elim (hn rfl)
  | [x], _ => by simpa using t x
  | x :: y :: ys, _ => by
    rw [List.map_cons,List.sum_cons]
    exact (t x).join (merge w t (y::ys) (List.cons_ne_nil _ _))

theorem visits_bound (t : Report rate a h) : t.visits ≤ a * h :=
  t.visits_le.trans (Nat.mul_le_mul_left _ t.shallow)

theorem charge_bound (t : Report rate a h) : t.charge ≤ a * h * rate :=
  t.charge_le.trans (Nat.mul_le_mul_right _ t.visits_bound)

end Report
end GI.FiniteAlgebra.Dispatch.Cost
