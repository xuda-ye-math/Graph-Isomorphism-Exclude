module

public import GITheory.Bound.Intersection.Descent
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# I4. The faithful call tree

A node stores the degree and the work performed outside its recursive calls.
The bound on the number of children is independent of that local work. The
induction gives an explicit exponent for the total cost even for nonuniform
subtrees and zero-degree leaves.
-/

namespace GI.Faithful

/-- A branching bound with absolute exponents and its polynomial potential. -/
def weight (a b s : ℕ) : ℕ := (max 1 s) ^ (4 * (2 * (a + b)))

theorem weight_pos (a b s : ℕ) : 1 ≤ weight a b s :=
  Nat.one_le_pow _ _ (by omega)

/-- Each child's potential times the full branching factor fits in the parent's.
The exponents use exactly the slack between three and four in the integer test. -/
theorem edge_weight {P s v a b n : ℕ} (h : route P s v = .recurse)
    (hn : n ≤ P ^ a * (s + 2) ^ b) :
    n * weight a b v ≤ weight a b s := by
  let k := 2 * (a + b)
  have hs := (recurse_iff.mp h).1
  unfold weight
  rw [max_eq_right hs.le, Nat.pow_mul (max 1 v)]
  calc
    _ ≤ s ^ k * (s ^ 3) ^ k :=
      Nat.mul_le_mul (arity_le h hn) (Nat.pow_le_pow_left (child_power h) k)
    _ = (s * s ^ 3) ^ k := (Nat.mul_pow _ _ _).symm
    _ = s ^ (4 * k) := by rw [Nat.pow_mul s 4, ← Nat.pow_succ']

/-- Finite, ordered children reflect recursive requests with multiplicity. -/
inductive Tree where
  | node (degree localWork arity : ℕ) (children : Fin arity → Tree)

namespace Tree

def degree : Tree → ℕ
  | node s _ _ _ => s

def nodes : Tree → ℕ
  | node _ _ _ c => 1 + ∑ i, (c i).nodes

def leaves : Tree → ℕ
  | node _ _ n c => if n = 0 then 1 else ∑ i, (c i).leaves

def cost : Tree → ℕ
  | node _ w _ c => w + ∑ i, (c i).cost

/-- Both stopping tests are forced at every edge. A leaf may finish early. -/
def Branches (P a b : ℕ) : Tree → Prop
  | node s _ n c => n ≤ P ^ a * (s + 2) ^ b ∧
      ∀ i, route P s (c i).degree = .recurse ∧ (c i).Branches P a b

/-- The local payment includes the work on rejected candidates and pullbacks. -/
def Local (F k : ℕ) : Tree → Prop
  | node s w _ c => w ≤ F * (s + 2) ^ k ∧ ∀ i, (c i).Local F k

variable {P a b F k s w n : ℕ} {c : Fin n → Tree}

theorem child_weights (h : (node s w n c).Branches P a b) :
    ∑ i, weight a b (c i).degree ≤ weight a b s := by
  rw [Branches] at h
  by_cases hn : n = 0
  · subst n
    simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin n, weight a b s :=
      Finset.sum_le_sum fun i _ => edge_weight (h.2 i).1 h.1
    _ = n * weight a b s := by simp

theorem leaves_le {t : Tree} (h : t.Branches P a b) :
    t.leaves ≤ weight a b t.degree := by
  induction t with
  | node s w n c ih =>
    have hw := child_weights h
    rw [Branches] at h
    rw [leaves, degree]
    split
    · exact weight_pos _ _ _
    · exact le_trans (Finset.sum_le_sum fun i _ => ih i (h.2 i).2) hw

/-- Allow one unit per level even on paths with only one child. -/
theorem nodes_le {t : Tree} (h : t.Branches P a b) :
    t.nodes ≤ (t.degree + 1) * weight a b t.degree := by
  induction t with
  | node s w n c ih =>
    have hw := child_weights h
    rw [Branches] at h
    rw [nodes, degree, Nat.add_mul, Nat.one_mul, Nat.add_comm 1]
    apply Nat.add_le_add _ (weight_pos _ _ _)
    calc
      _ ≤ ∑ i, s * weight a b (c i).degree :=
        Finset.sum_le_sum fun i _ => le_trans (ih i (h.2 i).2)
          (Nat.mul_le_mul_right _ (recursive_lt (h.2 i).1))
      _ = s * ∑ i, weight a b (c i).degree := (Finset.mul_sum _ _ _).symm
      _ ≤ s * weight a b s := Nat.mul_le_mul_left s hw

theorem cost_le_nodes {t : Tree} (h : t.Branches P a b) (hl : t.Local F k) :
    t.cost ≤ F * (t.degree + 2) ^ k * t.nodes := by
  induction t with
  | node s w n c ih =>
    rw [Branches] at h
    rw [Local] at hl
    rw [cost, degree, nodes, Nat.mul_add, Nat.mul_one, Finset.mul_sum]
    apply Nat.add_le_add hl.1
    apply Finset.sum_le_sum
    intro i _
    apply le_trans (ih i (h.2 i).2 (hl.2 i))
    have hs := (recursive_lt (h.2 i).1).le
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F
      (Nat.pow_le_pow_left (Nat.add_le_add_right hs 2) _))

/-- The parameter-dependent factor is paid only once in the final expression.
The polynomial exponent is uniform over all parameter values and tree shapes. -/
theorem cost_le {t : Tree} (h : t.Branches P a b) (hl : t.Local F k) :
    t.cost ≤ F * (t.degree + 2) ^ (k + 1 + 4 * (2 * (a + b))) := by
  apply le_trans (cost_le_nodes h hl)
  have hw : weight a b t.degree ≤ (t.degree + 2) ^ (4 * (2 * (a + b))) :=
    Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ F * (t.degree + 2) ^ k *
        ((t.degree + 2) * (t.degree + 2) ^ (4 * (2 * (a + b)))) :=
      Nat.mul_le_mul_left _ (le_trans (nodes_le h) (Nat.mul_le_mul (by omega) hw))
    _ = _ := by rw [Nat.pow_add _ (k + 1), Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]

/-- Specialization to the integer scales of G3. -/
theorem cost_le_budget {t : Tree} {sc : Scales} {e : ℕ}
    (h : t.Branches sc.P a b) (hl : t.Local (sc.F ^ e) k) :
    t.cost ≤ Budget 1 e (k + 1 + 4 * (2 * (a + b))) t.degree sc.d := by
  unfold Budget Scales.F at *
  rw [Nat.one_mul, Nat.mul_assoc e, Nat.mul_comm e, Nat.pow_mul]
  exact cost_le h hl

end Tree

end GI.Faithful
