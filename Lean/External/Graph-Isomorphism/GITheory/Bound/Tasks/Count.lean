module

public import GITheory.Bound.Tasks.Generation
public import GITheory.Bound.Tasks.Path

@[expose] public section

/-!
# I1. Total charge and number of tasks

The tree here records the positive C/R tasks. Its generation records contain
the intervening V trees. A top-only zero mass never becomes a recursive task.
-/

namespace GI.Tasks

open Finset

namespace VectorTree

inductive HasMass : VectorTree → ℝ → Prop where
  | root {m r : ℝ} {n : ℕ} {c : Fin n → VectorTree} : HasMass (node m r n c) m
  | child {m r x : ℝ} {n : ℕ} {c : Fin n → VectorTree} (i : Fin n) :
      HasMass (c i) x → HasMass (node m r n c) x

theorem charge_nonneg {t : VectorTree} (h : t.Valid) : 0 ≤ t.vectorCharge :=
  le_trans (Nat.cast_nonneg _) (nodes_le_charge h)

theorem mass_le_charge {t : VectorTree} {x : ℝ} (h : t.Valid) (hm : t.HasMass x) :
    x ≤ t.vectorCharge := by
  induction hm with
  | root =>
    rw [Valid] at h
    rw [vectorCharge]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => charge_nonneg (h.2.2.2.1 i))
    simpa using pow_le_pow_right₀ h.1 (show 1 ≤ 4 by decide)
  | child i _ ih =>
    rw [Valid] at h
    rw [vectorCharge]
    apply le_add_of_nonneg_of_le (by positivity)
    exact le_trans (ih (h.2.2.2.1 i))
      (single_le_sum (fun j _ => charge_nonneg (h.2.2.2.1 j)) (mem_univ i))

end VectorTree

theorem Generation.vectorCost_nonneg {g : Generation} {m : ℝ} (h : g.Valid m) :
    0 ≤ g.vectorCost := le_trans (Nat.cast_nonneg _) (Generation.count_le_cost h)

theorem Generation.mass_le_cost {g : Generation} {m x : ℝ} (h : g.Valid m)
    (i : Fin g.numEquations) (j : Fin (g.equations i).count)
    (hm : ((g.equations i).vectors j).HasMass x) : x ≤ g.vectorCost := by
  have hv := (h.2.1 i).2.2.1
  apply le_trans (VectorTree.mass_le_charge (hv j) hm)
  apply le_trans (b := (g.equations i).vectorsCost)
  · exact single_le_sum (fun k _ => VectorTree.charge_nonneg (hv k)) (mem_univ j)
  · exact single_le_sum (fun k _ => le_trans (Nat.cast_nonneg _)
      (Equation.count_le_cost (h.2.1 k))) (mem_univ i)

/-- The nontrivial C/R tree with its intervening V generations. -/
inductive TaskTree where
  | node (label : Label) (mass : ℝ) (generation : Generation)
      (arity : ℕ) (children : Fin arity → TaskTree)

namespace TaskTree

def label : TaskTree → Label
  | node l _ _ _ _ => l

def mass : TaskTree → ℝ
  | node _ m _ _ _ => m

def Valid : TaskTree → Prop
  | node l m g _ c =>
      l.kind ≠ .vector ∧ 1 ≤ m ∧ g.Valid m ∧ g.Links (fun i => (c i).mass) ∧
        ∀ i, Label.Next l (c i).label ∧ (c i).Valid

def nodes : TaskTree → ℕ
  | node _ _ g _ c => 1 + g.vectorCount + ∑ i, (c i).nodes

def charge : TaskTree → ℝ
  | node _ m g _ c => m ^ 4 + g.vectorCost + ∑ i, (c i).charge

/-- An occurrence in any C, R, or intervening V task. -/
inductive HasMass : TaskTree → ℝ → Prop where
  | root {l : Label} {m : ℝ} {g : Generation} {n : ℕ} {c : Fin n → TaskTree} :
      HasMass (node l m g n c) m
  | vector {l : Label} {m x : ℝ} {g : Generation} {n : ℕ} {c : Fin n → TaskTree}
      (i : Fin g.numEquations) (j : Fin (g.equations i).count) :
      ((g.equations i).vectors j).HasMass x → HasMass (node l m g n c) x
  | child {l : Label} {m x : ℝ} {g : Generation} {n : ℕ} {c : Fin n → TaskTree}
      (i : Fin n) : HasMass (c i) x → HasMass (node l m g n c) x

variable {t : TaskTree}

theorem one_le_mass (h : t.Valid) : 1 ≤ t.mass := by
  cases t
  rw [Valid] at h
  exact h.2.1

theorem nodes_le_charge (h : t.Valid) : (t.nodes : ℝ) ≤ t.charge := by
  induction t with
  | node l m g n c ih =>
    rw [Valid] at h
    obtain ⟨_, hm, hg, _, hc⟩ := h
    rw [nodes, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sum, charge]
    exact add_le_add (add_le_add (one_le_pow₀ hm) (Generation.count_le_cost hg))
      (sum_le_sum fun i _ => ih i (hc i).2)

theorem charge_nonneg (h : t.Valid) : 0 ≤ t.charge :=
  le_trans (Nat.cast_nonneg _) (nodes_le_charge h)

theorem mass_le_charge {x : ℝ} (h : t.Valid) (hm : t.HasMass x) : x ≤ t.charge := by
  induction hm with
  | root =>
    rw [Valid] at h
    obtain ⟨_, hm, hg, _, hc⟩ := h
    rw [charge]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => charge_nonneg (hc i).2)
    apply le_add_of_le_of_nonneg _ (Generation.vectorCost_nonneg hg)
    simpa using pow_le_pow_right₀ hm (show 1 ≤ 4 by decide)
  | vector i j hv =>
    rw [Valid] at h
    obtain ⟨_, _, hg, _, hc⟩ := h
    rw [charge]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun k _ => charge_nonneg (hc k).2)
    exact le_add_of_nonneg_of_le (by positivity) (Generation.mass_le_cost hg i j hv)
  | child i _ ih =>
    rw [Valid] at h
    obtain ⟨_, _, hg, _, hc⟩ := h
    rw [charge]
    apply le_add_of_nonneg_of_le (add_nonneg (by positivity) (Generation.vectorCost_nonneg hg))
    exact le_trans (ih (hc i).2)
      (single_le_sum (fun j _ => charge_nonneg (hc j).2) (mem_univ i))

/-- Induction over the actual branching pattern. The positive C/R depth
decreases by at least one on each edge of this tree. -/
theorem charge_le_rank (h : t.Valid) :
    t.charge ≤ (2 ^ 75) ^ (t.label.rank + 1) * t.mass ^ 4 := by
  induction t with
  | node l m g n c ih =>
    rw [Valid] at h
    obtain ⟨hk, _, hg, hl, hc⟩ := h
    have hchild (i : Fin n) :
        (c i).charge ≤ (2 ^ 75) ^ l.rank * (c i).mass ^ 4 := by
      apply le_trans (ih i (hc i).2)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Label.next_rank hk (hc i).1)) (by positivity)
    have hlocal : m ^ 4 + g.vectorCost ≤
        (2 ^ 75) ^ l.rank * (m ^ 4 + g.vectorCost) :=
      le_mul_of_one_le_left (add_nonneg (by positivity) (Generation.vectorCost_nonneg hg))
        (one_le_pow₀ (by norm_num))
    rw [charge, label, mass]
    calc
      _ ≤ (2 ^ 75) ^ l.rank * (m ^ 4 + g.vectorCost) +
          ∑ i, (2 ^ 75) ^ l.rank * (c i).mass ^ 4 :=
        add_le_add hlocal (sum_le_sum fun i _ => hchild i)
      _ = (2 ^ 75) ^ l.rank * (m ^ 4 + g.vectorCost + ∑ i, (c i).mass ^ 4) := by
        rw [← mul_sum, ← mul_add]
      _ ≤ (2 ^ 75) ^ l.rank * (2 ^ 75 * m ^ 4) :=
        mul_le_mul_of_nonneg_left (Generation.charge_bound hg hl) (by positivity)
      _ = _ := by rw [pow_succ _ l.rank, mul_assoc]

/-- Keep the large exponent symbolic while converting the logarithmic depth
to a fixed power of the input size. -/
theorem charge_le_pow {X K E : ℕ} (h : t.Valid) (hX : 1 ≤ X)
    (hm : t.mass ≤ (X : ℝ) ^ 2) (hd : t.label.rank + 1 ≤ K * Nat.log 2 X)
    (he : 75 * K + 8 ≤ E) :
    t.charge ≤ (X : ℝ) ^ E := by
  have hxr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have hdepth : ((2 : ℝ) ^ 75) ^ (t.label.rank + 1) ≤ (X : ℝ) ^ (75 * K) := by
    calc
      _ ≤ ((2 : ℝ) ^ 75) ^ (K * Nat.log 2 X) := pow_le_pow_right₀ (by norm_num) hd
      _ = ((2 : ℝ) ^ Nat.log 2 X) ^ (75 * K) := by
        rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ (Nat.log 2 X)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlog _
  calc
    _ ≤ _ := charge_le_rank h
    _ ≤ (X : ℝ) ^ (75 * K) * ((X : ℝ) ^ 2) ^ 4 :=
      mul_le_mul hdepth (pow_le_pow_left₀ (le_trans zero_le_one (one_le_mass h)) hm _)
        (by positivity) (by positivity)
    _ = (X : ℝ) ^ (75 * K + 8) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hxr he

theorem exponent_slack : 8 + 75 * 2 ^ 63 + 2 < (2 : ℕ) ^ 70 := by decide

/-- The I1 count estimate. The three conclusions use one absolute exponent. -/
theorem count {X : ℕ} (h : t.Valid) (hX : 16 ≤ X) (hm : t.mass ≤ (X : ℝ) ^ 2)
    (hp : t.label.potential ≤ 2 ^ 46 * ((Nat.log 2 X : ℝ) + 1)) :
    t.nodes ≤ X ^ (2 ^ 70) ∧ t.charge ≤ (X : ℝ) ^ (2 ^ 70) ∧
      ∀ x, t.HasMass x → x ≤ (X : ℝ) ^ (2 ^ 70) := by
  have he : 75 * 2 ^ 63 + 8 ≤ (2 : ℕ) ^ 70 := by have := exponent_slack; omega
  have hc := charge_le_pow h (show 1 ≤ X by omega) hm (Label.initial_rank hX hp) he
  refine ⟨?_, hc, fun _ hx => le_trans (mass_le_charge h hx) hc⟩
  exact_mod_cast le_trans (nodes_le_charge h) hc

end TaskTree

end GI.Tasks
