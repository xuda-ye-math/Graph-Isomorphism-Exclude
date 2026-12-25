module

public import GIMachine.Graph.Rooted.Formula.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# First row above a parent

The location is the number of nonempty initial segments containing
no matching label. The resulting expression is total even on malformed
packets. If a matching row exists the formula returns the least one.
-/

namespace GI.RAM.First.Parent

open Formula

def hits (f : ℕ → ℕ) (v n : ℕ) :=
  ∑ i ∈ Finset.range n, if f i = v then 1 else 0

def locate (n : ℕ) (f : ℕ → ℕ) (v : ℕ) :=
  ∑ i ∈ Finset.range n, if hits f v (i+1) = 0 then 1 else 0

theorem hits_zero (f : ℕ → ℕ) (v n : ℕ) :
    hits f v n = 0 ↔ ∀ i, i < n → f i ≠ v := by
  rw [hits,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

theorem locate_first {n : ℕ} {f : ℕ → ℕ} {v : ℕ} (i : Fin n)
    (hi : f i.val = v) (first : ∀ j, j < i.val → f j ≠ v) :
    locate n f v = i.val := by
  have h (j : ℕ) : hits f v (j+1) = 0 ↔ j < i.val := by
    rw [hits_zero]
    constructor
    · intro h
      by_contra! he
      exact h i.val (by omega) hi
    · intro h k hk
      exact first k (by omega)
  unfold locate
  simp only [h]
  rw [← Finset.sum_filter,show {j ∈ Finset.range n | j < i.val} = Finset.range i.val by
    ext j; simp; omega]
  simp

theorem locate_spec {n : ℕ} {f : ℕ → ℕ} {v : ℕ}
    (witness : ∃ i : Fin n, f i.val = v) :
    ∃ i : Fin n, locate n f v = i.val ∧ f i.val = v := by
  have h : ∃ i, i < n ∧ f i = v := by
    obtain ⟨i,hi⟩ := witness
    exact ⟨i.val,i.isLt,hi⟩
  obtain ⟨hl,he⟩ := Nat.find_spec h
  let i : Fin n := ⟨Nat.find h,hl⟩
  refine ⟨i,locate_first i he ?_,he⟩
  intro j hj eq
  exact Nat.find_min h hj ⟨by change j < i.val at hj; omega,eq⟩

def lookup (w : Bits) (i : ℕ) := field w (i+2)

variable {α : Type} {Γ : Context α} {w : α → Bits} {n v : α → ℕ}

theorem lookup_num (h : Word Γ w) (hi : Num Γ v) :
    Num Γ (fun a => lookup (w a) (v a)) := h.field (hi.add (Num.const _ 2))

theorem locate_num (hn : Num Γ n) (h : Word Γ w) (hv : Num Γ v) :
    Num Γ (fun a => locate (n a) (lookup (w a)) (v a)) := by
  have j := Num.index Γ.bind
  have hit := (lookup_num h.lift.lift j).iteEq hv.lift.lift (Num.const _ 1) (Num.const _ 0)
  have count := Num.sum' ((Num.index Γ).add (Num.const _ 1)) hit
  exact Num.sum' hn (count.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0))

end GI.RAM.First.Parent
