module

public import GIMachine.Graph.Rooted.Formula.Vector
public import GIMachine.First.Cap.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Finite checks for the block search

Each test produces zero or one in a scratch register. Quantification
over a finite interval counts the successful tests. All programs are
uniform in the context and in the lengths of the intervals.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula
open scoped Classical

def mark (p : Prop) : ℕ := if p then 1 else 0

theorem mark_zero (p : Prop) : mark p = 0 ↔ ¬ p := by simp [mark]

theorem mark_one (p : Prop) : mark p = 1 ↔ p := by simp [mark]

theorem mark_le (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> decide

variable {α : Type} {Γ : Context α} {P Q : α → Prop} {m n : α → ℕ}

def Check (Γ : Context α) (P : α → Prop) := Num Γ (fun a => mark (P a))

theorem Check.num (h : Check Γ P) : Num Γ (fun a => mark (P a)) := h

theorem Check.congr (h : Check Γ P) (e : ∀ a, P a ↔ Q a) : Check Γ Q :=
  (funext (fun a => propext (e a)) : P = Q) ▸ h

theorem Check.eq (hm : Num Γ m) (hn : Num Γ n) : Check Γ (fun a => m a = n a) :=
  (hm.iteEq hn (Num.const _ 1) (Num.const _ 0)).congr (fun _ => by simp [mark])

theorem Check.lt (hm : Num Γ m) (hn : Num Γ n) : Check Γ (fun a => m a < n a) :=
  (hm.iteLt hn (Num.const _ 1) (Num.const _ 0)).congr (fun _ => by simp [mark])

theorem Check.finEq {i j : ∀ a, Fin (n a)} (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) : Check Γ (fun a => i a = j a) :=
  (Check.eq hi hj).congr (fun _ => Fin.val_inj)

theorem Check.neg (h : Check Γ P) : Check Γ (fun a => ¬ P a) :=
  (Check.eq h.num (Num.const _ 0)).congr (fun _ => mark_zero _)

theorem Check.both (hp : Check Γ P) (hq : Check Γ Q) : Check Γ (fun a => P a ∧ Q a) :=
  (hp.num.mul hq.num).congr (fun a => by by_cases h : P a <;> simp [mark,h])

theorem Check.either (hp : Check Γ P) (hq : Check Γ Q) : Check Γ (fun a => P a ∨ Q a) :=
  (hp.neg.both hq.neg).neg.congr (fun _ => by tauto)

theorem Check.implies (hp : Check Γ P) (hq : Check Γ Q) : Check Γ (fun a => P a → Q a) :=
  (hp.neg.either hq).congr (fun _ => by tauto)

theorem Check.choose {u v : α → Bits} (hp : Check Γ P) (hu : Word Γ u) (hv : Word Γ v)
    [DecidablePred P] : Word Γ (fun a => if P a then u a else v a) :=
  (Word.iteEq hp.num (Num.const Γ 1) hu hv).congr (fun _ => by simp [mark_one])

theorem Check.select {u v : α → ℕ} (hp : Check Γ P) (hu : Num Γ u) (hv : Num Γ v)
    [DecidablePred P] : Num Γ (fun a => if P a then u a else v a) :=
  (hp.num.iteEq (Num.const Γ 1) hu hv).congr (fun _ => by simp [mark_one])

theorem Check.existsFin (hn : Num Γ n) {p : ∀ a, Fin (n a) → Prop}
    (hp : Check (Γ.bindFin n) (fun z => p z.1 z.2)) : Check Γ (fun a => ∃ i, p a i) := by
  have count := Num.sumFin hn (f := fun a i => mark (p a i)) hp.num
  apply (Check.eq count (Num.const Γ 0)).neg.congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [mark_zero]

theorem Check.forallFin (hn : Num Γ n) {p : ∀ a, Fin (n a) → Prop}
    (hp : Check (Γ.bindFin n) (fun z => p z.1 z.2)) : Check Γ (fun a => ∀ i, p a i) :=
  (Check.existsFin hn (p := fun a i => ¬ p a i) hp.neg).neg.congr (fun _ => by simp)

end GI.RAM.FrameTable.Labels
