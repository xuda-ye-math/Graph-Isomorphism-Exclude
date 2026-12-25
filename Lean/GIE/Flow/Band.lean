module

public import GIE.Flow.Loss
public import GIE.Flow.Obstacle

@[expose] public section

/-! # The total lost fraction along a chain of arbitrary length -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} {R : V → V → Prop}
variable {A B C S T U W X Y Z P Q : Finset V} {u v x y : V} {k t : ℕ}
variable [DecidableEq V]

/-- Consecutive classes disperse sets, and a new class is disjoint from
every earlier one. The middle index stores the union of all classes. -/
inductive Band (R : V → V → Prop) (t : ℕ) (A : Finset V) : Finset V → Finset V → Prop
  | base (a : t ≤ A.card) : Band R t A A A
  | add {W C B : Finset V} (p : Band R t A W C) (d : Disjoint W B)
      (b : t ≤ B.card) (e : Spread R C B) : Band R t A (W ∪ B) B

def port (R : V → V → Prop) (A W B : Finset V) (x y : V) :=
  x ∈ W ∧ y ∈ W ∧ x ∉ B ∧ y ∉ A ∧ R x y

namespace Band

theorem initial (p : Band R t A W B) : A ⊆ W ∧ t ≤ A.card := by
  induction p with
  | base a => exact ⟨Subset.rfl,a⟩
  | add _ _ _ _ ih => exact ⟨ih.1.trans subset_union_left,ih.2⟩

theorem terminal (p : Band R t A W B) : B ⊆ W ∧ t ≤ B.card := by
  cases p with
  | base a => exact ⟨Subset.rfl,a⟩
  | add _ _ b _ => exact ⟨subset_union_right,b⟩

theorem propagate (p : Band R t A W B) (ht : 0 < t)
    (s : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, port R A W B x y → y ∈ S ∪ Z)
    (h : Loss B (S ∩ B) t k) :
    Loss A ((S ∪ Z) ∩ A) t (k+(Z ∩ W).card) := by
  induction p generalizing k with
  | base a => exact h.spoil a Z
  | @add W C B p d b e ih =>
    have u : Loss C (S ∩ C) t (k+(Z ∩ B).card) := by
      apply e.pull (ht.trans_le b) _ (h.spoil b Z)
      intro x hx y hy f
      have a := p.terminal.1 (mem_inter.mp hx).2
      exact s (mem_inter.mp hx).1 ⟨mem_union_left _ a,mem_union_right _ hy,
        disjoint_left.mp d a,fun i => disjoint_left.mp d (p.initial.1 i) hy,f⟩
    have r : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, port R A W C x y → y ∈ S ∪ Z := by
      intro x hx y hy
      exact s hx ⟨mem_union_left _ hy.1,mem_union_left _ hy.2.1,disjoint_left.mp d hy.1,hy.2.2.2⟩
    have j : Disjoint (Z ∩ W) (Z ∩ B) := d.mono inter_subset_right inter_subset_right
    rw [inter_union_distrib_left,card_union_of_disjoint j,Nat.add_comm (Z ∩ W).card,
      ← Nat.add_assoc]
    exact ih r u

theorem loss (p : Band R t A W B) (ht : 0 < t)
    (a : P ⊆ A) (r : Barrier (port R A W B) P Q X.card S Z)
    (h : Loss B (B \ Q) t k) : Loss A P t (k+X.card) := by
  have h' := h.mono (show S ∩ B ⊆ B \ Q from fun _ m =>
    mem_sdiff.mpr ⟨(mem_inter.mp m).2,disjoint_left.mp r.exit (mem_inter.mp m).1⟩)
  exact ((p.propagate ht r.step h').mono (subset_inter r.entry a)).lift
    (Nat.add_le_add_left (le_trans (card_le_card inter_subset_left) r.size) _)

end Band

end GIE.Flow
