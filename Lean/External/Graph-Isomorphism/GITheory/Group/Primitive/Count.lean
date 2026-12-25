module

public import GITheory.Group.Primitive.Base

@[expose] public section

/-!
# Counting incidences in finite relations
-/

namespace GI.Primitive

open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def count (P : X → Prop) := (Finset.univ.filter P).card

theorem count_congr {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) : count P = count Q :=
  congrArg count (funext (fun x => propext (h x)))

theorem count_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : count P ≤ count Q :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun x _ => h x))

theorem count_equiv {P : X → Prop} {Q : Y → Prop} (e : X ≃ Y)
    (h : ∀ x, P x ↔ Q (e x)) : count P = count Q := by
  apply Finset.card_bij' (fun x _ => e x) (fun y _ => e.symm y)
  · intro x hx; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← h] using hx
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (h _).mpr (by rwa [e.apply_symm_apply])
  · exact fun _ _ => e.symm_apply_apply _
  · exact fun _ _ => e.apply_symm_apply _

theorem count_le (P : X → Prop) : count P ≤ Fintype.card X := Finset.card_le_univ _

theorem count_pos {P : X → Prop} {x : X} (hx : P x) : 0 < count P :=
  Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

theorem count_union (P Q : X → Prop) :
    count (fun x => P x ∨ Q x) ≤ count P + count Q := by
  unfold count
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using hx

theorem count_compl (P : X → Prop) : count P + count (fun x => ¬ P x) = Fintype.card X := by
  rw [count, count, Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem count_true : count (fun _ : X => True) = Fintype.card X := by simp [count]

theorem count_eq (x : X) : count (fun y => y = x) = 1 := by
  apply Finset.card_eq_one.mpr
  exact ⟨x, by ext; simp⟩

theorem count_ne (x : X) : count (fun y => y ≠ x) + 1 = Fintype.card X := by
  have h := count_compl (fun y => y = x)
  rw [count_eq, add_comm] at h
  exact h

theorem count_swap (R : X → Y → Prop) :
    ∑ x, count (R x) = ∑ y, count (fun x => R x y) := by
  simp only [count, Finset.card_filter]
  exact Finset.sum_comm

theorem count_prod (R : X × Y → Prop) :
    count R = ∑ x, count (fun y => R (x,y)) := by
  simp only [count, Finset.card_filter, Fintype.sum_prod_type]

theorem count_prod' (R : X × Y → Prop) :
    count R = ∑ y, count (fun x => R (x,y)) := by
  rw [count_prod]
  exact count_swap (fun x y => R (x,y))

theorem sum_const_card (m : ℕ) : ∑ _ : X, m = Fintype.card X * m := by
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]

theorem incidence (R : X → Y → Prop) {a b : ℕ} (ha : ∀ x, a ≤ count (R x))
    (hb : ∀ y, count (fun x => R x y) ≤ b) :
    Fintype.card X * a ≤ Fintype.card Y * b := by
  rw [← sum_const_card, ← sum_const_card]
  exact (Finset.sum_le_sum (fun x _ => ha x)).trans
    ((count_swap R).le.trans (Finset.sum_le_sum (fun y _ => hb y)))

theorem count_of_covered {P : X → Prop} (R : Y → X → Prop)
    (h : ∀ x, P x → ∃ y, R y x) : count P ≤ ∑ y, count (R y) := by
  unfold count
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro x hx
  obtain ⟨y, hy⟩ := h x (Finset.mem_filter.mp hx).2
  exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩

theorem guarded_count (P : X → Prop) (q : Prop) :
    count (fun x => q ∧ P x) = if q then count P else 0 := by
  by_cases h : q <;> simp [count, h]

theorem weighted_count (P : X → Prop) (k : ℕ) :
    (∑ x, if P x then k else 0) = count P * k := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, count]

end

end GI.Primitive
