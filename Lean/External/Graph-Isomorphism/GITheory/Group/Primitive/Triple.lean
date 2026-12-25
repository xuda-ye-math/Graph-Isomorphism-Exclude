module

public import GITheory.Group.Primitive.Matching

@[expose] public section

/-!
# Uniform sections of a ternary orbit

For a doubly transitive group, a relation on triples of distinct
points has a common section size in all three coordinates. The
relation need only be invariant under the group.
-/

namespace GI.Primitive

open scoped Classical

variable {X : Type*} {H : Subgroup (Equiv.Perm X)}

def Double (H : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ ⦃x y u v⦄, x ≠ y → u ≠ v → ∃ g : H, g.val x = u ∧ g.val y = v

def Distinct (x y z : X) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

def Triple (H : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ ⦃x y z u v w⦄, Distinct x y z → Distinct u v w →
    ∃ g : H, g.val x = u ∧ g.val y = v ∧ g.val z = w

structure Ternary (H : Subgroup (Equiv.Perm X)) (R : X → X → X → Prop) : Prop where
  distinct : ∀ ⦃x y z⦄, R x y z → Distinct x y z
  invariant : ∀ (g : H) (x y z), R x y z ↔ R (g.val x) (g.val y) (g.val z)

variable [Fintype X]

theorem count_none {P : X → Prop} (h : ∀ x, ¬ P x) : count P = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => h x (Finset.mem_filter.mp hx).2)

theorem count_disjoint {P Q : X → Prop} (h : ∀ x, P x → ¬ Q x) :
    count P + count Q ≤ Fintype.card X := by
  exact (Nat.add_le_add_left (count_mono (P := Q) (Q := fun x => ¬ P x)
    (fun x hq hp => h x hp hq)) _).trans (count_compl P).le

theorem sum_offdiag {a : X} {f : X → ℕ} {s : ℕ} (h : ∀ x, x ≠ a → f x = s)
    (h0 : f a = 0) : ∑ x, f x = count (fun x => x ≠ a) * s := by
  rw [← weighted_count]
  apply Finset.sum_congr rfl
  intro x _
  split
  · exact h x ‹_›
  · rename_i hx
    rwa [not_ne_iff.mp hx]

theorem count_ne_pos {a b : X} (hne : a ≠ b) : 0 < count (fun x => x ≠ a) :=
  count_pos hne.symm

namespace Ternary

variable {R : X → X → X → Prop} (h : Ternary H R)
include h

omit [Fintype X] in
theorem swap : Ternary H (fun x y z => R x z y) where
  distinct _ _ _ hr := ⟨(h.distinct hr).2.1, (h.distinct hr).1, (h.distinct hr).2.2.symm⟩
  invariant g x y z := h.invariant g x z y

omit [Fintype X] in
theorem flip : Ternary H (fun x y z => R y x z) where
  distinct _ _ _ hr := ⟨(h.distinct hr).1.symm, (h.distinct hr).2.2, (h.distinct hr).2.1⟩
  invariant g x y z := h.invariant g y x z

theorem uniform (hd : Double H) {x y u v : X} (hxy : x ≠ y) (huv : u ≠ v) :
    count (R x y) = count (R u v) := by
  obtain ⟨g, hx, hy⟩ := hd hxy huv
  apply count_equiv g.val
  intro z
  rw [← hx, ← hy]
  exact h.invariant _ _ _ _

theorem left_empty (x : X) : count (R x x) = 0 :=
  count_none fun _ hr => (h.distinct hr).1 rfl

theorem middle (hd : Double H) {x y : X} (hxy : x ≠ y) :
    count (fun z => R x z y) = count (R x y) := by
  apply Nat.eq_of_mul_eq_mul_left (count_ne_pos hxy)
  have ha := sum_offdiag (f := fun z => count (R x z)) (a := x)
    (fun _ hz => h.uniform hd hz.symm hxy) (h.left_empty x)
  have hb := sum_offdiag (f := fun z => count (fun t => R x t z)) (a := x)
    (fun _ hz => h.swap.uniform hd hz.symm hxy) (h.swap.left_empty x)
  exact hb.symm.trans ((count_swap (R x)).symm.trans ha)

theorem first (hd : Double H) {x y : X} (hxy : x ≠ y) :
    count (fun z => R z x y) = count (R x y) := by
  exact (h.flip.middle hd hxy).trans (h.uniform hd hxy.symm hxy)

end Ternary

end GI.Primitive
