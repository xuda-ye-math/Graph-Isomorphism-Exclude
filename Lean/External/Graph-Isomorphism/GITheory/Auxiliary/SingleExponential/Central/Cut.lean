module

public import GITheory.Auxiliary.SingleExponential.Forest.Domains

@[expose] public section

/-!
# The independent subgroup at a cut

A permutation belongs to the subgroup exactly when it preserves the
cut and its restriction to the selected letters still lies in the group.
The complement gives a multiplicative projection to the other letters.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut

open Equiv GI.Position.Batches.Mixed Forest

variable {X : Type} [DecidableEq X] {A B D : Finset X} {H K : Subgroup (Perm X)}

omit [DecidableEq X] in
def setwise (K : Subgroup (Perm X)) (A : Finset X) : Subgroup (Perm X) where
  carrier := {g | g ∈ K ∧ Stable g A}
  one_mem' := ⟨K.one_mem,fun _ => Iff.rfl⟩
  mul_mem' h k := ⟨K.mul_mem h.1 k.1,fun x => (h.2 _).trans (k.2 x)⟩
  inv_mem' h := ⟨K.inv_mem h.1,h.2.inv⟩

def group (K : Subgroup (Perm X)) (A : Finset X) : Subgroup (Perm X) :=
  (K.comap (maskHom (setwise K A).subtype A fun g => g.property.2)).map (setwise K A).subtype

theorem mem {g : Perm X} :
    g ∈ group K A ↔ g ∈ K ∧ ∃ h : Stable g A, mask g A h ∈ K := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.property.1,u.property.2,hu⟩
  rintro ⟨hg,h,ht⟩
  exact ⟨⟨g,hg,h⟩,ht,rfl⟩

theorem le : group K A ≤ K := fun _ h => (mem.mp h).1

theorem independent : Independent (group K A) A := by
  refine ⟨fun _ h => (mem.mp h).2.choose,?_⟩
  intro g hg
  obtain ⟨_,h,ht⟩ := mem.mp hg
  refine mem.mpr ⟨ht,mask_stable h h,?_⟩
  have he : mask (mask g A h) A (mask_stable h h) = mask g A h := by
    ext x
    by_cases hx : x ∈ A
    · rw [mask_in _ hx]
    rw [mask_out _ hx,mask_out _ hx]
  exact he.symm ▸ ht

theorem greatest (h : H ≤ K) (hi : Independent H A) : H ≤ group K A :=
  fun g hg => mem.mpr ⟨h hg,hi.fixed g hg,h (hi.restrict g hg)⟩

theorem at_empty (K : Subgroup (Perm X)) : group K ∅ = K :=
  le_antisymm le (greatest le_rfl (Independent.pointwise (by simp)))

variable [Fintype X]

theorem at_full (K : Subgroup (Perm X)) : group K Finset.univ = K := by
  have hi : Independent K (∅ : Finset X) := Independent.pointwise (by simp)
  exact le_antisymm le (greatest le_rfl (by simpa using hi.compl))

def remaining (K : Subgroup (Perm X)) (A : Finset X) : group K A →* K :=
  (maskHom (group K A).subtype Aᶜ
    (fun g => independent.compl.fixed _ g.property)).codRestrict K
    (fun g => le (independent.compl.restrict _ g.property))

theorem on (g : group K A) {x : X} (h : x ∈ A) : (remaining K A g).val x = x :=
  mask_out (independent.compl.fixed _ g.property) (fun he => Finset.mem_compl.mp he h)

theorem off (g : group K A) {x : X} (h : x ∉ A) : (remaining K A g).val x = g.val x :=
  mask_in (independent.compl.fixed _ g.property) (Finset.mem_compl.mpr h)

def Good (K : Subgroup (Perm X)) (A : Finset X) : Prop :=
  (group K A).relIndex K ≤ 2 ^ (484 * Fintype.card X)

theorem good_of (h : H ≤ K) (hi : Independent H A)
    (hc : H.relIndex K ≤ 2 ^ (484 * Fintype.card X)) : Good K A :=
  (Subgroup.relIndex_le_of_le_left (greatest h hi) (by
    rw [Subgroup.relIndex]; exact Subgroup.index_ne_zero)).trans hc

theorem good_empty (K : Subgroup (Perm X)) : Good K ∅ := by
  rw [Good,at_empty,Subgroup.relIndex_self]
  exact Nat.one_le_pow _ _ (by decide)

inductive Reach (K : Subgroup (Perm X)) : Finset X → Prop
  | empty : Reach K ∅
  | add {A : Finset X} {x : X} : Reach K A → x ∉ A → Good K (insert x A) →
      Reach K (insert x A)

theorem Reach.good (h : Reach K A) : Good K A := by
  cases h with
  | empty => exact good_empty K
  | add _ _ e => exact e

end GI.Auxiliary.SingleExponential.Central.Cut
