module

public import GITheory.Position.Batches.Mixed.Shrink

@[expose] public section

/-!
# Extension of retained wreath elements by the identity

The permutation sign on a retained letter type agrees with the sign
of its extension on the entire original type. A discarded letter type
has no retained points, so its sign condition is automatic.
-/

namespace GI.Position.Batches.Mixed

open Equiv

universe v
variable {G X : Type v} {ι : Type*} [Group G] [DecidableEq X] {C : Finset X}

def inflate (p : Wreath G C) : Wreath G X :=
  ⟨fun x => if h : x ∈ C then p.base ⟨x,h⟩ else 1,
    Perm.ofSubtype (p := fun x => x ∈ C) p.outer⟩

theorem inflate_in (p : Wreath G C) (x : C) :
    (inflate p).outer x.val = (p.outer x).val ∧ (inflate p).base x.val = p.base x :=
  ⟨Perm.ofSubtype_apply_of_mem _ x.property,dite_eq_left x.property⟩

theorem inflate_out (p : Wreath G C) {x : X} (hx : x ∉ C) :
    (inflate p).outer x = x ∧ (inflate p).base x = 1 :=
  ⟨Perm.ofSubtype_apply_of_not_mem _ hx,dite_eq_right hx⟩

namespace Layout

variable [Fintype X] [DecidableEq ι] (A : Layout G X ι) (B : Finset X)
  (p : Wreath G (A.kept B))

theorem inflate_color :
    (∀ x, A.color ((inflate p).outer x) = A.color x) ↔
      ∀ x, (A.shrink B).color (p.outer x) = (A.shrink B).color x := by
  constructor
  · intro h x
    exact (congrArg A.color (inflate_in p x).1.symm).trans (h x.val)
  · intro h x
    by_cases hx : x ∈ A.kept B
    · rw [(inflate_in p ⟨x,hx⟩).1]
      exact h ⟨x,hx⟩
    · rw [(inflate_out p hx).1]

theorem inflate_sign (h : ∀ x, A.color ((inflate p).outer x) = A.color x) (i : ι) :
    Perm.sign (mask (inflate p).outer (A.fiber i) (A.stable_fiber h i)) =
      Perm.sign (mask p.outer ((A.shrink B).fiber i)
        ((A.shrink B).stable_fiber ((A.inflate_color B p).mp h) i)) := by
  rw [← Perm.sign_ofSubtype (p := fun x => x ∈ A.kept B)]
  apply congrArg Perm.sign
  ext x
  by_cases hx : x ∈ A.kept B
  · rw [Perm.ofSubtype_apply_of_mem _ hx]
    have hi : (⟨x,hx⟩ : A.kept B) ∈ (A.shrink B).fiber i ↔ x ∈ A.fiber i := by
      rw [mem_fiber,mem_fiber]
      rfl
    by_cases he : x ∈ A.fiber i
    · rw [mask_in _ he,mask_in _ (hi.mpr he),(inflate_in p ⟨x,hx⟩).1]
    · rw [mask_out _ he,mask_out _ (mt hi.mp he)]
  · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
    by_cases he : x ∈ A.fiber i
    · rw [mask_in _ he,(inflate_out p hx).1]
    · rw [mask_out _ he]

theorem inflate_iff : inflate p ∈ A.ambient ↔ p ∈ (A.shrink B).ambient := by
  rw [ambient_iff,ambient_iff]
  constructor
  · rintro ⟨h,hb,hs⟩
    refine ⟨(A.inflate_color B p).mp h,fun x => ?_,fun i hi => ?_⟩
    · have h₀ := hb x.val
      rw [(inflate_in p x).2] at h₀
      exact h₀
    · rw [← A.inflate_sign B p h i]
      exact hs i ((A.shrink_letter B i).mp hi).1
  · rintro ⟨h,hb,hs⟩
    have hc := (A.inflate_color B p).mpr h
    refine ⟨hc,fun x => ?_,fun i hi => ?_⟩
    · by_cases hx : x ∈ A.kept B
      · rw [(inflate_in p ⟨x,hx⟩).2]
        exact hb ⟨x,hx⟩
      · rw [(inflate_out p hx).2]
        exact Subgroup.one_mem _
    · rw [A.inflate_sign B p hc i]
      rcases A.kept_letter B i hi with he|he
      · rw [mask_eq_one _ _,map_one]
        intro x hx
        exact False.elim (Finset.ne_empty_of_mem (Finset.mem_inter.mpr
          ⟨x.property,(A.mem_fiber _ _).mpr (((A.shrink B).mem_fiber x i).mp hx)⟩) he)
      · exact hs i ((A.shrink_letter B i).mpr ⟨hi,he⟩)

end Layout
end GI.Position.Batches.Mixed
