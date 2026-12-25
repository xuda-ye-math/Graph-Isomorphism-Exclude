module

public import GITheory.Auxiliary.SingleExponential.Coloring.Orientation

@[expose] public section

/-!
# Common refinement of oriented tests

A permutation even on each color class acts evenly on any union of
classes. Restricting a permutation to a union is reduced to one class
and the complement in that union.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [Fintype X] [DecidableEq X] {c d : Paint X} {g : Perm X}

omit [Fintype X] in
theorem difference {s t : Finset X} (hs : Stable g s) (ht : Stable g t) :
    Stable g (s \ t) := fun x => by rw [Finset.mem_sdiff,Finset.mem_sdiff,hs x,ht x]

omit [Fintype X] in
theorem split_mask {s t : Finset X} (hs : Stable g s) (ht : Stable g t) (hle : t ⊆ s) :
    mask g s hs = mask g t ht * mask g (s \ t) (difference hs ht) := by
  ext x
  rw [Perm.mul_apply]
  by_cases h : x ∈ t
  · rw [mask_in _ (hle h),mask_out _ (fun hu => (Finset.mem_sdiff.mp hu).2 h),mask_in _ h]
  by_cases hx : x ∈ s
  · rw [mask_in _ hx,mask_in _ (Finset.mem_sdiff.mpr ⟨hx,h⟩),
      mask_out _ (fun hu => h ((ht x).mp hu))]
  rw [mask_out _ hx,mask_out _ (fun hu => hx (Finset.mem_sdiff.mp hu).1),mask_out _ h]

def Saturated (c : Paint X) (s : Finset X) :=
  ∀ x y, c y = c x → (y ∈ s ↔ x ∈ s)

theorem even_of_saturated (hg : g ∈ oriented c) {s : Finset X}
    (hc : Saturated c s) (hs : Stable g s) : Perm.sign (mask g s hs) = 1 := by
  obtain ⟨he,hk⟩ := mem_oriented.mp hg
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = ∅
    · subst s
      have hz : mask g ∅ hs = 1 := Perm.ext fun _ => mask_out _ (by simp)
      rw [hz,map_one]
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hin : part c x ⊆ s := fun y hy => (hc x y (mem_part _ _ |>.mp hy)).mpr hx
    have hlt := Finset.sdiff_ssubset hin ⟨x,(mem_part _ _).mpr rfl⟩
    have hr : Saturated c (s \ part c x) := by
      intro a b e
      rw [Finset.mem_sdiff,Finset.mem_sdiff,hc a b e,mem_part,mem_part,e]
    rw [split_mask hs (he.stable x) hin,map_mul,hk x,ih _ hlt hr _,one_mul]

theorem refine_le (h : ∀ x y, c x = c y → d x = d y) : oriented c ≤ oriented d := by
  intro g hg
  have he : Preserves d g := fun x => h _ _ (preserves hg x)
  refine mem_oriented.mpr ⟨he,fun x => even_of_saturated hg ?_ _⟩
  intro a b hab
  rw [mem_part,mem_part,h b a hab]

theorem blend_le (c d : Paint X) : oriented (blend c d) ≤ oriented c ⊓ oriented d :=
  le_inf (refine_le fun x y h => ((blend_eq c d x y).mp h).1)
    (refine_le fun x y h => ((blend_eq c d x y).mp h).2)

def binary (s : Finset X) : Paint X := fun x => [decide (x ∈ s)]

theorem binary_cost (s : Finset X) : cost (binary s) = Fintype.card X := by
  simp [cost,binary]

theorem binary_stable {s : Finset X} (hg : g ∈ oriented (binary s)) : Stable g s := by
  intro x
  simpa [binary] using preserves hg x

theorem binary_even {s : Finset X} (hg : g ∈ oriented (binary s)) :
    Perm.sign (mask g s (binary_stable hg)) = 1 :=
  even_of_saturated hg (fun _ _ h => by simpa [binary] using h) _

end GI.Auxiliary.SingleExponential.Coloring
