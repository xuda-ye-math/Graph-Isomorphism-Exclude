module

public import Mathlib.Algebra.Lie.Subalgebra

@[expose] public section

/-!
# Right-nested brackets generate the Lie span

A submodule containing the generators and stable under bracketing
on the left by each generator contains their Lie span. The Jacobi
identity supplies stability under an arbitrary bracket.
-/

namespace GI.Geck.Bruhat

open LieSubalgebra

variable {R L I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem lieSpan_le_of_stable {s : Set L} {V : Submodule R L}
    (hg : ∀ x ∈ s, x ∈ V) (hs : ∀ x ∈ s, ∀ y ∈ V, ⁅x,y⁆ ∈ V) :
    (lieSpan R L s).toSubmodule ≤ V := by
  intro x hx
  suffices ∀ x ∈ lieSpan R L s, x ∈ V ∧ ∀ y ∈ V, ⁅x,y⁆ ∈ V from (this x hx).1
  intro u hu
  induction hu using lieSpan_induction with
  | mem x hx => exact ⟨hg x hx,hs x hx⟩
  | zero => exact ⟨V.zero_mem,fun y _ => by rw [zero_lie]; exact V.zero_mem⟩
  | add x y _ _ hx hy =>
    refine ⟨V.add_mem hx.1 hy.1,fun z hz => ?_⟩
    rw [add_lie]
    exact V.add_mem (hx.2 z hz) (hy.2 z hz)
  | smul a x _ hx =>
    refine ⟨V.smul_mem a hx.1,fun z hz => ?_⟩
    rw [smul_lie]
    exact V.smul_mem a (hx.2 z hz)
  | lie x y _ _ hx hy =>
    refine ⟨hx.2 y hy.1,fun z hz => ?_⟩
    rw [lie_lie]
    exact V.sub_mem (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))

/-- The final generator is separate, so the bracket is always nonempty. -/
def nested (X : I → L) : List I → I → L
  | [], i => X i
  | j :: w, i => ⁅X j,nested X w i⁆

theorem nested_mem (R : Type*) [CommRing R] [LieAlgebra R L]
    (X : I → L) (w : List I) (i : I) : nested X w i ∈ lieSpan R L (Set.range X) := by
  induction w with
  | nil => exact subset_lieSpan (Set.mem_range_self i)
  | cons j w hw => exact LieSubalgebra.lie_mem _ (subset_lieSpan (Set.mem_range_self j)) hw

theorem span_nested (R : Type*) [CommRing R] [LieAlgebra R L] (X : I → L) :
    (lieSpan R L (Set.range X)).toSubmodule =
      Submodule.span R {x | ∃ w i, nested X w i = x} := by
  refine le_antisymm (lieSpan_le_of_stable ?_ ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨[],i,rfl⟩
  · rintro _ ⟨i,rfl⟩ y hy
    induction hy using Submodule.span_induction with
    | mem x h =>
      obtain ⟨w,j,rfl⟩ := h
      exact Submodule.subset_span ⟨i :: w,j,rfl⟩
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx
  · rintro _ ⟨w,i,rfl⟩
    exact nested_mem R X w i

end GI.Geck.Bruhat
