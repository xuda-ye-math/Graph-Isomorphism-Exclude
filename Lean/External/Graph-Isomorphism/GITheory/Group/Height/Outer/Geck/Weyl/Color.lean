module

public import GITheory.Group.Geck.Types

@[expose] public section

/-!
# Signs for the Cartan block

The matrices of Geck use absolute Cartan entries. Changing the sign
on one color class of the diagram gives the signed entries of the
coroot reflections. Both classes are explicit for each exceptional
diagram used in the split and twisted families.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

structure Coloring (b : P.Base) where
  sign : b.support → ℤ
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  cartan : ∀ i j, sign i * |b.cartanMatrix i j| = sign j * b.cartanMatrix i j

theorem Coloring.nonzero (s : Coloring b) (K : Type*) [Field K] (i : b.support) :
    (s.sign i : K) ≠ 0 := by
  rcases s.unit i with h|h <;> simp [h]

private theorem coloring_of_cartan {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : HasCartan b A) (s : Fin n → ℤ) (hu : ∀ i, s i = 1 ∨ s i = -1)
    (hs : ∀ i j, s i * |A i j| = s j * A i j) : Nonempty (Coloring b) := by
  obtain ⟨e,he⟩ := h
  refine ⟨⟨fun i => s (e.symm i),fun _ => hu _,?_⟩⟩
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simpa only [e.symm_apply_apply,he] using hs i j

theorem split_coloring (h : SplitType b) : Nonempty (Coloring b) := by
  rcases h with h|h|h|h|h
  · exact coloring_of_cartan h ![1,-1] (by decide) (by decide)
  · exact coloring_of_cartan h ![1,-1,1,-1] (by decide) (by decide)
  · exact coloring_of_cartan h ![1,-1,-1,1,-1,1] (by decide) (by decide +kernel)
  · exact coloring_of_cartan h ![1,-1,-1,1,-1,1,-1] (by decide) (by decide +kernel)
  · exact coloring_of_cartan h ![1,-1,-1,1,-1,1,-1,1] (by decide) (by decide +kernel)

theorem twisted_coloring {e : ℕ} (h : TwistedType b e) : Nonempty (Coloring b) := by
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact coloring_of_cartan h ![1,-1,1,1] (by decide) (by decide +kernel)
  · exact coloring_of_cartan h ![1,-1,-1,1,-1,1] (by decide) (by decide +kernel)

end GI.Geck.Bruhat
