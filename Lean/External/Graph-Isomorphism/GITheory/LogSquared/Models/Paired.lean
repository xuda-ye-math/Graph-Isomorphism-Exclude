module

public import GITheory.LogSquared.Models.Sizes

@[expose] public section

/-!
# Passing a paired block through the derived subgroup
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {k m : ℕ} {Z : Type} [AddCommGroup Z] [Module F Z]
  [Finite T] [Nontrivial T] [Finite F] [NeZero k]

theorem from_derived (hm : 20 ≤ m) (hmk : m ≤ 8*k) {σ : F ≃+* F}
    {G K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (hg : Contains σ G) (hd : ⁅G,G⁆ ≤ K)
    (p : K →* T) (hp : p.ker ≤ Subgroup.center K) : Sizes T F m := by
  have h : Contains σ K := fun g => hd (hg.derived (.inl (by omega)) g)
  let f := (block (ι := Pair k) σ Z).codRestrict K h
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  exact from_block hm hmk (p.comp f) (pull_center p hp f hf)

end GI.LogSquared.Models

