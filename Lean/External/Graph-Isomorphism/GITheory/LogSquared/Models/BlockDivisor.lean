module

public import GITheory.LogSquared.Models.NaturalCover

@[expose] public section

/-!
# The additive field survives in every paired block modulo the centre
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F] {k m n : ℕ}

theorem block_dvd [Finite T] [Finite F] (hm : 20 ≤ m) (hmk : m ≤ 8*k)
    (p : SpecialLinearGroup (Pair k) F →* T) (hp : p.ker ≤ Subgroup.center _) :
    Nat.card F ∣ Nat.card T := by
  let M := Matrix (Fin k) (Fin k) F
  let f : Multiplicative M →* T :=
    MonoidHom.mk' (fun a => p (shear a.toAdd)) (by
      intro a b
      rw [← map_mul, ← shear_add]
      rfl)
  have hi : Function.Injective f := fun _ _ h =>
    Multiplicative.toAdd.injective (shear_injective p hp h)
  have h := Subgroup.card_dvd_of_injective f hi
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative M ≃ M),Matrix.card_matrix,
    Nat.card_fin] at h
  exact (dvd_pow_self _ (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k)).ne').trans h

theorem linear_dvd [Finite T] [Finite F]
    (hm : 20 ≤ m) (hn : m ≤ 2*n)
    (p : SL(n,F) →* T) (hp : p.ker ≤ Subgroup.center _) : Nat.card F ∣ Nat.card T := by
  obtain ⟨u, hu⟩ := pad F (show 2*(n/2) ≤ n by omega)
  exact block_dvd hm (by omega : m ≤ 8*(n/2)) (p.comp u) (pull_center p hp u hu)

variable {Z : Type} [AddCommGroup Z] [Module F Z]
  [Finite T] [Finite F] [NeZero k]

theorem derived_dvd (hm : 20 ≤ m) (hmk : m ≤ 8*k) {σ : F ≃+* F}
    {G K : Subgroup (Space (Pair k) F Z ≃ₗ[F] Space (Pair k) F Z)}
    (hg : Contains σ G) (hd : ⁅G,G⁆ ≤ K)
    (p : K →* T) (hp : p.ker ≤ Subgroup.center K) : Nat.card F ∣ Nat.card T := by
  have h : Contains σ K := fun g => hd (hg.derived (.inl (by omega)) g)
  let f := (ClassicalGroup.block (ι := Pair k) σ Z).codRestrict K h
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  exact block_dvd hm hmk (p.comp f) (pull_center p hp f hf)

end GI.LogSquared.Models


