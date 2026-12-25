module

public import GITheory.Group.Height.Outer.Opposite.Basic
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
# Root groups with one or two parameters

Both types of root group have a well-defined first parameter.
A long root ignores the second parameter. A short root uses the
twisted multiplication law, and squaring recovers the second layer.
-/

namespace GI.Wilson

variable {G I F : Type*} [Group G] [Field F]

structure RootData (H : Subgroup G) (X : I → Subgroup G) (τ : F ≃+* F) where
  twist : ∀ a, τ (τ a) = a^2
  x : I → F → F → G
  mul : ∀ i a b c d, x i a b * x i c d = x i (a+c) (b+d+a*τ c)
  first : ∀ i a b c d, x i a b = x i c d → a = c
  mem : ∀ i g, g ∈ X i ↔ ∃ a b, x i a b = g
  χ : I → H →* Fˣ
  scale : ∀ i (h : H) a b, h.val * x i a b * h.val⁻¹ =
    x i ((χ i h).val * a) ((χ i h).val * τ (χ i h).val * b)
  onto : ∀ i, Function.Surjective (χ i)

namespace RootData

variable {H : Subgroup G} {X : I → Subgroup G} {τ : F ≃+* F} (w : RootData H X τ)

/-- Commutators of positive roots belong to the interval of intermediate roots.
The same hypothesis will be used separately for the opposite roots. -/
structure Side [LinearOrder I] (P : I → Prop) (U : Subgroup G) : Prop where
  gen : (⨆ i, ⨆ _ : P i, X i) = U
  sep : ∀ i j, P i → P j → i ≠ j → ∃ h, w.χ i h = 1 ∧ w.χ j h ≠ 1
  comm : ∀ i j, P i → P j → i < j → ⁅X i,X j⁆ ≤ ⨆ k, ⨆ _ : P k ∧ i < k ∧ k < j, X k

theorem zero (i : I) : w.x i 0 0 = 1 := by
  apply mul_left_cancel (a := w.x i 0 0)
  rw [w.mul,zero_add,zero_add,zero_mul,mul_one]

theorem one_ne (i : I) : w.x i 1 0 ≠ 1 :=
  fun he => one_ne_zero (w.first i _ _ _ _ (he.trans (w.zero i).symm))

theorem x_mem (i : I) (a b : F) : w.x i a b ∈ X i := (w.mem i _).mpr ⟨a,b,rfl⟩

theorem split (i : I) (a b : F) : w.x i a 0 * w.x i 0 b = w.x i a b := by
  rw [w.mul,add_zero,zero_add,map_zero,mul_zero,add_zero]

include w in
theorem conjugate (i : I) (h : H) {g : G} (hg : g ∈ X i) : h.val * g * h.val⁻¹ ∈ X i := by
  obtain ⟨a,b,rfl⟩ := (w.mem i g).mp hg
  rw [w.scale]
  exact w.x_mem _ _ _

theorem fixes (i : I) (h : H) (hh : w.χ i h = 1) {g : G} (hg : g ∈ X i) :
    h.val * g * h.val⁻¹ = g := by
  obtain ⟨a,b,rfl⟩ := (w.mem i g).mp hg
  rw [w.scale,hh,Units.val_one,map_one,one_mul,one_mul,one_mul]

theorem fixes_one_iff (i : I) (h : H) :
    h.val * w.x i 1 0 * h.val⁻¹ = w.x i 1 0 ↔ w.χ i h = 1 := by
  refine ⟨fun he => ?_,fun hh => w.fixes i h hh (w.x_mem i 1 0)⟩
  rw [w.scale,mul_one] at he
  exact Units.ext (w.first i _ _ _ _ he)

end RootData

end GI.Wilson
