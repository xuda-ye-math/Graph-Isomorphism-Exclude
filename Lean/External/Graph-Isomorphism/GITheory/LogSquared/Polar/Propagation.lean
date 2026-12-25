module

public import GITheory.LogSquared.Polar.Moves

@[expose] public section

/-!
# Propagating a single asymmetric entry

The permitted parameters form an additive subgroup. Congruence by
the elementary matrices suffices even when the field is not prime.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

def Stable (S : AddSubgroup (Square F k)) (σ : F →+* F) : Prop :=
  ∀ X ∈ S, ∀ p i : Fin k, p ≠ i → ∀ s : F, changeBy p i s (σ s) X ∈ S

namespace Stable

variable {S : AddSubgroup (Square F k)} {σ : F →+* F} (hs : Stable S σ)
include hs

theorem unit (h : p ≠ i) {X : Square F k} (hx : X ∈ S) :
    changeBy p i 1 1 X ∈ S := by
  simpa only [map_one] using hs X hx p i h 1

theorem move (hk : 4 ≤ k) (h : i ≠ j) (h' : p ≠ q) {x : F} (hx : single i j x ∈ S) :
    single p q x ∈ S := by
  obtain ⟨a,hai,haj,haq⟩ := spare hk i j q
  have h₁ := hs.unit hai hx
  rw [move_left h haj] at h₁
  have h₂ : single a q x ∈ S := by
    by_cases he : q = j
    · rwa [he]
    have hm := hs.unit he h₁
    rwa [move_right haj haq] at hm
  by_cases he : p = a
  · rwa [he]
  have hm := hs.unit he h₂
  rwa [move_left haq h'] at hm

theorem extract (hk : 4 ≤ k) {X : Square F k} (hx : X ∈ S)
    (hn : X i j ≠ 0) (hz : X j i = 0) (h : p ≠ q) (x : F) :
    single p q x ∈ S := by
  obtain ⟨a,hai,haj,_⟩ := spare hk i j i
  obtain ⟨b,hba,hbj,_⟩ := spare hk a j j
  have h₁ := hs X hx a i hai (x / X i j)
  have h₂ := hs.unit hbj h₁
  rw [isolate _ _ _ haj.symm hba hz,div_mul_cancel₀ _ hn] at h₂
  exact hs.move hk hba.symm h h₂

theorem fill (hk : 4 ≤ k) {X : Square F k} (hx : X ∈ S)
    (hn : X i j ≠ 0) (hz : X j i = 0) (Y : Square F k) (hy : ∀ a, Y a a = 0) :
    Y ∈ S := by
  rw [matrix_eq_sum_single Y]
  refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
  by_cases he : a = b
  · subst b
    simp [hy]
  exact hs.extract hk hx hn hz he _

end Stable
end GI.LogSquared.Polar
