module

public import GITheory.Algebra.Finite.Interval
public import GITheory.Algebra.Finite.Local

@[expose] public section

/-!
# Subspace tests along an invariant flag

The observation in row `i`, column `j` is `(U ⊓ W i) ⊔ W j`. Its lower
neighbor in row `i-1` and upper neighbor in column `j+1` bound its orbit
once those two spaces have been fixed. Their dimension gap is at most
twice the largest step of the flag.
-/

namespace GI.FiniteAlgebra.Transport

open Module

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  {ρ : LinearRight K G V} {n d : ℕ}

structure InvariantFlag (ρ : LinearRight K G V) (n d : ℕ) where
  W : ℕ → Submodule K V
  zero : W 0 = ⊥
  top : W n = ⊤
  step : ∀ i < n, W i ≤ W (i+1)
  width : ∀ i < n, finrank K (W (i+1)) ≤ finrank K (W i) + d
  invariant : ∀ i ≤ n, ∀ g, ρ.subspaces.act (W i) g = W i

namespace InvariantFlag

variable (F : InvariantFlag ρ n d) (U : Submodule K V)

def observe (i j : ℕ) := (U ⊓ F.W i) ⊔ F.W j

@[simp] theorem observe_end : F.observe U n 0 = U := by
  simp [observe, F.top, F.zero]

@[simp] theorem observe_start (j : ℕ) : F.observe U 0 j = F.W j := by
  simp [observe, F.zero]

@[simp] theorem observe_last (i : ℕ) : F.observe U i n = ⊤ := by
  simp [observe, F.top]

theorem equivariant {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (g : G) :
    ρ.subspaces.act (F.observe U i j) g = F.observe (ρ.subspaces.act U g) i j := by
  simp only [observe, LinearRight.subspaces_act, Submodule.map_sup,
    Submodule.map_inf _ (ρ.bijective g).1]
  rw [← ρ.subspaces_act (F.W i), ← ρ.subspaces_act (F.W j), F.invariant i hi, F.invariant j hj]

theorem row_le {i : ℕ} (hi : i < n) (j : ℕ) : F.observe U i j ≤ F.observe U (i+1) j :=
  sup_le_sup (inf_le_inf_left _ (F.step i hi)) le_rfl

theorem col_le (i : ℕ) {j : ℕ} (hj : j < n) : F.observe U i j ≤ F.observe U i (j+1) :=
  sup_le_sup le_rfl (F.step j hj)

variable [FiniteDimensional K V]

theorem gap {i j : ℕ} (hi : i < n) (hj : j < n) :
    finrank K (F.observe U (i+1) (j+1)) ≤ finrank K (F.observe U i j) + 2*d := by
  have h₁ := F.width i hi
  have h₂ := F.width j hj
  have h₃ := U.finrank_sup_add_finrank_inf_eq (F.W i)
  have h₄ := U.finrank_sup_add_finrank_inf_eq (F.W (i+1))
  have h₅ := Submodule.finrank_mono (sup_le_sup (le_refl U) (F.step i hi))
  have h₆ := (U ⊓ F.W i).finrank_sup_add_finrank_inf_eq (F.W j)
  have h₇ := (U ⊓ F.W (i+1)).finrank_sup_add_finrank_inf_eq (F.W (j+1))
  have h₈ := Submodule.finrank_mono (inf_le_inf (inf_le_inf_left U (F.step i hi)) (F.step j hj))
  unfold observe
  omega

variable [Finite K]

def capacity (q d : ℕ) := q ^ ((2*d)*(2*d))

theorem capacity_pos : 1 ≤ capacity (Nat.card K) d := pow_pos Nat.card_pos _

theorem small (L : Subgroup G) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h₁ : ∀ g ∈ L, ρ.subspaces.act (F.observe U i j) g = F.observe U i j)
    (h₂ : ∀ g ∈ L, ρ.subspaces.act (F.observe U (i+1) (j+1)) g =
      F.observe U (i+1) (j+1)) :
    Small ρ.subspaces (capacity (Nat.card K) d) L (F.observe U (i+1) j) := by
  intro s hs
  apply interval_card ((F.row_le U hi j).trans (F.col_le U _ hj)) (F.gap U hi hj)
  intro Y hY
  obtain ⟨g,hg,rfl⟩ := hs Y hY
  constructor
  · rw [← h₁ g hg]
    exact Submodule.map_mono (F.row_le U hi j)
  · rw [← h₂ g hg]
    exact Submodule.map_mono (F.col_le U _ hj)

end InvariantFlag

end GI.FiniteAlgebra.Transport
