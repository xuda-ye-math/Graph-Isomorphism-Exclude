module

public import GITheory.Algebra.Finite.FlagTest

@[expose] public section

/-!
# Ordering the invariant-flag comparisons

Rows run from zero to the full space. Columns run in the opposite order.
The two bounding neighbors have already been compared at each interior
step. The last comparison is the requested transport equation itself.
-/

namespace GI.FiniteAlgebra.Transport.InvariantFlag

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  {ρ : LinearRight K G V} {n d : ℕ} (F : InvariantFlag ρ n d) (U Z : Submodule K V)

def cell (i j : ℕ) := (F.observe U i j, F.observe Z i j)

def row (i : ℕ) : ℕ → List (Submodule K V × Submodule K V)
  | 0 => []
  | k+1 => row i k ++ [F.cell U Z i (n-k)]

def table : ℕ → List (Submodule K V × Submodule K V)
  | 0 => []
  | k+1 => table k ++ F.row U Z k (n+1)

theorem row_mem {i k : ℕ} {z : Submodule K V × Submodule K V} :
    z ∈ F.row U Z i k ↔ ∃ j < k, z = F.cell U Z i (n-j) := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    rw [row, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | rfl
      · exact Or.inl ⟨j,h',h⟩
      · exact Or.inr h

theorem table_mem {k : ℕ} {z : Submodule K V × Submodule K V} :
    z ∈ F.table U Z k ↔ ∃ i < k, z ∈ F.row U Z i (n+1) := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    rw [table, List.mem_append, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
      · exact Or.inl ⟨i,h',h⟩
      · exact Or.inr h

theorem row_length (i k : ℕ) : (F.row U Z i k).length = k := by
  induction k <;> simp [row, *]

theorem table_length (k : ℕ) : (F.table U Z k).length = k * (n+1) := by
  induction k <;> simp [table, row_length, Nat.succ_mul, *]

theorem table_hits (g : G) :
    Hits ρ.subspaces (F.table U Z (n+1)) g ↔ ρ.subspaces.act U g = Z := by
  constructor
  · intro h
    have ht := h (F.cell U Z n 0) ((F.table_mem U Z).mpr ⟨n, by omega,
      (F.row_mem U Z).mpr ⟨n, by omega, by rw [Nat.sub_self]⟩⟩)
    simpa only [cell, observe_end] using ht
  · intro h z hz
    obtain ⟨i,hi,hz⟩ := (F.table_mem U Z).mp hz
    obtain ⟨j,_,rfl⟩ := (F.row_mem U Z).mp hz
    exact (F.equivariant U (Nat.le_of_lt_succ hi) (Nat.sub_le n j) g).trans
      (congrArg (fun W => F.observe W i (n-j)) h)

variable [FiniteDimensional K V] [Finite K]

theorem row_local (L : Subgroup G) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n+1)
    (hprev : ∀ a, i = a+1 → Fixes ρ.subspaces L (F.row U Z a (n+1))) :
    Local ρ.subspaces (capacity (Nat.card K) d) L (F.row U Z i k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [row]
    apply (ih (by omega)).append
    intro M hm hf
    rw [Local]
    refine ⟨?_, trivial⟩
    change Small ρ.subspaces _ M (F.observe U i (n-k))
    cases i with
    | zero =>
      rw [observe_start]
      exact Small.fixed capacity_pos (fun g _ => F.invariant _ (Nat.sub_le _ _) g)
    | succ i =>
      by_cases hz : k = 0
      · rw [hz, Nat.sub_zero, observe_last]
        exact Small.fixed capacity_pos (fun _ _ => ρ.act_top _)
      apply F.small U M (by omega) (by omega)
      · intro g hg
        exact hprev i rfl g (hm hg) (F.cell U Z i (n-k))
          ((F.row_mem U Z).mpr ⟨k, by omega, rfl⟩)
      · intro g hg
        exact hf g hg (F.cell U Z (i+1) (n-k+1))
          ((F.row_mem U Z).mpr ⟨k-1, by omega, by rw [show n-(k-1) = n-k+1 by omega]⟩)

theorem table_local (L : Subgroup G) {k : ℕ} (hk : k ≤ n+1) :
    Local ρ.subspaces (capacity (Nat.card K) d) L (F.table U Z k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [table]
    apply (ih (by omega)).append
    intro M _ hf
    apply F.row_local U Z M (by omega) le_rfl
    intro a ha g hg z hz
    exact hf g hg z ((F.table_mem U Z).mpr ⟨a,by omega,hz⟩)

end GI.FiniteAlgebra.Transport.InvariantFlag
