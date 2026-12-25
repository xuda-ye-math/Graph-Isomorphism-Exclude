module

public import GITheory.Table.Closure
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Greedy matching under the rectangle law

A row may take any available adjacent column. Given a perfect completion,
exchange the chosen column with the one previously assigned to this row.
The fourth corner of the rectangle supplies the only new edge needed.
The algorithm uses a list search and one transposition per row.
-/

namespace GI.Tables.Matching

variable {X : Type} [DecidableEq X] (edge : X → X → Bool)

def Closed : Prop :=
  ∀ ⦃i j a b⦄, edge i a → edge j a → edge j b → edge i b

def Fits (σ : Equiv.Perm X) : Prop := ∀ i, edge i (σ i)

def walk : List X → Equiv.Perm X → Option (Equiv.Perm X)
  | [], σ => some σ
  | i :: is, σ =>
    ((i :: is).find? fun j => edge i (σ j)).bind fun j => walk is (σ * Equiv.swap i j)

/-- The unused column slots are exactly those indexed by the remaining rows. -/
def Agrees (l : List X) (π σ : Equiv.Perm X) : Prop :=
  ∀ i, i ∉ l → π i = σ i

theorem unused {l : List X} {π σ : Equiv.Perm X} (h : Agrees l π σ)
    {i j : X} (hi : i ∈ l) (he : π i = σ j) : j ∈ l := by
  by_contra hj
  have eq := π.injective (he.trans (h j hj).symm)
  exact hj (eq ▸ hi)

theorem sound {l : List X} {π σ : Equiv.Perm X} (h : walk edge l π = some σ)
    (ho : ∀ i, i ∉ l → edge i (π i)) : Fits edge σ := by
  induction l generalizing π with
  | nil =>
    cases Option.some.inj h
    exact fun i => ho i List.not_mem_nil
  | cons i is ih =>
    obtain ⟨j, hj, hwalk⟩ := Option.bind_eq_some_iff.mp h
    apply ih hwalk
    intro k hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split
    · subst k
      exact List.find?_some (p := fun j => edge i (π j)) hj
    rename_i hi
    have hkj : k ≠ j := by
      rintro rfl
      exact hk ((List.mem_cons.mp (List.mem_of_find?_eq_some hj)).resolve_left hi)
    rw [ite_eq_right hkj]
    exact ho k (by simp [hi, hk])

theorem exchange (hc : Closed edge) {i j : X} {is : List X}
    {π σ : Equiv.Perm X} (ha : Agrees (i :: is) σ π) (hf : Fits edge σ)
    (hj : j ∈ i :: is) (he : edge i (π j)) :
    ∃ τ, Fits edge τ ∧ Agrees is τ (π * Equiv.swap i j) := by
  let k := σ⁻¹ (π j)
  have heq : σ k = π j := Equiv.apply_symm_apply _ _
  have hk : k ∈ i :: is := unused (π := π) (σ := σ) (fun a h => (ha a h).symm) hj heq.symm
  refine ⟨σ * Equiv.swap i k, ?_, ?_⟩
  · intro a
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split
    · subst a
      rwa [heq]
    split
    · subst a
      have ha := hf k
      rw [heq] at ha
      exact hc ha he (hf i)
    exact hf a
  · intro a h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hi : a = i
    · subst a
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left, heq]
    have h₁ : a ≠ j := by rintro rfl; exact h ((List.mem_cons.mp hj).resolve_left hi)
    have h₂ : a ≠ k := by rintro rfl; exact h ((List.mem_cons.mp hk).resolve_left hi)
    rw [Equiv.swap_apply_of_ne_of_ne hi h₁, Equiv.swap_apply_of_ne_of_ne hi h₂]
    exact ha a (by simp [hi, h])

theorem complete (hc : Closed edge) {l : List X} {π σ : Equiv.Perm X}
    (ha : Agrees l σ π) (hf : Fits edge σ) : ∃ τ, walk edge l π = some τ := by
  induction l generalizing π σ with
  | nil => exact ⟨_, rfl⟩
  | cons i is ih =>
    rw [walk]
    cases h : (i :: is).find? (fun j => edge i (π j)) with
    | none =>
      let k := π⁻¹ (σ i)
      have heq : σ i = π k := (Equiv.apply_symm_apply _ _).symm
      have hm := unused ha List.mem_cons_self heq
      exact False.elim ((List.find?_eq_none.mp h k hm) (heq ▸ hf i))
    | some j =>
      obtain ⟨τ, ht, ha'⟩ := exchange edge hc ha hf
        (List.mem_of_find?_eq_some h) (List.find?_some (p := fun j => edge i (π j)) h)
      exact ih ha' ht

/-- Reserve one full scan for the current row even on early success. -/
def visits : List X → Equiv.Perm X → ℕ
  | [], _ => 0
  | i :: is, σ =>
    (is.length + 1) +
      match (i :: is).find? (fun j => edge i (σ j)) with
      | none => 0
      | some j => visits is (σ * Equiv.swap i j)

theorem cost (l : List X) (σ : Equiv.Perm X) : visits edge l σ ≤ l.length ^ 2 := by
  induction l generalizing σ with
  | nil => simp [visits]
  | cons i is ih =>
    rw [visits, List.length_cons, Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
    split
    · omega
    rename_i j _
    have h := ih (σ * Equiv.swap i j)
    rw [Nat.pow_two] at h
    omega

end GI.Tables.Matching
