module

public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Homogeneous systems by explicit pivot projections

A row list may span the current space redundantly. To impose one equation
select the first row on which it is nonzero, normalize it, and project the
whole list to the kernel along that row. List length never grows. The
equation need only be linear on the starting subspace. The global linear
extension used in the proof is absent from the procedure.
-/

namespace GI.FiniteAlgebra

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def rowSpan (K : Type*) [Field K] [Module K V] (xs : List V) : Submodule K V :=
  Submodule.span K {x | x ∈ xs}

theorem row_mem {x : V} {xs : List V} (hx : x ∈ xs) : x ∈ rowSpan K xs :=
  Submodule.subset_span hx

theorem rowSpan_map (T : V →ₗ[K] V) (xs : List V) :
    rowSpan K (xs.map T) = Submodule.map T (rowSpan K xs) := by
  rw [rowSpan, rowSpan, Submodule.map_span]
  congr 1
  ext x
  exact List.mem_map

theorem rowSpan_basis {n : ℕ} (b : Basis (Fin n) K V) :
    rowSpan K ((List.finRange n).map b) = ⊤ := by
  rw [rowSpan, ← b.span_eq]
  congr 1
  ext x
  simp [Set.mem_range]

variable [DecidableEq K]

def projectRows (f : V → K) (xs : List V) : List V :=
  match xs.find? (fun x => decide (f x ≠ 0)) with
  | none => xs
  | some y =>
    let v := (f y)⁻¹ • y
    xs.map fun x => x - f x • v

def kernelRows (xs : List V) : List (V → K) → List V
  | [] => xs
  | f :: fs => kernelRows (projectRows f xs) fs

theorem projectRows_length (f : V → K) (xs : List V) :
    (projectRows f xs).length = xs.length := by
  unfold projectRows
  split <;> simp

theorem kernelRows_length (xs : List V) (fs : List (V → K)) :
    (kernelRows xs fs).length = xs.length := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih => rw [kernelRows, ih, projectRows_length]

def LinearOnSpace (S : Submodule K V) (f : V → K) : Prop :=
  ∃ T : S →ₗ[K] K, ∀ x (hx : x ∈ S), T ⟨x,hx⟩ = f x

omit [DecidableEq K] in
theorem LinearOnSpace.extend {S : Submodule K V} {f : V → K} (h : LinearOnSpace S f) :
    ∃ T : V →ₗ[K] K, ∀ x ∈ S, T x = f x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨T,hT⟩ := LinearMap.exists_extend u
  exact ⟨T, fun x hx => (LinearMap.congr_fun hT ⟨x,hx⟩).trans (hu x hx)⟩

theorem projectRows_correct {S : Submodule K V} {f : V → K} (h : LinearOnSpace S f)
    {xs : List V} (hs : rowSpan K xs ≤ S) (z : V) :
    z ∈ rowSpan K (projectRows f xs) ↔ z ∈ rowSpan K xs ∧ f z = 0 := by
  obtain ⟨T,hT⟩ := h.extend
  unfold projectRows
  split
  next hn =>
    have ht : rowSpan K xs ≤ T.ker := by
      apply Submodule.span_le.mpr
      intro x hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, hT _ (hs (row_mem hx))]
      exact of_not_not (fun h => List.find?_eq_none.mp hn x hx (decide_eq_true h))
    exact ⟨fun hz => ⟨hz, (hT z (hs hz)).symm.trans (LinearMap.mem_ker.mp (ht hz))⟩, And.left⟩
  next y hy =>
    let v := (f y)⁻¹ • y
    have hym := row_mem (K := K) (List.mem_of_find?_eq_some hy)
    have hv : v ∈ rowSpan K xs := (rowSpan K xs).smul_mem _ hym
    have ht : T v = 1 := by
      have hn := List.find?_some hy
      simp only [decide_eq_true_eq] at hn
      rw [show v = (f y)⁻¹ • y from rfl, map_smul, hT _ (hs hym), smul_eq_mul, inv_mul_cancel₀ hn]
    let P : V →ₗ[K] V := LinearMap.id - T.smulRight v
    have hp (x : V) : P x = x - T x • v := rfl
    have he : (xs.map fun x => x - f x • v) = xs.map P :=
      List.map_congr_left fun x hx => by rw [hp, hT _ (hs (row_mem hx))]
    dsimp only
    rw [he, rowSpan_map, Submodule.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hm : P x ∈ rowSpan K xs :=
        (rowSpan K xs).sub_mem hx ((rowSpan K xs).smul_mem (T x) hv)
      refine ⟨hm, ?_⟩
      rw [← hT _ (hs hm), hp, map_sub, map_smul, ht, smul_eq_mul, mul_one, sub_self]
    · rintro ⟨hz,hf⟩
      exact ⟨z,hz,by rw [hp, hT _ (hs hz), hf, zero_smul, sub_zero]⟩

theorem kernelRows_correct {S : Submodule K V} {fs : List (V → K)}
    (h : ∀ f ∈ fs, LinearOnSpace S f) {xs : List V} (hs : rowSpan K xs ≤ S) (z : V) :
    z ∈ rowSpan K (kernelRows xs fs) ↔ z ∈ rowSpan K xs ∧ ∀ f ∈ fs, f z = 0 := by
  induction fs generalizing xs with
  | nil => simp [kernelRows]
  | cons f fs ih =>
    have he := projectRows_correct (h f List.mem_cons_self) hs
    have h' : rowSpan K (projectRows f xs) ≤ S := fun x hx => hs ((he x).mp hx).1
    rw [kernelRows, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) h', he]
    simp [and_assoc]

end GI.FiniteAlgebra
