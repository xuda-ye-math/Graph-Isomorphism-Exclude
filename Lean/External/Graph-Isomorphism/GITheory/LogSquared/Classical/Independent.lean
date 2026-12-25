module

public import GITheory.LogSquared.Classical.Cell
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Independence of distinct rational cells

To isolate one summand, choose a direction in its hyperplane that is
transverse to a second one. Averaging scales the retained vector by p,
annihilates the second and preserves all the other cells.
-/

namespace GI.LogSquared.Classical
open Multiplicative Module

variable {p : ℕ} [Fact p.Prime] {U V K I : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V)) (f : I → U →ₗ[ZMod p] ZMod p)

def Separate := ∀ i j : I, i ≠ j → ∃ v, f i v = 0 ∧ f j v = 1

theorem isolate (hp : (p : K) ≠ 0) (hf : Separate f) (i : I) (s : Finset I)
    (hi : i ∉ s) (x : V) (hx : x ∈ cell ρ (f i)) (y : I → V)
    (hy : ∀ j, y j ∈ cell ρ (f j)) (hs : x + ∑ j ∈ s, y j = 0) : x = 0 := by
  classical
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa using hs
  | @insert j s hj ih =>
    obtain ⟨hne,hout⟩ : i ≠ j ∧ i ∉ s := by simpa using hi
    obtain ⟨v,hi',hj'⟩ := hf i j hne
    rw [Finset.sum_insert hj] at hs
    let L := line ρ (p := p) v
    have h := congrArg L hs
    rw [map_add,map_add,map_sum,map_zero,show L (y j) = 0 from (hy j).2 v hj',zero_add] at h
    have h₀ := ih hout (L x) (stable ρ _ v hx) (fun j => L (y j))
      (fun j => stable ρ _ v (hy j)) h
    exact (smul_eq_zero.mp ((scaled ρ _ hi' hx).symm.trans h₀)).resolve_left hp

variable [Fintype I]

def total : (∀ i, cell ρ (f i)) →ₗ[K] V where
  toFun x := ∑ i, (x i).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem injective (hp : (p : K) ≠ 0) (hf : Separate f) : Function.Injective (total ρ f) := by
  classical
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  funext i
  apply Subtype.ext
  apply isolate ρ f hp hf i (Finset.univ.erase i) (by simp) _ (x i).property
    (fun j => (x j).val) (fun j => (x j).property)
  exact (Finset.add_sum_erase _ (fun j => (x j).val) (Finset.mem_univ i)).trans hx

theorem dimensions [FiniteDimensional K V] (hp : (p : K) ≠ 0) (hf : Separate f) :
    ∑ i, finrank K (cell ρ (f i)) ≤ finrank K V := by
  rw [← finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective (injective ρ f hp hf)

end GI.LogSquared.Classical
