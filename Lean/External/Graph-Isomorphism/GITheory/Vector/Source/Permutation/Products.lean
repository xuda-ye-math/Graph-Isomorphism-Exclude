module

public import GITheory.Vector.Source.Permutation.Indices
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Exact multiplicities in products of selected layers

The direct product may contain different simple groups of the same
minimum index. Each coordinate supplies its full multiplicity.
-/

namespace GI.Vector.Source.Permutation.indices

universe u

theorem pi {I : Type u} [Fintype I] (T : I → Type u) [∀ i, Group (T i)] [∀ i, Finite (T i)] :
    indices (∀ i, T i) = ∑ i, indices (T i) := by
  classical
  rcases isEmpty_or_nonempty I with h | h
  · rw [trivial]
    simp
  let i : I := Classical.choice h
  let e : (∀ j, T j) ≃* T i × (∀ j : {j // j ≠ i}, T j.val) :=
    { Equiv.piSplitAt i T with map_mul' := fun _ _ => rfl }
  rw [congr e,prod,Fintype.sum_eq_add_sum_subtype_ne (fun j => indices (T j)) i,
    pi (fun j : {j // j ≠ i} => T j.val)]
termination_by Nat.card I
decreasing_by exact Finite.card_subtype_lt (not_not.mpr rfl)

theorem fin_power (T : Type u) [Group T] [Finite T] (n : ℕ) :
    indices (Fin n → T) = n • indices T := by
  let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  rw [← congr (MulEquiv.arrowCongr e (MulEquiv.refl T)),power,Nat.card_congr e,Nat.card_fin]

variable {I G : Type u} [Group G] [Finite G] (S : Finset I)
    (T : I → Type u) [∀ i, Group (T i)] [∀ i, Finite (T i)] (r : I → ℕ)

theorem selected (e : G ≃* ∀ i : S, Fin (r i.val) → T i.val)
    (hs : ∀ i ∈ S, IsSimpleGroup (T i)) (hn : ∀ i ∈ S, ¬ IsMulCommutative (T i)) :
    indices G = ∑ i ∈ S, r i • ({Simple.minIndex (T i)} : Multiset ℕ) := by
  rw [congr e,pi,← Finset.sum_attach S (fun i => r i • ({Simple.minIndex (T i)} : Multiset ℕ)),
    Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro i _
  have := hs i.val i.property
  rw [fin_power,simple (hn i.val i.property)]

end GI.Vector.Source.Permutation.indices
