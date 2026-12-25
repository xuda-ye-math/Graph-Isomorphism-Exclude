module

public import GITheory.LogSquared.Positions.MoveBounds

@[expose] public section

/-!
# Charge the original orders to one fixed lift per family
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

variable {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : Y →* ∀ i, T i) [Group.IsSolvable p.ker]
    (hp : Surjective p) [∀ i, Group.IsPerfect (B i)] (hb : ∀ i, B i ≤ Y)
    (ha : SimpleFlag ρ Y A)

open RankLayer
variable [Finite E] [Finite V] [∀ i, Finite (T i)] (main : CFSG)
    (hc : ∀ i, pureAt p i ((B i).subgroupOf Y))
    (hn : ∀ i, ¬ (B i).subgroupOf Y ≤ (coord p i).ker)
    {b : ℕ} (hs : ∀ i, ∃ s : List G, listGroup s = B i ∧ s.length ≤ b)
    (F : I → Finset I) (ht : Permutes Y B p F) (he : ∀ i, ∀ x ∈ F i, axisBits T x = axisBits T i)
include hp hb main hc hs

variable {J : Type} [Fintype J] (r : J ↪ I)

theorem first_blocks :
    ∑ j, amount ρ (B (r j)) ≤ 2*b*((Nat.clog 2 (finrank E V)*exponent) * finrank E V) := by
  classical
  apply le_trans _ (all_blocks ρ Y B p hp hb main hc hs)
  have h := Finset.sum_le_sum_of_subset (f := fun i => amount ρ (B i))
    (Finset.subset_univ (Finset.univ.image r))
  rwa [Finset.sum_image r.injective.injOn] at h

include hn ht he in
theorem first_weighted (L : J → ℕ) {c : ℕ}
    (hd : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint (fun j => F (r j)))
    (hf : ∀ j, ∀ i ∈ F (r j), F i = F (r j))
    (hg : ∀ j, ∀ i ∈ F (r j), ∃ g : G, B i = (B (r j)).map (MulAut.conj g).toMonoidHom)
    (hl : ∀ j, L j ≤ c * (F (r j)).card^2 * axisBits T (r j)) :
    ∑ j, L j * amount ρ (B (r j)) ≤
      c * (2*b*((2*exponent)^2*4*(scale * Nat.clog 2 (Nat.card E)) * (finrank E V)^2)) := by
  classical
  let w := fun i => (F i).card * axisBits T i * amount ρ (B i)
  have hu := Finset.sum_le_sum_of_subset (f := w)
    (Finset.subset_univ (Finset.univ.biUnion (fun j => F (r j))))
  rw [Finset.sum_biUnion hd] at hu
  refine le_trans ?_ (Nat.mul_le_mul_left c (hu.trans
    (per_block ρ Y B p hp hb main hc hn hs F ht he)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw : ∑ i ∈ F (r j), w i = (F (r j)).card * w (r j) := by
    trans ∑ _i ∈ F (r j), w (r j)
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨g,h⟩ := hg j i hi
      unfold w
      rw [hf j i hi,he _ _ hi,h,conj_eq]
    rw [Finset.sum_const,smul_eq_mul]
  rw [hw]
  refine (Nat.mul_le_mul_right _ (hl j)).trans_eq ?_
  unfold w
  rw [pow_two]
  simp only [mul_assoc]

end Movement

end GI.LogSquared.Positions
end

