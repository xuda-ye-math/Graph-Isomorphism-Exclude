module

public import Isomorphism.LogSquared.FrameRAM.PivotRead

@[expose] public section

/-! # Bound the removed mass and the order of a supported subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Support FrameTree
variable (v : Node) (l : List v.v.P.I) (k : ℕ) (j : Fin (words l.length k).length)
    (hd : l.Nodup) (full : ∀ i, i ∈ l) (large : v.z.M < v.v.active)
local notation "B" => (v.batch l k j)

include hd full large in
theorem batch_bounds :
    v.z.M ≤ 2 * ∑ i ∈ B, v.v.P.u i ∧
    (∑ i ∈ B, v.v.P.u i) ≤ v.z.M + k * v.z.a := by
  let u := v.v.P.u
  let P := seed u l v.z.M
  let D := atRow l k j
  have e : l.toFinset = Finset.univ := Finset.eq_univ_of_forall
    fun i => List.mem_toFinset.mpr (full i)
  have hp := seed_bounds u l v.z.M v.z.a hd (fun i _ => v.v.P.cap i)
    (by rw [e];exact large.le.trans (by change v.v.active ≤ 2 * v.v.active; omega))
  have ht : (∑ i ∈ P, u i) ≤ v.z.M := by
    have := v.z.fits
    dsimp [P]
    omega
  have hs : (∑ i ∈ D, u i) ≤ k * v.z.a := by
    refine (Finset.sum_le_sum (s := D) (fun i _ => v.v.P.cap i)).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (small l _)
  refine ⟨hp.1.trans (Nat.mul_le_mul_left 2
    (Finset.sum_le_sum_of_subset Finset.subset_union_left)),?_⟩
  have h : (∑ i ∈ P ∪ D, u i) + (∑ i ∈ P ∩ D, u i) =
      (∑ i ∈ P, u i) + ∑ i ∈ D, u i := Finset.sum_union_inter
  change (∑ i ∈ P ∪ D, u i) ≤ _
  omega

include hd full large in
theorem batch_size (J : Subgroup v.H) :
    Nat.card (supported (v.projection J) (v.symbols J) B) ≤ (2^v.z.M)^(k+1) := by
  refine (Nat.card_le_card_of_injective _ (LocalGap.embeds _ _ _ B (v.sees J))).trans ?_
  rw [Nat.card_pi]
  refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ => v.v.P.size i.val)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← Finset.sum_subtype B (p := fun i => i ∈ B) (fun _ => Iff.rfl) v.v.P.u]
  refine (v.batch_bounds l k j hd full large).2.trans ?_
  rw [mul_add,mul_one,add_comm,mul_comm v.z.M k]
  have h : v.z.a ≤ v.z.M := by have := v.z.fits; omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k h) _

end Node

end GI.LogSquared.FrameRAM
end
