module

public import GIReduce.LogSquared.Coordinates.Row

@[expose] public section

/-!
# Bounding any subfamily by the original affine weight
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable {I : Type} [Fintype I] (f : I ↪ C.activeSlots) (h : ∀ i, compress C (f i))

omit [DecidableEq P] in
theorem dimensions :
    ∏ j, C.refinement.dim (.inl (f j)) ≤ N.action.weight := by
  let ι : I → C.activeSlots ⊕ C.otherSlots := fun j => .inl (f j)
  have hi : Function.Injective ι := Sum.inl_injective.comp f.injective
  have hd := Finset.prod_dvd_prod_of_subset (Finset.univ.image ι) Finset.univ
    C.refinement.dim (Finset.subset_univ _)
  rw [Finset.prod_image hi.injOn] at hd
  have hw := C.refinement.system.dimensions
  simp only [finrank_pi,Fintype.card_fin] at hw
  rw [← N.powerBase_dimension (N.commutant_field C.simple C.positive)]
  apply Nat.le_of_dvd finrank_pos
  rw [hw]
  exact hd

omit [DecidableEq P] in
include f in
theorem count : 2 ^ Fintype.card I ≤ N.action.weight :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Fintype.card_le_of_embedding f)).trans C.active_cap

omit [Fintype I] in
theorem retained (j : I) (k : Fin 4) :
    2 ^ (R.sets (f j) (h j) k).card ≤ C.refinement.dim (.inl (f j)) ^ 32 := by
  have hb := (simpleSlots C).retained R.label (f j) (h j) k
  rw [finrank_pi,Fintype.card_fin] at hb
  exact hb

theorem total : 2 ^ (∑ j, R.size (f j) (h j)) ≤ N.action.weight ^ 128 :=
  Atoms.total_letters (fun j => R.sets (f j) (h j)) (R.retained f h) (dimensions f)

abbrev Light := {j : R.Small // compress C j.val}

abbrev bigIn : R.Big ↪ C.activeSlots := Function.Embedding.subtype _
abbrev lightIn : R.Light ↪ C.activeSlots :=
  (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)

theorem big_sum : 2 ^ (∑ j : R.Big, (Atoms.letters (R.labels j)).card) ≤ N.action.weight ^ 128 :=
  R.total R.bigIn R.compressed

theorem big_count : 2 ^ Fintype.card R.Big ≤ N.action.weight := count R.bigIn

theorem light_count : 2 ^ Fintype.card R.Light ≤ N.action.weight := count R.lightIn

def lightWidth (j : R.Light) := R.size j.val.val j.property + 2

theorem light (j : R.Light) :
    R.lightWidth j < Cutoff.threshold N.action.weight :=
  R.small_test j.val j.property

theorem light_fee : 2 ^ (∑ j, R.lightWidth j) ≤ N.action.weight ^ 130 := by
  simp only [lightWidth,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_comm _ 2]
  exact Cutoff.budget R.light_count (R.total R.lightIn (fun j => j.property))
end Row

end Native
end

end GI.LogSquared.Coordinates

