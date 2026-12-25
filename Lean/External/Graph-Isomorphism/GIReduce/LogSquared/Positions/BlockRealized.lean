module

public import GIReduce.LogSquared.Positions.BlockArrays

@[expose] public section

/-!
# Deriving the grade bounds from array coordinates and the section exact sequence
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]

open Module
variable (d : Grade F N) (k : Type) [Field k]
    {Z : Type} [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
    (B : Submodule k Z) (T B₁ : Submodule k B)
    {A V W : Type} [Ring A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    [Module k V] [Module k W] [SMulCommClass A k W]

theorem Grade.of_coordinates {m : ℕ}
    [Fintype d.I] [∀ i, Algebra k (d.centers.K i)] (a : ArrayData d.centers)
    (hn : d.labels.Nodup) (hl : ∀ i, i ∈ d.labels) (hp : d.shape = a.profile k)
    (hcy : ∀ i, Embeds (a.left i)) (coord : (B ⧸ T) ≃ₗ[k] a.carrier)
    (source : (Z ⧸ B) ≃ₗ[k] V) (target : (B ⧸ B₁) ≃ₗ[k] W)
    (v : V) (hv : ∀ y, ∃ r : A, r • v = y)
    (hd : d.dim = finrank k B) (ha : d.affine = finrank k (V →ₗ[A] W))
    (hm : finrank k Z ≤ m) : d.Fits m := by
  let _ := Module.Finite.equiv source
  let _ := Module.Finite.equiv target
  constructor
  · rw [hp]
    exact fun i _ => a.rank k i (hcy i)
  · rw [hp,a.dimension k _ hn hl,← coord.finrank_eq,hd]
    exact (Nat.le_add_right _ _).trans_eq T.finrank_quotient_add_finrank
  · rw [ha,hd]
    refine (section_bound k v hv).trans ?_
    rw [← target.finrank_eq]
    exact (Nat.le_add_right _ _).trans_eq B₁.finrank_quotient_add_finrank
  · rw [ha,hd]
    intro h
    have hs := section_room k h
    rw [← source.finrank_eq] at hs
    have he := B.finrank_quotient_add_finrank
    omega

end Blocks

end Mixed
end GI.LogSquared.Positions
end

