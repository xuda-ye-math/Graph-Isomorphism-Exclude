module

public import GITheory.Group.Height.Outer.Geck.Weyl.FixedFactor
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Existence

@[expose] public section

/-!
# Bruhat cells of the fixed subgroup

A partition of the positive roots refines the split decomposition to
a unique triple. Stability of this triple supplies three fixed factors
in the ambient representation.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : RingAut K)

theorem fixed_cell_normalized (hp : PositivePartition b K)
    (g : Rep b K) (hg : g ∈ fixedGroup D τ) :
    ∃ u ∈ (splitDatum b K).U ⊓ fixedGroup D τ,
      ∃ n ∈ monomial b K ⊓ fixedGroup D τ,
        ∃ v ∈ (splitDatum b K).U ⊓ fixedGroup D τ,
          g = u * n * v ∧ n⁻¹ * u * n ∈ (splitDatum b K).opposite := by
  obtain ⟨u,hu,n,v,hv,he,hn⟩ := cell_exists hp g (fixedGroup_le D τ hg)
  obtain ⟨ha,hb,hc⟩ := fixed_factors D τ hu hv n hn (he ▸ hg)
  exact ⟨u,⟨hu,ha⟩,n.val,⟨n.property,hb⟩,v,⟨hv,hc⟩,he,hn⟩

theorem fixed_cells (hp : PositivePartition b K) (g : Rep b K) (hg : g ∈ fixedGroup D τ) :
    ∃ u ∈ (splitDatum b K).U ⊓ fixedGroup D τ,
      ∃ n ∈ monomial b K ⊓ fixedGroup D τ,
        ∃ v ∈ (splitDatum b K).U ⊓ fixedGroup D τ, g = u * n * v := by
  obtain ⟨u,hu,n,hn,v,hv,he,_⟩ := fixed_cell_normalized D τ hp g hg
  exact ⟨u,hu,n,hn,v,hv,he⟩

end GI.Geck.Bruhat
end
