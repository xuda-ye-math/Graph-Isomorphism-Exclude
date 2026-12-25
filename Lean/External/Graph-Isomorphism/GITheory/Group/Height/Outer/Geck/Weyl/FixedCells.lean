module

public import GITheory.Group.Height.Outer.Geck.Weyl.Fixed
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Collection

@[expose] public section

/-!
# Fixed Bruhat cells without a partition hypothesis

The positive partition theorem discharges the remaining hypothesis in
the descent to fixed points. Even without a normalization of the left
unipotent factor, the monomial representative is uniquely determined.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : RingAut K)

theorem fixed_cells_of_twist (g : Rep b K) (hg : g ∈ fixedGroup D τ) :
    ∃ u ∈ (splitDatum b K).U ⊓ fixedGroup D τ,
      ∃ n ∈ monomial b K ⊓ fixedGroup D τ,
        ∃ v ∈ (splitDatum b K).U ⊓ fixedGroup D τ, g = u * n * v :=
  fixed_cells D τ (split_positive_partition b K) g hg

theorem fixed_join :
    ((splitDatum b K).U ⊓ fixedGroup D τ) ⊔ (monomial b K ⊓ fixedGroup D τ) =
      fixedGroup D τ := by
  refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
  intro g hg
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := fixed_cells_of_twist D τ g hg
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hu)
    (Subgroup.mem_sup_right hn)) (Subgroup.mem_sup_left hv)

theorem fixed_monomial_unique (g : Rep b K) (hg : g ∈ fixedGroup D τ) :
    ∃! n : ↥(monomial b K ⊓ fixedGroup D τ), ∃ u ∈ (splitDatum b K).U ⊓ fixedGroup D τ,
      ∃ v ∈ (splitDatum b K).U ⊓ fixedGroup D τ, g = u * n.val * v := by
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := fixed_cells_of_twist D τ g hg
  refine ⟨⟨n,hn⟩,⟨u,hu,v,hv,rfl⟩,?_⟩
  rintro m ⟨x,hx,y,hy,he⟩
  have hm := cell_monomial_unique hu.1 hv.1 hx.1 hy.1
    ⟨n,hn.1⟩ ⟨m.val,m.property.1⟩ he
  exact Subtype.ext (congrArg (fun z : monomial b K => z.val) hm.symm)

end GI.Geck.Bruhat
end
