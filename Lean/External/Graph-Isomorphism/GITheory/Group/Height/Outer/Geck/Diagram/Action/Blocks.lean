module

public import GITheory.Group.Height.Outer.Geck.Diagram.Action.Basic
public import GITheory.Group.Height.Outer.Geck.Line.Independent
public import GITheory.Group.Height.Outer.Geck.Bruhat.Conjugation

@[expose] public section

/-!
# Conjugation of folded root blocks

A fixed monomial representative carries the full block on an orbit
onto the full block on its image. Intersecting with the fixed group
then gives conjugation of the folded root subgroups.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] [Finite K]
  (D : Diagram b) (τ : RingAut K)

theorem fixedPerm_mem (n : fixedN D τ) (O : Orb D) (i : ι) :
    fixedPerm D τ n i ∈ ((foldedDatum D τ).σ n O).val ↔ i ∈ O.val := by
  rw [← Orb.eq_iff,← Orb.eq_iff,← folded_σ_orb,((foldedDatum D τ).σ n).injective.eq_iff]

theorem folded_conj_block (n : fixedN D τ) (O : Orb D) :
    conjSub n.val (orbitBlock D K O) = orbitBlock D K ((foldedDatum D τ).σ n O) := by
  have he (i : ι) : conjSub n.val (frame b K i).root =
      (frame b K (fixedPerm D τ n i)).root :=
    (frame b K i).conj_root ⟨n.val,n.property.1⟩
  simp only [orbitBlock,conjSub_iSup,he]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le (fixedPerm D τ n i)
      (le_iSup_of_le ((fixedPerm_mem D τ n O i).mpr hi) le_rfl)
  refine iSup_le fun i => iSup_le fun hi => ?_
  obtain ⟨j,rfl⟩ := (fixedPerm D τ n).surjective i
  exact le_iSup_of_le j (le_iSup_of_le ((fixedPerm_mem D τ n O j).mp hi) le_rfl)

theorem folded_conj_fixedBlock (n : fixedN D τ) (O : Orb D) :
    conjSub n.val (fixedBlock D τ O) = fixedBlock D τ ((foldedDatum D τ).σ n O) := by
  have he := conjSub_eq_self ((fixedGroup D τ).le_normalizer n.property.2)
  ext x
  rw [fixedBlock,fixedBlock,mem_conjSub,Subgroup.mem_inf,Subgroup.mem_inf,
    ← mem_conjSub,← mem_conjSub,folded_conj_block,he]

end GI.Geck.Bruhat
end
