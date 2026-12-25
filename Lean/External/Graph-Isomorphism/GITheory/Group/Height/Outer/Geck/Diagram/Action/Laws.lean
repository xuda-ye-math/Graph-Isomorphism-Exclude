module

public import GITheory.Group.Height.Outer.Geck.Diagram.Action.Blocks
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitAction

@[expose] public section

/-!
# Signed Weyl action on the folded root set

A representative preserving positive orbits preserves every positive
absolute root. The chamber criterion then identifies it as a diagonal
element. This simultaneously proves faithfulness modulo the fixed
diagonal group and the stabilizer condition.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] [Finite K]
  (D : Diagram b) (τ : RingAut K)

theorem folded_stabilizer (n : fixedN D τ)
    (h : ∀ O, (foldedDatum D τ).pos O → (foldedDatum D τ).pos ((foldedDatum D τ).σ n O)) :
    n.val ∈ fixedH D τ := by
  refine ⟨(mem_diagonal_iff ⟨n.val,n.property.1⟩).mpr (weyl_eq_one_of_pos b ?_),n.property.2⟩
  intro i hi
  have he := h (orb D i) ((folded_pos_orb D τ i).mpr hi)
  rw [folded_σ_orb,folded_pos_orb] at he
  exact he

theorem folded_kernel (n : fixedN D τ) :
    (foldedDatum D τ).σ n = 1 ↔ n.val ∈ fixedH D τ := by
  constructor
  · intro h
    apply folded_stabilizer
    intro O hp
    rwa [h,Equiv.Perm.one_apply]
  intro h
  have he := (mem_diagonal_iff ⟨n.val,n.property.1⟩).mp h.1
  ext O : 1
  obtain ⟨i,rfl⟩ := orb_surjective D O
  rw [folded_σ_orb,fixedPerm_apply,he,map_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply]

theorem folded_action : (foldedDatum D τ).ActionLaws where
  involutive := by
    intro O
    obtain ⟨i,rfl⟩ := orb_surjective D O
    rw [folded_neg_orb,folded_neg_orb,show
      P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i from
      P.indexNeg.neg_neg i]
  sign := by
    intro O
    obtain ⟨i,rfl⟩ := orb_surjective D O
    rw [folded_neg_orb,folded_pos_orb,folded_pos_orb]
    exact Base.IsPos.neg_iff_not b i
  H_le := inf_le_inf_right _ (diagonal_le_monomial b K)
  kernel := folded_kernel D τ
  perm_neg := by
    intro n O
    obtain ⟨i,rfl⟩ := orb_surjective D O
    rw [folded_neg_orb,folded_σ_orb D τ n,folded_σ_orb D τ n,folded_neg_orb]
    exact congrArg (orb D) (weyl_neg_root (weylHom b K ⟨n.val,n.property.1⟩) i)
  action := folded_conj_fixedBlock D τ
  stabilizer := folded_stabilizer D τ

end GI.Geck.Bruhat
end
