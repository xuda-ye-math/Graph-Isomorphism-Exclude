module

public import GITheory.LogSquared.Exceptional.FoldGenerate
public import GITheory.LogSquared.Exceptional.FoldThin
public import GITheory.LogSquared.Exceptional.Weighted

@[expose] public section

/-!
# Outer solvability on the perfect central image of the fixed group
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

namespace Fold
open GI.Geck RootPairing
variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}
    {K : Type} [Field K] [Finite K] {k : Type*} [Field k] [Finite k]
    {T : Type} [Group T] [Group.IsPerfect T] {e : ℕ}

theorem cover_outer (ht : TwistedType b e) (D : Diagram b) (τ : RingAut K)
    (δ : k →+* K) (hδ : ∀ x, τ (δ x) = δ x) (hk : 8 < Nat.card k)
    (J : Subgroup (D.subgroup τ)) (hJ : commutator (D.subgroup τ) ≤ J)
    (q : J →* T) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center J) : Group.IsSolvable (Simple.Outer T) := by
  obtain ⟨c⟩ := twisted_coloring ht
  let _ := split_group_finite b K
  let _ : Finite (fixedGroup D τ) :=
    Finite.of_injective (Subgroup.inclusion (fixedGroup_le D τ)) (Subgroup.inclusion_injective _)
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let _ : IsMulCommutative (foldedDatum D τ).H := folded_H_abelian D τ c
  let f := (group b K).subtype.comp (D.subgroup τ).subtype
  have hf : Function.Injective f :=
    (group b K).subtype_injective.comp (D.subgroup τ).subtype_injective
  have he : f.range = fixedGroup D τ := by
    unfold f
    rw [MonoidHom.range_comp,(D.subgroup τ).range_subtype,fixedGroup]
  have hs (O : Orb D) : 4 ≤ Nat.card (blockField ht D τ O) :=
    le_trans (by omega : 4 ≤ Nat.card k) (folded_field_card ht D τ δ hδ O)
  let w := foldedWeights ht D τ c
  let Y := foldedDatum D τ
  have act := folded_action D τ
  have fix := folded_fixed ht D τ
  have sq := folded_squares ht D τ c
  have sep := folded_separated ht D τ δ hδ hk c
  have cu := (foldedUpperOrder ht D τ).coordinates w
  have cv := (foldedLowerOrder ht D τ).coordinates w
  have hd := folded_disjoint D τ
  obtain ⟨hJ',hj⟩ := intermediate_image f (fixedGroup D τ) he J hJ
  let a := (J.equivMapOfInjective f hf).symm
  obtain ⟨u⟩ := Y.roots_equiv act fix hd w sq hs cu (folded_faithful ht D τ c)
    (J.map f) hJ' hj (q.comp a.toMonoidHom) (hq.comp a.surjective)
    (central_precomp q hc a.toMonoidHom a.injective)
  let _ := Y.finite_roots fix
  have : IsMulCommutative (marked ht D τ).H :=
    (inferInstance : IsMulCommutative ((foldedDatum D τ).H.subgroupOf Y.roots))
  have hu : IsPGroup (ringChar K) (Y.inside Y.roots).U := by
    rw [Y.inside_U Y.roots le_rfl]
    exact (folded_isPGroup D τ (p := ringChar K)).of_equiv
      (subgroupOfEquivOfLe Y.U_le_roots).symm
  have hp : ¬ ringChar K ∣ Nat.card (Y.inside Y.roots).H := by
    intro h
    apply folded_torus_prime D τ c
    refine h.trans (card_dvd_of_injective (Y.roots.subtype.subgroupComap Y.H) ?_)
    exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : Y.H => x.val) he))
  obtain ⟨g,hg,eg⟩ := Y.roots_conjugate act fix (folded_opposite ht D τ)
  have : Group.IsSolvable (Simple.Outer Y.roots) :=
    weighted_outer (marked ht D τ) (w.cut Y.roots Y.X_le_roots)
      (Y.cut_positive w sep) (Y.cut_negative w sep) (walls ht D τ)
      (Y.inside_cells fix _ le_rfl (Y.roots_le fix)) (descent ht D τ) hu hp
      (Y.inside_disjoint _ le_rfl hd) ⟨_,Y.inside_conjugate _ le_rfl ⟨g,hg⟩ eg⟩
      (Y.cut_squares w sq) hs (Y.cut_cu w cu) (Y.cut_cv w cv)
      (thin ht D τ) (generated ht D τ)
  exact Group.isSolvable_of_surjective (f := (Simple.outerCongr u).toMonoidHom)
    (Simple.outerCongr u).surjective

end Fold

end GI.LogSquared.Exceptional
end

