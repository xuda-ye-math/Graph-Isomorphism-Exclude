module

public import Equivalence.Positive

@[expose] public section

/-!
# Opposite roots

The integral involution used for the local negative generators fixes the
Cartan directions and exchanges opposite root vectors. It interchanges
the two string lengths and hence also the upstream raising and lowering
operators.
-/

noncomputable section

namespace GI.Equivalence.Numbering

open RootPairing GI.Geck
open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.TauCetiBridge.GeckRoots
open scoped Classical

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {τ : Tag}
  [Fintype ι] [P.IsReduced] (d : Numbering τ b)
  (i : Fin τ.rank) {K : Type} [Field K]

theorem flip_h (j : Fin τ.rank) :
    Geck.flip b K (d.read K (hVec τ K j)) = d.read K (hVec τ K j) := by
  funext k
  cases k with
  | inl k => rfl
  | inr k => simp [flip_right, read_cartan]

theorem flip_root (α : Fin τ.rank → ℤ) :
    Geck.flip b K (d.read K (rootVec τ K α)) = d.read K (rootVec τ K (-α)) := by
  funext k
  cases k with
  | inl k => rw [flip_left, read_apply, read_apply]; simp [labels, rootVec_apply_inl]
  | inr k =>
    rw [flip_right]
    change rootVec τ K α (.inr ⟨_, d.isRoot (P.reflectionPerm k k)⟩) =
      rootVec τ K (-α) (.inr ⟨_, d.isRoot k⟩)
    simp only [rootVec_apply_inr_mk, coord_neg, neg_eq_iff_eq_neg]

private theorem neg_root_iff (α : Fin τ.rank → ℤ) : IsRoot τ (-α) ↔ IsRoot τ α :=
  ⟨fun h => by simpa using _root_.CFSG.LieType.Chevalley.IsRoot.neg h,
    _root_.CFSG.LieType.Chevalley.IsRoot.neg⟩

theorem up_neg (α : Fin τ.rank → ℤ) : stringUp τ i (-α) = stringDown τ i α := by
  unfold stringUp stringDown
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  rw [show -α + (m : ℤ) • Pi.single i 1 = -(α - (m : ℤ) • Pi.single i 1) by abel,
    neg_root_iff]

theorem down_neg (α : Fin τ.rank → ℤ) : stringDown τ i (-α) = stringUp τ i α := by
  rw [← up_neg, neg_neg]

theorem flip_y_root (a : K) (j : ι) :
    Geck.flip b K (d.read K (yOp τ K i a (rootVec τ K (d.coord j)))) =
    d.read K (xOp τ K i a (rootVec τ K (-d.coord j))) := by
  by_cases h₁ : d.coord j = Pi.single i 1
  · rw [h₁, yOp_apply_rootVec_single, xOp_apply_rootVec_neg_single]
    simp only [map_add, map_smul, flip_h, flip_root, neg_neg]
  by_cases h₂ : d.coord j = -Pi.single i 1
  · rw [h₂, neg_neg, yOp_apply_rootVec_neg_single, xOp_apply_rootVec_single, flip_root, neg_neg]
  rw [yOp_apply_rootVec_of_ne i a (d.isRoot j) h₁ h₂,
    xOp_apply_rootVec_of_ne i a (_root_.CFSG.LieType.Chevalley.IsRoot.neg (d.isRoot j))
      (by rwa [Ne, neg_eq_iff_eq_neg]) (by simpa using h₁), up_neg, down_neg]
  simp only [map_sum, map_smul, flip_root]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show -(d.coord j - (m : ℤ) • Pi.single i 1) =
    -d.coord j + (m : ℤ) • Pi.single i 1 by abel]

theorem read_yOp (a : K) (v : RootModule τ K) :
    d.read K (yOp τ K i a v) = negative (d.node i) a (d.read K v) := by
  have he : Geck.flip b K (d.read K (yOp τ K i a v)) =
      positive (d.node i) a (Geck.flip b K (d.read K v)) := by
    refine d.on_generators
      ((Geck.flip b K).toLinearMap.comp ((d.read K).toLinearMap.comp (yOp τ K i a)))
      ((positive (d.node i) a).toLinearMap.comp
        ((Geck.flip b K).toLinearMap.comp (d.read K).toLinearMap)) ?_ ?_ v
    · intro j
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, flip_h, ← read_xOp,
        yOp_apply_hVec, xOp_apply_hVec, map_add, map_smul, flip_root, neg_neg]
    · intro j
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, flip_y_root, flip_root, read_xOp]
  apply (Geck.flip b K).injective
  rw [he, negative]
  simp only [mul_apply_eq_comp, flip_twice]

end GI.Equivalence.Numbering
