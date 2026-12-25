module

public import Equivalence.Strings

@[expose] public section

/-!
# Identification of positive root operators

Pull a finitely supported function on upstream labels back along the
simple-root numbering. We check the Cartan and root columns separately.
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

/-- The matrix change of coordinates is a permutation of the basis. -/
def read (K : Type) [Field K] : RootModule τ K ≃ₗ[K] (Index b → K) :=
  let _ : Finite (Label τ) := Finite.of_equiv _ d.labels
  (Finsupp.linearEquivFunOnFinite K K _).trans (LinearEquiv.funCongrLeft K K d.labels)

theorem read_apply (v : RootModule τ K) (k : Index b) : d.read K v k = v (d.labels k) := rfl

theorem read_cartan (j : Fin τ.rank) :
    d.read K (hVec τ K j) = Pi.single (.inl (d.node j)) 1 := by
  funext k
  rw [read_apply, hVec_apply]
  cases k with
  | inl k =>
    change (if Sum.inl (d.node.symm k) = (Sum.inl j : Label τ) then (1 : K) else 0) = _
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  | inr k => simp [labels]

theorem read_root (j : ι) :
    d.read K (rootVec τ K (d.coord j)) = Pi.single (.inr j) 1 := by
  funext k
  cases k with
  | inl k => exact (rootVec_apply_inl _ _).trans (by simp)
  | inr k =>
    change rootVec τ K (d.coord j) (.inr ⟨d.coord k, d.isRoot k⟩) = _
    rw [rootVec_apply_inr_mk]
    simp [Pi.single_apply, d.coord_injective.eq_iff]

theorem read_node :
    d.read K (rootVec τ K (Pi.single i 1)) = Pi.single (.inr (d.node i).val) 1 := by
  simpa only [coord_node] using d.read_root (K := K) (d.node i)

theorem read_opposite :
    d.read K (rootVec τ K (-Pi.single i 1)) =
      Pi.single (.inr (P.reflectionPerm (d.node i) (d.node i))) 1 := by
  simpa only [coord_neg, coord_node] using
    d.read_root (K := K) (P.reflectionPerm (d.node i) (d.node i))

theorem positive_cartan (a : K) (j : Fin τ.rank) :
    d.read K (xOp τ K i a (hVec τ K j)) = positive (d.node i) a (d.read K (hVec τ K j)) := by
  rw [xOp_apply_hVec, map_add, map_smul, read_cartan, read_node]
  change _ = step _ _ _
  funext k
  cases k with
  | inl k =>
    by_cases hk : k = d.node i
    · subst k; simp [step]
    · simp [step, hk]
  | inr k =>
    by_cases hk : k = (d.node i).val
    · subst k
      simp [step, total, Pi.single_apply, d.cartan, Nat.cast_natAbs, mul_comm]
    · simp [step, hk, Geck.translate]

omit [Fintype ι] [P.IsReduced] in
private theorem total_root (j : ι) :
    total (d.node i) (Pi.single (.inr j) (1 : K)) = 0 := by
  simp [total]

theorem positive_axis (a : K) (j : ι)
    (h : d.coord j = Pi.single i 1 ∨ d.coord j = -Pi.single i 1) :
    d.read K (xOp τ K i a (rootVec τ K (d.coord j))) =
      positive (d.node i) a (d.read K (rootVec τ K (d.coord j))) := by
  rw [read_root]
  change _ = step _ _ _
  have hop := opposite P (d.node i)
  rcases h with h | h
  · have he := d.coord_injective (h.trans (d.coord_node i).symm)
    rw [h, xOp_apply_rootVec_single, read_node]
    subst j
    funext k
    cases k with
    | inl k => simp [step, hop]
    | inr k =>
      by_cases hk : k = (d.node i).val
      · subst k; simp [step, total_root, hop]
      · rw [step, ite_eq_right hk, d.translate_axis i a _ k hk (.inl (d.coord_node i))]
        simp [hk]
  · have he : j = P.reflectionPerm (d.node i) (d.node i) :=
      d.coord_injective (by rw [h, coord_neg, coord_node])
    rw [h, xOp_apply_rootVec_neg_single, map_add, map_add, map_smul, map_smul,
      read_opposite, read_cartan, read_node]
    subst j
    funext k
    cases k with
    | inl k => simp [step, Pi.single_apply]
    | inr k =>
      by_cases hk : k = (d.node i).val
      · subst k; simp [step, total_root, Ne.symm hop]
      · rw [step, ite_eq_right hk, d.translate_axis i a _ k hk (.inr h)]
        simp [Pi.single_apply, hk]

theorem positive_off_axis (a : K) (j : ι) (h₁ : d.coord j ≠ Pi.single i 1)
    (h₂ : d.coord j ≠ -Pi.single i 1) :
    d.read K (xOp τ K i a (rootVec τ K (d.coord j))) =
      positive (d.node i) a (d.read K (rootVec τ K (d.coord j))) := by
  have hj : (d.node i).val ≠ j := fun he => h₁ (he ▸ d.coord_node i)
  have hn : P.reflectionPerm (d.node i) (d.node i) ≠ j :=
    fun he => h₂ (by rw [← he, coord_neg, coord_node])
  rw [xOp_apply_rootVec_of_ne i a (d.isRoot j) h₁ h₂, map_sum, read_root]
  change _ = step _ _ _
  funext k
  cases k with
  | inl k =>
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, read_apply]
    simp [labels, rootVec_apply_inl, step, hn]
  | inr k =>
    have hk : step (d.node i) a (Pi.single (.inr j) 1) (.inr k) =
        Geck.translate (d.node i) a (Pi.single (.inr j) 1) k := by
      by_cases he : k = (d.node i).val
      · subst k
        simp [step, total_root, hn, Geck.translate]
      · rw [step, ite_eq_right he]
    rw [hk, d.translate_column i a j k h₁ h₂, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (_ * ·) (rootVec_apply_inr_mk _ (d.coord k) (d.isRoot k))

theorem positive_root (a : K) (j : ι) :
    d.read K (xOp τ K i a (rootVec τ K (d.coord j))) =
      positive (d.node i) a (d.read K (rootVec τ K (d.coord j))) := by
  by_cases h : d.coord j = Pi.single i 1 ∨ d.coord j = -Pi.single i 1
  · exact d.positive_axis i a j h
  · exact d.positive_off_axis i a j (not_or.mp h).1 (not_or.mp h).2

/-- Linear extension from the Cartan basis and root vectors. -/
theorem on_generators {V : Type} [AddCommGroup V] [Module K V]
    (f g : RootModule τ K →ₗ[K] V)
    (h : ∀ j, f (hVec τ K j) = g (hVec τ K j))
    (r : ∀ j, f (rootVec τ K (d.coord j)) = g (rootVec τ K (d.coord j))) (v : RootModule τ K) :
    f v = g v := by
  suffices f = g by rw [this]
  apply Finsupp.lhom_ext
  intro l a
  rw [show Finsupp.single l a = a • Finsupp.single l (1 : K) by simp, map_smul, map_smul]
  congr 1
  cases l with
  | inl j => exact h j
  | inr u =>
    obtain ⟨j, rfl⟩ := d.roots.surjective u
    have hr := r j
    rw [rootVec_eq_single (d.isRoot j)] at hr
    exact hr

theorem read_xOp (a : K) (v : RootModule τ K) :
    d.read K (xOp τ K i a v) = positive (d.node i) a (d.read K v) :=
  d.on_generators ((d.read K).toLinearMap.comp (xOp τ K i a))
    ((positive (d.node i) a).toLinearMap.comp (d.read K).toLinearMap)
    (d.positive_cartan i a) (d.positive_root i a) v

end GI.Equivalence.Numbering
