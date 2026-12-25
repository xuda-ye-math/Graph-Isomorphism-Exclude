module

public import GITheory.LogSquared.ShortClass.Rows

@[expose] public section

/-!
# A single nonidentity tag detects the full conjugation kernel

Normality lets us test the kernel on one simple factor. If the
minimal normal subgroup fixed the selected row then the selected
element would belong to the center of that factor.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open GI.Simple GI.Tables GI.Tables.Label GI.Tables.Label.Columns

variable {G T : Type} [Group G] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [DecidableEq T] {a b : ℕ} {M : Subgroup G} [M.Normal] (f : M ≃* (Fin a → T))
    (x : T) (hx : x ≠ 1) (e : T ≃ Fin b) (i : Fin a)
    (s : List G) (hs : listGroup s = ⊤)

theorem not_fixed :
    ¬ M ≤ (rows (conjugation f) x hx e i s hs).action.toPerm.ker := by
  intro h
  have hc : x ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    let y := f.symm (Factors.single i z⁻¹)
    have he : conjugation f y.val = MulAut.conj (Factors.single i z⁻¹) := by
      rw [conjugation_inner]
      exact congrArg MulAut.conj (f.apply_symm_apply _)
    have ht := at_center (conjugation f) x hx e i s hs (h y.property)
    rw [Factors.transport_inner _ _ _ _ _ he i,Factors.single_apply,inv_inv,
      MulAut.conj_apply] at ht
    exact mul_inv_eq_iff_eq_mul.mp ht
  rw [center_bot] at hc
  exact hx hc

theorem kernel (hm : MinimalNormal M) :
    (rows (conjugation f) x hx e i s hs).action.toPerm.ker =
      Subgroup.centralizer (M : Set G) := by
  let K := (rows (conjugation f) x hx e i s hs).action.toPerm.ker
  have hi : M ⊓ K = ⊥ := hm.inf_eq_bot_or_le.resolve_right (not_fixed f x hx e i s hs)
  refine le_antisymm (Subgroup.commutator_eq_bot_iff_le_centralizer.mp ?_) ?_
  · exact bot_unique ((Subgroup.commutator_le_inf K M).trans ((inf_comm K M).le.trans hi.le))
  rw [← conjugation_kernel f]
  exact included _ _ _ _ _ _ _

end GI.LogSquared.ShortClass
