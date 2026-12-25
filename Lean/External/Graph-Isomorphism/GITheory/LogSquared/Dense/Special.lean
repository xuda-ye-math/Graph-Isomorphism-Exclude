module

public import GITheory.LogSquared.Dense.All

@[expose] public section

/-!
# Full transvections force equality with the special linear group
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module Matrix
open scoped MatrixGroups
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
    (H : Subgroup (SpecialLinearGroup I F))

def natural : H →* (I → F) ≃ₗ[F] (I → F) :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv F (I → F)).toMonoidHom.comp
    GeneralLinearGroup.toLin.toMonoidHom).comp (SpecialLinearGroup.toGL.comp H.subtype)

theorem natural_apply (g : H) (v : I → F) : natural H g v = g.val.val *ᵥ v := rfl

theorem full_group [Nontrivial I] (h : SimpleAction (natural H))
    {f : (I → F) →ₗ[F] F} (hf : f ≠ 0)
    (hs : 2 * Fintype.card I < 3 * finrank F (directions (natural H) f)) :
    H = ⊤ := by
  have hdim : 2 * finrank F (I → F) < 3 * finrank F (directions (natural H) f) := by
    rwa [finrank_pi]
  apply top_unique
  intro g _
  apply GI.LinearRoot.generate H _ g
  intro i j hij a
  let p : (I → F) →ₗ[F] F := LinearMap.proj j
  let x : I → F := Pi.single i 1
  have hx : p x = 0 := by
    change (Pi.single i (1:F) : I → F) j = 0
    simp [hij.symm]
  obtain ⟨u,hu⟩ := (universal _ h hf hdim p x hx).2 a
  have he : u.val = SpecialLinearGroup.transvection hij a := by
    apply GI.LinearRoot.eq_of_apply
    intro w k
    rw [GI.LinearRoot.root_apply,SpecialLinearGroup.smul_def,Matrix.smul_eq_mulVec,
      ← natural_apply H u,hu]
    change w k + (a * w j) * x k = _
    by_cases he : k = i <;> simp [x,he]
  rw [← he]
  exact u.property

end GI.LogSquared.Dense
