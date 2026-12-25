module

public import GIReduce.LogSquared.Tables.LinearProject

@[expose] public section

/-!
# Existence of an adapted basis in the frame enumeration

The complementary space and both bases are used only to prove
completeness. The search enumerates actual invertible matrices.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

open Module

abbrev Vectors (F : Type) (m : ℕ) := Fin m → F

theorem as_matrix (u : Vectors F m ≃ₗ[F] Vectors F m) :
    ∃ A : GL (Fin m) F, ∀ x, A.val *ᵥ x = u x := by
  let v := LinearMap.GeneralLinearGroup.ofLinearEquiv u
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm v,fun x => ?_⟩
  rw [← Matrix.mulVecLin_apply,← Matrix.GeneralLinearGroup.toLin_apply,
    MulEquiv.apply_symm_apply]
  rfl

variable (U V : Submodule F (Vectors F m)) (h : IsCompl U V)

include h in
theorem membership (x : U) (y : V) :
    (x.val + y.val ∈ U ↔ y = 0) ∧ (x.val + y.val ∈ V ↔ x = 0) := by
  constructor
  · rw [Submodule.add_mem_iff_right U x.property]
    exact ⟨fun hy => Subtype.ext (Submodule.disjoint_def.mp h.disjoint _ hy y.property),
      fun hy => by rw [hy]; exact U.zero_mem⟩
  rw [Submodule.add_mem_iff_left V y.property]
  exact ⟨fun hx => Subtype.ext (Submodule.disjoint_def.mp h.disjoint _ x.property hx),
    fun hx => by rw [hx]; exact V.zero_mem⟩

include h in
theorem adapted (e : Space a b ≃ Fin m) (hu : finrank F U = a) (hv : finrank F V = b) :
    ∃ A : GL (Fin m) F, ∀ x : Vectors F m,
      (A.val *ᵥ x ∈ U ↔ ∀ j : Fin b, x (e (.inr j)) = 0) ∧
      (A.val *ᵥ x ∈ V ↔ ∀ i : Fin a, x (e (.inl i)) = 0) := by
  let l := LinearEquiv.ofFinrankEq (R := F) (Fin a → F) U
    (by rw [finrank_pi,Fintype.card_fin,hu])
  let r := LinearEquiv.ofFinrankEq (R := F) (Fin b → F) V
    (by rw [finrank_pi,Fintype.card_fin,hv])
  let p := (LinearEquiv.funCongrLeft F F e).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) F F)
  obtain ⟨A,hA⟩ := as_matrix ((p.trans (l.prodCongr r)).trans (U.prodEquivOfIsCompl V h))
  refine ⟨A,fun x => ?_⟩
  rw [hA]
  let y := fun i => x (e (.inl i))
  let z := fun j => x (e (.inr j))
  change ((l y).val + (r z).val ∈ U ↔ _) ∧ ((l y).val + (r z).val ∈ V ↔ _)
  rw [(membership U V h _ _).1,(membership U V h _ _).2,
    map_eq_zero_iff r r.injective,map_eq_zero_iff l l.injective,funext_iff,funext_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

end GI.LogSquared.Star.Linear
