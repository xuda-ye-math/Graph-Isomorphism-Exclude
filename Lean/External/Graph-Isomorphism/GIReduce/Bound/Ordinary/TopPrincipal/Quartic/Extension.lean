module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.NativeOrder

@[expose] public section

/-!
# The common extension preserves the local image bound

A scalar lift on a stationary native coordinate stays scalar on the
working field. Thus the same roster cap works for the extended action.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {X J G K U : Type} [Group G] [Field K] [AddCommGroup U] [Module K U]
    {ρ : LinearRight K G U} {n : X ⊕ J → ℕ} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) (fun i => Fin (n i) → K))
    (E : Type) [Field E] [Algebra K E]

private theorem extend_scalar {i j : X} (h : j = i)
    (L : (Fin (n (.inl j)) → K) ≃ₗ[K] (Fin (n (.inl i)) → K))
    (M : (Fin (n (.inl j)) → E) ≃ₗ[E] (Fin (n (.inl i)) → E))
    (hc : ∃ c : Eˣ, ∀ v, M (Isotropic.e K E (n (.inl j)) v) =
      (c : E) • Isotropic.e K E (n (.inl i)) ((L.baseChange K E _ _) v))
    (hs : ∃ a : Kˣ, ∀ x,
      TensorMotion.align (V := fun x => Fin (n (.inl x)) → K) i h L x = (a : K) • x) :
    ∃ b : Eˣ, ∀ x, TensorMotion.align (V := fun x => Fin (n (.inl x)) → E) i h M x =
      (b : E) • x := by
  subst j
  obtain ⟨a,ha⟩ := hs
  obtain ⟨c,hc⟩ := hc
  let W := Fin (n (.inl i)) → K
  let b := Units.map (algebraMap K E).toMonoidHom a
  have he : L.toLinearMap = algebraMap K (End K W) (a : K) := LinearMap.ext ha
  have hx : (L.baseChange K E W W).toLinearMap =
      algebraMap E (End E (E ⊗[K] W)) (b : E) := by
    change End.baseChangeHom K E W L.toLinearMap =
      algebraMap E (End E (E ⊗[K] W)) (algebraMap K E (a : K))
    rw [he,AlgHom.commutes,IsScalarTower.algebraMap_apply K E]
  refine ⟨c*b,fun x => ?_⟩
  obtain ⟨v,rfl⟩ := (Isotropic.e K E (n (.inl i))).surjective x
  have hv : L.baseChange K E W W v = (b : E) • v := LinearMap.congr_fun hx v
  change M _ = _
  rw [hc,hv,map_smul,Units.val_mul,mul_smul]

variable [Module.Finite K U] [Nontrivial U]

theorem kernel_le (i : X) :
    (ProjectiveImage.image ((moving S).slotAction i)).ker ≤
      (ProjectiveImage.image ((moving (S.change E)).slotAction i)).ker := by
  intro g hg
  erw [ProjectiveImage.image,ChiefSection.in_kernel_iff] at hg ⊢
  have he := (SlotOrbit.mem_fix π i g.val).mp g.property
  exact extend_scalar (n := n) E he (S.lift g.val (.inl i)) ((S.change E).lift g.val (.inl i))
    (S.change_lift E g.val (.inl i)) hg

theorem order_le [Finite G] (i : X) :
    Nat.card (ProjectiveImage.image ((moving (S.change E)).slotAction i)).range ≤
      Nat.card (ProjectiveImage.image ((moving S).slotAction i)).range := by
  have h := Subgroup.index_antitone (kernel_le S E i)
  erw [Subgroup.index_ker,Subgroup.index_ker] at h
  exact h

end GI.Vector.Coordinates.Join.Quartic
