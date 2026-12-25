module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.CentralSimple
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Power
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Pullback

@[expose] public section

/-!
# Endomorphism algebras of all the simple factors of a chief layer

The split only uses the span, faithfulness and normalization laws of
the projective chief action. The induced factor permutation transports
the complete matrix subalgebras, including the identity.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Power

open GI.FiniteAlgebra Module GI.Simple

variable {F I T X : Type} [Field F] [DecidableEq I] [Group T] [AddCommGroup X] [Module F X]
    (τ : ProjectiveRight F (I → T) X)

structure MatrixFactor (i : I) where
  n : ℕ
  sub : End F (Fin n → F) →ₐ[F] End F X
  inj : Function.Injective sub
  range : sub.range = component τ i

def matrix [Finite I] [Group.IsPerfect T] [Finite F] [Module.Finite F X] [Nontrivial X]
    (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (i : I) : MatrixFactor τ i := by
  let h := matrix_factor (component τ) (commute τ) (generates τ hf) i
  let e := Classical.choice h.choose_spec
  refine ⟨h.choose,(component τ i).val.comp e.toAlgHom,
    Subtype.val_injective.comp e.injective,?_⟩
  exact le_antisymm (fun _ ⟨a,ha⟩ => ha ▸ (e a).property) (fun z hz =>
    ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩)

namespace MatrixFactor

variable {τ} {i : I} (B : MatrixFactor τ i)

def action : ProjectiveRight F T (Fin B.n → F) :=
  (pull_action (coordinate τ i) B.sub B.inj B.range).choose

theorem apply (t : T) :
    B.sub (B.action.act t).toLinearMap = (τ.act (Pi.mulSingle i t)).toLinearMap :=
  (pull_action (coordinate τ i) B.sub B.inj B.range).choose_spec t

theorem full : Submodule.span F (Set.range fun t => (B.action.act t).toLinearMap) = ⊤ :=
  pull_full (coordinate τ i) B.sub B.inj B.range B.action B.apply

theorem lower [Nontrivial T]
    (hf : ∀ t, (∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) → t = 1) :
    2 ≤ B.n := by
  have h := degree_ge B.action
    (pull_faithful (coordinate τ i) B.sub B.action B.apply (single_faithful τ hf i))
  simpa only [finrank_pi,Fintype.card_fin] using h

theorem upper [Finite T] : B.n ^ 2 ≤ Nat.card T := by
  simpa only [finrank_pi,Fintype.card_fin] using degree_le B.action B.full

end MatrixFactor

theorem single_in (i : I) (t : T) : Pi.mulSingle i t ∈ factor T i :=
  mem_factor.mpr fun _ hj => Pi.mulSingle_eq_of_ne hj _

theorem single_eq {i : I} {x : I → T} (hx : x ∈ factor T i) :
    x = Pi.mulSingle i (x i) :=
  factor_ext hx (single_in _ _) (by rw [Pi.mulSingle_eq_same])

theorem map_component {i j : I} (e : MulAut (I → T)) (hm : Moves e i j)
    (L : X ≃ₗ[F] X) (hn : ∀ t, ∃ c : Fˣ, L.conj (τ.act t).toLinearMap =
      (c : F) • (τ.act (e t)).toLinearMap) :
    (component τ i).map (LinearEquiv.conjAlgEquiv F L).toAlgHom = component τ j := by
  let a := (LinearEquiv.conjAlgEquiv F L).toAlgHom
  refine le_antisymm ?_ ?_
  · change (lifts (coordinate τ i)).map a ≤ _
    rw [lifts,AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    obtain ⟨c,hc⟩ := hn (Pi.mulSingle i t)
    change L.conj (τ.act (Pi.mulSingle i t)).toLinearMap ∈ _
    rw [hc,single_eq ((hm _).mp (single_in i t))]
    exact (component τ j).smul_mem (single_mem _ _ _) _
  · apply Algebra.adjoin_le
    rintro _ ⟨t,rfl⟩
    let x := e.symm (Pi.mulSingle j t)
    have hx := (hm.symm _).mp (single_in j t)
    have hy : (τ.act x).toLinearMap ∈ component τ i := by
      rw [show x = Pi.mulSingle i (x i) from single_eq hx]
      exact single_mem _ _ _
    obtain ⟨c,hc⟩ := hn x
    refine ⟨(c⁻¹ : Fˣ).val • (τ.act x).toLinearMap,(component τ i).smul_mem hy _,?_⟩
    change L.conj ((c⁻¹ : Fˣ).val • (τ.act x).toLinearMap) =
      (τ.act (Pi.mulSingle j t)).toLinearMap
    rw [map_smul,hc,show e x = Pi.mulSingle j t from e.apply_symm_apply _,
      ← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end GI.Vector.Coordinates.ChiefSection.Power
