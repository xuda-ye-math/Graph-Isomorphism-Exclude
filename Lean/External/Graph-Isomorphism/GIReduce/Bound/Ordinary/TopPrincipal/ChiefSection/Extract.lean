module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Factors

@[expose] public section

/-!
# Faithful projective action of an active chief factor

The subgroup acting by scalars is normal in the entire ambient group.
It contains the lower endpoint. Equality with the upper endpoint
would force the spanning family to lie on the identity line.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra GI.ChiefStep Module

variable {F G : Type} [Field F] [Group G] {n : ℕ} {L U : Subgroup G} [L.Normal] [U.Normal]
    (step : ChiefStep L U) (hn : 2 ≤ n) (σ : ProjectiveRight F G (Fin n → F))

include step hn

theorem faithful (hl : L ≤ σ.conjugation.left.ker)
    (τ : ProjectiveRight F (sectionGroup L U) (Fin n → F))
    (ha : ∀ u : U, ∃ c : Fˣ, ∀ x, τ.act (project L U u) x = (c : F) • σ.act u.val x)
    (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (t : sectionGroup L U) (ht : ∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) : t = 1 := by
  have hk : U ⊓ σ.conjugation.left.ker = L := by
    apply (step.gap _ inferInstance (le_inf step.strict.le hl) inf_le_left).resolve_right
    intro he
    have hu : U ≤ σ.conjugation.left.ker := he.ge.trans inf_le_right
    have : NeZero n := ⟨by omega⟩
    have hle : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) ≤
        Submodule.span F {(1 : End F (Fin n → F))} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      obtain ⟨u,rfl⟩ := project_onto L U s
      obtain ⟨c,hc⟩ := ha u
      obtain ⟨d,hd⟩ := (in_kernel_iff σ _).mp (hu u.property)
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c.val*d.val,LinearMap.ext fun x => ?_⟩
      change (c.val*d.val) • x = τ.act (project L U u) x
      rw [hc,hd,mul_smul]
    rw [hf] at hle
    have hh := Submodule.finrank_mono hle
    rw [finrank_top,finrank_span_singleton (one_ne_zero : (1 : End F (Fin n → F)) ≠ 0),
      finrank_linearMap,finrank_pi,Fintype.card_fin] at hh
    exact (by decide : ¬ 2 * 2 ≤ 1) ((Nat.mul_le_mul hn hn).trans hh)
  obtain ⟨u,rfl⟩ := project_onto L U t
  obtain ⟨c,hc⟩ := ht
  obtain ⟨d,hd⟩ := ha u
  apply (project_kernel L U u).mpr
  rw [← hk]
  refine ⟨u.property,(in_kernel_iff σ _).mpr ⟨d⁻¹*c,fun x => ?_⟩⟩
  rw [Units.val_mul,mul_smul,← hc,hd,← mul_smul,← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_smul]

variable {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
    {m : ℕ} (ρ : LinearRight F G V) (hA : End F (Fin m → F) ≃ₐ[F] algebra ρ L)
    (f : End F (Fin n → F) →ₐ[F] End F V) (hi : Function.Injective f)
    (hr : f.range = algebra ρ U ⊓ Subalgebra.centralizer F (algebra ρ L : Set (End F V)))

include hA hi hr

theorem extract_for (hσ : ∀ g a, f ((σ.act g).conj a) = ρ.onEnd.act g (f a)) :
    ∃ S : Action ρ L U f, S.σ = σ := by
  have hl := lower_kernel ρ f hi hr σ hσ
  obtain ⟨τ,ha,hc⟩ := descend (U := U) σ hl
  have hf := quotient_span ρ f hi hr σ hσ hA step.strict.le τ ha
  exact ⟨⟨σ,τ,hσ,ha,hf,faithful step hn σ hl τ ha hf,hc⟩,rfl⟩

theorem extract : Nonempty (Action ρ L U f) := by
  have hn' : ρ.Normalizes f.range := by
    rw [hr]
    exact relative_normal ρ (normalizes ρ L) (normalizes ρ U)
  obtain ⟨σ,hσ⟩ := ambient ρ f hi hn'
  obtain ⟨S,_⟩ := extract_for step hn σ ρ hA f hi hr hσ
  exact ⟨S⟩

end GI.Vector.Coordinates.ChiefSection
