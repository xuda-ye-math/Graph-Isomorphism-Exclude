module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Short

@[expose] public section

/-!
# Canonical kernels and arbitrary changes of slot

Use all invariant dual lines on a complementary subgroup. This
makes the quotient kernel independent of the choice of an initial
line, and natural under relabeling and projective intertwiners.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra Module Equiv

variable {F Ω Δ V W : Type} [Field F] [Fintype Ω] [DecidableEq Ω]
  [Fintype Δ] [DecidableEq Δ] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
  (ρ : ProjectiveRight F (alternatingGroup Ω) V)
  (σ : ProjectiveRight F (alternatingGroup Δ) W)

def kernel (B : Finset Ω) := annihilator ρ (unused B)

def Intertwines (e : Ω ≃ Δ) (E : V ≃ₗ[F] W) : Prop :=
  ∀ g, ∃ c : Fˣ, ∀ v, E (ρ.act g v) = (c : F) • σ.act (e.altCongrHom g) (E v)

namespace Intertwines

variable {ρ σ} {e : Ω ≃ Δ} {E : V ≃ₗ[F] W} (h : Intertwines ρ σ e E)

include h

theorem symm : Intertwines σ ρ e.symm E.symm := by
  intro g
  obtain ⟨a,rfl⟩ := e.altCongrHom.surjective g
  obtain ⟨c,hc⟩ := h a
  have he : e.symm.altCongrHom (e.altCongrHom a) = a := by
    apply Subtype.ext
    ext x
    simp [altCongrHom_apply_coe,permCongr_apply]
  refine ⟨c⁻¹,fun w => E.injective ?_⟩
  rw [he,E.apply_symm_apply,map_smul,hc,E.apply_symm_apply,← mul_smul,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem pull {B : Finset Ω} {φ : Dual F W}
    (hφ : Line σ (unused (B.map e.toEmbedding)) φ) :
    Line ρ (unused B) (E.dualMap φ) := by
  intro g hg
  obtain ⟨a,ha⟩ := h g
  obtain ⟨c,hc⟩ := hφ _ ((unused_map B e g).mpr hg)
  refine ⟨a*c,fun v => ?_⟩
  rw [LinearEquiv.dualMap_apply,LinearEquiv.dualMap_apply,ha,map_smul,hc,
    Units.val_mul,mul_smul]

theorem carry (B : Finset Ω) {v : V} (hv : v ∈ kernel ρ B) :
    E v ∈ kernel σ (B.map e.toEmbedding) :=
  fun _ hφ => hv _ (h.pull hφ)

theorem mem_iff (B : Finset Ω) (v : V) :
    E v ∈ kernel σ (B.map e.toEmbedding) ↔ v ∈ kernel ρ B := by
  refine ⟨fun hv => ?_,h.carry B⟩
  have he : (B.map e.toEmbedding).map e.symm.toEmbedding = B := by
    ext x
    simp only [Finset.mem_map_equiv,symm_symm,symm_apply_apply]
  simpa only [he,E.symm_apply_apply] using h.symm.carry _ hv

end Intertwines

theorem intertwines_of_extension {H : Type} [Group H] (τ : ProjectiveRight F H V)
    (ι : alternatingGroup Ω →* H) (g : H) (e : Perm Ω)
    (he : ∀ a, ι a * g = g * ι (e.altCongrHom a)) :
    Intertwines (τ.comap ι) (τ.comap ι) e (τ.act g) := by
  intro a
  obtain ⟨c,hc⟩ := τ.act_mul (ι a) g
  obtain ⟨d,hd⟩ := τ.act_mul g (ι (e.altCongrHom a))
  rw [he] at hc
  refine ⟨c⁻¹*d,fun v => ?_⟩
  change τ.act g (τ.act (ι a) v) = _ • τ.act (ι (e.altCongrHom a)) (τ.act g v)
  rw [Units.val_mul,mul_smul,← hd,hc,← mul_smul,← Units.val_mul,
    inv_mul_cancel,Units.val_one,one_smul]

theorem inner (g : alternatingGroup Ω) : Intertwines ρ ρ g.val.symm (ρ.act g) := by
  apply intertwines_of_extension ρ (MonoidHom.id _) g g.val.symm
  intro a
  apply Subtype.ext
  ext x
  change a.val (g.val x) = g.val ((g.val.symm.altCongrHom a).val x)
  rw [altCongrHom_apply_coe,permCongr_apply,symm_symm,g.val.apply_symm_apply]

end GI.Vector.Coordinates.Alternating
