module

public import GITheory.LogSquared.Classical.Pullback
public import GITheory.LogSquared.Classical.Family

@[expose] public section

/-!
# From a central section to a spanning projective family

Only the pulled-back extension has to split. Invariance is tested
directly on the given projective lifts of the inner subgroup.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Module Matrix
open scoped MatrixGroups

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] (Q : ProjectiveRight K J V) (π : G →* J)

def InnerIrreducible : Prop :=
  ∀ U : Submodule K V, (∀ g : G, ∀ x ∈ U, Q.act (π g) x ∈ U) → U = ⊥ ∨ U = ⊤

def Splits : Prop := ∃ σ : G →* pullback Q π, ∀ g, forget Q π (σ g) = g

theorem extract [Nontrivial V] (hi : InnerIrreducible Q π) (hs : Splits Q π) :
    ∃ ρ : G →* (V ≃ₗ[K] V), GI.Linear.Irreducible ρ ∧ Lifts Q π ρ := by
  obtain ⟨σ,hσ⟩ := hs
  let ρ : G →* (V ≃ₗ[K] V) :=
    (MonoidHom.snd _ _).comp ((pullback Q π).subtype.comp σ)
  have ha (g : G) : Align Q π g (ρ g) := by
    have e : (σ g).val.1 = g := hσ g
    have h : Align Q π (σ g).val.1 (ρ g) := (σ g).property
    rwa [e] at h
  refine ⟨ρ,⟨inferInstance,?_⟩,?_⟩
  · intro U hu
    apply hi U
    intro g x hx
    obtain ⟨c,hc⟩ := ha g⁻¹
    have h := hc x
    rw [map_inv,inv_inv] at h
    rw [h]
    exact U.smul_mem _ (hu _ _ hx)
  intro g x
  obtain ⟨a,h⟩ := ha g
  change (K ∙ x).map (Q.act (π g)⁻¹).toLinearMap = _
  rw [Submodule.map_span,Set.image_singleton]
  symm
  apply Submodule.span_singleton_eq_span_singleton.mpr
  exact ⟨a,h x |>.symm⟩

theorem family_of_section {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [FiniteDimensional K V] {n : ℕ}
    {J : Subgroup (MulAut PSL(n+2,F))} (hn : 1 ≤ n) (hp : (p : K) ≠ 0)
    (hh : 2 ≤ finrank K V) (hJ : Simple.inner PSL(n+2,F) ≤ J)
    (Q : ProjectiveRight K J V) (hi : InnerIrreducible Q (innerMap hJ))
    (hs : Splits Q (innerMap hJ)) : Nonempty (Family Q ((finrank K V)^42)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨ρ,hir,hl⟩ := extract Q _ hi hs
  exact linear_family hn hp hh hJ Q ρ hir hl

end GI.LogSquared.Classical.Natural
