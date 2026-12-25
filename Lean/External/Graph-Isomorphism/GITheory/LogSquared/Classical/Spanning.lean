module

public import GITheory.LogSquared.Classical.Projector

@[expose] public section

/-!
# Projecting spanning lists without changing basis

In cross characteristic the projection multiplies its target cell by
a unit. Restriction to the cell is only used in the correctness proof.
-/

namespace GI.LogSquared.Classical
open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

def Spans (K : Type*) [Field K] [Module K V] (s : List V) : Prop :=
  Submodule.span K {x | x ∈ s} = ⊤

theorem Spans.image {s : List V} (hs : Spans K s) (g : V →ₗ[K] W)
    (hg : Function.Surjective g) : Spans K (s.map g) := by
  have he : {y | y ∈ s.map g} = g '' {x | x ∈ s} := by
    ext y
    exact List.mem_map
  unfold Spans
  rw [he,← Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top.mpr hg]

theorem Spans.nonzero [Nontrivial V] {s : List V} (hs : Spans K s) :
    ∃ x ∈ s, x ≠ 0 := by
  by_contra! h
  have hb : Submodule.span K {x | x ∈ s} ≤ (⊥ : Submodule K V) :=
    Submodule.span_le.mpr fun x hx => (Submodule.mem_bot K).mpr (h x hx)
  exact top_ne_bot (le_bot_iff.mp (hs ▸ hb : (⊤ : Submodule K V) ≤ ⊥))

variable {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module (ZMod p) U] [Fintype U]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V)) (f : Dual (ZMod p) U) (e : U)

def restrictProject (he : f e = 1) : V →ₗ[K] cell ρ f :=
  (project ρ f e).codRestrict _ (project_mem ρ f e he)

theorem project_onto (he : f e = 1) (hp : (p : K) ≠ 0) :
    Function.Surjective (restrictProject ρ f e he) := by
  have hu : (Fintype.card U : K) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod,Nat.cast_pow]
    exact pow_ne_zero _ hp
  intro x
  refine ⟨((p : K) * Fintype.card U)⁻¹ • x.val,Subtype.ext ?_⟩
  change project ρ f e (_ • x.val) = x.val
  rw [map_smul,project_cell ρ f e he x.property,← Nat.cast_smul_eq_nsmul K,
    ← Nat.cast_smul_eq_nsmul K (Fintype.card U),← mul_smul (p : K),inv_smul_smul₀ (mul_ne_zero hp hu)]

theorem project_trivial (h : ∀ u y, act ρ u y = y) (x : V) : project ρ f e x = 0 := by
  rw [project_apply]
  simp only [avg,h,Finset.sum_const,Finset.card_univ,ZMod.card,sub_self]

end GI.LogSquared.Classical

