module

public import GIReduce.Position.Batches.Evaluation.Equivalence

@[expose] public section

/-!
# Separation by the full algebra of endomorphisms

For a vector x, subtract the projection onto its span from the identity.
This endomorphism kills x, and every vector it kills belongs to that
span. No nonzero or dimension hypothesis is needed.
-/

noncomputable section

namespace GI.Position.Batches.Evaluation

open GI.FiniteAlgebra Module MulOpposite

variable (k : Type*) {E U : Type*} [Field k] [Field E] [Algebra k E]
    [AddCommGroup U] [Module k U] [Module E U] [IsScalarTower k E U]

def endEval (x : U) : End E U →ₗ[k] U where
  toFun b := b x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem end_scalar (c : E) (x : U) (b : End E U) :
    endEval k (E := E) (c • x) b = c • endEval k x b := map_smul b c x

theorem end_span_le {x y : U}
    (h : LinearMap.ker (endEval k (E := E) x) ≤ LinearMap.ker (endEval k (E := E) y)) :
    Submodule.span E {y} ≤ Submodule.span E {x} := by
  let S := Submodule.span E {x}
  obtain ⟨L,hL⟩ := S.exists_isCompl
  let p := S.projection L hL
  have hx : x ∈ S := Submodule.mem_span_singleton_self _
  have hz : 1 - p ∈ LinearMap.ker (endEval k (E := E) x) := by
    change x - p x = 0
    exact sub_eq_zero.mpr (Submodule.projection_apply_of_mem_left hL hx).symm
  have hy : y - p y = 0 := h hz
  rw [Submodule.span_singleton_le_iff_mem,sub_eq_zero.mp hy]
  exact Submodule.projection_apply_mem hL _

theorem end_separates {x y : U}
    (h : LinearMap.ker (endEval k (E := E) x) = LinearMap.ker (endEval k (E := E) y)) :
    Submodule.span E {x} = Submodule.span E {y} :=
  le_antisymm (end_span_le k h.ge) (end_span_le k h.le)

variable {H : Type*} [Group H] (ρ : ProjectiveRight E H U)

def conjugation : LinearRight k H (End E U) where
  act h := (ρ.conjugation.act h).restrictScalars k
  act_one := ρ.conjugation.act_one
  act_mul := ρ.conjugation.act_mul

theorem conjugation_apply (h : H) (b : End E U) (x : U) :
    (conjugation k ρ).act h b x = ρ.act h (b ((ρ.act h).symm x)) :=
  ρ.conjugation_apply h b x

variable {G : Type*} [Group G] (θ : G →* H) (T : LinearRight E G U)
    (factor : ∀ g, ∃ c : Eˣ, ∀ x, ρ.act (θ g) x = (c : E) • T.act g x)

include factor in
theorem end_equivariant (g : G) (x : U) (b : End E U) :
    endEval k (E := E) (T.act g x) ((conjugation k ρ).act (θ g) b) =
      T.act g (endEval k x b) := by
  obtain ⟨c,hc⟩ := factor g
  have e : (conjugation k ρ).act (θ g) b (ρ.act (θ g) x) = ρ.act (θ g) (b x) := by
    rw [conjugation_apply,LinearEquiv.symm_apply_apply]
  rw [hc,hc,map_smul] at e
  exact smul_right_injective U c.ne_zero e

include factor in
theorem end_mixed (x y : U) :
    θ ⁻¹' mixedSet (action (conjugation k ρ)) (Coefficients k U)
      (endEval k x) (endEval k y) = {g | ∃ c : Eˣ, (c : E) • T.act g x = y} :=
  mixed_preimage T (conjugation k ρ) θ (endEval k)
    (end_equivariant k ρ θ T factor) (end_scalar k) Set.univ
    (fun _ _ _ => Set.mem_univ _) (fun _ _ _ _ => end_separates k)
    (Set.mem_univ x) (Set.mem_univ y)

end GI.Position.Batches.Evaluation

