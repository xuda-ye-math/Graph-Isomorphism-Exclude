module

public import GITheory.Abelian.Types.Evaluation

@[expose] public section

/-!
# Annihilator criterion for a local supporter

For a simple model, one nonzero target vector suffices in the converse
direction. To avoid choosing such a model or vector at runtime, the actual
test uses all projected spanning rows of the isotypic component.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {A S : Submodule F M} {f : M →ₗ[F] V}

variable [Finite M] [Finite V] {a : Index ρ H}

/-- If the annihilator of a stable source kills a nonzero vector in the
simple model, the source has this model as a subquotient. -/
theorem occurs_of_kills (hS : StableOn σ H S) {v : V} (hv : v ∈ simple a) (hn : v ≠ 0)
    (hk : ∀ T ∈ operators σ ρ H, S ≤ T.1.ker → T.2 v = 0) : Occurs σ S a := by
  have h : annihilator σ ρ H (S : Set M) ≤ (rightEval F M v).ker :=
    fun T ht => hk T ht.1 (fun _ hx => ht.2 _ hx)
  obtain ⟨x,hx,D,hD,hm⟩ := remove_test hn h
  let B := annihilator σ ρ H D
  have hl : Respects (leftAction σ ρ) σ H B (leftEval F V x) := fun _ _ _ _ => rfl
  have hr : Respects (leftAction σ ρ) ρ H B (rightEval F M v) := fun _ _ _ _ => rfl
  have hb := annihilator_stable σ ρ H D
  obtain ⟨b,hb',_,he⟩ := hl.factor hr hb hD
  refine ⟨B.map (leftEval F V x),?_,hl.map hb,b,hb',he.trans ?_⟩
  · rintro _ ⟨T,ht,rfl⟩
    exact first_stable ht.1 hS _ hx
  · apply ((simple_spec a).1.minimal _ (hr.map hb) ?_).resolve_left
    · exact fun h0 => hm (Submodule.map_le_iff_le_comap.mp h0.le)
    · rintro _ ⟨T,ht,rfl⟩
      exact second_stable ht.1 (simple_spec a).1.stable _ hv

theorem supporter_iff (hs : Semisimple ρ H) (hS : StableOn σ H S) :
    Occurs σ S a ↔ Passes σ S a := by
  refine ⟨fun h => h.passes hs,fun h => ?_⟩
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (simple_spec a).1.nonzero
  exact occurs_of_kills hS hv hn (fun T ht hk => h T ht hk ((simple_spec a).2 hv))

theorem supporter_criterion (hs : Semisimple ρ H) (hS : StableOn σ H S) :
    Occurs σ S a ↔ ∀ T ∈ operators σ ρ H,
      (∀ x ∈ S, T.1 x = 0) → ∀ v, T.2 (a.val.val v) = 0 := by
  rw [supporter_iff hs hS]
  refine ⟨fun h T ht hk v => h T ht (fun _ hx => hk _ hx) ⟨v,rfl⟩,?_⟩
  rintro h T ht hk _ ⟨v,rfl⟩
  exact h T ht (fun _ hx => hk hx) v

end GI.Abelian.Types
