module

public import GIReduce.Algebra.Finite.Solve
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Coordinates on operator spaces

The rank-one maps formed from all supplied vectors and linear probes
span the operator space, including when the coordinate system is
redundant. The same pairs give separating probes by evaluation.
-/

namespace GI.FiniteAlgebra.Coordinates

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (a : Coordinates F V)

def double : Coordinates F (V × V) where
  gens := (a.gens.map (LinearMap.inl F V V)) ++ a.gens.map (LinearMap.inr F V V)
  tests := (a.tests.map fun c => c.comp (LinearMap.fst F V V)) ++
    a.tests.map fun c => c.comp (LinearMap.snd F V V)
  spans := by
    let U := rowSpan F
      (a.gens.map (LinearMap.inl F V V) ++ a.gens.map (LinearMap.inr F V V))
    have h₁ : rowSpan F (a.gens.map (LinearMap.inl F V V)) ≤ U :=
      Submodule.span_mono (fun _ h => List.mem_append_left _ h)
    have h₂ : rowSpan F (a.gens.map (LinearMap.inr F V V)) ≤ U :=
      Submodule.span_mono (fun _ h => List.mem_append_right _ h)
    rw [rowSpan_image,a.spans] at h₁ h₂
    apply top_unique
    rintro ⟨x,y⟩ _
    have hx : (x,0) ∈ U := h₁ ⟨x,Submodule.mem_top,rfl⟩
    have hy : (0,y) ∈ U := h₂ ⟨y,Submodule.mem_top,rfl⟩
    change (x,y) ∈ U
    simpa using U.add_mem hx hy
  separates z h := Prod.ext
    (a.separates z.1 fun c hc => h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩)))
    (a.separates z.2 fun c hc => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩)))

def rankOne : List (End F V) :=
  (a.tests ×ˢ a.gens).map fun z => z.1.smulRight z.2

variable [FiniteDimensional F V]

theorem probes_span : rowSpan F a.tests = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  by_contra! hn
  exact hz (a.separates z hn)

theorem rankOne_mem (c : V →ₗ[F] F) (v : V) :
    c.smulRight v ∈ rowSpan F a.rankOne := by
  let U := rowSpan F a.rankOne
  let r : (V →ₗ[F] F) →ₗ[F] V →ₗ[F] End F V := LinearMap.smulRightₗ
  have h₁ (d : V →ₗ[F] F) (hd : d ∈ a.tests) : rowSpan F a.gens ≤ U.comap (r d) := by
    apply Submodule.span_le.mpr
    exact fun y hy => row_mem (List.mem_map.mpr ⟨(d,y),List.mem_product.mpr ⟨hd,hy⟩,rfl⟩)
  have h₂ : rowSpan F a.tests ≤ U.comap (r.flip v) := by
    apply Submodule.span_le.mpr
    intro d hd
    have he := h₁ d hd
    rw [a.spans] at he
    exact he (Submodule.mem_top (x := v))
  rw [a.probes_span] at h₂
  exact h₂ (Submodule.mem_top (x := c))

theorem rankOne_span : rowSpan F a.rankOne = ⊤ := by
  let b := Module.finBasis F V
  apply top_unique
  intro T _
  have he : T = ∑ i, (b.coord i).smulRight (T (b i)) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    simpa only [map_sum,map_smul,LinearMap.smulRight_apply,Basis.coord_apply] using (congrArg T (b.sum_repr v)).symm
  rw [he]
  exact Submodule.sum_mem _ fun i _ => a.rankOne_mem _ _

def endomorphisms : Coordinates F (End F V) where
  gens := a.rankOne
  tests := (a.gens ×ˢ a.tests).map fun z => z.2.comp (LinearMap.applyₗ z.1)
  spans := a.rankOne_span
  separates T h := LinearMap.ext (a.zero_of_gens T fun v hv =>
    a.separates _ fun c hc => h _ (List.mem_map.mpr
      ⟨(v,c),List.mem_product.mpr ⟨hv,hc⟩,rfl⟩))

theorem end_lengths :
    a.endomorphisms.gens.length = a.tests.length * a.gens.length ∧
    a.endomorphisms.tests.length = a.gens.length * a.tests.length := by
  simp [endomorphisms,rankOne,List.length_product]

end GI.FiniteAlgebra.Coordinates
