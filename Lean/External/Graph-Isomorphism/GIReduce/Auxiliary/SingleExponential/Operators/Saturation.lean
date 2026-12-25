module

public import GIReduce.Auxiliary.SingleExponential.Operators.Trials
public import GIReduce.Algebra.Finite.Scalar.Closure

@[expose] public section

/-!
# Computing the orbit span over an extension field

Saturate one seed over the prime field using the generator matrices
and multiplication by a basis of the scalar field. A stable space is
then closed under every scalar and every group element. Dividing the
prime rank by the scalar degree gives the native dimension.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open Module GI.FiniteAlgebra Submodule

variable {K F G A : Type} [Field K] [Field F] [Group G] [Ring A]
    [Algebra K F] [Algebra K A] [Algebra F A] [IsScalarTower K F A]
    {m n : ℕ} (a : Basis (Fin m) K F) (b : Basis (Fin n) K A)
    (ρ : G →* A ≃ₐ[F] A) (l : List G)

def operators : List (End K A) :=
  (l.map fun g => (ρ g).toLinearMap.restrictScalars K) ++
    (Coordinates.fromBasis a).gens.map fun c => LinearMap.mulLeft K (algebraMap F A c)

private theorem invariant_group [FiniteDimensional K A] (hl : listGroup l = ⊤)
    (U : Submodule K A) (hs : ∀ T ∈ operators a ρ l, U.map T ≤ U) (g : G) :
    ∀ x ∈ U, ρ g x ∈ U := by
  have hg : g ∈ listGroup l := hl.symm ▸ Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    exact fun x hx => hs _ (List.mem_append_left _ (List.mem_map.mpr ⟨g,h,rfl⟩)) ⟨x,hx,rfl⟩
  | one => simp
  | mul g t _ _ hg ht =>
    intro x hx
    rw [map_mul,AlgEquiv.mul_apply]
    exact hg _ (ht _ hx)
  | inv g _ ih =>
    let f := (ρ g).toLinearEquiv.restrictScalars K
    have h : U.map f.toLinearMap ≤ U := by
      rintro _ ⟨x,hx,rfl⟩
      exact ih x hx
    have eq := Submodule.eq_of_le_of_finrank_le h (f.finrank_map_eq U).ge
    intro x hx
    obtain ⟨y,hy,rfl⟩ := eq.ge hx
    change ρ g⁻¹ (ρ g y) ∈ U
    rwa [← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]

private theorem invariant_field (U : Submodule K A)
    (hs : ∀ T ∈ operators a ρ l, U.map T ≤ U) (c : F) (x : A) (hx : x ∈ U) :
    c • x ∈ U := by
  let f := (LinearMap.mulRight K x).comp (IsScalarTower.toAlgHom K F A).toLinearMap
  have h : span K (Set.range a) ≤ U.comap f := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : a i ∈ (Coordinates.fromBasis a).gens :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    exact hs _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩)) ⟨x,hx,rfl⟩
  rw [Basis.span_eq] at h
  rw [Algebra.smul_def]
  exact h (Submodule.mem_top (x := c))

variable [DecidableEq K] (z : A)

def orbitRows :=
  let c := Coordinates.fromBasis b
  saturate c.tests (operators a ρ l) [z] c.tests.length

theorem orbit_span (hl : listGroup l = ⊤) :
    rowSpan K (orbitRows a b ρ l z) = (orbit ρ z).restrictScalars K := by
  let _ := Module.Finite.of_basis b
  let c := Coordinates.fromBasis b
  let U := rowSpan K (orbitRows a b ρ l z)
  have hs : ∀ T ∈ operators a ρ l, U.map T ≤ U :=
    saturate_stable c.tests _ [z] c.separates
  apply le_antisymm
  · apply saturate_le _ _ _ c.separates
    · apply span_le.mpr
      simpa using self ρ z
    intro T hT
    rintro _ ⟨x,hx,rfl⟩
    rcases List.mem_append.mp hT with h | h
    · obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
      exact stable ρ z g x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact show algebraMap F A r * x ∈ orbit ρ z from
      (Algebra.smul_def r x) ▸ (orbit ρ z).smul_mem r hx
  have hz : z ∈ U := saturate_contains c.tests _ [z] c.separates _ (row_mem (by simp))
  intro x hx
  change x ∈ span F (Set.range fun g => ρ g z) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact invariant_group a ρ l hl U hs g z hz
  | zero => exact U.zero_mem
  | add _ _ _ _ hx hy => exact U.add_mem hx hy
  | smul r x _ hx => exact invariant_field a ρ l U hs r x hx

omit [DecidableEq K] in
include a in
theorem native_rank (U : Submodule F A) :
    finrank K (U.restrictScalars K) = m * finrank F U := by
  let _ := Module.Finite.of_basis a
  have h := finrank_mul_finrank K F U
  rw [Module.finrank_eq_card_basis a,Fintype.card_fin] at h
  exact h.symm

end GI.Auxiliary.SingleExponential.Operators.Escape
