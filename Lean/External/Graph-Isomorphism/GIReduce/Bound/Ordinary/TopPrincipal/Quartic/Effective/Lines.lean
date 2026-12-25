module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Operators
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Lines

@[expose] public section

/-!
# The computed projectors form a permuted line family

The normalization hypothesis is exactly the one on an isotropic
operator family. The common eigenvectors serve only to identify the
projectors that are actually returned by the matrix algorithm.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra

variable {F G R I J U : Type} [Field F] [AddCommGroup U] [Module F U]
    (T : I → End F U)

theorem coordinate_line (b : Basis J F U)
    (hb : ∀ j, Units.matrix b j j ∈ Submodule.span F (Set.range T))
    {v : U} (hv : v ≠ 0) (h : ∀ i, ∃ c : F, T i v = c • v) :
    ∃ j, ∃ c : Fˣ, v = (c : F) • b j := by
  have he (A : End F U) (hA : A ∈ Submodule.span F (Set.range T)) : ∃ c : F, A v = c • v := by
    induction hA using Submodule.span_induction with
    | mem A hA => obtain ⟨i,rfl⟩ := hA; exact h i
    | zero => exact ⟨0,(zero_smul F v).symm⟩
    | add A B _ _ hA hB =>
      obtain ⟨a,ha⟩ := hA
      obtain ⟨b,hb⟩ := hB
      exact ⟨a+b,by rw [LinearMap.add_apply,ha,hb,add_smul]⟩
    | smul c A _ hA =>
      obtain ⟨a,ha⟩ := hA
      exact ⟨c*a,by rw [LinearMap.smul_apply,ha,mul_smul]⟩
  obtain ⟨j,hj⟩ : ∃ j, b.repr v j ≠ 0 := by
    by_contra! hx
    exact hv (b.ext_elem fun i => by rw [hx,map_zero]; rfl)
  obtain ⟨d,hd⟩ := he _ (hb j)
  change b.repr v j • b j = d • v at hd
  have hd' : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact smul_ne_zero hj (b.ne_zero j) hd
  refine ⟨j,Units.mk0 _ (mul_ne_zero (inv_ne_zero hd') hj),?_⟩
  change v = (d⁻¹ * b.repr v j) • b j
  rw [mul_smul,hd,inv_smul_smul₀ hd']

variable [Fintype I] [Fintype R] [DecidableEq R] [Finite F] [DecidableEq F]
    [FiniteDimensional F U] [Group G] (ρ : ProjectiveRight F G U)
    (hi : LinearIndependent F T) (hn : Fintype.card I = finrank F U)
    (hc : ∀ i j, Commute (T i) (T j)) (hp : ∀ i, T i ^ (Nat.card F - 1) = 1)
    (ha : ∀ g i, ∃ (j : I) (c : F), ∀ v, T i (ρ.act g v) = c • ρ.act g (T j v))
    (a : Basis R F U) (M : I → Matrix R R F) (hM : ∀ i, M i = LinearMap.toMatrixAlgEquiv a (T i))
    (xs : List I) (hx : Listing xs) (rs : List R) (hr : Listing rs)
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (u : Coordinates (ZMod p) F)

omit [DecidableEq F] in
include ha hi hn hc hp hM in
theorem normalized_range :
    ∃ L : LineBasis ρ, ∃ _ : DecidableEq L.I, algebra M = (diagonal a L.b).range := by
  classical
  obtain ⟨J,b,l,hl⟩ := Isotropic.eigenbasis T hc hp
  let _ := FiniteDimensional.fintypeBasisIndex b
  have he := diagonal_eq a M T hM hi hn b l hl
  refine ⟨⟨J,b,?_⟩,Classical.typeDecidableEq J,he⟩
  intro g j
  refine coordinate_line T b (unit_span a M T hM hi hn b l hl)
    (by simpa using b.ne_zero j) ?_
  intro i
  obtain ⟨k,c,h⟩ := ha g i
  exact ⟨c * l k j,by rw [h,hl,map_smul,mul_smul]⟩

include ha in
theorem normalized :
    let q := split M xs rs hr (rows_span a M T hM hi hn hc hp hx) u (matrices_commute a M T hM hc)
    let ans := q.run RowProgram.service
    ans.Nodup ∧ (∃ L : LineBasis ρ, ∀ A, A ∈ ans ↔
      ∃ j, A = LinearMap.toMatrixAlgEquiv a (Units.matrix L.b j j)) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (finrank F U * u.gens.length) (finrank F U ^ 2 * u.tests.length) := by
  obtain ⟨L,dec,he⟩ := normalized_range T ρ hi hn hc hp ha a M hM
  obtain ⟨hnd,hans,hcost⟩ := split_spec M xs rs hr (rows_span a M T hM hi hn hc hp hx)
    u (matrices_commute a M T hM hc) a L.b he
  rw [hx.length,hr.length,hn,← finrank_eq_card_basis a] at hcost
  exact ⟨hnd,⟨L,hans⟩,hcost⟩

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
