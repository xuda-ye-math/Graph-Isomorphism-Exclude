module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.ProfileMap

@[expose] public section

/-!
# A chief section in the original coordinates

Here the matrix input consists only of nonzero ambient lifts, known
up to scalars. The auxiliary basis in the smaller vector space occurs
only in the proof. Higher multiplicities do not introduce extra rows.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame GI.ChiefStep Isotropic

variable {K G U X R : Type} [Field K] [Finite K] [Group G]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal] [Fintype (sectionGroup L H)]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}
    (A : ChiefSection.Action ρ L H f) (h : ChiefStep L H) (hf : Function.Injective f)
    {r : ℕ} [Fact r.Prime] (B : Isotropic.Chief A.τ r)
    [Fintype R] [DecidableEq R] (b : Basis R K U) (Q : sectionGroup L H → Matrix R R K)
    (hQ : ∀ i, ∃ c : Kˣ, Q i = LinearMap.toMatrixAlgEquiv b ((c : K) • f (lift A.τ i)))
    (xs : List (sectionGroup L H)) (hx : Listing xs) (ys : List R) (hy : Listing ys)
    [DecidableEq K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (fields : Coordinates (ZMod p) K)

include h hf B hQ hx hy in
theorem chief_ambient :
    ∃ (span : rowSpan K ((xs ×ˢ xs).map (item (family ys r Q))) = ⊤)
      (comm : (Set.range (family ys r Q)).Pairwise Commute),
    let q := split (family ys r Q) (xs ×ˢ xs) ((ys ×ˢ ys) ×ˢ (ys ×ˢ ys))
      hy.prod.prod span fields comm
    let ans := q.run RowProgram.service
    ans.Nodup ∧
    (∃ (W : LineBasis (projectiveFour A.σ)) (e : Fin ans.length ≃ W.I),
      ∀ i, ans.get i = LinearMap.toMatrixAlgEquiv (fourBasis b)
        (FourthPower.onFourth f (Units.matrix W.b (e i) (e i)))) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (finrank K X ^ 4 * fields.gens.length) (finrank K U ^ 8 * fields.tests.length) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  have : Nontrivial X := B.nontrivial
  choose c hc using hQ
  let a := finBasis K X
  let M := fun i => LinearMap.toMatrixAlgEquiv a (lift A.τ i)
  let rs := List.finRange (finrank K X)
  have hr : Listing rs := ⟨List.nodup_finRange _,List.mem_finRange⟩
  let D := familyEmbedding f a b hf r (lift A.τ) M Q rs ys hr hy (fun i => rfl) c hc
  obtain ⟨sp,comm,nd,⟨W,e,he⟩,cost⟩ := ordered_ambient A h B a M (fun i => rfl)
    xs hx rs hr fields (family ys r Q) D _ hy.prod.prod
  rw [hx.prod.length,hy.prod.prod.length,number B.basis,← finrank_eq_card_basis (fourBasis b),
    FourthPower.dimension,FourthPower.dimension,← pow_mul] at cost
  refine ⟨sp,comm,nd,⟨W,e,fun i => ?_⟩,cost⟩
  exact (he i).trans (actionMap_apply f a b _)

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
