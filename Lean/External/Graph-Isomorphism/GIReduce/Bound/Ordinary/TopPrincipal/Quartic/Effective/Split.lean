module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Spectrum
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Entries
public import GIReduce.Algebra.Finite.Cost.Rows.Labels
public import GIReduce.Algebra.Finite.ScalarRestriction

@[expose] public section

/-!
# Primitive projectors from the actual commuting matrices

Use a spanning list of operators and read every matrix coefficient over
the prime field. The Frobenius and prime digit solver then outputs each
primitive projection once. Only the proof uses a diagonalizing basis.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra
open scoped IsMulCommutative

variable {F R I : Type} [Field F] [Fintype R] [DecidableEq R] (M : I → Matrix R R F)
    (xs : List I) (rs : List R) (hr : Listing rs)
    (hs : rowSpan F (xs.map (item M)) = ⊤)

def probes : Coordinates F (algebra M) where
  gens := xs.map (item M)
  tests := (rs ×ˢ rs).map fun z =>
    (Matrix.entryLinearMap F F z.1 z.2).comp (algebra M).val.toLinearMap
  spans := hs
  separates A h := by
    apply Subtype.ext
    ext i j
    exact h _ (List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨hr.full i,hr.full j⟩,rfl⟩)

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (u : Coordinates (ZMod p) F)
    (hc : (Set.range M).Pairwise Commute)

def split : RowProgram.Plan (ZMod p) (algebra M) (List (Matrix R R F)) :=
  have := Algebra.isMulCommutative_adjoin F hc
  (RowProgram.projectors (Transport.expanded u (probes M xs rs hr hs))).bind fun ys =>
    .done (ys.map Subtype.val)

variable [Finite F] [DecidableEq F] {U J : Type} [AddCommGroup U] [Module F U]
    [Fintype J] [DecidableEq J] (a : Basis R F U) (b : Basis J F U)
    (he : algebra M = (diagonal a b).range)

omit [Fintype J] in
/-- The primitive idempotents of any displayed product of copies of
the field. The eigenspaces in the ambient matrix representation can
have arbitrary positive multiplicities. -/
theorem split_product (e : (J → F) ≃ₐ[F] algebra M) :
    let q := split M xs rs hr hs u hc
    let ans := q.run RowProgram.service
    ans.Nodup ∧ (∀ A, A ∈ ans ↔ ∃ j, A = (e (Pi.single j 1)).val) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (xs.length * u.gens.length) (rs.length ^ 2 * u.tests.length) := by
  have := Algebra.isMulCommutative_adjoin F hc
  have : IsReduced (algebra M) := isReduced_of_injective e.symm e.symm.injective
  let d := Transport.expanded u (probes M xs rs hr hs)
  obtain ⟨hans,hcost⟩ := RowProgram.projectors_spec d
  dsimp only [split]
  rw [Query.run_bind,RowProgram.units_bind,hans,Query.run]
  refine ⟨(Solvable.projections_nodup d).map Subtype.val_injective,?_,?_⟩
  · intro A
    rw [List.mem_map]
    constructor
    · rintro ⟨B,hB,rfl⟩
      have hz := (Solvable.projections_exact d B).mp hB
      obtain ⟨j,hj⟩ := (Solvable.label_iff_single e.symm.toRingEquiv B).mp hz
      refine ⟨j,?_⟩
      change e.symm B = Pi.single j 1 at hj
      exact congrArg Subtype.val ((e.symm_apply_eq.mp hj))
    · rintro ⟨j,rfl⟩
      refine ⟨e (Pi.single j 1),(Solvable.projections_exact d _).mpr ?_,rfl⟩
      apply (Solvable.label_iff_single e.symm.toRingEquiv _).mpr
      exact ⟨j,e.symm_apply_apply _⟩
  · obtain ⟨hg,ht⟩ := Transport.expanded_lengths u (probes M xs rs hr hs)
    change RowProgram.units (RowProgram.projectors d) + 0 ≤ _
    rw [Nat.add_zero]
    refine hcost.trans ?_
    dsimp only [d]
    rw [hg,ht]
    simp only [probes,List.length_map,List.length_product,sq,Nat.le_refl]

include he in
theorem split_spec :
    let q := split M xs rs hr hs u hc
    let ans := q.run RowProgram.service
    ans.Nodup ∧ (∀ A, A ∈ ans ↔ ∃ j, A = LinearMap.toMatrixAlgEquiv a (Units.matrix b j j)) ∧
    RowProgram.units q ≤ RowProgram.projectionUnits p
      (xs.length * u.gens.length) (rs.length ^ 2 * u.tests.length) := by
  simpa only [coordinates_apply, single] using
    split_product M xs rs hr hs u hc (coordinates a b M he)

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
