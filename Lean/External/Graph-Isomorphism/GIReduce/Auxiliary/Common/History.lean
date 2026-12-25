module

public import GIReduce.Auxiliary.Common.Preimage
public import GITheory.Auxiliary.Common.Support

@[expose] public section

/-!
# History tests in the original space

The basis of the second coefficient algebra is obtained by linear
preimage in the old second algebra. Its dimension is bounded by
the square of the original vector dimension.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable [DecidableEq F] {e t n : ℕ} (a : Basis (Fin e) F R.E) (b : Basis (Fin t) F M)
  (v : Basis (Fin n) F V) (rs : List M) {C : Subalgebra F M} (h : rowSpan F rs = C.toSubmodule)

def reverseMap : R.E →ₗ[F] M :=
  (opLinearEquiv F).symm.toLinearMap.comp R.left.toLinearMap

def pullRows := (Fiber.rows (Coordinates.fromBasis a) (Coordinates.fromBasis b)
  R.reverseMap rs).map R.E.val.toLinearMap

theorem pullRows_length : (R.pullRows a b rs).length = e := by
  rw [pullRows,List.length_map,Fiber.length]
  simp [Coordinates.fromBasis]

include h in
theorem pullRows_span : rowSpan F (R.pullRows a b rs) = (R.pull C).toSubmodule := by
  rw [pullRows,row_span_map,Fiber.span,h]
  rfl

def pullBasis : IndexedBasis F (R.pull C) :=
  explicitBasis (rowEndBasis v) _ (R.pullRows a b rs) (R.pullRows_span a b rs h)

theorem size : (R.pullBasis a b v rs h).1 ≤ n*n :=
  explicitBasis_length _ _ _ _

variable {G : Type*} [Group G] (A : Side F G V)
variable {p k m : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)
    (g : Basis (Fin m) F A.coeff) (u : Mˣ) (z : G)

def test := Side.specified d v g (R.pullBasis a b v rs h).2 R.x (R.read u.val) z

theorem test_iff [Finite (RowEnd F V)] [Finite M] (hs : R.Supports A) :
    (R.test a b v rs h A d g u z).isSome ↔ z ∈ R.history C u A := by
  let := Module.Finite.of_basis a
  rw [test,Side.specified_iff _ _ _ _ _ _ _
    (hs.cross.mono (Set.Subset.refl _) (R.pull_le C)),R.projected]

theorem test_some {p : A.coeffˣ × (R.pull C)ˣ}
    (hp : R.test a b v rs h A d g u z = some p) :
    R.Rel A (z,p.1) (R.recover C u p.2) ∧ (R.recover C u p.2*u⁻¹).val ∈ C :=
  ⟨R.recover_eq C u _ (Side.specified_some _ _ _ _ _ _ _ hp),R.recover_mem _ _ _⟩

end Regular

end GI.Auxiliary.Common
