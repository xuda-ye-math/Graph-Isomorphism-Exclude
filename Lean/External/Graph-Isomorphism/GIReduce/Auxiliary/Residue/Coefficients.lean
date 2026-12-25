module

public import GIReduce.Auxiliary.Residue.Translate
public import GIReduce.Auxiliary.Residue.Coordinates

@[expose] public section

/-!
# Bases of the two internal coefficient algebras

Take preimages of the physical kernel lists under the two inclusions.
The second inclusion is a linear map into the opposite algebra.
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open GI.Position.Batches Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {n t : ℕ} {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
    [Finite M] {C : Subalgebra F M}

namespace Record

variable (z : Record f g T C)

variable [DecidableEq F]

def current := Window.basis f.common z.rows

theorem width : z.current.1 ≤ t := explicitBasis_length _ _ _ z.rows.span

def leftRowsOf := Fiber.rows (Coordinates.fromBasis z.current.2)
  (Coordinates.fromBasis f.common) C.val.toLinearMap
  (R.kernelRows A f.vector f.coeff.2 f.source.2)

def rightRowsOf := Fiber.rows (Coordinates.fromBasis z.current.2)
  (Coordinates.fromBasis g.common) ((opLinearEquiv F).toLinearMap.comp C.val.toLinearMap)
  (R.flip.kernelRows B g.vector g.coeff.2 g.source.2)

variable [Finite (RowEnd F V)]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

theorem left_span : rowSpan F z.leftRowsOf = (z.source d).coeff.toSubmodule := by
  rw [leftRowsOf,Fiber.span,R.kernel_span]
  rfl

theorem right_span : rowSpan F z.rightRowsOf = (z.opposite d).coeff.toSubmodule := by
  rw [rightRowsOf,Fiber.span,R.flip.kernel_span]
  ext x
  let v := C.mopAlgEquivOp (op x)
  change v ∈ R.flip.kernelAt B C.op ↔ op x ∈
    (R.flip.kernelAt B C.op).map C.mopAlgEquivOp.symm.toAlgHom
  constructor
  · exact fun h => ⟨v,h,rfl⟩
  · rintro ⟨w,hw,he⟩
    have hh : w = v := C.mopAlgEquivOp.symm.injective he
    exact hh ▸ hw

def firstBasis : IndexedBasis F (z.source d).coeff :=
  explicitBasis z.current.2 _ _ (z.left_span d)

def secondBasis : IndexedBasis F (z.opposite d).coeff :=
  explicitBasis z.current.2 _ _ (z.right_span d)

theorem lengths : (z.firstBasis d).1 ≤ z.current.1 ∧ (z.secondBasis d).1 ≤ z.current.1 :=
  ⟨explicitBasis_length _ _ _ _,explicitBasis_length _ _ _ _⟩

end Record

end GI.Auxiliary.Common.Regular
