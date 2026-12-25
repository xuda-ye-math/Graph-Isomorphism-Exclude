module

public import GITheory.Auxiliary.Common.Opposite
public import GIReduce.Auxiliary.Projection.Answer

@[expose] public section

/-!
# Computing the two maps and the common basis

Solve linear equations in D for evaluation at the source. This gives
the inverse of the regular representation on the cyclic space and
the opposite algebra map. The common algebra has dimension at most
the original vector dimension.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Data

variable (C : Data F V)

variable [DecidableEq F] {m n : ℕ} (a : Basis (Fin m) F C.D) (b : Basis (Fin n) F V)

def solve (z : V) : C.D :=
  (Coordinates.solve (Coordinates.fromBasis a) (Coordinates.fromBasis b)
    (Projection.evaluate C.D C.x) z).getD 0

theorem solve_correct (z : V) (hz : z ∈ C.U) :
    (C.solve a b z).val.unop C.x = z :=
  Coordinates.solve_getD _ _ _ _ hz

def sectionOf : C.Section where
  lift e := C.solve a b (e.val.unop C.x)
  agrees e := C.solve_correct a b _ (C.equal.ge (Projection.mem.mpr ⟨_,e.property,rfl⟩))

def encode (z : C.U) := C.right (C.solve a b z.val)

theorem decode (z : C.U) : C.read (C.encode a b z) = z.val :=
  C.solve_correct a b _ z.property

def coordinates : C.M ≃ₗ[F] C.U where
  toFun z := ⟨C.read z,C.read_range.le ⟨z,rfl⟩⟩
  invFun := C.encode a b
  left_inv _ := C.faithful (C.decode a b _)
  right_inv _ := Subtype.ext (C.decode a b _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def basis : IndexedBasis F C.M :=
  let u := explicitBasis b C.U (cyclicRows a C.x) (Side.rows_space a C.x)
  ⟨u.1,u.2.map (C.coordinates a b).symm⟩

theorem dimension : (C.basis a b).1 ≤ n := explicitBasis_length b C.U _ (Side.rows_space a C.x)

theorem product (p q : C.U) :
    C.read (C.encode a b p * C.encode a b q) =
      (C.solve a b q.val).val.unop p.val := by
  rw [show C.encode a b q = C.right (C.solve a b q.val) from rfl,
    C.right_mul,C.decode]

end Data

end GI.Auxiliary.Common
