module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Native

@[expose] public section

/-!
# The ambient matrix product in the original ordered fourth basis

A line-only factor of dimension one contributes the identity. At
every other position the matrix is the spectral row at the digit
selected by the prescribed mixed-radix order.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates Decompose.Effective
open FourthPower

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

abbrev localMatrix (j : C.otherSlots) (i : Fin (C.lineCount j)) :=
  LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (C.localBlock j i)

abbrev diagonalMatrix (r : Fin C.lineRows.length) :=
  LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (C.diagonal r)

theorem localMatrix_plane (j : C.otherSlots) (ha : 2 ≤ C.nativeDim j.val)
    (i : Fin (C.lineCount j)) :
    C.localMatrix j i = (C.planeRows j ha).get (C.atPlane j ha i) := by
  rw [C.planeRows_get]
  unfold localMatrix localBlock localUnit indexedLines lineKeys numbered
  rw [dite_eq_left ha]
  rfl

private theorem only_unit {K U I : Type} [Field K] [AddCommGroup U] [Module K U]
    [Subsingleton I] (b : Basis I K U) (i : I) :
    Decompose.Units.matrix b i i = 1 := by
  classical
  apply b.ext
  intro j
  rw [Subsingleton.elim j i,Decompose.Units.on_basis,ite_eq_left rfl]
  rfl

theorem localMatrix_single (j : C.otherSlots) (ha : ¬ 2 ≤ C.nativeDim j.val)
    (i : Fin (C.lineCount j)) : C.localMatrix j i = 1 := by
  have h : C.lineCount j = 1 := by
    have hn := C.native_nonzero j.val
    rw [lineCount,show C.nativeDim j.val = 1 by omega,one_pow]
  have he : Fintype.card (C.indexedLines j).I = 1 :=
    (C.lineCount_eq j _).symm.trans h
  have := Fintype.card_le_one_iff_subsingleton.mp he.le
  have hx : C.localUnit j i = 1 := only_unit (C.indexedLines j).b (C.lineKeys j i)
  rw [localMatrix,localBlock,hx,map_one,map_one]

theorem diagonalMatrix_eq (r : Fin C.lineRows.length) :
    C.diagonalMatrix r =
      (C.lineSlots.map fun j => C.localMatrix j (C.lineRows.get r j)).prod := by
  rw [diagonalMatrix,diagonal,map_list_prod,List.map_map]
  rfl

end GI.Vector.Affine.Frame.Chief

