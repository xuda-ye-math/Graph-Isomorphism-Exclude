module

public import GIReduce.Vector.Affine.SingleExponential.Scalar
public import GIReduce.Vector.Affine.Principal.Quartic.Images
public import GIReduce.Bound.Small.Faithful

@[expose] public section

/-!
# One auxiliary comparison on the original operator algebra

The scalar problem uses precisely the retained letters, generators
and adjoint action. Its answer is consumed with its actual order.
All lifts, translations, merges and final shortenings are those of
the original principal composition.
-/

noncomputable section
namespace GI.Vector.Affine.Frame.LetterCover

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful GI.Position.Batches
open scoped GI.Auxiliary.Scalar

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.LetterCover) (v w : N.V)

def scalarContext : Context (ZMod p) C.letters.Product N.action.operators (ZMod p) where
  action := C.action
  one T := C.kernel (C.lifts.pick 1) (C.lift_exact 1) T
  commutes g T c := map_smul (C.action.act g) c T

def auxiliary :
    GI.Auxiliary.Input (ZMod p) C.letters.Product (Fin C.count) N.action.operators (ZMod p) where
  letters := Positions.numbers C.count
  action := C.letters.letterAction.toPerm.comp C.letters.combine
  faithful := C.letters.faithful.comp C.letters.equiv.injective
  gens := C.input.generators
  top := C.input.generated
  D := C.scalarContext
  m := 1
  n := N.opData.dimension
  a := scalar p
  b := N.opBasis
  source := N.annRows v
  target := N.annRows w

theorem auxiliary_exact :
    (C.auxiliary v w).solutions = answers (C.imageAnswer v w) := by
  ext g
  obtain ⟨h,rfl⟩ := C.onto g
  change C.scalarContext.aligns (rowSpan (ZMod p) (N.annRows v))
    (rowSpan (ZMod p) (N.annRows w)) (C.project h) ↔ _
  rw [GI.Auxiliary.Scalar.aligns,N.annRows_spec,N.annRows_spec,(C.image_exact v w).1 h]
  exact congrArg (· = N.action.annihilator w) (C.subspace_project h (N.action.annihilator v)) |>.to_iff

def viaAuxiliary (solve : ∀ p [Fact p.Prime], GI.Auxiliary.Solver.{0,0} (ZMod p)) :
    Frame.Images where
  run C v w := (solve _ (C.auxiliary v w)).answer
  correct C v w := (solve _ (C.auxiliary v w)).sound.trans (C.auxiliary_exact v w)

end GI.Vector.Affine.Frame.LetterCover
