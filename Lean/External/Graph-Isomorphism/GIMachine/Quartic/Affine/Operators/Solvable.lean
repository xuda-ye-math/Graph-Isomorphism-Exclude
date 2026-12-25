module

public import GIMachine.Quartic.Affine.Operators.Generators
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Read

@[expose] public section

/-!
# Operator formulas on a solvable frame

These formulas use the scalar operator construction on the current
group. In particular a newly restricted frame uses the order of the
new generating list.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula GI.RAM.Quartic

abbrev Frame.opData (F : Frame) :=
  F.N.action.opCoordinates F.N.gens F.N.coords F.N.generated

noncomputable abbrev Frame.opBasis (F : Frame) := F.opData.elimBasis

namespace Data

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem opWidth : Num Γ (fun a => (F a).opData.tests.length) :=
  Operators.width (p := fun a => (F a).p) (G := fun a => (F a).N.G) (V := fun a => (F a).N.V)
    (fun a => (F a).N.action) (fun a => (F a).N.coords) h.width h.basis

theorem opOne : Word Γ (fun a => Elimination.row (F a).opData.tests 1) :=
  Operators.identity (p := fun a => (F a).p) (G := fun a => (F a).N.G) (V := fun a => (F a).N.V)
    (fun a => (F a).N.action) (fun a => (F a).N.coords) h.width h.basis

theorem opRows :
    Word Γ (fun a => Elimination.rows (F a).opData.tests (F a).opData.gens) := by
  let n := fun a => (F a).N.gens.length
  have hg := (h.liftFin n).actionAt Sigma.snd (Num.finIndex Γ n)
  exact Operators.generators (p := fun a => (F a).p) (G := fun a => (F a).N.G) (V := fun a => (F a).N.V)
    (fun a => (F a).N.action) (fun a => (F a).N.coords) h.prime h.width h.basis
    (fun a => (F a).N.gens) h.count hg (fun a => (F a).N.generated)

theorem opDimension : Num Γ (fun a => (F a).opData.dimension) :=
  Elimination.rank (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
    (fun a => (F a).opData.tests) (fun a => (F a).opData.gens) h.prime h.opWidth h.opRows

theorem opBasis :
    Word Γ (fun a => Elimination.rows (F a).opData.tests
      ((List.finRange (F a).opData.dimension).map (F a).opBasis)) :=
  Operators.basis (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
    (fun a => (F a).opData) h.prime h.opWidth h.opRows

theorem opImages (T : ∀ a, (F a).N.action.operators)
    (ht : Word Γ (fun a => Elimination.row (F a).opData.tests (T a))) :
    Word Γ (fun a => Elimination.rows (F a).N.coords.tests ((F a).N.coords.gens.map (T a).val)) :=
  Operators.images (p := fun a => (F a).p) (G := fun a => (F a).N.G) (V := fun a => (F a).N.V)
    (fun a => (F a).N.action) (fun a => (F a).N.coords) T h.width h.basis ht

theorem opEval (T : ∀ a, (F a).N.action.operators) (v : ∀ a, (F a).N.V)
    (ht : Word Γ (fun a => Elimination.row (F a).opData.tests (T a)))
    (hv : Word Γ (fun a => Elimination.row (F a).N.coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (F a).N.coords.tests ((T a).val (v a))) :=
  Operators.apply_op (p := fun a => (F a).p) (G := fun a => (F a).N.G) (V := fun a => (F a).N.V)
    (fun a => (F a).N.action) (fun a => (F a).N.coords) T h.prime h.width h.basis ht v hv

theorem opMul (T S : ∀ a, (F a).N.action.operators)
    (ht : Word Γ (fun a => Elimination.row (F a).opData.tests (T a)))
    (hs : Word Γ (fun a => Elimination.row (F a).opData.tests (S a))) :
    Word Γ (fun a => Elimination.row (F a).opData.tests (T a * S a)) :=
  Operators.product (p := fun a => (F a).p) (G := fun a => (F a).N.G) (V := fun a => (F a).N.V)
    (fun a => (F a).N.action) (fun a => (F a).N.coords) T S h.prime h.width h.basis ht hs

end Data
end GI.RAM.First.Quartic.Inflation.Solvable
