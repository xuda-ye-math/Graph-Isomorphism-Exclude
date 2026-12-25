module

public import GIMachine.Quartic.Affine.Operators.Generators
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data
public import GIReduce.Vector.Affine.Cuts.Select

@[expose] public section

/-!
# Operator formulas on a visible affine job

The construction uses the prime, the spanning rows and one action
table per supplied generator. The group and the underlying vector
space do not need to be enumerated.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

theorem opWidth : Num Γ (fun a => (M a).opData.tests.length) :=
  Operators.width (p := p) (G := fun a => (M a).G) (V := fun a => (M a).V)
    (fun a => (M a).action) (fun a => (M a).coords) h.width h.basis

theorem opOne : Word Γ (fun a => Elimination.row (M a).opData.tests 1) :=
  Operators.identity (p := p) (G := fun a => (M a).G) (V := fun a => (M a).V)
    (fun a => (M a).action) (fun a => (M a).coords) h.width h.basis

theorem opRows :
    Word Γ (fun a => Elimination.rows (M a).opData.tests (M a).opData.gens) := by
  let n := fun a => (M a).gens.length
  have hg := (h.liftFin n).image Sigma.snd (Num.finIndex Γ n)
  exact Operators.generators (p := p) (G := fun a => (M a).G) (V := fun a => (M a).V)
    (fun a => (M a).action) (fun a => (M a).coords) h.prime h.width h.basis
    (fun a => (M a).gens) h.count hg (fun a => (M a).generated)

theorem opDimension : Num Γ (fun a => (M a).opData.dimension) :=
  Elimination.rank (p := p) (V := fun a => (M a).action.operators)
    (fun a => (M a).opData.tests) (fun a => (M a).opData.gens) h.prime h.opWidth h.opRows

theorem opBasis :
    Word Γ (fun a => Elimination.rows (M a).opData.tests
      ((List.finRange (M a).opData.dimension).map (M a).opBasis)) :=
  Operators.basis (p := p) (V := fun a => (M a).action.operators)
    (fun a => (M a).opData) h.prime h.opWidth h.opRows

theorem opImages (T : ∀ a, (M a).action.operators)
    (ht : Word Γ (fun a => Elimination.row (M a).opData.tests (T a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((M a).coords.gens.map (T a).val)) :=
  Operators.images (p := p) (G := fun a => (M a).G) (V := fun a => (M a).V)
    (fun a => (M a).action) (fun a => (M a).coords) T h.width h.basis ht

theorem opEval (T : ∀ a, (M a).action.operators) (v : ∀ a, (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).opData.tests (T a)))
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests ((T a).val (v a))) :=
  Operators.apply_op (p := p) (G := fun a => (M a).G) (V := fun a => (M a).V)
    (fun a => (M a).action) (fun a => (M a).coords) T h.prime h.width h.basis ht v hv

theorem opMul (T S : ∀ a, (M a).action.operators)
    (ht : Word Γ (fun a => Elimination.row (M a).opData.tests (T a)))
    (hs : Word Γ (fun a => Elimination.row (M a).opData.tests (S a))) :
    Word Γ (fun a => Elimination.row (M a).opData.tests (T a * S a)) :=
  Operators.product (p := p) (G := fun a => (M a).G) (V := fun a => (M a).V)
    (fun a => (M a).action) (fun a => (M a).coords) T S h.prime h.width h.basis ht hs

end GI.RAM.First.Quartic.Inflation.Affine.Data
