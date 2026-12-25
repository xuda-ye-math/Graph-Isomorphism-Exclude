module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.ImageVector
public import GIMachine.Quartic.Affine.Operators.Frame
public import GIMachine.Quartic.Affine.Operators.Basis

@[expose] public section

/-!
# Turning the algebra radical into an affine cut

Radical vectors first return to the spanning probes for the operator
algebra. The first nonzero operator determines an image vector. Acting
on that vector with the original operator generators gives the exact
ordered rows of the invariant cut.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open GI.Faithful GI.FiniteAlgebra GI.Vector.Affine GI.RAM.Quartic Formula

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)

include h

theorem radicalWitness (hr : Word Γ (fun a =>
    Elimination.rows (Coordinates.fromBasis (M a).opBasis).tests
      (GI.FiniteAlgebra.Radical.radicalRows (M a).opBasis))) :
    Word Γ (fun a => Elimination.result (M a).opData.tests
      (GI.FiniteAlgebra.Nonunit.witness (M a).opData
        (GI.FiniteAlgebra.Radical.radicalRows (M a).opBasis))) := by
  let rs := fun a => GI.FiniteAlgebra.Radical.radicalRows (M a).opBasis
  have raw := Operators.fromBasisRows (p := p) (V := fun a => (M a).action.operators)
    (fun a => (M a).opData) (fun a => (M a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis rs hr
  exact GI.RAM.Quartic.Nonunit.witness (p := p) (V := fun a => (M a).action.operators)
    (fun a => (M a).opData) rs h.opWidth raw

theorem cyclic (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      ((M a).opData.gens.map ((M a).action.evaluate (v a)))) := by
  let k := fun a => (M a).opData.gens.length
  let T := fun z : Σ a, Fin (k a) => (M z.1).opData.gens.get z.2
  have ht := Elimination.all_rows (p := p) (V := fun a => (M a).action.operators)
    h.opWidth h.opRows
  have images := (h.liftFin k).opEval T (fun z => v z.1) ht (hv.liftFin k)
  exact Elimination.map_rows (p := p) (V := fun a => (M a).V)
    (I := fun a => (M a).action.operators) (l := fun a => (M a).opData.gens)
    (fun a => (M a).action.evaluate (v a)) (Elimination.count h.opRows) images

theorem fromRadical (T : ∀ a, (M a).action.operators) (hn : ∀ a, T a ≠ 0)
    (hr : ∀ a, T a ∈ Ring.jacobson (M a).action.operators)
    (ht : Word Γ (fun a => Elimination.row (M a).opData.tests (T a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      ((M a).fromRadical (T a) (hn a) (hr a)).rows) := by
  have hx (a) : (T a).val ≠ 0 := fun he => hn a (Subtype.ext he)
  have hv := GI.RAM.Quartic.Nonunit.imageVector (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) (fun a => (T a).val) hx h.width (h.opImages T ht)
  let v := fun a => ((M a).coords.imageVector (T a).val (hx a)).val
  exact Elimination.echelon (fun a => (M a).coords.tests)
    (fun a => (M a).opData.gens.map ((M a).action.evaluate (v a))) h.prime h.width (h.cyclic v hv)

end GI.RAM.First.Quartic.Inflation.Affine.Data
