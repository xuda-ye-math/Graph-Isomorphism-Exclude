module

public import GIMachine.Quartic.Affine.Nonunit.End
public import GIMachine.Quartic.Affine.Nonunit.Central

@[expose] public section

/-!
# The exact commutant basis of an affine module

The operator probes and the full endomorphism probes yield the same
measurements after forgetting the membership witness. Convert them to
the elimination basis before imposing the commutator equations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h

theorem opBasisEnd :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((List.finRange (M a).opData.dimension).map fun i => ((M a).opBasis i).val)) := by
  apply h.opBasis.congr
  intro a
  simp only [Elimination.rows,Elimination.values,GI.Vector.Affine.Frame.opData,
    GI.FiniteAlgebra.LinearRight.opCoordinates,GI.FiniteAlgebra.LinearRight.opTests,
    Coordinates.endomorphisms,List.map_map,Function.comp_def]
  rfl

theorem commutantInputs :
    Word Γ (fun a => Elimination.rows
      (Coordinates.fromBasis (M a).coords.endomorphisms.elimBasis).tests
      ((List.finRange (M a).opData.dimension).map fun i => ((M a).opBasis i).val)) :=
  Operators.toBasisRows (p := p) (V := fun a => Module.End (ZMod (p a)) (M a).V)
    (n := fun a => (M a).coords.endomorphisms.dimension)
    (fun a => (M a).coords.endomorphisms) (fun a => (M a).coords.endomorphisms.elimBasis)
    h.prime h.endWidth h.endDimension h.endBasis _ h.opBasisEnd

theorem commutantBasis : Nonunit.Visible Γ (fun a => (M a).commutantBasis) :=
  h.endVisible.centralBasis (t := fun a => (M a).opData.dimension)
    (fun a i => ((M a).opBasis i).val) h.commutantInputs

theorem commutantImages :
    Word Γ (fun a => Elimination.rows
      (Coordinates.fromBasis (M a).coords.endomorphisms.elimBasis).tests
      ((Coordinates.fromBasis (M a).commutantBasis).gens.map
        ((M a).action.commutant (M a).opBasis).val)) := by
  have hc := h.endVisible.centralRows (t := fun a => (M a).opData.dimension)
    (fun a i => ((M a).opBasis i).val) h.commutantInputs
  exact hc.congr fun a => congrArg
    (Elimination.rows (Coordinates.fromBasis (M a).coords.endomorphisms.elimBasis).tests)
    (Nonunit.central_images (M a).coords.endomorphisms.elimBasis
      (fun i => ((M a).opBasis i).val)).symm

theorem commutantEnd (T : ∀ a, (M a).action.commutant (M a).opBasis)
    (ht : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (M a).commutantBasis).tests
      (T a))) :
    Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a).val) := by
  apply h.fromEndBasis
  exact Nonunit.push (p := p) (V := fun a => (M a).action.commutant (M a).opBasis)
    (W := fun a => Module.End (ZMod (p a)) (M a).V)
    (fun a => ((M a).action.commutant (M a).opBasis).val.toLinearMap)
    (fun a => Coordinates.fromBasis (M a).coords.endomorphisms.elimBasis)
    (fun a => (M a).commutantBasis) h.prime h.endVisible.width h.commutantBasis.size
    h.commutantImages T ht

end GI.RAM.First.Quartic.Inflation.Affine.Data
