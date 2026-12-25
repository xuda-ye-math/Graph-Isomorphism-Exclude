module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Scalars
public import GIMachine.Quartic.Affine.Nonunit.Commutant
public import GIMachine.Quartic.Affine.Scalars.Transport

@[expose] public section

/-!
# The actual native scalar operations

The commutant program works over the prime field. It supplies multiplication
in the coefficient field and the action of a given coefficient on a vector.
No enumeration of the extension field appears in either program.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (C : ∀ a, (M a).Chief)

include h

theorem scalarBasis : Nonunit.Visible Γ (fun a => (C a).scalarBasis) := by
  have hb : Nonunit.Visible Γ (fun a => (M a).scalarOperators) := h.commutantBasis
  exact hb.transport (fun a => (C a).scalars)

theorem scalarMatrix (T : ∀ a, (M a).powerBase.K)
    (ht : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (C a).scalarBasis).tests
      (T a))) :
    Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests
      ((C a).scalars.symm (T a)).val) := by
  apply h.commutantEnd
  exact ht.congr fun a => Nonunit.mapped_row (M a).scalarOperators (C a).scalars _

theorem scalarEval (T : ∀ a, (M a).powerBase.K) (v : ∀ a, (M a).V)
    (ht : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (C a).scalarBasis).tests
      (T a)))
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests (T a • v a)) := by
  apply (h.endEval (fun a => ((C a).scalars.symm (T a)).val) v
    (h.scalarMatrix C T ht) hv).congr
  intro a
  rw [← (C a).scalars_apply,(C a).scalars.apply_symm_apply]

end GI.RAM.First.Quartic.Inflation.Affine.Data
