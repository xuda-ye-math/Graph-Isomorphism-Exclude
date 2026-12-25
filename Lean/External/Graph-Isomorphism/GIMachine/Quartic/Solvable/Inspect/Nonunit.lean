module

public import GIMachine.Quartic.Solvable.Inspect.Basis
public import GIMachine.Quartic.Solvable.Inspect.Projections

@[expose] public section

/-!
# Primitive label rows in the given nonunit basis

Use the same split order and the same field of scalar coefficients as
the coordinate procedure. The rows encode the actual primitive labels,
including the label selected at the head of a nontrivial decomposition.
-/

namespace GI.RAM.Quartic.Nonunit.Visible

open GI.FiniteAlgebra Formula Module Elimination

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Finite (A i)] [∀ i, IsReduced (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)

include h

theorem projections : Word Γ (fun i => rows (Coordinates.fromBasis (b i)).tests
    (Solvable.projections (Coordinates.fromBasis (b i)))) :=
  h.inspection.projections

theorem labels : Word Γ (fun i => rows (Coordinates.fromBasis (b i)).tests
    ((Solvable.labels (Coordinates.fromBasis (b i))).map Subtype.val)) :=
  h.inspection.labels

theorem label_count [∀ i, Fintype (Label (A i))] :
    Num Γ (fun i => Fintype.card (Label (A i))) :=
  h.inspection.cardinal

end GI.RAM.Quartic.Nonunit.Visible
