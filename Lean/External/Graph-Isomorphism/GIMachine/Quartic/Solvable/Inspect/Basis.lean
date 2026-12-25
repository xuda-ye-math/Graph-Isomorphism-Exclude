module

public import GIMachine.Quartic.Solvable.Inspect.Frobenius
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# Frobenius inspection in a prescribed basis

Use the basis columns as a particular list of separating coordinates.
The elimination order is therefore also the order used by the nonunit
procedure.
-/

namespace GI.RAM.Quartic.Nonunit.Visible

open GI.FiniteAlgebra Formula Module Elimination

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)

include h

theorem inspection : Inspect.Visible Γ (fun i => Coordinates.fromBasis (b i)) :=
  ⟨h.prime,h.one,h.basis,h.product⟩

theorem nilRows : Word Γ (fun i => rows (Coordinates.fromBasis (b i)).tests
    (Solvable.nilRows (Coordinates.fromBasis (b i)))) :=
  h.inspection.nilRows

theorem fixedRows : Word Γ (fun i => rows (Coordinates.fromBasis (b i)).tests
    (Solvable.fixedRows (Coordinates.fromBasis (b i)))) :=
  h.inspection.fixedRows

theorem reduced : Num Γ (fun i => (Solvable.reducedTest (Coordinates.fromBasis (b i))).toNat) :=
  h.inspection.reduced

end GI.RAM.Quartic.Nonunit.Visible
