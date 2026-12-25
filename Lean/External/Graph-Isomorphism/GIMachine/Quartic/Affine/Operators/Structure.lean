module

public import GIMachine.Quartic.Affine.Operators.Frame
public import GIMachine.Quartic.Affine.Operators.Solvable
public import GIMachine.Quartic.Affine.Operators.Basis
public import GIMachine.Quartic.Affine.Operators.Constants

@[expose] public section

/-!
# The operator algebra with its multiplication table

The same elimination basis supplies the rows used to convert inputs
and the coordinates returned by the radical computation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.FiniteAlgebra GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h


theorem toBasis (x : ∀ a, (M a).action.operators)
    (hx : Word Γ (fun a => Elimination.row (M a).opData.tests (x a))) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (M a).opBasis).tests (x a)) :=
  Operators.toBasis (p := p) (V := fun a => (M a).action.operators)
    (n := fun a => (M a).opData.dimension) (fun a => (M a).opData) (fun a => (M a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis x hx

theorem fromBasis (x : ∀ a, (M a).action.operators)
    (hx : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (M a).opBasis).tests (x a))) :
    Word Γ (fun a => Elimination.row (M a).opData.tests (x a)) :=
  Operators.fromBasis (p := p) (V := fun a => (M a).action.operators)
    (n := fun a => (M a).opData.dimension) (fun a => (M a).opData) (fun a => (M a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis x hx

theorem toBasisRows (xs : ∀ a, List (M a).action.operators)
    (hx : Word Γ (fun a => Elimination.rows (M a).opData.tests (xs a))) :
    Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (M a).opBasis).tests (xs a)) :=
  Operators.toBasisRows (p := p) (V := fun a => (M a).action.operators)
    (n := fun a => (M a).opData.dimension) (fun a => (M a).opData) (fun a => (M a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis xs hx

theorem fromBasisRows (xs : ∀ a, List (M a).action.operators)
    (hx : Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (M a).opBasis).tests (xs a))) :
    Word Γ (fun a => Elimination.rows (M a).opData.tests (xs a)) :=
  Operators.fromBasisRows (p := p) (V := fun a => (M a).action.operators)
    (n := fun a => (M a).opData.dimension) (fun a => (M a).opData) (fun a => (M a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis xs hx

theorem opVisible : Nonunit.Visible Γ (fun a => (M a).opBasis) := by
  refine ⟨h.prime,h.opDimension,h.toBasis (fun _ => 1) h.opOne,?_⟩
  intro β Δ e inc T S ht hs
  have h' := h.pull (Δ := Δ) e inc.port inc.value
  exact h'.toBasis (fun z => T z * S z)
    (h'.opMul T S (h'.fromBasis T ht) (h'.fromBasis S hs))

theorem opTable : Word Γ (fun a => GI.RAM.Quartic.Affine.Radical.table (M a).opBasis) :=
  h.opVisible.table_word

end GI.RAM.First.Quartic.Inflation.Affine.Data

namespace GI.RAM.First.Quartic.Inflation.Solvable.Data

open Formula GI.FiniteAlgebra GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem toBasis (x : ∀ a, (F a).N.action.operators)
    (hx : Word Γ (fun a => Elimination.row (F a).opData.tests (x a))) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (F a).opBasis).tests (x a)) :=
  Operators.toBasis (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
    (n := fun a => (F a).opData.dimension) (fun a => (F a).opData) (fun a => (F a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis x hx

theorem fromBasis (x : ∀ a, (F a).N.action.operators)
    (hx : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (F a).opBasis).tests (x a))) :
    Word Γ (fun a => Elimination.row (F a).opData.tests (x a)) :=
  Operators.fromBasis (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
    (n := fun a => (F a).opData.dimension) (fun a => (F a).opData) (fun a => (F a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis x hx

theorem toBasisRows (xs : ∀ a, List (F a).N.action.operators)
    (hx : Word Γ (fun a => Elimination.rows (F a).opData.tests (xs a))) :
    Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (F a).opBasis).tests (xs a)) :=
  Operators.toBasisRows (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
    (n := fun a => (F a).opData.dimension) (fun a => (F a).opData) (fun a => (F a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis xs hx

theorem fromBasisRows (xs : ∀ a, List (F a).N.action.operators)
    (hx : Word Γ (fun a => Elimination.rows (Coordinates.fromBasis (F a).opBasis).tests (xs a))) :
    Word Γ (fun a => Elimination.rows (F a).opData.tests (xs a)) :=
  Operators.fromBasisRows (p := fun a => (F a).p) (V := fun a => (F a).N.action.operators)
    (n := fun a => (F a).opData.dimension) (fun a => (F a).opData) (fun a => (F a).opBasis)
    h.prime h.opWidth h.opDimension h.opBasis xs hx

theorem opVisible : Nonunit.Visible Γ (fun a => (F a).opBasis) := by
  refine ⟨h.prime,h.opDimension,h.toBasis (fun _ => 1) h.opOne,?_⟩
  intro β Δ e inc T S ht hs
  have h' := h.pull (Δ := Δ) e inc.port inc.value
  exact h'.toBasis (fun z => T z * S z)
    (h'.opMul T S (h'.fromBasis T ht) (h'.fromBasis S hs))

theorem opTable : Word Γ (fun a => GI.RAM.Quartic.Affine.Radical.table (F a).opBasis) :=
  h.opVisible.table_word

end GI.RAM.First.Quartic.Inflation.Solvable.Data
