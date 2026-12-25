module

public import GIMachine.Quartic.Affine.Operators.End
public import GIMachine.Quartic.Affine.Operators.Frame
public import GIMachine.Quartic.Affine.Operators.Basis

@[expose] public section

/-!
# The affine endomorphism algebra in the elimination basis

The redundant rank-one generators determine the ordered basis by
elimination. This basis is the ambient representation used throughout
the commutant search.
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

theorem endDimension : Num Γ (fun a => (M a).coords.endomorphisms.dimension) :=
  Elimination.rank (p := p) (V := fun a => Module.End (ZMod (p a)) (M a).V)
    (fun a => (M a).coords.endomorphisms.tests) (fun a => (M a).coords.endomorphisms.gens)
    h.prime h.endWidth h.endRows

theorem endBasis :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((List.finRange (M a).coords.endomorphisms.dimension).map
        (M a).coords.endomorphisms.elimBasis)) :=
  Operators.basis (p := p) (V := fun a => Module.End (ZMod (p a)) (M a).V)
    (fun a => (M a).coords.endomorphisms) h.prime h.endWidth h.endRows

theorem toEndBasis (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.row
      (Coordinates.fromBasis (M a).coords.endomorphisms.elimBasis).tests (T a)) :=
  Operators.toBasis (p := p) (V := fun a => Module.End (ZMod (p a)) (M a).V)
    (n := fun a => (M a).coords.endomorphisms.dimension)
    (fun a => (M a).coords.endomorphisms) (fun a => (M a).coords.endomorphisms.elimBasis)
    h.prime h.endWidth h.endDimension h.endBasis T ht

theorem fromEndBasis (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row
      (Coordinates.fromBasis (M a).coords.endomorphisms.elimBasis).tests (T a))) :
    Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a)) :=
  Operators.fromBasis (p := p) (V := fun a => Module.End (ZMod (p a)) (M a).V)
    (n := fun a => (M a).coords.endomorphisms.dimension)
    (fun a => (M a).coords.endomorphisms) (fun a => (M a).coords.endomorphisms.elimBasis)
    h.prime h.endWidth h.endDimension h.endBasis T ht

theorem endVisible : Nonunit.Visible Γ (fun a => (M a).coords.endomorphisms.elimBasis) := by
  refine ⟨h.prime,h.endDimension,h.toEndBasis (fun _ => 1) h.endOne,?_⟩
  intro β Δ e inc T S ht hs
  have h' := h.pull (Δ := Δ) e inc.port inc.value
  exact h'.toEndBasis (fun z => T z * S z)
    (h'.endMul T S (h'.fromEndBasis T ht) (h'.fromEndBasis S hs))

end GI.RAM.First.Quartic.Inflation.Affine.Data
