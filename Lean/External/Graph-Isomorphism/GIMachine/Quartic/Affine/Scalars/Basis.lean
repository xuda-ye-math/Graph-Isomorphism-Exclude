module

public import GIMachine.Quartic.Affine.Scalars.Visible
public import GIMachine.Quartic.Affine.Scalars.Space

@[expose] public section

/-!
# Computing a basis over the commutant

The input is the original affine packet. The output consists of vectors
in the same prime-field coordinates as the spanning rows of the packet.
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

theorem nativeSpace :
    ScalarSpace Γ (fun a => (C a).scalarBasis) (fun a => (M a).coords) := by
  refine ⟨h.scalarBasis C,h.width,?_⟩
  intro β Δ e inc
  exact (h.pull e inc.port inc.value).scalarEval (fun z => C (e z))

include C in
theorem nativeBasis :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      (Coordinates.fromBasis (GI.FiniteAlgebra.ExtensionRows.basis
        (M a).powerBase.K (M a).coords)).gens) :=
  (h.nativeSpace C).basis h.basis

include C in
theorem nativeRank :
    Num Γ (fun a => Module.finrank (M a).powerBase.K (M a).V) := by
  apply (Elimination.count (h.nativeBasis C)).congr
  intro a
  rw [Module.finrank_eq_card_basis (GI.FiniteAlgebra.ExtensionRows.basis
    (M a).powerBase.K (M a).coords),Fintype.card_fin,Coordinates.fromBasis]
  simp

end GI.RAM.First.Quartic.Inflation.Affine.Data
