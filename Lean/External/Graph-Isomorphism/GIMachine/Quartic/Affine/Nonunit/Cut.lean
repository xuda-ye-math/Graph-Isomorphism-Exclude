module

public import GIMachine.Quartic.Affine.Nonunit.Commutant

@[expose] public section

/-!
# Computing the cut from a singular commutant element

First solve the homogeneous equations induced by the endomorphism on
the spanning family. The affine cut uses the echelon reduction of those
kernel rows in the original module coordinates.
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

theorem nullRows (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((M a).coords.nullRows (T a))) := by
  let cs := fun a => Operators.probes (M a).coords.tests (T a)
  have hc : Num Γ (fun a => (cs a).length) := h.width.congr fun _ => (List.length_map _).symm
  have hx : Word Γ (fun a => Elimination.rows (cs a) (M a).coords.gens) :=
    (h.endImages T ht).congr fun _ => (Operators.rows_probes ..).symm
  apply (Elimination.kernel_with (p := p) (V := fun a => (M a).V) cs
    (fun a => (M a).coords.tests) (fun a => (M a).coords.gens)
    h.prime hc h.width hx h.basis).congr
  intro a
  simp only [Coordinates.nullRows,cs,Operators.probes,Elimination.tests,List.map_map,
    Function.comp_def]
  rfl

theorem kernelCut (T : ∀ a, (M a).action.commutant (M a).opBasis)
    (ht : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (M a).commutantBasis).tests
      (T a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      (GI.FiniteAlgebra.echelon ((M a).coords.nullRows (T a).val) (M a).coords.tests)) :=
  Elimination.echelon (p := p) (V := fun a => (M a).V) (fun a => (M a).coords.tests)
    (fun a => (M a).coords.nullRows (T a).val) h.prime h.width
    (h.nullRows (fun a => (T a).val) (h.commutantEnd T ht))

theorem fromCommutant (T : ∀ a, (M a).action.commutant (M a).opBasis)
    (hn : ∀ a, T a ≠ 0) (hu : ∀ a, ¬IsUnit (T a))
    (ht : Word Γ (fun a => Elimination.row (Coordinates.fromBasis (M a).commutantBasis).tests
      (T a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests
      ((M a).fromCommutant (T a) (hn a) (hu a)).rows) :=
  h.kernelCut T ht

end GI.RAM.First.Quartic.Inflation.Affine.Data
