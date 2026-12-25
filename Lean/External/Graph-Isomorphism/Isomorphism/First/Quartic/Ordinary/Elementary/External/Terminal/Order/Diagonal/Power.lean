module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Power
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Run
public import GIMachine.Quartic.Affine.Spectral.Moves

@[expose] public section

/-!
# Reading a pure fourth power and the action on the ambient basis

A pure coordinate uses four field entries in the original vector.
The action on the fourth power is a pair of Kronecker products
followed by a final Kronecker product, in the same index order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)

include h

open GI.FiniteAlgebra Spectral

private theorem nativeEntry {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i)))
    {a : ∀ i, (M i).ambientIndex} (ha : Spectral.At Γ (fun i => (M i).ambientRows) a) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (C i).scalarBasis).tests
      ((M i).ambientBasis.repr (v i) (a i))) :=
  (h.data.nativeChart C).coefficient hv (r := a) (At.fin ha)

theorem powerEntry {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i)))
    {a : ∀ i, Four (M i).ambientIndex} (ha : Spectral.At Γ (fun i => (M i).fourthRows) a) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (C i).scalarBasis).tests
      ((M i).ambientFourthBasis.repr ((M i).power (v i)) (a i))) := by
  have n := h.data.ambientLength C
  have b := h.data.scalarBasis C
  have parts := ha.parts (productLength n n)
  obtain ⟨h₁,h₂⟩ := parts.1.parts n
  obtain ⟨h₃,h₄⟩ := parts.2.parts n
  let val := fun i => (M i).ambientBasis.repr (v i)
  have l := b.mul (fun i => val i (a i).1.1) (fun i => val i (a i).1.2)
    (h.nativeEntry hv h₁) (h.nativeEntry hv h₂)
  have r := b.mul (fun i => val i (a i).2.1) (fun i => val i (a i).2.2)
    (h.nativeEntry hv h₃) (h.nativeEntry hv h₄)
  apply (b.mul (fun i => val i (a i).1.1 * val i (a i).1.2)
    (fun i => val i (a i).2.1 * val i (a i).2.2) l r).congr
  intro i
  exact congrArg (Elimination.row (Coordinates.fromBasis (C i).scalarBasis).tests)
    ((M i).power_repr (v i) (a i)).symm

theorem fourthActionMatrix (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => (M i).fourthActionMatrix (g i)) := by
  have b := h.data.scalarBasis C
  have n := h.data.ambientLength C
  have t := h.data.ambientAction h.view C g hg
  have d := Spectral.Table.tensor b n n t t
  apply Word.congr (Spectral.Table.tensor b (productLength n n) (productLength n n) d d)
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    ((M i).fourthActionMatrix_eq (g i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

