module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Loop
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Factors

@[expose] public section

/-!
# The projector of an arbitrary input row

The mixed-radix enumeration supplies a local digit at every slot,
and the loop writes their product in the ambient fourth basis.
The empty list and the one-dimensional slots require no separate
input and are included in the same formula.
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
    {C : ∀ i, (M i).Chief} [∀ i, Nontrivial (M i).V] (h : Layers Γ u x C)

include h

variable {r : ∀ i, Fin (C i).lineRows.length}
    (hr : Num Γ (fun i => (r i).val))

include hr

theorem diagonalMatrix :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => (C i).diagonalMatrix (r i)) := by
  let m := fun i => (C i).lineSlots.length
  have factors := (h.liftFin m).matrixAt (r := fun z => r z.1) (j := Sigma.snd)
    (hr.liftFin m) (Num.finIndex Γ m)
  apply Word.congr (Spectral.Table.product (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (fun i => (C i).lineSlots)
    (fun i j => (C i).localMatrix j ((C i).lineRows.get (r i) j)) h.lineLength factors)
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    ((C i).diagonalMatrix_eq (r i)).symm

theorem diagonalEntry {a b : ∀ i, Four (M i).ambientIndex}
    (ha : Spectral.At Γ (fun i => (M i).fourthRows) a)
    (hb : Spectral.At Γ (fun i => (M i).fourthRows) b) :
    Word Γ (fun i => Elimination.row (GI.FiniteAlgebra.Coordinates.fromBasis
      (C i).scalarBasis).tests ((C i).diagonalMatrix (r i) (a i) (b i))) :=
  Spectral.Table.entry (h.diagonalMatrix (r := r) hr)
    (h.data.scalarBasis C) h.fourthLength ha hb

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

