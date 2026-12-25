module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Columns.Read
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Raw
public import GIMachine.Quartic.Affine.Change.Action

@[expose] public section

/-!
# Observing a projected vector and its stabilizer translates

The scalar correction needs the genuine action. A lift specified only
up to scalar is sufficient for the earlier projective comparison but
cannot serve as an observation here. Evaluate the original group
element before projection and use equivariance to identify the result.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open GI.FiniteAlgebra (SplitColumns)
open scoped Classical

attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} [∀ i, Nontrivial (M i).V] (h : Layers Γ u x C)
    {r : ∀ i, Fin (C i).lineRows.length} (hr : Num Γ (fun i => (r i).val))

abbrev primeTests (C : ∀ i, (M i).Chief) (r : ∀ i, Fin (C i).lineRows.length) (i : α) :=
  (Columns.restrict (C i).scalarBasis (labelSplit C r i).coords).tests

include h hr

theorem powerRow {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i))) :
    Word Γ (fun i => Elimination.row (primeTests C r i)
      (((C i).rawAction (r i)).π (v i))) := by
  have a : Columns.Vector Γ (fun i => (C i).scalarBasis) (fun i => (M i).ambientFourthBasis)
      (fun i => (M i).fourthRows) (fun i => (M i).power (v i)) := by
    intro β Δ e inc b hb
    exact (h.weaken inc).powerEntry (v := fun z => v (e z)) (hv.weaken inc) (a := b) hb
  apply (Columns.projection (labelSplit C r) (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (h.blockMatrix (r := r) hr)
    (z := fun i => (M i).power (v i)) a).congr
  intro i
  exact congrArg (fun y => Elimination.row (primeTests C r i)
    ((C i).indexedFamily.q ((C i).solverLabel (r i)) y)) ((M i).fourthExtension_power (v i))

theorem genuineRow {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i)))
    (g : ∀ i, (C i).rawStabilizer (r i))
    (hg : Scan.Table Γ (fun i => u i (g i).val)) :
    Word Γ (fun i => Elimination.row (primeTests C r i)
      (((C i).rawAction (r i)).ρ.act (g i) (((C i).rawAction (r i)).π (v i)))) := by
  let t := fun i => (g i).val
  have hi := (h.data.evaluate (fun i => (h.view i).faithful) t hg).1
  have tr := Change.on_vector h.data t v hi hv
  apply (h.powerRow (r := r) hr (v := fun i => (M i).action.act (t i) (v i)) tr).congr
  intro i
  exact congrArg (Elimination.row (primeTests C r i))
    (((C i).rawAction (r i)).equiv (g i) (v i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
