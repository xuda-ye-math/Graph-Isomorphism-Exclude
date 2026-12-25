module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Split
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Columns.Observe

@[expose] public section

/-!
# Measuring a joint row

Scanning the ambient projector produces an ordered basis and a prime
field test family. The tests measure the original powers and the
genuine stabilizer action, needed for scalar recovery.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.FiniteAlgebra (SplitColumns)
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

set_option maxHeartbeats 1200000

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief}
    [∀ i, Nontrivial (M i).V]



abbrev jointSpace (C : ∀ i, (M i).Chief) (main : ∀ _ : α, GI.CFSG.Factors)
    (r : ∀ i, Fin ((C i).jointRows (main i)).length) (i : α) :=
  let z := (C i).atRow (main i) (r i)
  z.family.W z.label

abbrev jointSplit (C : ∀ i, (M i).Chief) (main : ∀ _ : α, GI.CFSG.Factors)
    (r : ∀ i, Fin ((C i).jointRows (main i)).length) (i : α) :=
  ((C i).atRow (main i) (r i)).columns

def JointColumns (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (x : ∀ i, Job (M i)) (C : ∀ i, (M i).Chief) (main : ∀ _ : α, GI.CFSG.Factors)
    (r : ∀ i, Fin ((C i).jointRows (main i)).length)
    (coords : ∀ i, GI.FiniteAlgebra.Coordinates (ZMod (p i)) (jointSpace C main r i)) : Prop :=
  Nonempty (Layers Γ u x C) ∧
    ∃ s : ∀ i, (jointSplit C main r i).Split,
      Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
        (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis (s i).columns.block) ∧
      coords = fun i => Columns.restrict (C i).scalarBasis (s i).columns.coords

namespace JointColumns

variable {main : ∀ _ : α, GI.CFSG.Factors}
    {r : ∀ i, Fin ((C i).jointRows (main i)).length}
    {coords : ∀ i, GI.FiniteAlgebra.Coordinates (ZMod (p i)) (jointSpace C main r i)}
    (w : JointColumns Γ u x C main r coords)

include w

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    JointColumns Δ (M := fun z => M (e z)) (fun z => u (e z)) (fun z => x (e z))
      (fun z => C (e z)) (fun z => main (e z)) (fun z => r (e z)) (fun z => coords (e z)) := by
  obtain ⟨⟨h⟩,s,ht,rfl⟩ := w
  exact ⟨⟨h.weaken inc⟩,fun z => s (e z),ht.weaken inc,rfl⟩

theorem chart :
    ScalarChart Γ (fun i => (C i).scalarBasis) coords
      (fun i => (jointSplit C main r i).quotientBasis) := by
  obtain ⟨⟨h⟩,s,ht,rfl⟩ := w
  exact Columns.quotient (C := fun i => (s i).columns) (h.data.scalarBasis C) h.fourthLength ht

theorem powerRow {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i))) :
    Word Γ (fun i => Elimination.row (coords i).tests
      (((C i).atRow (main i) (r i)).action.π (v i))) := by
  obtain ⟨⟨h⟩,s,ht,rfl⟩ := w
  have a : Columns.Vector Γ (fun i => (C i).scalarBasis) (fun i => (M i).ambientFourthBasis)
      (fun i => (M i).fourthRows) (fun i => (M i).power (v i)) := by
    intro β Δ e inc b hb
    exact (h.weaken inc).powerEntry (v := fun z => v (e z)) (hv.weaken inc) (a := b) hb
  apply (Columns.projection (fun i => (s i).columns) (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) ht (z := fun i => (M i).power (v i)) a).congr
  intro i
  let z := (C i).atRow (main i) (r i)
  exact congrArg (fun y => Elimination.row
    (Columns.restrict (C i).scalarBasis (s i).columns.coords).tests
    (z.family.q z.label y)) ((M i).fourthExtension_power (v i))

theorem genuineRow {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i)))
    (g : ∀ i, ((C i).atRow (main i) (r i)).group)
    (hg : Scan.Table Γ (fun i => u i (g i).val)) :
    Word Γ (fun i => Elimination.row (coords i).tests
      (((C i).atRow (main i) (r i)).action.ρ.act (g i)
        (((C i).atRow (main i) (r i)).action.π (v i)))) := by
  obtain ⟨h⟩ := w.1
  let t := fun i => (g i).val
  have hi := (h.data.evaluate (fun i => (h.view i).faithful) t hg).1
  have tr := Change.on_vector h.data t v hi hv
  apply (w.powerRow (v := fun i => (M i).action.act (t i) (v i)) tr).congr
  intro i
  exact congrArg (Elimination.row (coords i).tests)
    (((C i).atRow (main i) (r i)).action.equiv (g i) (v i)).symm

end JointColumns
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
