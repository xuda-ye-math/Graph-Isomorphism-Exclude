module

public import Isomorphism.LogSquared.LeafRAM.Descent
public import Isomorphism.LogSquared.CoordinateRAM.TensorAction
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Representative

@[expose] public section

/-! # Matrices on the original active slots of a simple root

Use the field basis computed by descent. A column of the output matrix is
a column of a lift, in one fixed basis for each slot. No normalization of
projective representatives is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

namespace Root

variable (x : Root)

def layers {z : α → Root} (h : Word Γ (fun i => (z i).packet)) :
    Layers Γ (M := fun i => (z i).last.child)
      (fun i => (z i).act.comp (z i).last.embed)
      (fun i => Affine.Principal.zeroJob (z i).last.child)
      (fun i => (z i).chief) := by
  have d := (data (z := z) h).child
  let v := fun i => (z i).view.child (z i).last
  exact ⟨d,v,Affine.ChiefScan.survey d v Affine.ChiefScan.refine
    (fun i => (z i).chief) (fun i => last_search (z i).simple (z i).positive)⟩

scoped instance childNontrivial : Nontrivial x.last.child.V :=
  x.last.child.dimension_pos_iff.mp x.last.positive

variable (a : x.chief.activeSlots) (g : x.chief.slotFix a)

abbrev localSize := SlotFrame.size x.chief a

def slotRow (r : Fin (x.localSize a)) :=
  fields (List.ofFn fun s => x.row (SlotFrame.entry x.chief a g r s))

def slotMatrix := fields (List.ofFn (x.slotRow a g))

variable {z : α → Root} (h : Word Γ (fun i => (z i).packet))
    (j : ∀ i, (z i).chief.activeSlots)
    (hj : Spectral.At Γ (fun i => (z i).chief.activeRows) j)
    (u : ∀ i, (z i).chief.slotFix (j i))
    (hu : Scan.Table Γ (fun i => (z i).act ((z i).last.embed (u i).val)))

include h hj hu

theorem rowRead (r : ∀ i, Fin ((z i).localSize (j i)))
    (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (z i).slotRow (j i) (u i) (r i)) := by
  let m := fun i => (z i).localSize (j i)
  let t := layers (z := z) h
  refine Fields.tabulate (n := m) (f := fun i s => (z i).row
    (SlotFrame.entry (z i).chief (j i) (u i) (r i) s)) (slotDim t j hj) ?_
  exact slotEntry (t.liftFin m) (fun v => j v.1) (hj.liftFin m)
    (fun v => u v.1) (Word.liftFin hu m) (fun v => r v.1) Sigma.snd
    (hr.liftFin m) (Num.finIndex Γ m)

theorem matrixRead :
    Word Γ (fun i => (z i).slotMatrix (j i) (u i)) := by
  let m := fun i => (z i).localSize (j i)
  refine Fields.tabulate (n := m) (f := fun i => (z i).slotRow (j i) (u i))
    (slotDim (layers (z := z) h) j hj) ?_
  exact rowRead (z := fun v : Σ i, Fin (m i) => z v.1) (h.liftFin m)
    (fun v => j v.1) (hj.liftFin m) (fun v => u v.1) (Word.liftFin hu m)
    Sigma.snd (Num.finIndex Γ m)

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
