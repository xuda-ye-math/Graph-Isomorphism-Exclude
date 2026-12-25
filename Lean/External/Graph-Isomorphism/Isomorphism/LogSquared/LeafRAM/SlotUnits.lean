module

public import Isomorphism.LogSquared.LeafRAM.SlotSurvey
public import Isomorphism.LogSquared.CoordinateRAM.PointActionBaseTable
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Images

@[expose] public section

/-! # Embed the matrix units back into the actual leaf space

The row in position (r,s) is an endomorphism in the child coordinates. Its
restriction to the chosen factor is the matrix unit in the basis used by
the projective matrices. The extra permutation list uses the same generator
order as the child presentation, and acts on the catalog row numbers.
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
open Module GI.RAM.First.Atom

variable (x : Root)

abbrev endRow := Elimination.row x.last.child.coords.endomorphisms.tests

abbrev embedded (a : x.chief.activeSlots) (r s : Fin (x.localSize a)) :=
  SlotFrame.rep x.chief a (Physical.baseUnit x.chief a r s)

def unitRow (a : x.chief.activeSlots) (r : Fin (x.localSize a)) :=
  fields (List.ofFn fun s => x.endRow (x.embedded a r s))

def units (a : x.chief.activeSlots) := fields (List.ofFn (x.unitRow a))

def activeUnits := fields (List.ofFn fun i => x.units (x.chief.activeRows.get i))

abbrev movement := x.chief.activeRank.permCongrHom.toMonoidHom.comp x.chief.activePerm

def motions := (Codec.permutation x.chief.activeRows.length).list.put
  (x.last.child.gens.map x.movement)

variable {z : α → Root} (h : Word Γ (fun i => (z i).packet))
    (j : ∀ i, (z i).chief.activeSlots)
    (hj : Spectral.At Γ (fun i => (z i).chief.activeRows) j)

include h hj

theorem embeddedRead (r s : ∀ i, Fin ((z i).localSize (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => (z i).endRow ((z i).embedded (j i) (r i) (s i))) := by
  let d := layers (z := z) h
  let _ : ∀ i, Nontrivial ((z i).chief.movingSpace (j i)) :=
    fun i => SlotFrame.positive (z i).chief (j i)
  have t := CornerPlay.readUnit (slotRing d j hj) (slotDim d j hj) (slotSpace d j hj)
    (fun i => SlotFrame.column (z i).chief (j i)) r s hr hs
  exact slotPush d j hj (fun i => Physical.baseUnit (z i).chief (j i) (r i) (s i)) t

theorem unitRowRead (r : ∀ i, Fin ((z i).localSize (j i)))
    (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (z i).unitRow (j i) (r i)) := by
  let n := fun i => (z i).localSize (j i)
  refine Fields.tabulate (n := n)
    (f := fun i s => (z i).endRow ((z i).embedded (j i) (r i) s))
    (slotDim (layers (z := z) h) j hj) ?_
  exact embeddedRead (z := fun v : Σ i, Fin (n i) => z v.1)
    (h.liftFin n) (fun v => j v.1) (hj.liftFin n) (fun v => r v.1)
    Sigma.snd (hr.liftFin n) (Num.finIndex Γ n)

theorem unitsRead : Word Γ (fun i => (z i).units (j i)) := by
  let n := fun i => (z i).localSize (j i)
  refine Fields.tabulate (n := n) (f := fun i => (z i).unitRow (j i))
    (slotDim (layers (z := z) h) j hj) ?_
  exact unitRowRead (z := fun v : Σ i, Fin (n i) => z v.1)
    (h.liftFin n) (fun v => j v.1) (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)

omit hj in
theorem allUnits : Word Γ (fun i => (z i).activeUnits) := by
  let n := fun i => (z i).chief.activeRows.length
  refine Fields.tabulate (n := n)
    (f := fun i r => (z i).units ((z i).chief.activeRows.get r))
    (layers (z := z) h).activeLength ?_
  exact unitsRead (z := fun v : Σ i, Fin (n i) => z v.1) (h.liftFin n)
    (fun v => (z v.1).chief.activeRows.get v.2) ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩

omit hj in
theorem motionsRead : Word Γ (fun i => (z i).motions) := by
  let t := layers (z := z) h
  let f := fun i g => (z i).act ((z i).last.embed g)
  let l := fun i => (z i).last.child.gens
  let n := fun i => (l i).length
  have m := Probe.count (l := l) (f := f) t.data.perms
  have g := Probe.entries (l := l) (f := f) t.data.perms t.data.degree
  exact Probe.mapTables (l := l) (fun i g => (z i).movement g) m
    ((t.liftFin n).activeTable (fun v => (l v.1).get v.2) g)

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
