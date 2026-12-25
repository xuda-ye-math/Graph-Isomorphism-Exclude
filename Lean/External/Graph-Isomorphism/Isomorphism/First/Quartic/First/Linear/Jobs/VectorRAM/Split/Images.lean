module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Labels

@[expose] public section

/-!
# The induced block images in the attachment packet
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem image (g : ∀ a, (x a).N.G) (hg : Scan.Table Γ (fun a => (x a).carrier (g a))) :
    Word Γ (fun a => Codec.nat.list.put ((x a).roster.map
      fun i => label (x a).attachment ((x a).moved i (g a)))) := by
  let n := fun a => (x a).roster.length
  apply Jobs.Transport.Cursor.pack (c := fun _ => Codec.nat)
    (fun a => (x a).roster) (fun a i => label (x a).attachment ((x a).moved i (g a))) h.rosterSize
  have hh := h.liftFin n
  let i := fun z : Σ a, Fin (n a) => (x z.1).roster.get z.2
  have hi := hh.name Sigma.snd (Num.finIndex Γ n)
  exact (hh.ordinal (fun z => (x z.1).moved (i z) (g z.1))
    (hh.move i (fun z => g z.1) hi (hg.liftFin n))).put

theorem images : Word Γ (fun a => Codec.nat.list.list.put (blockImages (x a).attachment)) := by
  let m := fun a => (x a).N.gens.length
  apply Jobs.Transport.Cursor.pack (c := fun _ => Codec.nat.list)
    (fun a => (x a).N.gens) (fun a g =>
      (x a).roster.map fun i => label (x a).attachment ((x a).moved i g)) h.data.count
  have hh := h.liftFin m
  have hc := Atom.Probe.get (Γ := Γ.bindFin m) (l := fun z => (x z.1).N.gens)
    (f := fun z => (x z.1).carrier) hh.data.columns.gens hh.data.degree (i := Sigma.snd)
    (Num.finIndex Γ m)
  exact hh.image (fun z => (x z.1).N.gens.get z.2) hc

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
