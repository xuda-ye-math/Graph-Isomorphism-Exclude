module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Grid

@[expose] public section

/-!
# Visible operators attached to kernel generators
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic.Elimination Presentation

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem baseData : Jobs.Transport.Data Γ (fun i => (x i).sibling (x i).base (x i).base) :=
  h.pair (fun i => (x i).base) (Num.const _ 0) (fun i => (x i).base) (Num.const _ 0)

theorem probeCount : Num Γ (fun i => (x i).probeFrame.gens.length) :=
  Atom.Probe.count (l := fun i => (x i).probeFrame.gens)
    (f := fun i => cover (x i).probeFrame) h.probeGenerators

theorem probeGet :
    Scan.Table (Γ.bindFin fun i => (x i).probeFrame.gens.length)
      (fun z => cover (x z.1).probeFrame ((x z.1).probeFrame.gens.get z.2)) := by
  let n := fun i => (x i).probeFrame.gens.length
  exact Atom.Probe.get (Γ := Γ.bindFin n) (l := fun z => (x z.1).probeFrame.gens)
    (f := fun z => cover (x z.1).probeFrame) (h.probeGenerators.liftFin n)
    (h.data.degree.liftFin n) (i := Sigma.snd) (Num.finIndex Γ n)

theorem kernelAction (g : ∀ i, (x i).probeFrame.G)
    (hg : Scan.Table Γ (fun i => cover (x i).probeFrame (g i))) :
    Word Γ (fun i => GI.RAM.Quartic.Elimination.rows
      ((x i).F (x i).base).coords.tests (((x i).F (x i).base).coords.gens.map
        ((x i).baseChild.probeAction.act (g i)))) :=
  matrix h.baseData (fun i => (g i).val) hg

theorem kernelActions :
    Word (Γ.bindFin fun i => (x i).probeFrame.gens.length)
      (fun z => GI.RAM.Quartic.Elimination.rows
        ((x z.1).F (x z.1).base).coords.tests (((x z.1).F (x z.1).base).coords.gens.map
          ((x z.1).baseChild.probeAction.act ((x z.1).probeFrame.gens.get z.2)))) :=
  (h.liftFin (fun i => (x i).probeFrame.gens.length)).kernelAction
    (fun z => (x z.1).probeFrame.gens.get z.2) h.probeGet

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
