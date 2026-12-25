module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Generators
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Regular

@[expose] public section

/-!
# Reading the reduced coordinate frame of the kernel probe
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

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem probeBasis : Word Γ (fun i => Codec.nat.list.list.put (x i).probeQuery.basis) :=
  Probe.basis (p := fun i => (x i).c.job.prime)
    (G := fun i => (x i).probeFrame.G) (V := fun i => ((x i).F (x i).base).V)
    (fun i => (x i).baseChild.probeAction) (fun i => ((x i).F (x i).base).coords)
    h.data.prime (Presentation.width h.baseData) (h.blockBasis (fun i => (x i).base) (Num.const _ 0))
    (fun i => (x i).probeFrame.gens) h.probeCount h.kernelActions
    (fun i => (x i).probeFrame.generated)

theorem probeOne : Word Γ (fun i => Codec.nat.list.put (x i).probeQuery.source) :=
  Probe.one (p := fun i => (x i).c.job.prime)
    (G := fun i => (x i).probeFrame.G) (V := fun i => ((x i).F (x i).base).V)
    (fun i => (x i).baseChild.probeAction) (fun i => ((x i).F (x i).base).coords)
    h.data.prime (Presentation.width h.baseData) (h.blockBasis (fun i => (x i).base) (Num.const _ 0))
    (fun i => (x i).probeFrame.gens) h.probeCount h.kernelActions
    (fun i => (x i).probeFrame.generated)

theorem probeAction (g : ∀ i, (x i).probeFrame.G)
    (hg : Scan.Table Γ (fun i => cover (x i).probeFrame (g i))) :
    Word Γ (fun i => Codec.nat.list.list.put
      (linearRows (x i).probeFrame ((x i).probeFrame.action.act (g i)))) := by
  have f := Probe.action (p := fun i => (x i).c.job.prime)
    (G := fun i => (x i).probeFrame.G) (V := fun i => ((x i).F (x i).base).V)
    (fun i => (x i).baseChild.probeAction) (fun i => ((x i).F (x i).base).coords)
    h.data.prime (Presentation.width h.baseData) (h.blockBasis (fun i => (x i).base) (Num.const _ 0))
    (fun i => (x i).probeFrame.gens) h.probeCount h.kernelActions
    (fun i => (x i).probeFrame.generated)
    g (h.kernelAction g hg)
  apply f.congr
  intro i
  simp only [GI.RAM.Quartic.Elimination.rows,linearRows,List.map_map]
  rfl

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
