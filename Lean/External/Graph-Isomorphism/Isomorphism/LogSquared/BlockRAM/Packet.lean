module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Probe

@[expose] public section

/-!
# Executing a complete split, including the kernel probe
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

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem probeEntry (g : ∀ i, (x i).probeFrame.G)
    (hg : Scan.Table Γ (fun i => cover (x i).probeFrame (g i))) :
    Word Γ (fun i => (rowCodec (x i).parent.n (x i).parent.w (x i).parent.v).put
      (generator (x i).probeFrame (x i).probeTask (g i))) := by
  have ht := Scan.Table.identity h.data.topDegree
  have hl := Presentation.hom h.data (fun i => (x i).A.localPart) h.data.support
    h.data.columns.locals (fun i => (g i).val.val) hg
  exact Word.append hg (Word.append ht (Word.append hl (h.probeAction g hg)))

set_option maxHeartbeats 530000 in
theorem probeEntries :
    Word Γ (fun i => (rowCodec (x i).parent.n (x i).parent.w (x i).parent.v).list.put
      ((x i).probeFrame.gens.map (generator (x i).probeFrame (x i).probeTask))) := by
  let n := fun i => (x i).probeFrame.gens.length
  have entry := (h.liftFin n).probeEntry (fun z => (x z.1).probeFrame.gens.get z.2) h.probeGet
  exact Jobs.Transport.Cursor.pack
    (c := fun i => rowCodec (x i).parent.n (x i).parent.w (x i).parent.v)
    (fun i => (x i).probeFrame.gens)
    (fun i => generator (x i).probeFrame (x i).probeTask) h.probeCount entry

theorem probe : Jobs.Transport.Data Γ (fun i => (x i).probeQuery) :=
  ⟨h.data.measure,h.data.header,h.data.points,h.probeBasis,h.probeEntries,h.probeGenerators,
    h.probeOne,h.probeOne⟩

theorem plays : Plays Γ (fun i => (x i).sample.log) (fun i => (x i).sample.answer) :=
  Ready.execute (x := x) ⟨h,h.probe.word,h.base,h.projectors,h.images,h.table⟩

end Input


end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
