module

public import Isomorphism.First.Quartic.LabelStack.Refining
public import Isomorphism.First.Quartic.LabelStack.Leaves

@[expose] public section

/-!
# The finite local instruction set of the recursive label program

Constructor tags distinguish the three initial instructions. The saved
bit distinguishes high-side recursion from alternative gathering.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic
open GI.RAM.First.Quartic.LabelStack GI.RAM.First.Quartic.Restriction
open Terminal

def enter : Instructions := prepare Fresh.input Fresh.tagged
  (fun B => branch (branch (Refining.enter B) (Grouping.enter B)) (Leaf.enter B))

def finish : Instructions := prepare Return.input Return.tagged
  (fun B => branch (Gather.finish B) (Grouping.Resume.finish B))

def steps : Instructions := fun B => scanner (enter B) (finish B)

theorem effective (ht : TerminalInput.Executes) : Effective steps := by
  unfold steps
  apply Effective.scanner
  · apply effective_prepare Fresh.expose
    apply Effective.choose
    · apply Effective.choose
      · exact @Refining.effective
      · exact @Grouping.effective
    exact @Leaf.effective ht
  · apply effective_prepare Return.expose
    apply Effective.choose
    · exact @Gather.effective
    exact @Grouping.Resume.effective

theorem point_enter (t : TerminalInput) :
    enter t.D.B (envelope t.D.S.base t.L t.B t.c t.header (LabelScheme.pointWord t.p.atPoint.val))
      (.done t.output) t.log :=
  ⟨⟨t.header,0,Codec.nat.put t.p.atPoint.val,rect t.D.S.base t.L t.B t.c⟩,rfl,
    t,rfl,rfl,rfl,HEq.rfl⟩

namespace Grouping

variable (z : Grouping)

def plan := LabelScheme.groupWord (groupData z.D.S.base z.n) z.low z.high

theorem begin_step :
    Active.LabelStack.enter z.D.B (envelope z.D.S.base z.L z.B z.c z.header z.plan) z.action [] :=
  ⟨⟨z.header,1,z.data,rect z.D.S.base z.L z.B z.c⟩,rfl,z,rfl,rfl,rfl,HEq.rfl⟩

theorem high_step (w : Resume) :
    Active.LabelStack.finish w.z.D.B (pair w.z.saved w.replies) w.action [] :=
  ⟨⟨false,pair (template w.z.header w.z.high) w.z.localInput,w.replies⟩,
    rfl,w,rfl,rfl,rfl,HEq.rfl⟩

end Grouping

namespace Refining

variable (z : Refining)

def plan := LabelScheme.refineWord (refineData z.D.S.base z.e) z.child

theorem first_step {j : Jump} {l : List z.D.B.Request}
    (h : Refining.enter z.D.B z.input j l) :
    Active.LabelStack.enter z.D.B (envelope z.D.S.base z.L z.B z.c z.header z.plan) j l :=
  ⟨⟨z.header,2,z.data,rect z.D.S.base z.L z.B z.c⟩,rfl,h⟩

theorem empty_step (h : z.source = []) :
    Active.LabelStack.enter z.D.B (envelope z.D.S.base z.L z.B z.c z.header z.plan) z.immediate [] := by
  apply z.first_step
  refine ⟨z,rfl,?_⟩
  rw [tagged,h]
  exact ⟨z,rfl,rfl,rfl,HEq.rfl⟩

theorem live_step (w : Live) :
    Active.LabelStack.enter w.z.D.B (envelope w.z.D.S.base w.z.L w.z.B w.z.c w.z.header w.z.plan)
      w.action (w.z.table.requests w.z.D.B.f) := by
  apply w.z.first_step
  refine ⟨w.z,rfl,?_⟩
  rw [tagged,w.source_eq]
  exact ⟨w,rfl,rfl,rfl,HEq.rfl⟩

end Refining

theorem gather_step (z : Gather) :
    finish z.D.B (pair (refineSaved z.D.header) z.replies) z.action [] :=
  ⟨⟨true,z.D.header,z.replies⟩,rfl,z,rfl,rfl,rfl,HEq.rfl⟩

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
