module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Leaf

@[expose] public section

/-!
# Semantic cases accepted by the instruction selector

The first two bits are the same ones read by the batch scanner.
The remaining selector discriminates point, group and refinement
entries, or high-side and alternative returns.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

variable {p : Problem}

namespace Grouping

variable (z : Grouping p)

def plan := LabelScheme.groupWord (groupData p.base z.n) z.low z.high

theorem begin_step :
    Interpreter.enter p (envelope p.base z.L z.B z.c (header p) z.plan) z.action [] :=
  ⟨⟨header p,1,z.data,rect p.base z.L z.B z.c⟩,rfl,z,rfl,rfl,rfl⟩

theorem high_step (w : Resume p) :
    Interpreter.finish p (pair w.z.saved w.replies) w.action [] :=
  ⟨⟨false,pair (template (header p) w.z.high) w.z.localInput,w.replies⟩,
    rfl,w,rfl,rfl,rfl⟩

variable [DecidableEq z.I] [DecidableEq z.J]

theorem high_batch (job : z.I → z.J → p.x.Program (Answer p.H)) :
    Interpreter.finish p
      (pair z.saved (frames (fun ij : z.I × z.J => wire p ((job ij.1 ij.2).run p.x.f))
        ((z.L.groups z.N).rows ×ˢ (z.B.groups z.N).rows)))
      (.tail (start (envelope p.base (z.L.groups z.N) (z.B.groups z.N)
        ((tabulate (z.L.groups z.N) (z.B.groups z.N) job).run p.x.f) (header p) z.high))) [] := by
  let g := (tabulate (z.L.groups z.N) (z.B.groups z.N) job).run p.x.f
  have h := high_step ⟨z,g⟩
  change Interpreter.finish p
    (pair z.saved (responses p.base (z.L.groups z.N) (z.B.groups z.N) g))
    (.tail (start (template (header p) z.high ++
      rect p.base (z.L.groups z.N) (z.B.groups z.N) g))) [] at h
  unfold g at h
  rw [responses_tabulate,template_append] at h
  exact h

end Grouping

namespace Refining

variable (z : Refining p)

def plan := LabelScheme.refineWord (refineData p.base z.e) z.child

theorem first_step {j : Jump} {l : List p.x.Request}
    (h : Refining.enter p z.input j l) :
    Interpreter.enter p (envelope p.base z.L z.B z.c (header p) z.plan) j l :=
  ⟨⟨header p,2,z.data,rect p.base z.L z.B z.c⟩,rfl,h⟩

theorem empty_step (h : z.source = []) :
    Interpreter.enter p (envelope p.base z.L z.B z.c (header p) z.plan) z.immediate [] := by
  apply z.first_step
  refine ⟨z,rfl,?_⟩
  rw [tagged,h]
  exact ⟨z,rfl,rfl,rfl⟩

theorem live_step (w : Selected p) :
    Interpreter.enter p (envelope p.base w.z.L w.z.B w.z.c (header p) w.z.plan)
      w.action (w.z.table.requests p.x.f) := by
  apply w.z.first_step
  refine ⟨w.z,rfl,?_⟩
  rw [tagged,w.source_eq]
  exact ⟨w,rfl,rfl,rfl⟩

end Refining

theorem gather_step (z : Gather p) :
    finish p (pair (refineSaved (header p)) z.replies) z.action [] :=
  ⟨⟨true,header p,z.replies⟩,rfl,z,rfl,rfl,rfl⟩

theorem table_requests (p : Problem) {I J : Type} [DecidableEq I] [DecidableEq J]
    (L : Side p.H I) (B : Side p.H J) (job : I → J → p.x.Program (Answer p.H)) :
    (tabulate L B job).requests p.x.f =
      (L.rows ×ˢ B.rows).flatMap (fun ij => (job ij.1 ij.2).requests p.x.f) := by
  rw [tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

