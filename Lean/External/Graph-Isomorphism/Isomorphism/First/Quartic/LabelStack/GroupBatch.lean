module

public import Isomorphism.First.Quartic.LabelStack.Certificate

@[expose] public section

/-!
# From a table of replies to a grouped high call

The occurrence order of a low batch is the product order used by
tabulation, so the high call consumes precisely its computed grid.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic
open GI.RAM.First.Quartic.LabelStack GI.RAM.First.Quartic.Restriction
open GI.Tables GI.Tables.Label

theorem table_requests (D : Domain) {I J : Type} [DecidableEq I] [DecidableEq J]
    (L : Side D.H I) (B : Side D.H J) (job : I → J → D.B.Cmd (Answer D.H)) :
    (tabulate L B job).requests D.B.f =
      (L.rows ×ˢ B.rows).flatMap (fun ij => (job ij.1 ij.2).requests D.B.f) := by
  rw [tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]

namespace Grouping

variable (z : Grouping) [DecidableEq z.I] [DecidableEq z.J]

theorem high_batch (job : z.I → z.J → z.D.B.Cmd (Answer z.D.H)) :
    Active.LabelStack.finish z.D.B
      (pair z.saved (frames (fun ij : z.I × z.J => z.D.wire ((job ij.1 ij.2).run z.D.B.f))
        ((z.L.groups z.N).rows ×ˢ (z.B.groups z.N).rows)))
      (.tail (start (envelope z.D.S.base (z.L.groups z.N) (z.B.groups z.N)
        ((tabulate (z.L.groups z.N) (z.B.groups z.N) job).run z.D.B.f) z.header z.high))) [] := by
  let g := (tabulate (z.L.groups z.N) (z.B.groups z.N) job).run z.D.B.f
  have h := high_step ⟨z,g⟩
  change Active.LabelStack.finish z.D.B
    (pair z.saved (responses z.D.S.base (z.L.groups z.N) (z.B.groups z.N) g))
    (.tail (start (template z.header z.high ++
      rect z.D.S.base (z.L.groups z.N) (z.B.groups z.N) g))) [] at h
  unfold g at h
  rw [responses_tabulate,template_append] at h
  exact h

end Grouping

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
