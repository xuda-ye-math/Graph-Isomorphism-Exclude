module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Raw

@[expose] public section

/-!
# Flattening the recursive calls in the true row and column order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Task

variable (a : Task)

abbrev ids := List.finRange a.C.p.points.length

abbrev matrix := a.N.R.table a.C.p a.N.D a.N.hc a.C.covers
  a.S.e a.N.a a.N.b a.N.x a.N.y

abbrev entries := a.N.R.entry a.C.p a.N.D a.N.hc a.C.covers
  a.S.e a.N.a a.N.b a.N.x a.N.y

abbrev rowService (i : a.Index) := Grid.row (first a.service) i

abbrev cells := a.matrix.run (first a.service)

theorem entry_value (i j : a.Index) :
    a.cells i j = (a.entries i j).run (a.rowService i) :=
  Grid.read a.ids a.entries (first a.service) i j (List.mem_finRange i) (List.mem_finRange j)

abbrev subset := Family.outerSolver a.N.η a.C.p a.N.R.positionsDomain
  a.N.R.actual a.N.R.actual_top

abbrev relaxed := a.raw.run a.service

theorem actual (q : Coupling.Pair a.N.L) :
    second a.service q = a.N.intersection q :=
  (extend_eq a.C.p a.N.D a.N.hc a.C.covers a.N.x a.ordinary ⟨.inr q,trivial⟩).symm

theorem via_cells : a.relaxed = (a.subset.run a.cells).run a.N.intersection := by
  refine (link_run a.service a.matrix a.subset.run).trans ?_
  exact congrArg (a.subset.run a.cells).run (funext a.actual)

def calls (i j : a.Index) : List Task :=
  (((a.entries i j).requests (a.rowService i)).filterMap Sum.getLeft?).filterMap (a.lower i)

def rowCalls (i : a.Index) := a.ids.flatMap (a.calls i)

private theorem skip_outer :
    a.children = (a.matrix.requests (first a.service)).filterMap
      (fun q => a.project (.inl q)) := by
  have ht := link_trace a.service a.matrix a.subset.run
  refine a.schedule.trans ((congrArg (List.filterMap a.project) ht).trans ?_)
  rw [List.filterMap_append,
    List.filterMap_map,List.filterMap_map]
  have h (l : List (Coupling.Pair a.N.L)) :
      l.filterMap (a.project ∘ Sum.inr) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h,List.append_nil]
  rfl

set_option maxHeartbeats 800000 in
theorem grid_calls : a.children = a.ids.flatMap a.rowCalls := by
  have ht := Grid.trace a.ids a.entries (first a.service)
  refine a.skip_outer.trans ((congrArg (List.filterMap (fun q => a.project (.inl q))) ht).trans ?_)
  erw [List.filterMap_flatMap]
  simp only [SProd.sprod,List.product,List.flatMap_assoc,List.flatMap_map]
  apply congrArg (fun f => a.ids.flatMap f)
  funext i
  unfold rowCalls
  apply congrArg (fun f => a.ids.flatMap f)
  funext j
  erw [List.filterMap_map,calls,List.filterMap_filterMap]
  apply congrArg (fun f => ((a.entries i j).requests (a.rowService i)).filterMap f)
  funext q
  cases q <;> rfl
end Task
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

