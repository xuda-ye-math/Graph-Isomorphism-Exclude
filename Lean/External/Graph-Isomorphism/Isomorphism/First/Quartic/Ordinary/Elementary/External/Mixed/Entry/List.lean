module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.Order

@[expose] public section

/-!
# Ordered branch families and their merged answer
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

namespace Batch

variable (b : Batch) (j : b.x.I)

abbrev route (q : GeneratorCoset b.x.N.L) : Route := ⟨b,j,q⟩
abbrev trips := fun q => (b.route j q).calls
abbrev replies : List (Option (GeneratorCoset b.x.N.L)) := (b.branches j).map (fun q => (b.route j q).result)
abbrev result := (b.x.a.entries b.i j).run (b.x.a.rowService b.i)

set_option maxHeartbeats 800000 in
theorem calls : b.x.a.calls b.i j = (b.branches j).flatMap (b.trips j) := by
  unfold Local.Task.calls Local.Task.entries Presentation.entry Layout.cellProgram
  erw [assemble_requests,List.filterMap_flatMap,List.filterMap_flatMap]
  rfl

theorem combined : b.result j = GeneratorCoset.merge (b.replies j) := by
  unfold result Local.Task.entries Presentation.entry Layout.cellProgram
  erw [assemble_run]
  rfl

end Batch

def Descendant (p : Prime.Job) (a : Local.Task) :=
  ∃ x : Prime.Job, x.B = p.B ∧ x.a = a ∧ Span.Faithful x ∧ (Mail.Genuine p → Mail.Genuine x)

theorem Route.descends (z : Route) {a : Local.Task} (ha : a ∈ z.calls) :
    Descendant z.b.x a := by
  cases e : z.aim with
  | none =>
    rw [z.empty e] at ha
    cases ha
  | some r =>
    let u : Hit := ⟨z,r.1,r.2,e⟩
    change a ∈ u.z.calls at ha
    rw [u.calls] at ha
    obtain ⟨q,_,eq⟩ := List.mem_map.mp ha
    exact ⟨u.child q,rfl,eq,u.childFaithful q,u.childGenuine q⟩

theorem descendant (p : Prime.Job) {a : Local.Task} (ha : a ∈ p.a.children) :
    Descendant p a := by
  rw [p.a.grid_calls] at ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  let b : Batch := ⟨p,i⟩
  rw [b.calls j] at hj
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hj
  exact (b.route j q).descends hq

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

