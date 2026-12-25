module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Nested

@[expose] public section

/-!
# The subset branch for a long fibre

The failed capped scan proves that the full inner mask space fits
within the visible budget. The same subset program can therefore
run in the nested scope. Returning to the outer scope only changes
the representative.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

namespace Fibre

variable (x : Fibre) (h : x.long) (e : ¬ x.limited)

def board : Subsets.Board :=
  ⟨x.inner,x.q,x.restricted,x.z.p.B,x.room h e⟩

include h e

theorem subset_eq : x.task = x.aligned.subsets x.z.p.S x.D.x.r x.D.x.t x.D.hd := by
  unfold task Point.localMatch
  split
  · exact False.elim (h.not_ge ‹_›)
  split
  · exact False.elim (e ‹_›)
  rfl

theorem subset_log : x.D.log x.task = x.inner.log (x.board h e).task := by
  rw [x.subset_eq h e,Subsets.Place.log,Aligned.subsets,Query.requests,
    Query.requests_bind,Query.requests,List.append_nil]
  rfl

theorem subset_out :
    x.D.out x.task =
      x.D.wire (x.aligned.restore x.z.p.S ((x.board h e).task.run x.D.x.f)) := by
  rw [x.subset_eq h e,Subsets.Place.out,Aligned.subsets,Query.run,Query.run_bind,Query.run]
  rfl

end Fibre

variable {α : Type} {Γ : Context α} {x : α → Fibre}

theorem Enabled.subsets (k : Enabled Γ x) (h : ∀ i, (x i).long)
    (e : ∀ i, ¬ (x i).limited) (port : Permit Γ (fun i => (x i).D) (fun i => (x i).task)) :
    RunsAt Γ (fun i => (x i).D) (fun i => (x i).task) := by
  let T := fun i => (x i).board (h i) (e i)
  have view : Subsets.View Γ T := ⟨k.inner,k.arity,k.cap,k.restricted⟩
  have live : Permit Γ (fun i => (T i).D) (fun i => (T i).task) := by
    apply port.restrict
    intro i q hq
    change q ∈ (x i).D.log (x i).task
    rw [(x i).subset_log (h i) (e i)]
    exact hq
  let y := fun i => (T i).task.run (x i).D.x.f
  have run := (view.program live).finish
    (v := fun i => (x i).D.wire ((x i).aligned.restore (x i).z.p.S (y i))) (by
      intro β f w
      have sub := k.weaken (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩
      exact sub.restore (fun i => y (f i)) w)
  exact run.congr (fun i => congrArg (List.flatMap (x i).D.x.script)
    ((x i).subset_log (h i) (e i)).symm) (fun i => ((x i).subset_out (h i) (e i)).symm)

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

