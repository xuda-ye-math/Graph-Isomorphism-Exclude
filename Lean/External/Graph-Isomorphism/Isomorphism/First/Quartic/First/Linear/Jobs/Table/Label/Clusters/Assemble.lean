module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Input

@[expose] public section

/-!
# From a cluster pair to the point program

The live domain is split along the actual request log. Matrix
construction sees only its own calls. The recurrence consumes the
resulting matrix and gets precisely the remaining live calls.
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

def PairSolver : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Input), Given Γ z →
    ∀ a b : ∀ i, Fin (z i).p.m, Num Γ (fun i => (a i).val) → Num Γ (fun i => (b i).val) →
      Permit Γ (fun i => (z i).D) (fun i => (z i).call (a i) (b i)) →
      RunsAt Γ (fun i => (z i).D) (fun i => (z i).call (a i) (b i))

namespace Input

variable (z : Input)

theorem cells_used (q : z.D.x.Request) (h : z.D.used z.cells q) : z.D.used z.task q := by
  change q ∈ z.D.log z.task
  rw [task_log]
  exact List.mem_append_left _ h

theorem board_used (q : z.D.x.Request) (h : z.D.used z.board.task q) : z.D.used z.task q := by
  change q ∈ z.D.log z.task
  rw [task_log]
  exact List.mem_append_right _ h

theorem visible : z.D.visible z.task = z.D.visible z.cells ++ z.D.visible z.board.task := by
  change (z.D.log z.task).flatMap z.p.x.script = _
  rw [task_log,List.flatMap_append]

end Input

variable {α : Type} {Γ : Context α} {z : α → Input}

theorem Given.program (k : Given Γ z) (solve : PairSolver)
    (live : Permit Γ (fun i => (z i).D) (fun i => (z i).task)) :
    RunsAt Γ (fun i => (z i).D) (fun i => (z i).task) := by
  have pass := live.restrict (fun i => (z i).D.used (z i).cells) (fun i => (z i).cells_used)
  have collect := matrix_program (p := fun i => (z i).D) k.m (fun i => (z i).call)
    pass (fun _ inc => solve _ (k.weaken inc))
  have run : Plays Γ
      (fun i => (z i).D.visible (z i).cells ++ (z i).D.visible (z i).board.task)
      (fun i => (z i).D.out (z i).board.task) := by
    apply collect.bind (r := fun i => (z i).D.visible (z i).board.task)
    intro β e grid
    have sub := k.weaken (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩
    have view : Subsets.View (Γ.reindex e) (fun i => (z (e i)).board) :=
      ⟨sub.scope,sub.m,sub.cap,grid⟩
    exact view.program ((live.reindex e).restrict _ (fun i => (z (e i)).board_used))
  exact run.congr (fun i => (z i).visible.symm) (fun i => (z i).task_out.symm)

theorem leaf (solve : PairSolver) : Leaf.Solver := by
  intro α Γ p k port f active hj hr
  let z : α → Input := fun i => ⟨p i,f i⟩
  exact (read (z := z) k hj hr).program solve (port.restrict _ active)

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

