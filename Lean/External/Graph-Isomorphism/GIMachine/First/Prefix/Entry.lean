module

public import GIMachine.First.Prefix.Model
public import GIMachine.First.Compress.Plain

@[expose] public section

/-!
# A closed Sims procedure for a prefix stabilizer

The input contains the prefix length, the degree and the generator
list. The base is constructed in increasing order inside the procedure.
The output records every selected table entry in order.
-/

noncomputable section

namespace GI.RAM.First.Prefix

open Window GraphIso GraphIso.Cost

abbrev Input := Ty.prod .nat (.prod .nat Ty.gens)

def entry (var : Ty → Type) (u : var Input) : Code var Ty.gens :=
  .bind (.op1 .fst u) fun m =>
  .bind (.op1 .snd u) fun rest =>
  .bind (.op1 .fst rest) fun n =>
  .bind (.op1 .snd rest) fun gs =>
  .bind (.op1 .range n) fun is =>
  .bind (.op1 .arrayOfList is) fun b =>
  Sims.tableEntriesProg n b gs m

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) := by
  exact .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    Sims.wf_tableEntriesProg (by simp) (List.Mem.head _) (by simp) (by simp)

def fee (n r : ℕ) := Sims.buildCost n r + 7*(n*n) + 2*n + 10

variable {N : ℕ} (m : ℕ) (gs : List (Window.Table N))

def request : Input.denote := (m,N,Compact.rows gs)

theorem entry_run :
    RunsWithin Ctx.empty (base.proc Ty.denote) (entry Ty.denote (request m gs))
      (Compact.rows (FrameTable.Kernel.prefix m gs)) (fee N gs.length) := by
  have hb : Sims.BaseOrder N (List.range N).toArray := Sims.BaseOrder.of_perm (by simp)
  rw [FrameTable.Kernel.rows_prefix]
  apply RunsWithin.mono
  case h =>
    unfold entry
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact Sims.RunsWithin.tableEntriesProg hb (Compact.rows_valid gs) m
  case hc =>
    simp only [fee,Prim.cost,Prim.eval,Args.head_cons,request,List.length_range,Compact.rows_length]
    omega

end GI.RAM.First.Prefix
