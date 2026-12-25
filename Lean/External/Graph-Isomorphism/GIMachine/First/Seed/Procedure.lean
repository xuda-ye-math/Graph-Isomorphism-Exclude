module

public import GIMachine.First.Compress.Procedure
public import GIMachine.First.Orbit.Letters
public import GIMachine.First.Sweep.Seed
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Initializing the first-coordinate accumulator

The matrix is unused for the initial accumulator. The faithful column
is compressed in its original order and the initial representative is
the identity of the first degree.
-/

noncomputable section

namespace GI.RAM.First.Seed

open Window GraphIso GraphIso.Cost GraphIso.Programs

abbrev Input := Ty.prod .nat (.prod .nat Columns)

def entry (var : Ty → Type) (u : var Input) : Code var Compact.Output :=
  .bind (.op1 .fst u) fun p =>
  .bind (.op1 .snd u) fun rest =>
  .bind (.op1 .snd rest) fun ps =>
  .bind (mapList ps fun g => .op1 .fst g) fun gs =>
  .bind (Compress.scan p gs) fun rs =>
  .bind (permOne p) fun e =>
  Compact.finish p rs e

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) := by
  exact .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (wf_mapList (List.Mem.head _) (fun _ _ _ _ hg => .prim _ (.cons hg .nil))) fun _ _ =>
    .bind (Compress.scan_wf (by simp) (List.Mem.head _)) fun _ _ =>
    .bind (wf_permOne (by simp)) fun _ _ =>
    Compact.finish_wf (by simp) (by simp) (List.Mem.head _)

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x))

def request : Input.denote := (p,x,columns ps)

def result := Compact.replyData (compressGenerators (ps.map Prod.fst)) (1 : Window.Table p)

theorem project_run :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (mapList (a' := Column) (columns ps) fun g => .op1 .fst g)
      (Compact.rows (ps.map Prod.fst)) (ps.length*(1+3)+2) := by
  rw [Compact.rows,List.map_map]
  exact Orbit.map_run ps _ _ (fun _ _ => RunsWithin.prim_le rfl le_rfl)

theorem entry_run :
    RunsWithin Ctx.empty (base.proc Ty.denote) (entry Ty.denote (request ps))
      (result ps) (Compact.bill p ps.length+4*ps.length+2*p+16) := by
  apply RunsWithin.mono
  case h =>
    unfold entry
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (project_run ps)
    run_step (Compress.scan_run (ps.map Prod.fst))
    run_step ((Programs.RunsWithin.permOne p).of_eq (Orbit.one_data p))
    exact Compact.runs_finish _ _
  case hc =>
    simp only [Prim.cost,List.length_map]
    omega

end GI.RAM.First.Seed
