module

public import GIMachine.First.Schreier.Reply
public import GIMachine.First.Orbit.Run

@[expose] public section

/-!
# A closed first-coordinate cell procedure

The program receives the two row indices, both degrees and the list
of paired generators. It computes its own orbit representatives and
returns the exact projected transporter. The trace has no calls.
-/

namespace GI.RAM.First.Schreier

open Window GraphIso GraphIso.Cost

def entry (var : Ty → Type) (a : var Input) : Code var Output :=
  .bind (.op1 .fst a) fun i =>
  .bind (.op1 .snd a) fun b =>
  .bind (.op1 .fst b) fun j =>
  .bind (.op1 .snd b) fun c =>
  .bind (.op1 .fst c) fun p =>
  .bind (.op1 .snd c) fun d =>
  .bind (.op1 .fst d) fun x =>
  .bind (.op1 .snd d) fun ps =>
  .bind (orbit p x i ps) fun rs =>
  reply p x i j ps rs

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) := by
  exact .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (orbit_wf (by simp) (by simp) (by simp) (List.Mem.head _)) fun _ _ =>
    reply_wf (by simp) (by simp) (by simp) (by simp) (by simp) (List.Mem.head _)

theorem total_price (p x m : ℕ) :
    orbitCost p x m + 100 * (volume p x m)^3 ≤ 16 * (volume p x m)^4 := by
  unfold orbitCost Orbit.roundCost Orbit.expandCost volume
  ring_nf
  omega

variable {p x : ℕ}

theorem entry_run (ps : List (Table p × Table x)) (i j : Fin x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (entry Ty.denote (input ps i j)) (answer (transport ps i j))
      (16 * (volume p x ps.length)^4) := by
  apply RunsWithin.mono
  case h =>
    unfold entry
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (orbit_cost i ps)
    exact reply_run ps i j
  case hc =>
    simp only [Prim.cost]
    apply le_trans _ (total_price _ _ _)
    have hc := reply_price_reps ps i
    omega

theorem entry_trace (ps : List (Table p × Table x)) (i j : Fin x) :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (input ps i j))
        (answer (transport ps i j)) tr ∧ tr.localCost ≤ (volume p x ps.length)^5 := by
  obtain ⟨tr,hr,hu,_⟩ := entry_run ps i j
  rw [Trace.cost_empty] at hu
  refine ⟨tr,hr,hu.trans ?_⟩
  rw [pow_succ' _ 4]
  exact Nat.mul_le_mul_right _ (by unfold volume; omega)

end GI.RAM.First.Schreier

namespace GI.RAM.First

def cellSolver : CellSolver where
  entry := Schreier.entry
  entry_wf := Schreier.entry_wf
  k := 5
  run := Schreier.entry_trace

end GI.RAM.First
