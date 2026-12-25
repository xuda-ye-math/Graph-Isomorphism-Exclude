module

public import GIMachine.First.Lift.Batch

@[expose] public section

/-!
# The closed paired-output solver

The total local cost is a single degree-six construction plus linear
terms in the two list lengths. For the interpreter interface we also
provide a unit-coefficient polynomial in the combined input volume.
-/

namespace GI.RAM.First.Lift

open Window GraphIso GraphIso.Cost

def entry (var : Ty → Type) (a : var Input) : Code var Columns :=
  .bind (.op1 .fst a) fun p =>
  .bind (.op1 .snd a) fun b =>
  .bind (.op1 .fst b) fun x =>
  .bind (.op1 .snd b) fun c =>
  .bind (.op1 .fst c) fun ps =>
  .bind (.op1 .snd c) fun ys =>
  .bind (.op2 .add p x) fun n =>
  batch p x n ps ys

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) := by
  exact .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (by simp) .nil))) fun _ _ =>
    batch_wf (by simp) (by simp) (List.Mem.head _) (by simp) (by simp)

def majorant (n : ℕ) :=
  Sims.buildCost n n + n*(20*n+18) + n*(n*(12*n+22)+(16*n+11+1)+3) + 15*n+4*n+24+7

theorem envelope (p x m k : ℕ) :
    batchFee p x m k + 7 ≤ majorant (p+x+m+k) := by
  suffices ∀ n, p+x ≤ n → m ≤ n → k ≤ n → batchFee p x m k + 7 ≤ majorant n from
    this _ (by omega) (by omega) (by omega)
  intro n hn hm hk
  unfold batchFee majorant fee Sims.buildCost Sims.initCost Sims.slotCost Sims.insCost
    Sims.itemCost Sims.siftCost
  gcongr <;> omega

theorem bound (p x m k : ℕ) :
    batchFee p x m k + 7 ≤ 24*(volume p x m k)^6 ∧
    batchFee p x m k + 7 ≤ (volume p x m k)^7 := by
  have he : volume p x m k = 16+(p+x+m+k) := by unfold volume; omega
  rw [he]
  suffices ∀ n, majorant n ≤ 24*(16+n)^6 ∧ majorant n ≤ (16+n)^7 from
    ⟨(envelope p x m k).trans (this _).1,(envelope p x m k).trans (this _).2⟩
  intro n
  unfold majorant Sims.buildCost Sims.initCost Sims.slotCost Sims.insCost
    Sims.itemCost Sims.siftCost
  ring_nf
  omega

variable {p x : ℕ}

theorem entry_run (ps ys : List (Table p × Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)))
    (hy : ∀ y ∈ ys, y ∈ listGroup ps) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (entry Ty.denote (input ps ys)) (columns ys) (batchFee p x ps.length ys.length + 7) := by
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
    exact batch_run ps ys hi hy
  case hc => simp only [Prim.cost]; omega

def solver : Solver where
  entry := entry
  entry_wf := entry_wf
  k := 7
  run := by
    intro p x ps ys hi hy
    obtain ⟨tr,hr,hk,_⟩ := entry_run ps ys hi hy
    rw [Trace.cost_empty] at hk
    exact ⟨tr,hr,hk.trans (bound _ _ _ _).2⟩

end GI.RAM.First.Lift
