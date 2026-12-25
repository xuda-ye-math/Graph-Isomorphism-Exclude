module

public import GIMachine.First.Lift.Recover

@[expose] public section

/-!
# Batched paired reconstruction

The program converts every input generator once, orders a single
Schreier–Sims table with the faithful points first, and shares that
table across the entire output list.
-/

namespace GI.RAM.First.Lift

open Window GraphIso GraphIso.Cost GraphIso.Programs

def batch {var : Ty → Type} (p x n : var .nat) (ps : var Columns) (ys : var Ty.gens) :
    Code var Columns :=
  .bind (mapList ps (pack p n)) fun gs =>
  .bind (window p n) fun w =>
  .bind (Sims.frontBaseProg n w) fun b =>
  .bind (Sims.buildProg n b gs) fun st =>
  .bind (.op1 .fst st) fun t =>
  .bind (.op1 .fst w) fun is =>
  .bind (.op1 .arrayOfList is) fun a =>
  .bind (permOne n) fun e =>
  mapList ys (recover p x t is a e)

theorem batch_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {p₁ x₁ n₁ : v .nat} {p₂ x₂ n₂ : w .nat} {s₁ : v Columns} {s₂ : w Columns}
    {y₁ : v Ty.gens} {y₂ : w Ty.gens}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hy : ⟨Ty.gens,y₁,y₂⟩ ∈ Γ) :
    Prog.Wf true Γ (batch p₁ x₁ n₁ s₁ y₁) (batch p₂ x₂ n₂ s₂ y₂) := by
  refine .bind (wf_mapList hs (fun _ h _ _ hv => pack_wf (h hp) (h hn) hv)) fun _ _ =>
    .bind (window_wf (by simp [hp]) (by simp [hn])) fun _ _ =>
    .bind (Sims.wf_frontBaseProg (by simp [hn]) (List.Mem.head _)) fun _ _ =>
    .bind (Sims.wf_buildProg (by simp [hn]) (List.Mem.head _) (by simp)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (wf_permOne (by simp [hn])) fun _ _ =>
    wf_mapList (by simp [hy]) fun _ h _ _ hv => ?_
  exact recover_wf (h (by simp [hp])) (h (by simp [hx])) (h (by simp))
    (h (by simp)) (h (by simp)) (h (List.Mem.head _)) hv

def batchFee (p x m k : ℕ) :=
  Sims.buildCost (p+x) m + m*(20*(p+x)+18) + k*(fee p x+3) + 15*(p+x)+4*p+24

variable {p x : ℕ}

theorem pack_list (ps : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (mapList (a' := Column) (columns ps) (pack p (p+x))) (packed ps)
      (ps.length*(20*(p+x)+15+3)+2) := by
  rw [packed,Compact.rows,List.map_map]
  exact encoded_map (a := Column) ps column _ _ (fun g _ => pack_run g)

theorem batch_run (ps ys : List (Table p × Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)))
    (hy : ∀ y ∈ ys, y ∈ listGroup ps) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (batch p x (p+x) (columns ps) ((ys.map Prod.fst).map PermData.ofPerm))
      (columns ys) (batchFee p x ps.length ys.length) := by
  have ok : GensData.AllValid (p+x) (packed ps) := Compact.rows_valid _
  apply RunsWithin.mono
  case h =>
    unfold batch
    run_step (pack_list ps)
    run_step (window_run p x)
    run_step (Sims.RunsWithin.frontBaseProg (front p x))
    run_step (Sims.RunsWithin.buildProg (Sims.frontBase_base (valid_front p x)) ok)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Programs.RunsWithin.permOne (p+x))
    exact recover_list ps ys hi hy
  case hc =>
    simp only [Prim.cost,Prim.eval,Args.head_cons,front,List.length_range,
      packed,Compact.rows_length,List.length_map,batchFee]
    exact le_of_eq (by ring)

end GI.RAM.First.Lift
