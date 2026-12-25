module

public import GIMachine.First.Orbit.Stages

@[expose] public section

/-!
# A finite program for paired orbit representatives

A singleton identity list is advanced exactly once per row. The cost
bound is uniform in both degrees and the number of input generators.
There is no oracle call and no recursion through the enclosing program.
-/

namespace GI.RAM.First

open Window GraphIso GraphIso.Cost Orbit

def orbit {var : Ty → Type} (p x i : var .nat) (ps : var Columns) : Code var Columns :=
  .bind (unitPair p x) fun one =>
  .bind (.op0 .nil) fun nil =>
  .bind (.op2 .cons one nil) fun start =>
  .bind (.op1 .range x) fun steps =>
  .foldList steps start fun rs _ => advance i ps rs

theorem orbit_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {p₁ x₁ i₁ : v .nat} {p₂ x₂ i₂ : w .nat} {s₁ : v Columns} {s₂ : w Columns}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ)
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (orbit p₁ x₁ i₁ s₁) (orbit p₂ x₂ i₂ s₂) :=
  .bind (unitPair_wf hp hx) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hx]) .nil)) fun _ _ =>
    .foldList (List.Mem.head _) (by simp) fun _ _ _ _ =>
      advance_wf (by simp [hi]) (by simp [hs]) (List.Mem.head _)

def orbitCost (p x m : ℕ) := 2*p+3*x+10 + x*(roundCost p x m + 1)

theorem orbitCost_bound (p x m : ℕ) : orbitCost p x m ≤ volume p x m ^ 5 := by
  unfold orbitCost roundCost expandCost volume
  ring_nf
  omega

variable {p x : ℕ} (i : Fin x) (ps : List (Table p × Table x))

theorem orbit_cost :
    RunsWithin Ctx.empty (base.proc Ty.denote) (orbit p x i.val (columns ps))
      (columns (reps ps i)) (orbitCost p x ps.length) := by
  have hr := rounds_run i ps (List.range x) 0
  rw [List.length_range,Nat.zero_add] at hr
  rw [reps,Sift.orbitReps,Fintype.card_fin]
  apply RunsWithin.mono
  case h =>
    unfold orbit
    run_step (unitPair_run p x)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact hr
  case hc =>
    simp only [Prim.cost,Args.head_cons,orbitCost]
    omega

theorem orbit_short :
    RunsWithin Ctx.empty (base.proc Ty.denote) (orbit p x i.val (columns ps))
      (columns (reps ps i)) (volume p x ps.length ^ 5) :=
  (orbit_cost i ps).mono (orbitCost_bound _ _ _)

theorem orbit_run :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (orbit p x i.val (columns ps))
        (columns (reps ps i)) tr ∧ tr.localCost ≤ volume p x ps.length ^ 32 := by
  obtain ⟨tr,hr,hu,_⟩ := orbit_short i ps
  rw [Trace.cost_empty] at hu
  exact ⟨tr,hr,hu.trans (Nat.pow_le_pow_right (by unfold volume; omega) (by decide))⟩

end GI.RAM.First
