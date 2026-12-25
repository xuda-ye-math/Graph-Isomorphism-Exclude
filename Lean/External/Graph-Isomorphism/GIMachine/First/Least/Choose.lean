module

public import GIMachine.First.Least.Closure

@[expose] public section

/-!
# First minimum of the unequal seeds

The live candidate stores the actual closure. The update compares its
length with the new length strictly, so a tie keeps the earlier seed.
The loop agrees with the precise fold defining List.argmin.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost

variable {var : Ty → Type}

def improve (old : var (.option Relation)) (r : var Relation) : Code var (.option Relation) :=
  .caseOption old (.op1 .some r) fun t =>
    .bind (.op1 .length r) fun a =>
    .bind (.op1 .length t) fun b =>
    .bind (.op2 .natLt a b) fun smaller =>
    .ite smaller (.op1 .some r) (.ret old)

def compete (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens)
    (old : var (.option Relation)) (p : var Pair) : Code var (.option Relation) :=
  .bind (closure sq ns gs p) (improve old)

def choose (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens) : Code var Relation :=
  .bind (select sq unequal) fun seeds =>
  .bind (.op0 .none) fun start =>
  .bind (.foldList seeds start (compete sq ns gs)) fun best =>
  .caseOption best (.op0 .nil) (fun r => .ret r)

variable {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ : v Ty.gens} {s₂ : w Ty.gens} {l₁ : v Relation} {l₂ : w Relation}
    {n₁ : v (.list .nat)} {n₂ : w (.list .nat)}

theorem improve_wf {z₁ : v (.option Relation)} {z₂ : w (.option Relation)}
    (hz : ⟨.option Relation,z₁,z₂⟩ ∈ Γ) (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) :
    Prog.Wf true Γ (improve z₁ l₁) (improve z₂ l₂) := by
  unfold improve
  prog_wf

theorem choose_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (choose l₁ n₁ s₁) (choose l₂ n₂ s₂) := by
  refine .bind (select_wf hl (fun _ _ _ _ h => unequal_wf h)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.foldList (by simp) (List.Mem.head _) fun _ _ _ _ =>
      .bind (closure_wf (by simp [hl]) (by simp [hn]) (by simp [hs]) (by simp)) fun _ _ =>
        improve_wf (by simp) (List.Mem.head _)) fun _ _ => ?_
  prog_wf

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)

def candidate (z : Option (Fin n × Fin n)) : (Ty.option Relation).denote :=
  z.map (fun p => present (Tables.Least.close ρ gs p))

def replace := List.argAux (fun p q => Tables.Least.weight ρ gs p < Tables.Least.weight ρ gs q)

theorem improve_run (z : Option (Fin n × Fin n)) (p : Fin n × Fin n) :
    Check (improve (candidate ρ gs z) (present (Tables.Least.close ρ gs p)))
      (candidate ρ gs (replace ρ gs z p)) (2*(n*n)+6) := by
  cases z with
  | none =>
    refine (RunsWithin.caseOption_none (k := 1) (RunsWithin.prim_le rfl le_rfl)).mono ?_
    omega
  | some q =>
    let r := present (Tables.Least.close ρ gs p)
    let t := present (Tables.Least.close ρ gs q)
    have hr : r.length ≤ n*n := present_bound _
    have ht : t.length ≤ n*n := present_bound _
    have he : (r.length < t.length) ↔ Tables.Least.weight ρ gs p < Tables.Least.weight ρ gs q := by
      exact (congrArg₂ (fun a b : ℕ => a < b) (present_length _) (present_length _)).to_iff
    change Check (improve (some t) r)
      (candidate ρ gs (if Tables.Least.weight ρ gs p < Tables.Least.weight ρ gs q
        then some p else some q)) _
    refine (RunsWithin.caseOption_some (k := 2*(n*n)+5) ?_).mono (by omega)
    apply RunsWithin.mono
    case h =>
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      change Check (.ite (decide (r.length < t.length)) (.op1 .some r) (.ret (some t))) _ _
      by_cases h : r.length < t.length
      · rw [decide_eq_true h,ite_eq_left (he.mp h)]
        exact RunsWithin.ite_true (k := 1) (RunsWithin.prim_le rfl le_rfl)
      · rw [decide_eq_false h,ite_eq_right (mt he.mpr h)]
        exact (RunsWithin.ite_false (RunsWithin.ret _)).mono (by decide)
    case hc =>
      simp only [Prim.cost,Args.head_cons]
      omega

def contestCost (n m : ℕ) := closeCost n m+(2*(n*n)+6)

theorem compete_run (z : Option (Fin n × Fin n)) (p : Fin n × Fin n) :
    Check (compete ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ))
      (candidate ρ gs z) (pair p)) (candidate ρ gs (replace ρ gs z p)) (contestCost n gs.length) :=
  RunsWithin.bind (closure_run ρ gs p) (improve_run ρ gs z p)

def chooseCost (n m : ℕ) := n*n*8+4+n*n*(contestCost n m+1)

def selected (hn : 2 ≤ n) := Tables.Least.close ρ gs (Tables.Least.seed ρ gs hn)

theorem choose_run (hn : 2 ≤ n) :
    Check (choose ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)))
      (present (selected ρ gs hn)) (chooseCost n gs.length) := by
  have hr := forward (a := Pair) (b := .option Relation)
    (Tables.Least.seeds n) none pair (candidate ρ gs)
    (compete ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)))
    (replace ρ gs) (fun z p _ => compete_run ρ gs z p)
  have he : (Tables.Least.seeds n).foldl (replace ρ gs) none = some (Tables.Least.seed ρ gs hn) :=
    (Option.some_get (Tables.Least.found ρ gs hn)).symm
  rw [he] at hr
  apply RunsWithin.mono
  case h =>
    unfold choose
    run_step (seeds_run n)
    run_step (RunsWithin.prim _ _)
    run_step hr
    exact RunsWithin.caseOption_some (k := 0) (RunsWithin.ret _)
  case hc =>
    have h := Nat.mul_le_mul_right (contestCost n gs.length+1) (Tables.Least.seeds_length (n := n))
    rw [pow_two] at h
    simp only [Prim.cost,chooseCost]
    omega

end GI.RAM.First.Least
