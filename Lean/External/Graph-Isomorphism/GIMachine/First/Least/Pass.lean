module

public import GIMachine.First.Least.Witness

@[expose] public section

/-!
# A simultaneous invariant-equivalence pass

Every read in the filter body uses the old relation. Each successful
ordered pair is emitted once, independently of the number of witnesses.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def combine (a b c d e : var .bool) : Code var .bool :=
  .bind (.op2 .or d e) fun de =>
  .bind (.op2 .or c de) fun cde =>
  .bind (.op2 .or b cde) fun bcde =>
  .op2 .or a bcde

def accept (ns : var (.list .nat)) (gs : var Ty.gens) (r : var Relation) (p : var Pair) :
    Code var .bool :=
  .bind (.op1 .fst p) fun i =>
  .bind (.op1 .snd p) fun j =>
  .bind (member r i j) fun a =>
  .bind (.op2 .natEq i j) fun b =>
  .bind (member r j i) fun c =>
  .bind (anyList ns (path r i j)) fun d =>
  .bind (anyList gs (image r i j)) fun e =>
  combine a b c d e

def pass (sq : var Relation) (ns : var (.list .nat)) (gs : var Ty.gens) (r : var Relation) :
    Code var Relation :=
  select sq (accept ns gs r)

variable {v w : Ty → Type} {Γ : WfCtx v w} {s₁ : v Ty.gens} {s₂ : w Ty.gens}
    {r₁ l₁ : v Relation} {r₂ l₂ : w Relation} {p₁ : v Pair} {p₂ : w Pair}
    {n₁ : v (.list .nat)} {n₂ : w (.list .nat)}

theorem accept_wf (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ) (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ)
    (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) (hp : ⟨Pair,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (accept n₁ s₁ r₁ p₁) (accept n₂ s₂ r₂ p₂) := by
  refine .bind (.prim _ (.cons hp .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hp]) .nil)) fun _ _ =>
    .bind (member_wf (by simp [hr]) (by simp) (by simp)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (by simp) .nil))) fun _ _ =>
    .bind (member_wf (by simp [hr]) (by simp) (by simp)) fun _ _ =>
    .bind (wf_anyList (by simp [hn]) (fun _ he _ _ hz =>
      path_wf (he (by simp [hr])) (he (by simp)) (he (by simp)) hz)) fun _ _ =>
    .bind (wf_anyList (by simp [hs]) (fun _ he _ _ hg =>
      image_wf (he (by simp [hr])) (he (by simp)) (he (by simp)) hg)) fun _ _ => ?_
  unfold combine
  prog_wf

theorem pass_wf (hl : ⟨Relation,l₁,l₂⟩ ∈ Γ) (hn : ⟨.list .nat,n₁,n₂⟩ ∈ Γ)
    (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (pass l₁ n₁ s₁ r₁) (pass l₂ n₂ s₂ r₂) :=
  select_wf hl (fun _ he _ _ hp => accept_wf (he hn) (he hs) (he hr) hp)

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
    (R : Finset (Fin n × Fin n))

theorem combine_run (a b c d e : Bool) : Check (combine a b c d e) (a || (b || (c || (d || e)))) 4 :=
  by
    apply RunsWithin.mono
    case h =>
      unfold combine
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      exact RunsWithin.prim_le rfl le_rfl
    case hc => exact le_rfl

def acceptCost (n m : ℕ) := 2*readCost n+n*(2*readCost n+3)+(2*m)*(readCost n+5)+9

theorem accept_run (p : Fin n × Fin n) :
    Check (accept (List.range n) ((Sift.letters gs).map (datum ρ)) (present R) (pair p))
      (decide (p ∈ Blocks.pass ρ (List.finRange n) gs R)) (acceptCost n gs.length) := by
  rcases p with ⟨i,j⟩
  apply RunsWithin.mono
  case h =>
    unfold accept
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (member_run R i j)
    run_step (RunsWithin.prim _ _)
    run_step (member_run R j i)
    run_step (paths_run R i j)
    run_step (images_run ρ gs R i j)
    refine (combine_run _ _ _ _ _).of_eq ?_
    apply Bool.eq_iff_iff.mpr
    simp [Prim.eval,pair,Blocks.mem_pass,Fin.ext_iff]
  case hc =>
    simp only [Prim.cost,acceptCost]
    omega

def passCost (n m : ℕ) := n*n*(acceptCost n m+4)+2

theorem pass_run :
    Check (pass ((square n).map pair) (List.range n) ((Sift.letters gs).map (datum ρ)) (present R))
      (present (Blocks.pass ρ (List.finRange n) gs R)) (passCost n gs.length) := by
  have h := select_run (a := Pair) (square n) pair
    (accept (List.range n) ((Sift.letters gs).map (datum ρ)) (present R))
    (fun p => decide (p ∈ Blocks.pass ρ (List.finRange n) gs R)) (fun p _ => accept_run ρ gs R p)
  rw [square_length] at h
  exact h

end GI.RAM.First.Least
