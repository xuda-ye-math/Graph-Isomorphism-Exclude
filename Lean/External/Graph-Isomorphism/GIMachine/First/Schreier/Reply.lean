module

public import GIMachine.First.Schreier.Generators
public import GIMachine.Window.Compact.Fold

@[expose] public section

/-!
# Returning the optional faithful transporter

The same ordered transversal serves both the witness search and all
Schreier corrections. On success the first component of the witness
is inverted for the group-reply encoder. On failure no generators
need to be constructed.
-/

namespace GI.RAM.First.Schreier

open Window GraphIso GraphIso.Cost GraphIso.Programs

def reply {var : Ty → Type} (p x i j : var .nat) (ps rs : var Columns) :
    Code var Output :=
  .bind (search i j rs) fun z =>
  .caseOption z (.op0 .none) fun r =>
    .bind (generators p x i ps rs) fun gs =>
    .bind (.op1 .fst r) fun q =>
    Compact.finish p gs q

theorem reply_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {p₁ x₁ i₁ j₁ : v .nat} {p₂ x₂ i₂ j₂ : w .nat}
    {s₁ r₁ : v Columns} {s₂ r₂ : w Columns}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ)
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ)
    (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hr : ⟨Columns,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (reply p₁ x₁ i₁ j₁ s₁ r₁) (reply p₂ x₂ i₂ j₂ s₂ r₂) := by
  exact .bind (search_wf hi hj hr) fun _ _ =>
    .caseOption (List.Mem.head _) (.prim _ .nil) fun _ _ =>
      .bind (generators_wf (by simp [hp]) (by simp [hx]) (by simp [hi])
        (by simp [hs]) (by simp [hr])) fun _ _ =>
      .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
      Compact.finish_wf (by simp [hp]) (by simp) (List.Mem.head _)

def replyBill (p x m k : ℕ) := 1+8*k + (1 + (generatorBill p x m k + (1 + 8)))

variable {p x : ℕ}

theorem encoding (ps : List (Table p × Table x)) (i j : Fin x) :
    answer (transport ps i j) = (hit i j (reps ps i)).bind fun r =>
      Compact.replyData ((Sift.stabilizerList (action p x) i ps).map Prod.fst) r.1 := by
  unfold answer transport hit
  cases (reps ps i).find? (fun g => decide ((action p x).act i g = j)) <;> rfl

theorem reply_run (ps : List (Table p × Table x)) (i j : Fin x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (reply p x i.val j.val (columns ps) (columns (reps ps i)))
      (answer (transport ps i j)) (replyBill p x ps.length (reps ps i).length) := by
  unfold reply replyBill
  run_step (search_run i j (reps ps i))
  rw [encoding]
  cases hit i j (reps ps i) with
  | none =>
    exact RunsWithin.caseOption_none (RunsWithin.prim_le rfl
      (by simp only [Prim.cost]; omega))
  | some r =>
    refine RunsWithin.caseOption_some ?_
    run_step (stabilizer_run i ps)
    run_step (RunsWithin.prim _ _)
    exact Compact.runs_finish _ r.1

theorem reply_price (p x m k : ℕ) (hk : k ≤ x) :
    replyBill p x m k + 8 ≤ 100 * (volume p x m)^3 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold replyBill generatorBill unitCost volume
  ring_nf
  omega

theorem reply_price_reps (ps : List (Table p × Table x)) (i : Fin x) :
    replyBill p x ps.length (reps ps i).length + 8 ≤ 100 * (volume p x ps.length)^3 := by
  apply reply_price
  simpa [reps] using Sift.orbitReps_length (action p x) i ps

end GI.RAM.First.Schreier
