module

public import GIMachine.First.Orbit.Flat

@[expose] public section

/-!
# One unpruned breadth-first expansion

The existing representatives are followed by all their one-letter
extensions, with the representatives as the outer loop. The alphabet
keeps the order of the generators and then of their inverses.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost GraphIso.Programs

def expand {var : Ty → Type} (ps rs : var Columns) : Code var Columns :=
  .bind (alphabet ps) fun letters =>
  .bind (flat rs fun r => mapList letters (multiply r)) fun next =>
  .op2 .append rs next

theorem expand_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {s₁ r₁ : v Columns} {s₂ r₂ : w Columns}
    (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hr : ⟨Columns,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (expand s₁ r₁) (expand s₂ r₂) := by
  refine .bind (alphabet_wf hs) fun _ _ =>
    .bind (flat_wf (by simp [hr]) ?_) fun _ _ =>
      .prim _ (.cons (by simp [hr]) (.cons (List.Mem.head _) .nil))
  intro _ he _ _ hu
  exact wf_mapList (he (List.Mem.head _)) (fun _ he' _ _ ha => multiply_wf (he' hu) ha)

variable {p x : ℕ}

def expandCost (p x m l : ℕ) := 13*m+6 + l*(2*m*(12*p+12*x+35)+6)

theorem expansion_list (ps rs : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (flat (columns rs) fun r => mapList (columns (Sift.letters ps)) (multiply r))
      (rs.flatMap fun r => (Sift.letters ps).map (fun a => column (r*a)))
      (rs.length*((Sift.letters ps).length*(12*p+12*x+31+3)+2+
        (Sift.letters ps).length+3)+2) := by
  exact flat_run rs _ (fun r => (Sift.letters ps).map fun a => column (r*a))
    (fun r _ => map_run (Sift.letters ps) (multiply (column r))
      (fun a => column (r*a)) (fun a _ => multiply_run _ _))
    (fun _ _ => (List.length_map _).le)

theorem expand_run (ps rs : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (expand (columns ps) (columns rs))
      (columns (Sift.expand ps rs)) (expandCost p x ps.length rs.length) := by
  apply RunsWithin.mono
  case h =>
    unfold expand
    run_step (alphabet_run ps)
    run_step (expansion_list ps rs)
    exact RunsWithin.prim_le (by
      simp [Prim.eval,columns,Sift.expand,List.map_flatMap,List.map_map,Function.comp_def]) le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,Sift.letters_length,expandCost]
    rw [columns_length]
    exact le_of_eq (by ring)

end GI.RAM.First.Orbit
