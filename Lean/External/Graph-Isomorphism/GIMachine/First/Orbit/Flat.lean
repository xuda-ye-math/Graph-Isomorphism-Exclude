module

public import GIMachine.First.Orbit.Reverse

@[expose] public section

/-!
# Ordered concatenation of one result list per column

The cost of appending depends only on the list produced for the
current column. No scan of the accumulated suffix is required.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {p x : ℕ} {b : Ty}

def flat {var : Ty → Type} (xs : var Columns) (f : var Column → Code var (.list b)) :
    Code var (.list b) :=
  rightFold xs fun acc g => .bind (f g) fun l => .op2 .append l acc

theorem flat_wf {v w : Ty → Type} {Γ : WfCtx v w} {s₁ : v Columns} {s₂ : w Columns}
    {f₁ : v Column → Code v (.list b)} {f₂ : w Column → Code w (.list b)}
    (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hf : WfFun true Γ f₁ f₂) :
    Prog.Wf true Γ (flat s₁ f₁) (flat s₂ f₂) :=
  rightFold_wf hs (fun _ he _ _ _ _ ha hg =>
    .bind (hf _ he _ _ hg) fun _ _ => .prim _ (.cons (List.Mem.head _) (.cons (by simp [ha]) .nil)))

theorem flat_run (ps : List (Table p × Table x))
    (f : Column.denote → Code Ty.denote (.list b))
    (F : Table p × Table x → List b.denote) {c m : ℕ}
    (hf : ∀ g ∈ ps, RunsWithin Ctx.empty (base.proc Ty.denote) (f (column g)) (F g) c)
    (hlen : ∀ g ∈ ps, (F g).length ≤ m) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (flat (columns ps) f) (ps.flatMap F) (ps.length*(c+m+3)+2) := by
  refine rightFold_run (c := c+m+1)
    (fun acc g => .bind (f g) fun l => .op2 .append l acc)
    (fun ys => ys.flatMap F) ps rfl ?_
  intro g hg zs
  refine RunsWithin.bind_le (hf g hg) (RunsWithin.prim_le rfl le_rfl) ?_
  simp only [Prim.cost,Args.head_cons]
  have hh := hlen g hg
  omega

end GI.RAM.First.Orbit
