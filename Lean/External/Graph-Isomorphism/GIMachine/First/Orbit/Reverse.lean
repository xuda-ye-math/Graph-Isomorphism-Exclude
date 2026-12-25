module

public import GIMachine.First.Orbit.Letters

@[expose] public section

/-!
# Ordered right folds on paired columns

The fold invariant uses a model on the remaining suffix. This rule
retains the order of the input while using only the left fold
instruction of the cost language.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost

variable {p x : ℕ} {b : Ty}

def rightFold {var : Ty → Type} (xs : var Columns)
    (f : var (.list b) → var Column → Code var (.list b)) : Code var (.list b) :=
  .bind (.op1 .reverse xs) fun ys =>
  .bind (.op0 .nil) fun nil =>
  .foldList ys nil f

theorem rightFold_wf {v w : Ty → Type} {Γ : WfCtx v w} {s₁ : v Columns} {s₂ : w Columns}
    {f₁ : v (.list b) → v Column → Code v (.list b)}
    {f₂ : w (.list b) → w Column → Code w (.list b)}
    (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ)
    (hf : ∀ Γ' : WfCtx v w, Γ ⊆ Γ' → ∀ a a' g g',
      ⟨.list b,a,a'⟩ ∈ Γ' → ⟨Column,g,g'⟩ ∈ Γ' → Prog.Wf true Γ' (f₁ a g) (f₂ a' g')) :
    Prog.Wf true Γ (rightFold s₁ f₁) (rightFold s₂ f₂) :=
  .bind (.prim _ (.cons hs .nil)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .foldList (by simp) (List.Mem.head _) fun _ _ _ _ =>
      hf _ (fun _ h => by simp [h]) _ _ _ _ (List.Mem.head _) (by simp)

variable (f : List b.denote → Column.denote → Code Ty.denote (.list b))
  (F : List (Table p × Table x) → List b.denote) {c : ℕ}

private theorem fold_suffix (xs ys : List (Table p × Table x))
    (hf : ∀ g ∈ xs, ∀ zs, RunsWithin Ctx.empty (base.proc Ty.denote)
      (f (F zs) (column g)) (F (g :: zs)) c) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := Column) (b := .list b) (columns xs) (F ys) f)
      (F (xs.reverse ++ ys)) (xs.length * (c+1)) := by
  induction xs generalizing ys with
  | nil =>
    rw [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul]
    exact RunsWithin.foldList_nil
  | cons g xs ih =>
    have h := RunsWithin.foldList_cons (a' := Column) (b' := .list b) (f := f)
      (hf g List.mem_cons_self ys) (ih (g::ys) (fun a ha => hf a (List.mem_cons_of_mem _ ha)))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul]
    exact h.mono (by omega)

theorem rightFold_run (ps : List (Table p × Table x)) (hnil : F [] = [])
    (hf : ∀ g ∈ ps, ∀ zs, RunsWithin Ctx.empty (base.proc Ty.denote)
      (f (F zs) (column g)) (F (g :: zs)) c) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (rightFold (columns ps) f)
      (F ps) (ps.length*(c+2)+2) := by
  have hr := fold_suffix f F ps.reverse [] (fun g hg => hf g (List.mem_reverse.mp hg))
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,hnil,columns,List.map_reverse] at hr
  apply RunsWithin.mono
  case h =>
    unfold rightFold
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact hr
  case hc =>
    simp only [Prim.cost,Args.head_cons,Nat.mul_add]
    have hu := columns_length ps
    omega

end GI.RAM.First.Orbit
