module

public import GIMachine.First.Orbit.Expand
public import GIMachine.First.Orbit.Prune

@[expose] public section

/-!
# Breadth-first rounds on two simultaneous permutation actions

The round bound depends on the row degree and the size of the original
generator list. It holds uniformly at every depth, including rounds
after the orbit stops growing.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost

def advance {var : Ty → Type} (i : var .nat) (ps rs : var Columns) : Code var Columns :=
  .bind (expand ps rs) (prune i)

theorem advance_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {i₁ : v .nat} {i₂ : w .nat} {s₁ r₁ : v Columns} {s₂ r₂ : w Columns}
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hr : ⟨Columns,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (advance i₁ s₁ r₁) (advance i₂ s₂ r₂) :=
  .bind (expand_wf hs hr) fun _ _ => prune_wf (by simp [hi]) (List.Mem.head _)

def roundCost (p x m : ℕ) := expandCost p x m x + (x*(1+2*m)*(11*x+8)+2)

variable {p x : ℕ} (i : Fin x) (ps : List (Table p × Table x))

theorem stage_length (n : ℕ) : (Sift.stages (action p x) i ps n).length ≤ x := by
  have h := Finset.card_le_univ (Sift.reached (action p x) i ps n)
  rwa [Sift.reached_card,Fintype.card_fin] at h

theorem advance_run (n : ℕ) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (advance i.val (columns ps) (columns (Sift.stages (action p x) i ps n)))
      (columns (Sift.stages (action p x) i ps (n+1))) (roundCost p x ps.length) := by
  rw [Sift.stages]
  refine RunsWithin.bind_le (expand_run ps _) (prune_run i _) ?_
  rw [Sift.expand_length,roundCost,expandCost,expandCost]
  have hl := stage_length i ps n
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)) _)

theorem rounds_run (xs : List ℕ) (n : ℕ) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := .nat) (b := Columns) xs (columns (Sift.stages (action p x) i ps n))
        (fun rs _ => advance i.val (columns ps) rs))
      (columns (Sift.stages (action p x) i ps (n + xs.length)))
      (xs.length * (roundCost p x ps.length + 1)) := by
  induction xs generalizing n with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact RunsWithin.foldList_nil
  | cons a xs ih =>
    have h := RunsWithin.foldList_cons (a' := .nat) (b' := Columns) (x := a)
      (f := fun rs _ => advance i.val (columns ps) rs) (advance_run i ps n) (ih (n+1))
    rw [List.length_cons,show n + (xs.length+1) = n+1 + xs.length by omega,Nat.succ_mul]
    exact h.mono (by omega)

end GI.RAM.First.Orbit
