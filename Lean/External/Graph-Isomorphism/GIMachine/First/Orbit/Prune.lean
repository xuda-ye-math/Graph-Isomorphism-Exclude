module

public import GIMachine.First.Orbit.Filter

@[expose] public section

/-!
# Stable pruning after an orbit expansion

When a new leftmost element is inserted, its image takes precedence
over every representative in the suffix. The suffix already has at
most one representative per row, so each filter sees at most x pairs.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost

variable {var : Ty → Type}

def keep (i : var .nat) (acc : var Columns) (g : var Column) : Code var Columns :=
  .bind (image i g) fun j =>
  .bind (flat acc (select i j)) fun ys =>
  .op2 .cons g ys

def prune (i : var .nat) (ps : var Columns) : Code var Columns :=
  rightFold ps (keep i)

variable {v w : Ty → Type} {Γ : WfCtx v w}
  {i₁ : v .nat} {i₂ : w .nat} {s₁ : v Columns} {s₂ : w Columns}

theorem keep_wf {g₁ : v Column} {g₂ : w Column}
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hg : ⟨Column,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (keep i₁ s₁ g₁) (keep i₂ s₂ g₂) := by
  refine .bind (image_wf hi hg) fun _ _ =>
    .bind (flat_wf (by simp [hs]) ?_) fun _ _ =>
      .prim _ (.cons (by simp [hg]) (.cons (List.Mem.head _) .nil))
  intro _ he _ _ ha
  exact select_wf (he (by simp [hi])) (he (List.Mem.head _)) ha

theorem prune_wf (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (prune i₁ s₁) (prune i₂ s₂) :=
  rightFold_wf hs (fun _ he _ _ _ _ ha hg => keep_wf (he hi) ha hg)

variable {p x : ℕ} (i : Fin x)

theorem prune_length (ps : List (Table p × Table x)) :
    (Sift.prune (action p x) i ps).length ≤ x := by
  have h := Finset.card_le_univ
    (((Sift.prune (action p x) i ps).map ((action p x).act i)).toFinset)
  rwa [List.toFinset_card_of_nodup (Sift.prune_nodup _ _ _),List.length_map,Fintype.card_fin] at h

theorem keep_run (g : Table p × Table x) (ps : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (keep i.val (columns (Sift.prune (action p x) i ps)) (column g))
      (columns (Sift.prune (action p x) i (g::ps))) (11*x+6) := by
  refine RunsWithin.bind_le (image_run i g)
    (RunsWithin.bind_le (filter_run i _ _) (RunsWithin.prim_le rfl le_rfl) le_rfl) ?_
  simp only [Prim.cost]
  have hl := prune_length i ps
  omega

theorem prune_run (ps : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (prune i.val (columns ps))
      (columns (Sift.prune (action p x) i ps)) (ps.length*(11*x+8)+2) :=
  rightFold_run (b := Column) (c := 11*x+6) (keep (var := Ty.denote) i.val) (fun ys => columns (Sift.prune (action p x) i ys))
    ps rfl (fun g _ ys => keep_run i g ys)

end GI.RAM.First.Orbit
