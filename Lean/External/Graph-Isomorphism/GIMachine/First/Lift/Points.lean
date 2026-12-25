module

public import GIMachine.First.Lift.Action
public import GIMachine.First.Lift.Map

@[expose] public section

/-!
# Index arithmetic for a paired column

The first block is copied unchanged. Indices and images in the
second block are translated by the size of the first one.
-/

namespace GI.RAM.First.Lift

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def joinPoint (p : var .nat) (a b : var (.array .nat)) (i : var .nat) : Code var .nat :=
  .bind (.op2 .natLt i p) fun small =>
  .ite small (.op2 .arrayGet a i)
    (.bind (.op2 .sub i p) fun j =>
      .bind (.op2 .arrayGet b j) fun k => .op2 .add p k)

def projectPoint (p : var .nat) (t : var (.array .nat)) (i : var .nat) : Code var .nat :=
  .bind (.op2 .add p i) fun j =>
  .bind (.op2 .arrayGet t j) fun k =>
  .op2 .sub k p

variable {v w : Ty → Type} {Γ : WfCtx v w}
  {p₁ : v .nat} {p₂ : w .nat} {a₁ b₁ : v (.array .nat)} {a₂ b₂ : w (.array .nat)}

theorem joinPoint_wf (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (ha : ⟨.array .nat,a₁,a₂⟩ ∈ Γ)
    (hb : ⟨.array .nat,b₁,b₂⟩ ∈ Γ) :
    WfFun true Γ (joinPoint p₁ a₁ b₁) (joinPoint p₂ a₂ b₂) := by
  intro _ e _ _ hi
  have hp' := e hp
  have ha' := e ha
  have hb' := e hb
  unfold joinPoint
  prog_wf

theorem projectPoint_wf (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (ha : ⟨.array .nat,a₁,a₂⟩ ∈ Γ) :
    WfFun true Γ (projectPoint p₁ a₁) (projectPoint p₂ a₂) := by
  intro _ e _ _ hi
  have hp' := e hp
  have ha' := e ha
  unfold projectPoint
  prog_wf

variable {p x : ℕ}

theorem joinPoint_run (g : Table p × Table x) (i : Fin (p+x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (joinPoint p (PermData.ofPerm g.1).1 (PermData.ofPerm g.2).1 i.val)
      (block p x g i).val 5 := by
  unfold joinPoint
  refine RunsWithin.bind_le (c₁ := 1) (c₂ := 4) (RunsWithin.prim _ _) ?_ le_rfl
  simp only [Prim.eval]
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    rw [finSumFinEquiv_apply_left,Fin.val_castAdd,left,decide_eq_true j.isLt]
    refine RunsWithin.ite_true (k := 3) ?_
    exact RunsWithin.prim_le (get_ofFn (fun k => (g.1 k).val) j) (by simp [Prim.cost])
  | inr j =>
    rw [finSumFinEquiv_apply_right,Fin.val_natAdd,right,Fin.val_natAdd,
      decide_eq_false (by omega : ¬ p+j.val < p)]
    refine RunsWithin.ite_false (k := 3) ?_
    exact RunsWithin.bind_le (c₁ := 1) (c₂ := 2)
      (RunsWithin.prim_le (Nat.add_sub_cancel_left p j.val) le_rfl)
      (RunsWithin.bind_le (c₁ := 1) (c₂ := 1)
        (RunsWithin.prim_le (get_ofFn (fun k => (g.2 k).val) j) le_rfl)
        (RunsWithin.prim_le rfl le_rfl) le_rfl) le_rfl

theorem projectPoint_run (g : Table p × Table x) (i : Fin x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (projectPoint p (PermData.ofPerm (block p x g)).1 i.val)
      (g.2 i).val 3 := by
  unfold projectPoint
  exact RunsWithin.bind_le (c₁ := 1) (c₂ := 2) (RunsWithin.prim _ _)
    (RunsWithin.bind_le (c₁ := 1) (c₂ := 1)
      (RunsWithin.prim_le (right_image g i) le_rfl)
      (RunsWithin.prim_le (Nat.add_sub_cancel_left _ _) le_rfl) le_rfl) le_rfl

end GI.RAM.First.Lift
