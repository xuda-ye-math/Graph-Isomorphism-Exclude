module

public import GIMachine.First.Interface
public import GraphIso.Programs.Perm

@[expose] public section

/-!
# Operations on one paired column

Each column carries both directions of both permutations. The action
on a row reads the inverse array of the second coordinate. Multiplying
the columns uses the group multiplication order in each coordinate.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def unitPair (p x : var .nat) : Code var Column :=
  .bind (permOne p) fun a =>
  .bind (permOne x) fun b =>
  .op2 .pair a b

def invert (g : var Column) : Code var Column :=
  .bind (.op1 .fst g) fun a =>
  .bind (.op1 .snd g) fun b =>
  .bind (permInv a) fun u =>
  .bind (permInv b) fun v =>
  .op2 .pair u v

def multiply (g h : var Column) : Code var Column :=
  .bind (.op1 .fst g) fun a =>
  .bind (.op1 .snd g) fun b =>
  .bind (.op1 .fst h) fun c =>
  .bind (.op1 .snd h) fun d =>
  .bind (permMul a c) fun u =>
  .bind (permMul b d) fun v =>
  .op2 .pair u v

def image (i : var .nat) (g : var Column) : Code var .nat :=
  .bind (.op1 .snd g) fun b =>
  .bind (.op1 .snd b) fun inv =>
  .op2 .arrayGet inv i

variable {v w : Ty → Type} {Γ : WfCtx v w}
  {i₁ x₁ : v .nat} {i₂ x₂ : w .nat} {g₁ h₁ : v Column} {g₂ h₂ : w Column}

theorem unitPair_wf (hp : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ) :
    Prog.Wf true Γ (unitPair i₁ x₁) (unitPair i₂ x₂) := by
  exact .bind (wf_permOne hp) fun _ _ =>
    .bind (wf_permOne (by simp [hx])) fun _ _ => .prim _ (.cons (by simp) (.cons (by simp) .nil))

theorem invert_wf (hg : ⟨Column,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (invert g₁) (invert g₂) := by
  unfold invert permInv
  prog_wf

theorem multiply_wf (hg : ⟨Column,g₁,g₂⟩ ∈ Γ) (hh : ⟨Column,h₁,h₂⟩ ∈ Γ) :
    Prog.Wf true Γ (multiply g₁ h₁) (multiply g₂ h₂) := by
  exact .bind (.prim _ (.cons hg .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hg]) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hh]) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hh]) .nil)) fun _ _ =>
    .bind (wf_permMul (by simp) (by simp)) fun _ _ =>
    .bind (wf_permMul (by simp) (by simp)) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (by simp) .nil))

theorem image_wf (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hg : ⟨Column,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (image i₁ g₁) (image i₂ g₂) := by
  unfold image
  prog_wf

variable {p x n : ℕ}

theorem one_data (n : ℕ) : PermData.one n = PermData.ofPerm (1 : Table n) := by
  rw [PermData.eq_ofPerm_denote (PermData.valid_one n), PermData.denote_one]

theorem inverse_data (g : Table n) :
    PermData.inv (PermData.ofPerm g) = PermData.ofPerm g⁻¹ := by
  simp [PermData.inv,PermData.ofPerm]

theorem product_data (g h : Table n) :
    PermData.mul (PermData.ofPerm g) (PermData.ofPerm h) = PermData.ofPerm (g*h) := by
  have hg := PermData.valid_ofPerm g
  have hh := PermData.valid_ofPerm h
  rw [PermData.eq_ofPerm_denote (hg.mul hh),PermData.denote_mul hg hh,
    PermData.denote_ofPerm,PermData.denote_ofPerm]

theorem unitPair_run (p x : ℕ) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (unitPair p x)
      (column (1 : Table p × Table x)) (2*p+2*x+7) := by
  apply RunsWithin.mono
  case h =>
    unfold unitPair
    run_step ((Programs.RunsWithin.permOne p).of_eq (one_data p))
    run_step ((Programs.RunsWithin.permOne x).of_eq (one_data x))
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost]; omega

theorem invert_run (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (invert (column g)) (column g⁻¹) 9 := by
  apply RunsWithin.mono
  case h =>
    unfold invert
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step ((Programs.RunsWithin.permInv _).of_eq (inverse_data g.1))
    run_step ((Programs.RunsWithin.permInv _).of_eq (inverse_data g.2))
    exact RunsWithin.prim_le rfl le_rfl
  case hc => exact le_rfl

theorem multiply_run (g h : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (multiply (column g) (column h))
      (column (g*h)) (12*p+12*x+31) := by
  apply RunsWithin.mono
  case h =>
    unfold multiply
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step ((Programs.RunsWithin.permMul (PermData.valid_ofPerm g.1)
      (PermData.valid_ofPerm h.1)).of_eq (product_data g.1 h.1))
    run_step ((Programs.RunsWithin.permMul (PermData.valid_ofPerm g.2)
      (PermData.valid_ofPerm h.2)).of_eq (product_data g.2 h.2))
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost]; omega

theorem image_run (i : Fin x) (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (image i.val (column g))
      ((action p x).act i g).val 3 := by
  refine RunsWithin.bind_le (c₂ := 2) (RunsWithin.prim _ _)
    (RunsWithin.bind_le (c₂ := 1) (RunsWithin.prim _ _) ?_ le_rfl) le_rfl
  exact RunsWithin.prim_le (get_ofFn (fun j => (g.2⁻¹ j).val) i) le_rfl

end GI.RAM.First.Orbit
