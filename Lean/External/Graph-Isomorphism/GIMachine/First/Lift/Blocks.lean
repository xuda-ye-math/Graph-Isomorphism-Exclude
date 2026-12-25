module

public import GIMachine.First.Lift.Points

@[expose] public section

/-!
# Packing and extracting the two permutation blocks

Both directions of every permutation are tabulated explicitly. The
same point program applies to a permutation and to its inverse.
-/

namespace GI.RAM.First.Lift

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def pack (p n : var .nat) (g : var Column) : Code var Ty.perm :=
  .bind (.op1 .fst g) fun a =>
  .bind (.op1 .snd g) fun b =>
  .bind (.op1 .fst a) fun af =>
  .bind (.op1 .snd a) fun ai =>
  .bind (.op1 .fst b) fun bf =>
  .bind (.op1 .snd b) fun bi =>
  .bind (series n (joinPoint p af bf)) fun f =>
  .bind (series n (joinPoint p ai bi)) fun r =>
  .op2 .pair f r

def extract (p x : var .nat) (g : var Ty.perm) : Code var Ty.perm :=
  .bind (.op1 .fst g) fun gf =>
  .bind (.op1 .snd g) fun gi =>
  .bind (series x (projectPoint p gf)) fun f =>
  .bind (series x (projectPoint p gi)) fun r =>
  .op2 .pair f r

def window (p n : var .nat) : Code var Ty.win :=
  .bind (.op1 .range p) fun is =>
  .bind (series n fun i => .op2 .natLt i p) fun mask =>
  .op2 .pair is mask

variable {v w : Ty → Type} {Γ : WfCtx v w}
  {p₁ n₁ : v .nat} {p₂ n₂ : w .nat}

theorem pack_wf {g₁ : v Column} {g₂ : w Column}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Column,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (pack p₁ n₁ g₁) (pack p₂ n₂ g₂) := by
  exact .bind (.prim _ (.cons hg .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hg]) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (series_wf (by simp [hn]) (joinPoint_wf (by simp [hp]) (by simp) (by simp))) fun _ _ =>
    .bind (series_wf (by simp [hn]) (joinPoint_wf (by simp [hp]) (by simp) (by simp))) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

theorem extract_wf {g₁ : v Ty.perm} {g₂ : w Ty.perm}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.perm,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (extract p₁ n₁ g₁) (extract p₂ n₂ g₂) := by
  exact .bind (.prim _ (.cons hg .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hg]) .nil)) fun _ _ =>
    .bind (series_wf (by simp [hn]) (projectPoint_wf (by simp [hp]) (by simp))) fun _ _ =>
    .bind (series_wf (by simp [hn]) (projectPoint_wf (by simp [hp]) (by simp))) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

theorem window_wf (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) :
    Prog.Wf true Γ (window p₁ n₁) (window p₂ n₂) := by
  exact .bind (.prim _ (.cons hp .nil)) fun _ _ =>
    .bind (series_wf (by simp [hn]) (fun _ h _ _ hi =>
      .prim _ (.cons hi (.cons (h (by simp [hp])) .nil)))) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

variable {p x : ℕ}

theorem pack_run (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (pack p (p+x) (column g)) (PermData.ofPerm (block p x g)) (20*(p+x)+15) := by
  have build (y : Table p × Table x) := series_run (b := .nat) (p+x)
    (joinPoint (var := Ty.denote) p (PermData.ofPerm y.1).1 (PermData.ofPerm y.2).1)
    (fun i => (block p x y i).val) (joinPoint_run y)
  have back := build g⁻¹
  rw [map_inv] at back
  apply RunsWithin.mono
  case h =>
    unfold pack
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (build g)
    run_step back
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost]; omega

theorem extract_run (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (extract p x (PermData.ofPerm (block p x g))) (PermData.ofPerm g.2) (16*x+11) := by
  have build (y : Table p × Table x) := series_run (b := .nat) x
    (projectPoint (var := Ty.denote) p (PermData.ofPerm (block p x y)).1)
    (fun i => (y.2 i).val) (projectPoint_run y)
  have back := build g⁻¹
  rw [map_inv] at back
  apply RunsWithin.mono
  case h =>
    unfold extract
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (build g)
    run_step back
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost]; omega

theorem window_run (p x : ℕ) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (window p (p+x)) (front p x) (p+6*(p+x)+6) := by
  have mask := series_run (b := .bool) (p+x) (fun i => .op2 .natLt i p)
    (fun i => decide (i.val < p)) (c := 1) (fun _ => RunsWithin.prim_le rfl le_rfl)
  apply RunsWithin.mono
  case h =>
    unfold window
    run_step (RunsWithin.prim _ _)
    run_step mask
    exact RunsWithin.prim_le rfl le_rfl
  case hc => simp only [Prim.cost,Args.head_cons]; omega

end GI.RAM.First.Lift
