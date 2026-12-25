module

public import GIMachine.First.Orbit.Flat

@[expose] public section

/-!
# Filtering out a previously claimed row

The selected list is empty for a repeated row and a singleton
otherwise. Ordered concatenation implements the stable filter.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost

def select {var : Ty → Type} (i j : var .nat) (g : var Column) : Code var Columns :=
  .bind (image i g) fun y =>
  .bind (.op2 .natEq y j) fun same =>
  .bind (.op0 .nil) fun nil =>
  .ite same (.ret nil) (.op2 .cons g nil)

theorem select_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {i₁ j₁ : v .nat} {i₂ j₂ : w .nat} {g₁ : v Column} {g₂ : w Column}
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ) (hg : ⟨Column,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (select i₁ j₁ g₁) (select i₂ j₂ g₂) := by
  refine .bind (image_wf hi hg) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) (.cons (by simp [hj]) .nil))) fun _ _ =>
      .bind (.prim _ .nil) fun _ _ =>
        .ite (by simp) (.ret (List.Mem.head _))
          (.prim _ (.cons (by simp [hg]) (.cons (List.Mem.head _) .nil)))

variable {p x : ℕ} (i j : Fin x)

def selected (g : Table p × Table x) : List Column.denote :=
  if (action p x).act i g = j then [] else [column g]

theorem selected_length (g : Table p × Table x) : (selected i j g).length ≤ 1 := by
  unfold selected
  split <;> simp

theorem select_run (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (select i.val j.val (column g))
      (selected i j g) 7 := by
  refine RunsWithin.bind_le (c₂ := 4) (image_run i g) ?_ le_rfl
  refine RunsWithin.bind_le (c₁ := 1) (c₂ := 3) (RunsWithin.prim _ _) ?_ le_rfl
  refine RunsWithin.bind_le (c₁ := 1) (c₂ := 2) (RunsWithin.prim _ _) ?_ le_rfl
  by_cases h : (action p x).act i g = j
  · have ht : (((action p x).act i g).val == j.val) = true := by simp [h]
    simp only [Prim.eval,ht,selected,ite_eq_left h]
    exact (RunsWithin.ite_true (RunsWithin.ret _)).mono (by decide)
  · have ht : (((action p x).act i g).val == j.val) = false :=
      Bool.eq_false_iff.mpr (fun he => h (Fin.ext (beq_iff_eq.mp he)))
    simp only [Prim.eval,ht,selected,ite_eq_right h]
    exact RunsWithin.ite_false (RunsWithin.prim_le rfl le_rfl)

theorem selected_flat (ps : List (Table p × Table x)) :
    ps.flatMap (selected i j) =
      columns (ps.filter fun g => decide ((action p x).act i g ≠ j)) := by
  induction ps with
  | nil => rfl
  | cons g ps ih =>
    rw [List.flatMap_cons,ih]
    by_cases h : (action p x).act i g = j <;> simp [selected,h,columns]

theorem filter_run (ps : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote) (flat (columns ps) (select i.val j.val))
      (columns (ps.filter fun g => decide ((action p x).act i g ≠ j)))
      (ps.length*11+2) := by
  exact (flat_run ps (select i.val j.val) (selected i j)
    (fun g _ => select_run _ _ g) (fun g _ => selected_length _ _ g)).of_eq (selected_flat i j ps)

end GI.RAM.First.Orbit
