module

public import GIE.Subsets.State
public import GIE.Machine.Init

@[expose] public section

/-! # The complete charged loop over subset transporters -/

noncomputable section
namespace GIE.Subsets

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra
open GIE.Columns GIE.Transport GIE.Vectors GIE.Machine

variable {P : VectorFunction} {k : ℕ}

namespace Index

variable (S : CoprimeSolver)

theorem test : Condition (arg S) (dead S) := by
  intro α Γ f w
  have r := (readStage (a := fun i => (f i).1.input) (j := fun i => (f i).2.val)
    (b := fun i => (f i).1.state S (f i).2.val) w).2.2
  have b := r.congr (fun i => (f i).1.state_eq S _ (f i).2.isLt.le)
  exact Solvable.absent (fun i => (f i).1.D.embedding) (fun i => (fiber S (f i)).answer) b

abbrev Yes := {y : Index // ¬ dead S y}

def live (i : Yes S) : Live :=
  display (y := i.val) (S := S) _ (Option.some_get (Option.isSome_iff_ne_none.mpr i.2)).symm

theorem valid (i : Yes S) :
    arg S i.val = (live S i).input ∧ result S i.val = (live S i).update S :=
  step (y := i.val) (S := S) (Option.some_get (Option.isSome_iff_ne_none.mpr i.2)).symm

theorem loop (h : VectorProgram P (k+1)) :
    Routine k (fun y : Index => y.1.t) (arg (service P)) (result (service P)) := by
  let s := service P
  apply Routine.branch (dead s) (test s)
  · exact Routine.poly fun f _ => (Word.const _ [false]).congr
      fun i => (stop s _ (f i).property).symm
  · have h₁ := (live_program h).pull (live s)
    have h₂ := h₁.pre (x := fun i : Yes s => arg s i.val)
      (fun f w => w.congr fun i => (valid s (f i)).1)
    exact h₂.congr fun i => (valid s i).2.symm

end Index

theorem routine (h : VectorProgram P (k+2)) :
    Routine k Request.t Request.input (fun q => q.reply (service P)) := by
  let S := service P
  let states q := Request.state S q
  have start : Routine (k+1) Request.t Request.input (fun q => states q 0) := by
    have a := Routine.pull (Routine.limit h (Nat.le_succ _)) Request.start
    have b := a.pre (x := Request.input) (fun f w => (read (x := f) w).start)
    apply b.congr
    intro q
    rw [show states q 0 = _ from q.state_eq S 0 (Nat.zero_le _)]
    rfl
  have bound : Count Request.input (fun q => (q.v+2)^5) := by
    intro α Γ f w
    have x := (read (x := f) w).group.degree.add (Num.const Γ 2)
    exact ((((x.mul x).mul x).mul x).mul x).congr fun _ => by simp [pow_succ]
  have z := Routine.started (s := states) (m := Request.u)
    (fun f w => (read (x := f) w).size) start bound (fun q => q.bounded S) (Index.loop h)
  apply z.congr
  intro q
  exact q.state_eq S q.u le_rfl

end GIE.Subsets
