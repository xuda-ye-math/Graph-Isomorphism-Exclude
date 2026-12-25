module

public import GIE.Nested.Second

@[expose] public section

/-! # Keeping the first reply available to the final translation -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

open GI.RAM.First.Quartic.Inflation GIE.Machine

namespace Request
variable (S : CoprimeSolver) (q : Request)

def middle := pair q.input (q.first.reply S)
def dead := (q.first.solve S).answer = none

theorem test : Condition (middle S) (dead S) := by
  intro α Γ f w
  exact Solvable.absent (fun i => (f i).D.embedding) (fun i => ((f i).first.solve S).answer)
    (readPair (x := fun i => (f i).input) (y := fun i => (f i).first.reply S) w).2

theorem stop (h : q.dead S) : q.output S = [false] := by
  erw [output,solve,Subsets.stuck _ _ _ h]
  rfl

abbrev Yes := {y : Request // ¬ y.dead S}

def live (i : Yes S) : Live :=
  let a := i.val.first.solve S
  let h : a.answer.isSome := Option.isSome_iff_ne_none.mpr i.2
  let hz := Option.some_get h
  ⟨i.val,a.answer.get h,by have e := a.exact; rw [← hz] at e; exact e⟩

theorem known (i : Yes S) : (i.val.first.solve S).answer = some (live S i).z :=
  (Option.some_get (Option.isSome_iff_ne_none.mpr i.2)).symm

theorem args (i : Yes S) : i.val.middle S = (live S i).input := by
  erw [middle,Subsets.Request.reply, known]
  rfl

theorem result (i : Yes S) : i.val.output S = (live S i).update S := by
  erw [output,solve,Subsets.continue_some _ _ _ (known S i) (live S i).eq]
  rfl

end Request

theorem routine {k : ℕ} {S : CoprimeSolver} (h : Provider (k+1) S) :
    Routine k Request.t Request.input (fun q => q.output S) := by
  have a : Routine k Request.t Request.input (Request.middle S) :=
    (Routine.pull h Request.first).call Request.input (fun _ w => w)
      (fun f w => (visible (q := f) w).first)
  apply a.trans
  apply Routine.branch (Request.dead S) (Request.test S)
  · exact Routine.poly fun f _ => (Word.const _ [false]).congr
      fun i => (Request.stop S _ (f i).property).symm
  · have h₁ := (live_program h).pull (Request.live S)
    have h₂ := h₁.pre (x := fun i : Request.Yes S => i.val.middle S)
      (fun f w => w.congr fun i => Request.args S (f i))
    exact h₂.congr (fun i => (Request.result S i).symm)

end GIE.Nested
