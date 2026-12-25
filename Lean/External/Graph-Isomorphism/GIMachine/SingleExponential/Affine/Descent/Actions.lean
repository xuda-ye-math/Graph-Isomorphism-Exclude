module

public import GIMachine.Quartic.Affine.Descent.Actions
public import GIMachine.SingleExponential.Affine.Descent.Machine
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# The five affine transitions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem Leaf.singleExponentialSolve (z : Leaf i)
    (he : ((D z.d).select z.M z.h z.hn).1 = .inr ⟨z.hs⟩) :
    singleExponentialProgram D z.d z.singleExponentialCap (fresh z.input) (.done (z.result D)) [] := by
  refine ⟨z.toPositive,rfl,rfl,rfl,?_⟩
  rw [Positive.staged,Positive.selection,he]
  exact ⟨z,rfl,rfl,rfl,rfl⟩

theorem Upper.singleExponentialCall (w : Upper i)
    (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C) :
    singleExponentialProgram D w.z.d w.z.singleExponentialCap (fresh w.z.input) w.action [] := by
  refine ⟨w.z,rfl,rfl,rfl,?_⟩
  rw [Positive.staged,Positive.selection,he]
  exact ⟨w,rfl,rfl,rfl,rfl⟩

theorem Upper.singleExponentialAbsent (w : Upper i) :
    singleExponentialProgram D w.z.d w.z.singleExponentialCap (pair w.saved [false]) (.done [false]) [] := by
  let r : Return := ⟨false,w.payload,[false]⟩
  change singleExponentialProgram D w.z.d w.z.singleExponentialCap (pair (r.tag :: r.saved) r.answer) _ []
  rw [← r.restore]
  exact ⟨r,rfl,(w.payload,[false]),rfl,rfl⟩

theorem Residual.singleExponentialCall (w : Residual i) :
    singleExponentialProgram D w.z.d w.z.singleExponentialCap
      (pair w.toUpper.saved (Solvable.reply w.z.u (some w.b))) w.action [] := by
  let r : Return := ⟨false,w.payload,true :: w.answer⟩
  change singleExponentialProgram D w.z.d w.z.singleExponentialCap (pair (r.tag :: r.saved) r.answer) _ []
  rw [← r.restore]
  exact ⟨r,rfl,(w.payload,true :: w.answer),rfl,w,rfl,rfl,rfl,rfl⟩

theorem Restore.finish_step_singleExponential (r : Restore i) :
    singleExponentialProgram D r.w.z.d r.w.z.singleExponentialCap (pair r.w.saved r.answer) (.done r.result) [] := by
  let t : Return := ⟨true,r.w.carry,r.answer⟩
  change singleExponentialProgram D r.w.z.d r.w.z.singleExponentialCap (pair (t.tag :: t.saved) t.answer) _ []
  rw [← t.restore]
  exact ⟨t,rfl,r,rfl,rfl,rfl,rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Descent
