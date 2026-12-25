module

public import GIMachine.Quartic.Affine.Descent.Actions
public import GIMachine.Enumeration.Affine.Descent.Machine
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# The five affine transitions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem Leaf.enumerationSolve (z : Leaf i)
    (he : ((D z.d).select z.M z.h z.hn).1 = .inr ⟨z.hs⟩) :
    enumerationProgram D z.d z.enumerationCap (fresh z.input) (.done (z.result D)) [] := by
  refine ⟨z.toPositive,rfl,rfl,rfl,?_⟩
  rw [Positive.staged,Positive.selection,he]
  exact ⟨z,rfl,rfl,rfl,rfl⟩

theorem Upper.enumerationCall (w : Upper i)
    (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C) :
    enumerationProgram D w.z.d w.z.enumerationCap (fresh w.z.input) w.action [] := by
  refine ⟨w.z,rfl,rfl,rfl,?_⟩
  rw [Positive.staged,Positive.selection,he]
  exact ⟨w,rfl,rfl,rfl,rfl⟩

theorem Upper.enumerationAbsent (w : Upper i) :
    enumerationProgram D w.z.d w.z.enumerationCap (pair w.saved [false]) (.done [false]) [] := by
  let r : Return := ⟨false,w.payload,[false]⟩
  change enumerationProgram D w.z.d w.z.enumerationCap (pair (r.tag :: r.saved) r.answer) _ []
  rw [← r.restore]
  exact ⟨r,rfl,(w.payload,[false]),rfl,rfl⟩

theorem Residual.enumerationCall (w : Residual i) :
    enumerationProgram D w.z.d w.z.enumerationCap
      (pair w.toUpper.saved (Solvable.reply w.z.u (some w.b))) w.action [] := by
  let r : Return := ⟨false,w.payload,true :: w.answer⟩
  change enumerationProgram D w.z.d w.z.enumerationCap (pair (r.tag :: r.saved) r.answer) _ []
  rw [← r.restore]
  exact ⟨r,rfl,(w.payload,true :: w.answer),rfl,w,rfl,rfl,rfl,rfl⟩

theorem Restore.finish_step_enumeration (r : Restore i) :
    enumerationProgram D r.w.z.d r.w.z.enumerationCap (pair r.w.saved r.answer) (.done r.result) [] := by
  let t : Return := ⟨true,r.w.carry,r.answer⟩
  change enumerationProgram D r.w.z.d r.w.z.enumerationCap (pair (t.tag :: t.saved) t.answer) _ []
  rw [← t.restore]
  exact ⟨t,rfl,r,rfl,rfl,rfl,rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Descent
