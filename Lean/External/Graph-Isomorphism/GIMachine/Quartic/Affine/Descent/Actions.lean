module

public import GIMachine.Quartic.Affine.Descent.Machine

@[expose] public section

/-!
# The five affine transitions

The selector's answer only controls a single instruction. On success
the homogeneous subgroup of an upper answer is passed unchanged to the
residual subproblem. A failed upper answer stops the descent immediately.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem Leaf.solve (z : Leaf i)
    (he : ((D z.d).select z.M z.h z.hn).1 = .inr ⟨z.hs⟩) :
    program D z.d z.cap (fresh z.input) (.done (z.result D)) [] := by
  refine ⟨z.toPositive,rfl,rfl,rfl,?_⟩
  rw [Positive.staged,Positive.selection,he]
  exact ⟨z,rfl,rfl,rfl,rfl⟩

theorem Upper.call (w : Upper i)
    (he : ((D w.z.d).select w.z.M w.z.h w.z.hn).1 = .inl w.C) :
    program D w.z.d w.z.cap (fresh w.z.input) w.action [] := by
  refine ⟨w.z,rfl,rfl,rfl,?_⟩
  rw [Positive.staged,Positive.selection,he]
  exact ⟨w,rfl,rfl,rfl,rfl⟩

theorem Upper.absent (w : Upper i) :
    program D w.z.d w.z.cap (pair w.saved [false]) (.done [false]) [] := by
  let r : Return := ⟨false,w.payload,[false]⟩
  change program D w.z.d w.z.cap (pair (r.tag :: r.saved) r.answer) _ []
  rw [← r.restore]
  exact ⟨r,rfl,(w.payload,[false]),rfl,rfl⟩

theorem Residual.call (w : Residual i) :
    program D w.z.d w.z.cap
      (pair w.toUpper.saved (Solvable.reply w.z.u (some w.b))) w.action [] := by
  let r : Return := ⟨false,w.payload,true :: w.answer⟩
  change program D w.z.d w.z.cap (pair (r.tag :: r.saved) r.answer) _ []
  rw [← r.restore]
  exact ⟨r,rfl,(w.payload,true :: w.answer),rfl,w,rfl,rfl,rfl,rfl⟩

theorem Restore.finish_step (r : Restore i) :
    program D r.w.z.d r.w.z.cap (pair r.w.saved r.answer) (.done r.result) [] := by
  let t : Return := ⟨true,r.w.carry,r.answer⟩
  change program D r.w.z.d r.w.z.cap (pair (t.tag :: t.saved) t.answer) _ []
  rw [← t.restore]
  exact ⟨t,rfl,r,rfl,rfl,rfl,rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Descent
