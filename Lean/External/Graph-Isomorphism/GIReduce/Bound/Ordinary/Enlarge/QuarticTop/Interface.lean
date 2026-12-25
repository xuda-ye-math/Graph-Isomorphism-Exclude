module

public import GIReduce.Bound.Height.Equations.Top
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Top equations with quartic local work

The request type and request count retain the original short scale.
Only the work performed inside the affine solver uses the quartic scale.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d}

structure EquationTop (F : Frame j) (hd : 5 ≤ d) (k : ℕ) (q : Rules) (u v : Monomial) where
  run : ∀ x : Call F hd k, ∀ t : Ticket.Top x, F.ShortProgram q t.frame.Raw
  valid : ∀ x t f, ValidShort f (run x t) → t.job.Good ((run x t).run f)
  priced : ∀ x t f, (run x t).localCost f ≤ u.eval (GI.Quartic.workScale d) j.measure ∧
    ((run x t).requests f).length ≤ v.eval (Scales.mk d).P j.measure

end GI.Faithful.Ordinary.Frame.Quartic
