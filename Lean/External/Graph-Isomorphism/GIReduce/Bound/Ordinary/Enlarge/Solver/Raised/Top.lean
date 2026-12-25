module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Direct

@[expose] public section

/-!
# A root-scoped service for elementary top questions

The service runs on exactly the top branch of the elementary
test. It has no access to recursive callbacks. A local algorithm
can supply it by a bridge when a bridge is available.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ} {hd : 5 ≤ d}


structure TopService (R : Frame j) (F : Frame u) (c : Rules) (hd : 5 ≤ d)
    (k work calls : ℕ) where
  run : ∀ x : Call F hd k, ∀ t : Ticket.Top x, R.ShortProgram c t.frame.Raw
  valid : ∀ x t f, ValidShort f (run x t) → t.job.Good ((run x t).run f)
  priced : ∀ x t f, (run x t).localCost f ≤ work ∧ ((run x t).requests f).length ≤ calls

def TopService.lift {q : Rules} {v w : Monomial}
    (T : F.EquationTop hd k q v w) (D : R.Bridge F c q) :
    TopService R F c hd k (v.eval (Scales.mk d).F u.measure)
      (w.eval (Scales.mk d).P u.measure) where
  run x t := D.lift (T.run x t)
  valid x t f hf := by
    rw [D.run]
    exact T.valid x t _ (D.valid f _ hf)
  priced x t f := by
    rw [D.cost,D.length]
    exact T.priced x t _

def TopService.widen {v w : ℕ} (T : TopService R F c hd k work calls)
    (hw : work ≤ v) (hc : calls ≤ w) : TopService R F c hd k v w where
  run := T.run
  valid := T.valid
  priced x t f := ⟨(T.priced x t f).1.trans hw,(T.priced x t f).2.trans hc⟩

end Raised

end GI.Faithful.Ordinary.Frame
