module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Assembly.Node

@[expose] public section

/-!
# Local obligations for one root

Direct ordinary children, the upper quotients and the early
restorations have no algorithmic obligations in this structure.
An implementation supplies the two remaining kinds of ordinary
continuation and one local step on each auxiliary presentation.
Both receive the same typed family of recursive callbacks.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Tariff

open GI.Bound GI.Tasks GI.Faithful.Inflated

universe i

variable {d k : ℕ} {j : Internal d} {R : Frame j} {t : Tariff} {hd : 5 ≤ d}


abbrev Respond (R : Frame j) (t : Tariff) (X : Auxiliary.{i}) (z : Node R t X) :=
  (family R t X).Calls (fun y : R.Request t.rules => y.val.Reply) z

structure Controller (R : Frame j) (t : Tariff) (hd : 5 ≤ d) (k : ℕ) where
  X : Auxiliary.{i}
  regular : ∀ (y : t.Place R) (go : Respond R t X (.ordinary y)),
    Services.Residual go y.frame y.exact hd k
  extra : ∀ z (go : Respond R t X (.extra z)),
    Branch.Action go (t.rules.prices.work.eval (Scales.mk d).F j.measure)
      (t.rules.prices.calls.eval (Scales.mk d).P j.measure)

namespace Controller

variable (D : Controller R t hd k) (S : t.Services hd k)

def actions : Branch.Actions R t.rules (family R t D.X)
  | .ordinary y,go =>
    S.ordinary y.current (S.ports D.X y) (D.regular y go) rfl rfl rfl (fun _ h => h)
  | .extra z,go => D.extra z go

def execution (he : R.Exact) (hm : 0 < R.taskMass)
    (hy : (packetPower t.a).eval (Scales.mk d).P j.measure ≤
      t.domain.eval (Scales.mk d).P j.measure) : R.Execution t.rules :=
  let x := S.initial R he hm hy
  (D.actions S).execution (Node.ordinary x) rfl rfl rfl (fun _ h => h)

end Controller

end GI.Faithful.Ordinary.Frame.Tariff
