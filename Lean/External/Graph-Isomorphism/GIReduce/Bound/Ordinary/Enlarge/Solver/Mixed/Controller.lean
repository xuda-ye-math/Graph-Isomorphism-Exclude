module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Branch

@[expose] public section

/-!
# Controllers that need only reachable presentations

The regular interface receives the actual path certificate and
can pass it through the active equations. Re-entry accepts a
compressed ordinary child with its mixed edge, independently
of any already postulated bounds on later ordinary descendants.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

universe i

variable {t : Raised.Plan} {hd : 5 ≤ d} {k : ℕ}

structure Controller (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  X : Tariff.Auxiliary.{i}
  regular : ∀ (y : Ticket R e) (go : Respond R t e X (.inl y)),
    Raised.Plan.Services.Residual go y.frame y.exact hd k
  extra : ∀ z (go : Respond R t e X (.inr z)),
    Branch.Action go (t.rules.prices.work.eval (Scales.mk d).F j.measure)
      (t.rules.prices.calls.eval (Scales.mk d).P j.measure)

namespace Controller

variable (D : Controller R t e hd k) (S : t.Services hd k) (price : Budget t e)

def actions (hr : R.Exact) : Branch.Actions R t.rules (family R e D.X)
  | .inl y,go => S.ordinary hr (y.scope S price) (y.ports price S D.X)
      (D.regular y go) rfl rfl rfl (fun _ h => h)
  | .inr z,go => D.extra z go

def execution (he : R.Exact) (hm : 0 < R.taskMass) : R.Execution t.rules :=
  let x := Ticket.initial (e := e) R he hm
  (D.actions S price he).execution (Sum.inl x) rfl rfl rfl (fun _ h => h)

end Controller

def resumePort {X : Tariff.Auxiliary.{i}} (z : Ticket R e ⊕ X.Job) {x : State}
    (h : Reached R e x) (hl : (family R e X).label z = x.label)
    (F : Frame u) (he : F.Exact) (hm : 0 < F.taskMass) (hc : u.Compact)
    (s : Edge d (factor d e) x (ordinary F)) :
    (family R e X).Port z u.Reply u.Good F.taskMass :=
  returnPort z (Ticket.resume h F he hm hc s) (hl.symm ▸ s.step)

end Mixed

end GI.Faithful.Ordinary.Frame
