module

public import GIReduce.Abelian.Types.Ordinary.Active
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Addresses of the two active equation branches

A principal question and a nonprincipal orbit chart retain the mixed
path computed by the issuing equation. They share the same regular
return address and a single price at the original root.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary

variable {d : ℕ} {j : Internal d}

abbrev jobs (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  (LinearSolver.jobs R t e hd k).sum (OrbitSolver.jobs R t e hd k)

abbrev work (t : Raised.Plan) (j : Internal d) :=
  t.rules.prices.work.eval (GI.Quartic.workScale d) j.measure

abbrev calls (t : Raised.Plan) (j : Internal d) :=
  t.rules.prices.calls.eval (Scales.mk d).P j.measure

variable {R : Frame j} {t : Raised.Plan} {e k : ℕ} {hd : 5 ≤ d}

abbrev LinearAction (z : (LinearSolver.jobs R t e hd k).Job) :=
  ∀ go : Mixed.Respond R t e (jobs R t e hd k) (.inr (.inl z)),
    Branch.Action go (work t j) (calls t j)

abbrev OrbitAction (z : (OrbitSolver.jobs R t e hd k).Job) :=
  ∀ go : Mixed.Respond R t e (jobs R t e hd k) (.inr (.inr z)),
    Branch.Action go (work t j) (calls t j)

def auxiliary
    (linear : ∀ z : (LinearSolver.jobs R t e hd k).Job, LinearAction (t := t) z)
    (orbit : ∀ z : (OrbitSolver.jobs R t e hd k).Job, OrbitAction (t := t) z) :
    ∀ z (go : Mixed.Respond R t e (jobs R t e hd k) (.inr z)),
      Branch.Action go (work t j) (calls t j)
  | .inl x => linear x
  | .inr x => orbit x

end GI.Faithful.Ordinary.Frame.Quartic
