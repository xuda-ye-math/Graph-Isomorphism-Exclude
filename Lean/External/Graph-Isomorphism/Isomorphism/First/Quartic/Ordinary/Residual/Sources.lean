module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Residual.Invocation

@[expose] public section

/-!
# A common supply of active solvers

The rate plan may depend on the degree. The classification, the
finite program and the type of each question remain uniform across
these plans. This includes the constant-plan model.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width core bounds)

abbrev Sources (base : ℕ → Frame.Raised.Plan) (k : ℕ) :=
  ∀ d (hd : 5 ≤ d), Roots (plan (base d) k) (width (base d) k) hd k

variable {base : ℕ → Frame.Raised.Plan} {k : ℕ} (main : GI.CFSG.Factors)
    (get : Sources base k)

def install (d : ℕ) (hd : 5 ≤ d) :
    Installation (plan (base d) k) (width (base d) k) hd k :=
  ⟨core (base d) k main hd,bounds (base d) k,get d hd⟩

def actions (d : ℕ) (hd : 5 ≤ d) :
    Frame.Enumeration.Active (plan (base d) k) (width (base d) k) hd k :=
  Frame.Enumeration.Inputs.active (fun R => Frame.Quartic.fullAttachments R
    (plan (base d) k) (width (base d) k)) (get d hd)

theorem installed_active (d : ℕ) (hd : 5 ≤ d) :
    (install main get d hd).active = actions get d hd := rfl

end GI.Quartic.OrdinaryRAM
