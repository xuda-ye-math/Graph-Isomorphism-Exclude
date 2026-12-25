module

public import GIReduce.Bound.Enumeration.Ordinary.Budget
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Residual.Controller
public import Isomorphism.Quartic.Model.Reduced.Visible

@[expose] public section

/-!
# Installing one visible controller at all degrees

The degree may affect the count of table calls. It does not enter
the exit exponent, the register budget, the program or its local
prices. The program is fixed before the degree and all replies.
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming GI.Quartic.OrdinaryRAM.Timing

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.Bound GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan budgeted core bounds)

namespace Devices

/-- Expose the active actions before specializing the rate family.
This avoids reducing the entire implementation of the dispatcher. -/
theorem installed (B : Devices) {u : ℕ → Frame.Raised.Plan} {k : ℕ}
    (main : GI.CFSG.Factors) (get : Sources u k)
    (m d : ℕ) (hd : 5 ≤ d) (run : B.Runs (install main get d hd) m) :
    let S := core (u d) k main hd
    let h := bounds (u d) k
    B.kernels.ReadyVisible S h (Frame.Enumeration.Core.top S) (Frame.Enumeration.Core.dispatch S h (actions get d hd)) m := by
  have answer := B.ready m run
  rw [installed_active] at answer
  exact answer

end Devices

namespace Components

variable (base : Frame.Raised.Plan) (k : ℕ) (find w : Monomial)
    (r : Tables.Rates) (c : ℕ → Monomial)

abbrev tariff (d : ℕ) :=
  budgeted base k find w (c d) r

/-- The model overwrites its structural exponent and the mixed path
bound independently of the allowance for table calls. -/
theorem exitPower_eq (d : ℕ) :
    Invocation.exitPower (plan (tariff base k find w r c d) k) =
      Invocation.exitPower (plan base k) := rfl

variable (main : GI.CFSG.Factors)
    (get : Sources (tariff base k find w r c) k)
    (B : Components) (W : Large.Linear.Engine.Traversal) (m : ℕ)

def Implements {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime] : Prop :=
  ∀ d (hd : 5 ≤ d), B.Serves W m (Invocation.exitPower (plan base k))
    (install main get d hd)

abbrev concrete :=
  (B.devices W m (Invocation.exitPower (plan base k))).kernels

private theorem service (ok : Implements base k find w r c main get B W m)
    (d : ℕ) (hd : 5 ≤ d) :
    (B.devices W m (Invocation.exitPower (plan base k))).Runs (install main get d hd) m :=
  B.runs W m (Invocation.exitPower (plan base k))
    (U := install main get d hd) (exitPower_eq base k find w r c d) (ok d hd)

theorem funded (ok : Implements base k find w r c main get B W m) :
    (concrete base k B W m).FundedVisible base k find w r main c (actions get) m := by
  intro d hd
  exact (B.devices W m (Invocation.exitPower (plan base k))).installed main get m d hd
    (service base k find w r c main get B W m ok d hd)

end Components

end GI.Quartic.OrdinaryRAM
