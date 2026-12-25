module

public import Isomorphism.SingleExponential.Ordinary.Entry.Visible
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import Isomorphism.First.Quartic.Ordinary.Residual.Paid
public import Isomorphism.First.Quartic.Ordinary.Residual.Credit
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Cases
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Compile

@[expose] public section

/-!
# One dispatch for both kinds of prepaid visits

At an ordinary node the input contains the word for the actual top
action. At an auxiliary node the original job packet is used. The two
controllers share a root, the ordering of the replies and a bound on
local work, and they do not share a register while either is suspended.
Each bound below applies only to nodes reached with the given replies.
-/

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.Large.Linear

/-- The three auxiliary entry blocks share a polynomial price. The
separate controller charges its own calls to the four ordinary arms. -/
structure Devices where
  controller : Regular.Controller
  extra : Jobs.Kind → Block
  coefficient : ℕ
  exponent : ℕ

namespace Devices

variable (B : Devices) {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}
    {U : Installation t e hd k}

def kernels : Kernels :=
  let r := B.controller.combined
  Jobs.combine r.code B.extra r.A r.b B.coefficient B.exponent

section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

/-- Keep the six auxiliary jobs on their own reply functions. The
ordinary part includes the charge for all saved and restored words. -/
structure Local (a : Invocation U) (m N : ℕ) : Prop where
  ordinary : ∀ y : Mixed.Ticket a.R e, a.visited y →
    (a.site y).VisibleCases m B.controller N
  auxiliary : Jobs.Visible.Cases a.I a.P a.f m B.extra a.reached
    (B.coefficient * N ^ B.exponent)

def Runs (U : Installation t e hd k) (m : ℕ) : Prop :=
  ∀ (a : Invocation U) (N : ℕ), a.credit ≤ N → B.Local a m N

set_option maxHeartbeats 1000000 in
theorem visibleAt (m : ℕ) (ok : B.Runs U m) (a : Invocation U) :
    B.kernels.VisibleAt (Jobs.auxWire a.R t e hd k) a.P a.f a.he a.hm m a.credit := by
  intro N hN
  have h : 1 ≤ N := (by decide : 1 ≤ 2).trans (a.two hN)
  constructor
  · intro y hy
    exact (a.site y).visible_ordinary m B.controller N h ((ok a N hN).ordinary y hy)
  intro z hz
  exact Jobs.Visible.install _ _ _ _ _ _ rfl rfl B.coefficient B.exponent N h
    ((ok a N hN).auxiliary.all z hz)

end

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

theorem visible (m : ℕ) (ok : B.Runs U m) (a : Invocation U) :
    B.kernels.Visible (Jobs.auxWire a.R t e hd k) a.P a.f a.he a.hm m := by
  intro N hN
  apply B.visibleAt m ok a N
  change 2+d+a.j.measure+max (Scales.mk d).P (GI.Enumeration.workScale d) ≤ N
  rw [max_eq_right (GI.Enumeration.request_le_work hd)]
  have base : 2+d+a.j.measure ≤ a.limit := by unfold Invocation.limit Kernels.limit; omega
  exact (Nat.add_le_add_right base _).trans hN

set_option maxHeartbeats 1000000 in
/-- The same auxiliary wire is fixed before the oracle is quantified.
This prevents selecting a different physical format according to a
later reply. -/
theorem ready (m : ℕ) (ok : B.Runs U m) :
    B.kernels.ReadyVisible U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) (GI.Faithful.Ordinary.Frame.Enumeration.Core.dispatch U.S U.h U.active) m := by
  intro j R he entry compact hard hm L
  refine ⟨Jobs.auxWire R t e hd k, ?_⟩
  intro f hf
  exact B.visible m ok ⟨j,R,he,entry,compact,hard.unfinished,f,hf⟩

end Devices

end GI.Quartic.OrdinaryRAM
