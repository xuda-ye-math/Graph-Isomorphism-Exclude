module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.Ordinary.Residual.Assembly
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Upper

@[expose] public section

/-!
# The upper arm with a degree-independent tariff

The test, the forward traversal and the decoder run on the visible
input. Its size is measured against the credit of the root. No choice
of a new exponent is made at a descendant.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.Large.Linear

namespace Invocation

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}

theorem exitPower_pos (t : Raised.Plan) : 0 < exitPower t := by
  unfold exitPower
  omega

set_option maxHeartbeats 1000000 in
theorem upper (a : Invocation U) (y : Mixed.Ticket a.R e) (W : Engine.Traversal)
    (m p N : ℕ) (hN : a.credit ≤ N) (hp : exitPower t = p) (c : Regular.Controller)
    (hc : c.arm .upper = (Regular.Exit.engine W m p).routine m) :
    (a.site y).VisibleUpper m c N := by
  have hn := a.two hN
  have le : N ≤ N ^ p := Nat.le_self_pow (hp ▸ (exitPower_pos t).ne') N
  exact (a.site y).visible_upper W m p c N ((by decide : 1 ≤ 2).trans hn)
    (hn.trans le) ((a.degree_bound hN).trans le) ((a.scale_bound hN).trans le)
    ((a.measure_bound hN).trans le) (fun x => hp ▸ a.exit_bound y x hN) a.hf hc

end Invocation

/-- Supply the three nonterminal arms and the control loop. The
terminal arm is fixed by the normal-chain implementation. -/
structure Components where
  layers : Regular.Routine
  early : Regular.Routine
  late : Regular.Routine
  active : Regular.Routine
  extra : Jobs.Kind → Block
  coefficient : ℕ
  exponent : ℕ

namespace Components

variable (B : Components) (W : Engine.Traversal) (m p : ℕ)

def controller : Regular.Controller where
  layers := B.layers
  arm
    | .upper => (Regular.Exit.engine W m p).routine m
    | .early => B.early
    | .late => B.late
    | .active => B.active

def devices : Devices :=
  ⟨B.controller W m p,B.extra,B.coefficient,B.exponent⟩

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}

/-- Each condition uses the replies, saved state and scheduling order
of this invocation. The upper arm is supplied in `runs`. -/
structure At (a : Invocation U) (N : ℕ) : Prop where
  layers : ∀ y : Mixed.Ticket a.R e, a.visited y →
    (a.site y).VisibleLayers m Regular.visibleFormat (B.controller W m p) N
  rows : ∀ y : Mixed.Ticket a.R e, a.visited y →
    (a.site y).VisibleComparisons m (B.controller W m p) N
  active : ∀ y : Mixed.Ticket a.R e, a.visited y →
    (a.site y).VisibleEquations m (B.controller W m p) N
  extra : Jobs.Visible.Cases a.I a.P a.f m B.extra a.reached
    (B.coefficient * N ^ B.exponent)

def Serves (U : Installation t e hd k) : Prop :=
  ∀ (a : Invocation U) (N : ℕ), a.credit ≤ N → B.At W m p a N

theorem runs (hp : Invocation.exitPower t = p) (ok : B.Serves W m p U) :
    (B.devices W m p).Runs U m := by
  intro a N hN
  have h := ok a N hN
  refine ⟨?_,h.extra⟩
  intro y hy
  exact ⟨h.layers y hy,a.upper y W m p N hN hp (B.controller W m p) rfl,
    h.rows y hy,h.active y hy⟩

end Components

end GI.Quartic.OrdinaryRAM
