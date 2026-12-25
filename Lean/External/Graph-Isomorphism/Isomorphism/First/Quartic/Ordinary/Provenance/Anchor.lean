module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.Ordinary.Residual.Invocation
public import Isomorphism.Quartic.Model.Entry.Key

@[expose] public section

/-!
# Pointwise lifts along the actual mixed path

An arbitrary ticket records numerical descent. It need not carry the
coordinate identity of the kernel lifts. The initial frame satisfies
that identity by its entry construction. To propagate it, the two
sorts of nodes are checked only on the children in their trace.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}
    {j : Internal d} {R : Frame j} {X : Tariff.Auxiliary.{u}}

def Anchor (R : Frame j) (e : ℕ) {X : Tariff.Auxiliary.{u}} (extra : X.Job → Prop) :
    (Mixed.family R e X).Node → Prop :=
  Sum.elim (fun y : Mixed.Ticket R e => FrameTable.Pointwise y.frame) extra

namespace Invocation

variable {U : Installation t e hd k} (a : Invocation U) (extra : a.X.Job → Prop)

abbrev anchored := Anchor a.R e (X := a.X) extra

def OrdinaryStep : Prop :=
  ∀ y : Mixed.Ticket a.R e, a.visited y → FrameTable.Pointwise y.frame →
    ∀ w ∈ a.P.trace (.inl y) a.f,
      a.anchored extra ((Mixed.family a.R e a.X).next (.inl y) w)

def AuxiliaryStep : Prop :=
  ∀ z : a.X.Job, a.reached z → extra z →
    ∀ w ∈ a.P.trace (.inr z) a.f,
      a.anchored extra ((Mixed.family a.R e a.X).next (.inr z) w)

theorem path_anchor (ordinary : a.OrdinaryStep extra) (auxiliary : a.AuxiliaryStep extra)
    {x : (Mixed.family a.R e a.X).Node} (hx : Reach a.P a.f a.root x) :
    a.anchored extra x := by
  induction hx with
  | root => exact Large.Entry.pointwise a.entry
  | @next x hx y hy ih =>
    change Mixed.Ticket a.R e ⊕ a.X.Job at x
    cases x with
    | inl u => exact ordinary u hx ih y hy
    | inr z => exact auxiliary z hx ih y hy

theorem pointwise_of_steps (ordinary : a.OrdinaryStep extra) (auxiliary : a.AuxiliaryStep extra)
    {y : Mixed.Ticket a.R e} (hy : a.visited y) : FrameTable.Pointwise y.frame :=
  a.path_anchor extra ordinary auxiliary hy

end Invocation

end GI.Quartic.OrdinaryRAM
