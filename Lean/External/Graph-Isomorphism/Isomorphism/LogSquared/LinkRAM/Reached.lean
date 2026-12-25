module

public import Isomorphism.LogSquared.LinkRAM.Projection

@[expose] public section

/-! # Support obligations only for the outcome selected by the physical screen -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Link

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Tasks GI.Bound
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM
open GI.Faithful.Ordinary.Frame
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open Track Equations
variable {g : Internal x.d} {H : Frame g} {k work calls : ℕ}
    (q : GI.LogSquared.Affine.Raw.Item H x.hd)
    (spec : q.Reply → Script → Prop)

variable {aa bb t : ℕ} (A : GI.LogSquared.Affine.Irreducible x.d k)
    (ha : GI.LogSquared.Affine.Priced A aa bb)
    (hg : g.measure ≤ Cost.extent x.j l ^ 10)

structure Reached
    (next : Equations.Remaining go x.hd H k (Cost.workFee x.j t) calls) : Prop where
  compact : ∀ hs : Fits q k, spec (Equations.small q A hs).1.answer []
  stopped : ¬ Fits q k → ∀ a, (screen q).out = .inl a → spec a.answer []
  wide : ∀ (hl : ¬ Fits q k) t, (screen q).out = .inr t →
    Supported N h E P f e z extra (next q (Equations.request q ⟨hl,t.2.down⟩ t.1)) spec

theorem confirm
    (next : Equations.Remaining go x.hd H k (Cost.workFee x.j t) calls)
    (hr : Equations.exponent l aa bb t ≤ b)
    (ready : Reached N h E P f e z extra q spec A next) :
    Supported N h E P f e z extra
      ((Equations.route go A ha hg next q).price (Cost.embed hr hr) le_rfl) spec :=
  (route_case N h E P f e z extra q spec A ha hg next ready.compact ready.stopped
    ready.wide).price (Cost.embed hr hr) le_rfl

end GI.LogSquared.Wide.Wire.Job.Link
end
