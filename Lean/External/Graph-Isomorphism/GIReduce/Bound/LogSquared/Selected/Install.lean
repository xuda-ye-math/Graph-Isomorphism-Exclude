module

public import GIReduce.Bound.LogSquared.Selected.Price

@[expose] public section

/-!
# All selected matches supplied by the same table controller
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open GI.Faithful.Ordinary.Elementary Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
universe i
variable {d w u N e work calls : ℕ} {j : Internal d} {c : Rules} {hd : 5 ≤ d}
    {R : Frame j} {X : Tariff.Auxiliary.{i}} (main : GI.CFSG)

open Cost

structure Residual (R : Frame j) (e : ℕ) (hd : 5 ≤ d) (X : Tariff.Auxiliary.{i})
    (c : Rules) (w u a b m : ℕ) where
  compare : ∀ (v : Principal.Packet R e hd) z x y h
    (go : Stages.Route v X c w u (.compare z x y) h),
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m))
  probe : ∀ (v : Principal.Packet R e hd) z h (go : Stages.Route v X c w u (.probe z) h),
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m))
  rest : ∀ (v : X.Job) (go : Stages.At R e hd X c w u (.inr (.inr v))),
    Wide.Action go (workFee j (coefficient e a b)) (limit j (Cost.requests e m))


variable (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    {a b p m : ℕ} (hf : fee ≤ Cost.workFee j b) (hd : 5 ≤ d)
    (hwk : Hierarchy.comparisonWork r e w a b ≤ p)
    (hcl : Hierarchy.comparisonCalls r e w ≤ m)

def install (S : Residual R e hd X (Early.rules e w A C) w u a p m) :
    Stages.Services R e hd X (Early.rules e w A C) w u a p m where
  mark v go hs :=
    (marked main (Early.ready R A C hw hu) (Hierarchy.atOrigin fee main he r hd hf) fee v go hs).price
      ((room_price r hf a).trans (Cost.embed hwk hwk)) ((call_price r).trans (Joined.more hcl))
  panel v b₀ a₀ ha h go hb hs :=
    (linear main (Early.ready R A C hw hu) (Hierarchy.atOrigin fee main he r hd hf)
      fee v b₀ a₀ ha h go hb hs).price
      ((room_price r hf a).trans (Cost.embed hwk hwk)) ((call_price r).trans (Joined.more hcl))
  compare := S.compare
  probe := S.probe
  rest := S.rest

end GI.LogSquared.Wide.Selected
end
