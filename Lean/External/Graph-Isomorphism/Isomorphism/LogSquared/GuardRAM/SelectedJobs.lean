module

public import Isomorphism.LogSquared.GuardRAM.Residual
public import GIReduce.Bound.LogSquared.Selected.Install

@[expose] public section

/-! # The selected service uses the verified vector continuation -/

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

variable (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    {a b p m : ℕ} (hf : fee ≤ Cost.workFee j b) (hd : 5 ≤ d)
    (hwk : Hierarchy.comparisonWork r e w a b ≤ p)
    (hcl : Hierarchy.comparisonCalls r e w ≤ m)


theorem correct_install
    (S : Residual R e hd (VectorEntry.extra R e) (Early.rules e w A C) w u a p m)
    (ok : VectorEntry.Kept S) :
    VectorEntry.Correct (install main A C hw hu fee r he hf hd hwk hcl S) :=
  ⟨ok.compare,ok.probe,ok.rest⟩

end GI.LogSquared.Wide.Selected
end
