module

public import Isomorphism.LogSquared.CarrierRAM.Dispatch
public import Isomorphism.LogSquared.CarrierRAM.Compact
public import Isomorphism.LogSquared.GuardRAM.Entries

@[expose] public section

/-! # Bounding the concrete vector and chart replies along the realized trace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula

open GI.Faithful.Ordinary.Elementary GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d}

open GI.LogSquared.CoreRAM
variable (main : GI.CFSG) (v : Wide.Principal.Packet R e hd)
    (a : v.item.task.Label v.frame)

include main

theorem comparison (x y : GI.FiniteAlgebra.Solvable.part a)
    (h : Track.Reaches R e (show Wide.Principal.Question v.item v.live from .compare a x y).state)
    (ho : v.item.task.Ordered)
    (r : (Stages.replace v (.compare a x y) h).question.Reply)
    (ok : (Stages.replace v (.compare a x y) h).question.Good r) :
    Within (Cost.extent j e) (Wire.LinearPlay.packet (Stages.replace v (.compare a x y) h)) r := by
  have site := Site.comparison v ho a x y h
  exact vector main (v.item.task.comparisonInput v.frame v.item.inside v.live v.exact a)
    site.bounds site.roots site.path x y r ok.2

theorem probe (h : Track.Reaches R e (show Wide.Principal.Question v.item v.live from .probe a).state)
    (ho : v.item.task.Ordered) (r : (Stages.replace v (.probe a) h).question.Reply)
    (ok : (Stages.replace v (.probe a) h).question.Good r) :
    Within (Cost.extent j e) (Wire.LinearPlay.packet (Stages.replace v (.probe a) h)) r := by
  have site := Site.kernel v ho a h
  let unit := (1 : (GI.Abelian.Types.component a).operators)
  exact vector main (v.item.task.kernelInput v.frame v.item.inside v.live a)
    site.bounds site.roots site.path unit unit r ok.2

end GI.LogSquared.Wide.VectorEntry.Carrier
end
