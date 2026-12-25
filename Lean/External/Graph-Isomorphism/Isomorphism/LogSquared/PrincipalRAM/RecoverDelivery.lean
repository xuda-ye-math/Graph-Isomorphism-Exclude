module

public import Isomorphism.LogSquared.PrincipalRAM.Bridge
public import Isomorphism.LogSquared.PrincipalRAM.Delivery

@[expose] public section

/-! # The marked records give the exact hypotheses of the sparse player -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
attribute [local instance] Task.typeDecidable Task.typeFintype
open Layers

variable {p : Sweep.Port}

def recover (z : Origin)
    (D : LinearPlay.Delivery z.q z.active z.x.ht z.v z.x.m p) : Delivery z.toSource where
  answer := D.ans
  path := D.script
  port := p
  table := D.tables
  small := D.short
  probe := by
    obtain ⟨b,hb,eq⟩ := D.children (.probe z.base)
    refine ⟨b,?_,eq⟩
    rw [← z.probe_reply z.base b]
    exact hb
  preliminary := by
    intro b v hv
    obtain ⟨c,hc,eq⟩ := D.children (.preliminary b v hv)
    refine ⟨c,?_,eq⟩
    rw [← z.reply_eq b c]
    exact hc
  compare := by
    intro a x y
    obtain ⟨b,hb,eq⟩ := D.children (.compare a x y)
    exact ⟨b,hb,eq⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
end
