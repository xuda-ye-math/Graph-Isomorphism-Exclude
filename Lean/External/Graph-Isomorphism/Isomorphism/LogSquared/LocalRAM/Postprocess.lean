module

public import Isomorphism.LogSquared.LocalRAM.Meeting

@[expose] public section

/-! # Reading a decoded result without inserting a new event -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Local

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.Tasks
universe u v

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.LogSquared.Wide
variable {d w u' e a b m : ℕ} {j : Internal d} {F : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    {W : Wire B (Wide.reply (F := F) (c := c) (w := w) (u := u'))}
    {P : B.Program (Wide.reply (F := F) (c := c) (w := w) (u := u'))}
    {f : Inputs F c w u'} {l : Script}
    {Y : Type} {good : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}

variable {D : Fragment (P.recall x) Y good guard mass eqns work calls}
    {spec : Y → Script → Prop}

theorem Supports.finish {Z : Type} {ok : Z → Prop} (g : Y → Z) (fee : ℕ)
    (hg : ∀ y, good y → ok (g y)) (h : Supports W P f D spec) :
    Supports W P f (D.finish g fee hg) (fun z s => ∃ y, spec y s ∧ z = g y) := by
  obtain ⟨s,log,hv⟩ := h
  refine ⟨s,log.finish g fee hg,_,hv,?_⟩
  simp only [Fragment.finish,Query.run_bind,Query.run]

theorem Reports.charge (fee : ℕ) (h : Reports W P f D l) :
    Reports W P f (D.charge fee) l := h

end GI.LogSquared.Feedback.Local
end
