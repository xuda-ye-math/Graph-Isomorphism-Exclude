module

public import Isomorphism.LogSquared.LocalRAM.Restore

@[expose] public section

/-!
# Joint semantic and bit witnesses for a leg

Keep a single existential script through each adjustment of a budget.
This avoids comparing the numerical bounds when reading an answer.
-/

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


def Supports (W : Wire B (Wide.reply (F := F) (c := c) (w := w) (u := u')))
    (P : B.Program (Wide.reply (F := F) (c := c) (w := w) (u := u')))
    (f : Inputs F c w u')
    (D : Fragment (P.recall x) Y good guard mass eqns work calls)
    (spec : Y → Script → Prop) : Prop :=
  ∃ s, Reports W P f D s ∧ spec (D.body.run f) s

variable {D : Fragment (P.recall x) Y good guard mass eqns work calls}
    {spec : Y → Script → Prop}

theorem Supports.price (h : Supports W P f D spec) (ha : work ≤ a) (hb : calls ≤ b) :
    Supports W P f (D.price ha hb) spec := by
  obtain ⟨s,log,ok⟩ := h
  exact ⟨s,log.price ha hb,ok⟩

theorem Supports.adapt {new : Prop} {k : ℕ} (h : Supports W P f D spec)
    (hg : new → guard) (hm : mass ≤ m) (hk : eqns ≤ k) :
    Supports W P f (D.adapt hg hm hk) spec := by
  obtain ⟨s,log,ok⟩ := h
  exact ⟨s,log.adapt hg hm hk,ok⟩

theorem Supports.imp {other : Y → Script → Prop} (h : Supports W P f D spec)
    (more : ∀ y s, spec y s → other y s) :
    Supports W P f D other := by
  obtain ⟨s,log,ok⟩ := h
  exact ⟨s,log,more _ _ ok⟩

end GI.LogSquared.Feedback.Local
end
