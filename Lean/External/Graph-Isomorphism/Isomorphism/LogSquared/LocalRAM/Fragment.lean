module

public import Isomorphism.LogSquared.LocalRAM.Query
public import GIReduce.Bound.LogSquared.Wide.Controller

@[expose] public section

/-!
# Reading the callback list of a single fragment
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

def Reports (W : Wire B (Wide.reply (F := F) (c := c) (w := w) (u := u')))
    (P : B.Program (Wide.reply (F := F) (c := c) (w := w) (u := u')))
    (f : Inputs F c w u')
    (D : Fragment (P.recall x) Y good guard mass eqns work calls) (l : Script) : Prop :=
  Capture W P f x D.body (D.visits f) l

theorem direct_reports (p : B.Port x Y good mass) :
    Reports W P f (Wide.direct (P.recall x) p guard eqns work calls)
      [(true :: W.input (B.next x p.child),W.result P f (B.next x p.child))] := by
  simp only [Reports,Capture,Wide.direct,Query.requests_bind,Query.requests,List.append_nil]
  exact .child _

variable {D : Fragment (P.recall x) Y good guard mass eqns work calls}

theorem Reports.finish {Z : Type} {ok : Z → Prop}
    (h : Reports W P f D l) (g : Y → Z) (fee : ℕ) (hg : ∀ y, good y → ok (g y)) :
    Reports W P f (D.finish g fee hg) l := by
  simp only [Reports,Capture,Fragment.finish,Query.requests_bind,Query.requests,List.append_nil]
  exact h

theorem Reports.price {a b : ℕ} (h : Reports W P f D l)
    (ha : work ≤ a) (hb : calls ≤ b) :
    Reports W P f (D.price ha hb) l := h

theorem Reports.adapt {new : Prop} {m k : ℕ} (h : Reports W P f D l)
    (hg : new → guard) (hm : mass ≤ m) (hk : eqns ≤ k) :
    Reports W P f (D.adapt hg hm hk) l := h

end GI.LogSquared.Feedback.Local
end
