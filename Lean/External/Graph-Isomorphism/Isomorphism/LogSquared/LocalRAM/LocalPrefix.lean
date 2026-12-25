module

public import Isomorphism.LogSquared.LocalRAM.Fragment
public import GIReduce.Bound.LogSquared.Joined.Bind

@[expose] public section

/-! # Adding a local prefix preserves every child and prepends its physical events -/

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

variable {Z : Type} {done : Z → Prop} {a₀ b₀ : ℕ}

theorem Reports.prefix (test : Dialogue F c w u' Y) (ok : ∀ f, Checks f test → good (test.run f))
    (bound : ∀ f, test.localCost f ≤ a₀ ∧ (test.requests f).length ≤ b₀)
    (next : ∀ v, Fragment (P.recall x) Z (fun w => good v → done w) True mass 0 work calls)
    (h : Reports W P f (next (test.run f)) l) :
    Reports W P f (Fragment.afterLocal (P.recall x) test good ok bound next)
      (events test f (outside W f) ++ l) := by
  unfold Reports Capture
  rw [Fragment.afterLocal,Query.requests_bind]
  exact Record.append (Capture.external (W := W) (P := P) (x := x) test) h

theorem Reports.local_done (z : Z) (hz : done z) :
    Reports W P f (Fragment.locallyDone (mass := mass) (work := work) (calls := calls)
      (P.recall x) z hz) [] := by
  exact Record.nil

end GI.LogSquared.Feedback.Local
end
