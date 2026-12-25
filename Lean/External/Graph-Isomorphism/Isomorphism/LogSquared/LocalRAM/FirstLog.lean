module

public import Isomorphism.LogSquared.LocalRAM.RowPreserve

@[expose] public section

/-!
# Short comparison followed by the exact list of row restorations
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

open GI.Faithful.Linked

variable {g : Internal d} {R : Frame g} {p n : ℕ} {s : R.Stage false}
    {z : GeneratorCoset (g.cover.group × g.cover.group)}
    (main : GI.CFSG)
    (C : Comparison (Wide.Rows.left s z) (Wide.Rows.right s z) (Wide.Rows.shift s z) F c w u' p n)
    (L : ∀ q : Wide.Rows.Ticket s z, Restore (P.recall x) (Wide.Rows.left s z)
      (Wide.Rows.right s z) work calls q)
    (fee : ℕ)

theorem first_log {scripts : Wide.Rows.Ticket s z → Script}
    (ok : ∀ q ∈ C.log L fee f, Reports W P f (L q) (scripts q)) :
    Reports W P f (Wide.Rows.fragment main C L fee)
      (events C.body f (outside W f) ++ (C.log L fee f).flatMap scripts) := by
  unfold Reports Capture
  rw [(first_fields main C L fee).1,(first_fields main C L fee).2,C.requests]
  exact Record.append (Capture.external (W:=W) (P:=P) (f:=f) (x:=x) C.body)
    (Record.flatten _ (v := fun q => (L q).visits f)
      (q := fun q => (L q).body.requests f) ok)

end GI.LogSquared.Feedback.Local
end
