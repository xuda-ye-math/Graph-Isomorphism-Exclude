module

public import Isomorphism.LogSquared.LocalRAM.RowPlans

@[expose] public section

/-!
# From a shortened physical comparison to the two projections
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

open GI.LogSquared.Wide.Wire

theorem short_trace (hd : 5 ≤ d) (size : ℕ)
    (init : Option (Bilateral.Initial z s) → Script → Prop)
    (hi : init (C.body.run f) (events C.body f (outside W f)))
    {scripts : Wide.Rows.Ticket s z → Script}
    (ok : ∀ q, Reports W P f (L q) (scripts q) ∧
      Exit.Matches ((Bilateral.early hd size z s).target q) ((L q).body.run f) (scripts q)) :
    Supports W P f (Wide.Rows.fragment main C L fee) ((Bilateral.early hd size z s).Accepts init) := by
  refine ⟨_,first_log main C L fee (scripts := scripts) (fun q _ => (ok q).1),_,_,hi,
    (fun q => (L q).body.run f),scripts,(fun q _ => (ok q).2),?_,?_⟩
  · rw [(first_fields main C L fee).1,C.run,Comparison.attempt,GI.Quartic.OrdinaryRAM.Regular.Comparison.Early.result]
    rfl
  · rw [Comparison.log,Comparison.attempt,GI.Quartic.OrdinaryRAM.Regular.Comparison.Early.requests]
    rfl

end GI.LogSquared.Feedback.Local
end
