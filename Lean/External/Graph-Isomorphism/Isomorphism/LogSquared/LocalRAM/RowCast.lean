module

public import Isomorphism.LogSquared.LocalRAM.Preserve

@[expose] public section

/-!
# The first row goal changes no observable field

The comparison is phrased in terms of the projected alphabet. The
dispatcher casts its answer predicate to the original goal. Both
the dialogue and the chronological children survive that cast.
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

theorem cast_body {other : Y → Prop}
    (D : Fragment (P.recall x) Y good guard mass eqns work calls)
    (h : other = good)
    (eq : Fragment (P.recall x) Y other guard mass eqns work calls =
      Fragment (P.recall x) Y good guard mass eqns work calls) :
    (show Fragment (P.recall x) Y other guard mass eqns work calls from eq.mpr D).body = D.body ∧
    (show Fragment (P.recall x) Y other guard mass eqns work calls from eq.mpr D).visits = D.visits := by
  subst other
  exact ⟨rfl,rfl⟩

variable {g : Internal d} {R : Frame g} {p n : ℕ} {s : R.Stage false}
    {z : GeneratorCoset (g.cover.group × g.cover.group)}
    (main : GI.CFSG)
    (C : Comparison (Wide.Rows.left s z) (Wide.Rows.right s z) (Wide.Rows.shift s z) F c w u' p n)
    (L : ∀ q : Wide.Rows.Ticket s z, Restore (P.recall x) (Wide.Rows.left s z)
      (Wide.Rows.right s z) work calls q)
    (fee : ℕ)

theorem first_fields :
    (Wide.Rows.fragment main C L fee).body = C.program L fee ∧
    (Wide.Rows.fragment main C L fee).visits = C.visits L fee := by
  unfold Wide.Rows.fragment
  apply cast_body
  exact funext fun y => congrArg (fun target => values y = target) (Marks.goal false s z).symm

end GI.LogSquared.Feedback.Local
end
