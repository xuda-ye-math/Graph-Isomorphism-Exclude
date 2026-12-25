module

public import Isomorphism.LogSquared.GuardRAM.Roster
public import GIReduce.Bound.LogSquared.Synchronized.Action

@[expose] public section

/-! # Every return from the attachment service is an ordered ordinary frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
open GI.LogSquared.Wide.Synchronized

variable (h : a.gate) (main : GI.CFSG) (hd : 5 ≤ d) (U : Early.Space R c l t n e)
    (T : TablesAt R c l t n work calls) (b fee : ℕ)
    {localWork localCount : ℕ}
    (budget : returnCost j e b + fee + fee ≤ localWork)
    (room : Selected.cost (Early.degree j e) fee work ≤ localWork)
    (one : 1 ≤ localCount)
    (count : Focused.Route.count (Early.degree j e) (Early.degree j e) calls ≤ localCount)
    (go : VectorEntry.At R e hd c l t (.inr a))


local notation "vis" => Stages.Only (Stages.jobs R e hd (extra R e))
  (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))

theorem only_compare (z : GeneratorCoset (a.parent.problem.visible a.system).range)
    (f : Inputs R c l t) :
    vis ((a.compare h main hd U T b fee budget room one count go z).visits f) := by
  unfold compare
  apply Synchronized.only_run

theorem only_next (z : a.Projected) (f : Inputs R c l t) :
    vis ((a.next h main hd U T b fee budget room one count go z).visits f) := by
  cases z with
  | none => exact Stages.nil_only _ _
  | some z => exact a.only_compare h main hd U T b fee budget room one count go z f

theorem only_action (f : Inputs R c l t) :
    vis ((a.action main hd U T b fee budget room one count go).visits f) := by
  unfold action
  split
  · rename_i ok
    exact a.only_next ok main hd U T b fee budget room one count go
      ((a.project ok main U T fee).run f) f
  · exact Stages.nil_only _ _

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
