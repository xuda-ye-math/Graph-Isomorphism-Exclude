module

public import GIReduce.Bound.LogSquared.Principal.Parts

@[expose] public section

/-!
# Substitution in the actual principal trace with separate prices
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Principal
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

variable (ht : F.Exact) (hs : Mixed.Source y.frame F)
open GI.FiniteAlgebra.Transport
variable (A : q.task.LinearPorts F q.inside ha (Track.family R e X) (Sum.inl y))
variable {N : ℕ} (U : Focused.Early.Space R c w u N e)
    (T : Focused.TablesAt R c w u N work calls)
    (hm : (Matching.packet Available.extent).eval (Scales.mk d).P g.measure ≤ N)

def schedule : Schedule go (q.task.MarkReply F q.inside ha) where
  good := q.task.markGood F q.inside ha
  guard := q.task.markGuard F q.inside ha ht
  mass := q.task.markMass F q.inside ha
  work := q.task.markPrice F q.inside ha work
  calls := q.task.markPrice F q.inside ha calls
  part
    | (.compare a x y,b) => comparePart go q ha ht A a x y b
    | (.probe a,b) => probePart go q ha ht A a b
    | (.table I,b) => tablePart go q ha main ht hs U T hm I b
    | (.preliminary y,b) => preliminaryPart go q ha ht A b y

theorem schedule_short (f : Inputs R c w u) (I : q.task.LinearTable F) :
    Tables.Compact F.degree ((schedule go q ha main ht hs A U T hm).answer f (.table I,none)) :=
  short q main ht hs U T hm I f

def controller (x : q.task.leaf.frame.V) (hx : q.task.leaf.job.origin = some x) :
    Equations.Result go q work calls := by
  let S := schedule go q ha main ht hs A U T hm
  refine S.compose (q.task.runStamped F q.inside ha ht x) ?_ ?_ ?_ ?_ ?_
  · exact fun f _ => q.task.stamped_guards F q.inside ha ht x (S.answer f)
      (schedule_short go q ha main ht hs A U T hm f)
  · exact fun f _ => q.task.stamped_correct F q.inside ha ht x (S.answer f) hx
  · intro f _
    rw [q.task.stamped_local,Nat.zero_add]
    exact q.task.stamped_price F q.inside ha ht x (S.answer f) _
  · exact fun f _ => q.task.stamped_price F q.inside ha ht x (S.answer f) _
  · exact fun f _ => q.task.stamped_fourth F q.inside ha ht x (S.answer f)


end GI.LogSquared.Wide.Principal
end
