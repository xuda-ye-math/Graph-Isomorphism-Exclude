module

public import GIReduce.Bound.LogSquared.Principal.Compose
public import GIReduce.Bound.LogSquared.Principal.Check

@[expose] public section

/-!
# The four responses to a stamped linear controller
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

abbrev Part (work calls : ℕ) (t : q.task.Mark F q.inside ha) :=
  Fragment go (q.task.MarkReply F q.inside ha t)
    (q.task.markGood F q.inside ha t) (q.task.markGuard F q.inside ha ht t)
    (q.task.markMass F q.inside ha t) 0 (q.task.markPrice F q.inside ha work t)
    (q.task.markPrice F q.inside ha calls t)

variable {N : ℕ} (U : Focused.Early.Space R c w u N e)
    (T : Focused.TablesAt R c w u N work calls)
    (hm : (Matching.packet Available.extent).eval (Scales.mk d).P g.measure ≤ N)
    (I : q.task.LinearTable F)

def tablePart (b : Tables.Answer (q.task.Γ F)) : Part go q ha ht work calls (.table I,b) :=
  Fragment.terminal go (table q main ht hs U T hm I)
    (fun f h hf => exact_table q main ht hs U T hm I f h hf)
    (fun f _ => (price_table q main ht hs U T hm I f).1)
    (fun f _ => (price_table q main ht hs U T hm I f).2)

def comparePart (a : q.task.Label F) (x y : GI.FiniteAlgebra.Solvable.part a) (b : Tables.Answer (q.task.Γ F)) :
    Part go q ha ht work calls (.compare a x y,b) :=
  Port.trim go (Linked.Input.clip (q.task.linearCounts F q.inside ha).cover)
    (fun z hz => by rw [Linked.Input.clip_eq _ hz.2]; exact hz) (A.compare a x y)

def probePart (a : q.task.Label F) (b : Tables.Answer (q.task.Γ F)) :
    Part go q ha ht work calls (.probe a,b) :=
  Port.trim go (Linked.Input.clip (q.task.linearCounts F q.inside ha).cover)
    (fun z hz => by rw [Linked.Input.clip_eq _ hz.2]; exact hz) (A.probe a)

def preliminaryPart (b : Tables.Answer (q.task.Γ F)) (y : q.task.PrincipalRequest F q.inside ha) :
    Part go q ha ht work calls (.preliminary y,b) :=
  letI : Decidable (q.task.LinearFits F q.inside ha y) := by unfold Task.LinearFits; infer_instance
  if h : q.task.LinearFits F q.inside ha y then
    Port.trim go (Linked.Input.clip (q.task.principalChart F q.inside ha).width)
      (fun z hz hb hr => by
        rw [Linked.Input.clip_eq _ (hz hb hr).2]
        exact hz hb hr) (A.preliminary b y h)
  else
    Fragment.terminal go (.done none)
      (fun _ hh => (h hh).elim) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)


end GI.LogSquared.Wide.Principal
end
