module

public import Isomorphism.First.Quartic.Ordinary.Regular.Controller
public import GIReduce.Bound.Ordinary.Nonprincipal.Route

@[expose] public section

/-!
# The two projections of the physical orbit log

An ordinary request becomes one external event. An admissible
preliminary question becomes one child event, whose expansion may
contain many external requests. The formula for both projections holds
even on the rejected preliminary branch.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary.Task GI.Faithful.Ordinary.OrbitSolver

namespace Orbit

universe n i

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    {B : GI.Tasks.Branch.{n,i,0}} {x : B.Node} {G : Type}
    (D : Routes B x G) (L : R.Bridge F C c)
    (P : B.Program (fun q : R.Request C => q.val.Reply)) (f : R.ShortAnswers C)

attribute [local instance] Routes.test

def events : OrbitTicket F c G → List (Wire.Label B (R.Request C) x)
  | .ordinary q => [.inr (L.up q)]
  | .preliminary y => if h : D.fits y then [.inl (D.port y h).child] else []

theorem projection (t : OrbitTicket F c G) :
    (events D L t).filterMap Sum.getLeft? = D.visits t := by
  cases t with
  | ordinary => rfl
  | preliminary y =>
    by_cases h : D.fits y <;> simp only [events,Routes.visits,h,↓reduceDIte] <;> rfl

theorem expansion (t : OrbitTicket F c G) :
    (events D L t).flatMap (Wire.requests P f x) =
      (D.send L (P.recall x) t).requests f := by
  cases t with
  | ordinary => rfl
  | preliminary y =>
    by_cases h : D.fits y <;> simp only [events,Routes.send,h,↓reduceDIte]
    · rw [Query.requests_bind,Query.requests]
      rfl
    rfl

theorem children (l : List (OrbitTicket F c G)) :
    (l.flatMap (events D L)).filterMap Sum.getLeft? = l.flatMap D.visits := by
  rw [List.filterMap_flatMap]
  exact List.flatMap_congr fun t _ => projection D L t

theorem queries (l : List (OrbitTicket F c G)) :
    (l.flatMap (events D L)).flatMap (Wire.requests P f x) =
      l.flatMap (fun t => (D.send L (P.recall x) t).requests f) := by
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun t _ => expansion D L P f t

end Orbit
end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
