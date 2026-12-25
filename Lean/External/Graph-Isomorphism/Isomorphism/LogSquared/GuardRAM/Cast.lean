module

public import GIReduce.Bound.LogSquared.Stages.Cover

@[expose] public section

/-! # Changing the displayed mass preserves the program and all visits -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.FiniteAlgebra.Transport GI.Tasks

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
  [DecidableEq H] {n : ℕ} (C : Chart H Q I n)
  (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)

variable [DecidableEq I]

universe u v

variable {d w l : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
  {B : Branch.{u,v,0}} {x : B.Node}
  (go : B.Calls (reply (F := R) (c := c) (w := w) (u := l)) x) (m work calls : ℕ)


theorem recorded_mass {p : ℕ} (eq : m = p)
    (transport : handlers C r M q gate go m work calls = handlers C r M q gate go p work calls)
    (t : handlers C r M q gate go p work calls) (f : Inputs R c w l) :
    Plan.visits (Eq.mpr transport t) f = t.visits f := by
  subst p
  rfl

theorem issued_mass {p : ℕ} (eq : m = p)
    (transport : handlers C r M q gate go m work calls = handlers C r M q gate go p work calls)
    (t : handlers C r M q gate go p work calls) :
    Plan.body (Eq.mpr transport t) = t.body := by
  subst p
  rfl

end GI.LogSquared.Wide.Stages
end
