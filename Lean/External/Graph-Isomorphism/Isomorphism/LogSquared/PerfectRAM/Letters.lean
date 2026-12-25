module

public import Isomorphism.LogSquared.PerfectRAM.Action
public import Isomorphism.LogSquared.PerfectRAM.Route
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Disjoint

@[expose] public section

/-! # Marked local charts at orbit representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker)

namespace Source
variable (u : Source) (main : GI.CFSG) (a : u.Orbit)

abbrev choice := GI.LogSquared.Affine.select u.w (u.ref a) main
abbrev alphabet := (u.choice main a).letters.points.length
abbrev localDegree := Marker.width u.s.gamma a (u.choice main a)
abbrev perm := Marker.localPerm u.s.gamma a (u.choice main a)
abbrev chart := Marker.packed u.s.gamma a (u.choice main a)

theorem back (g : u.stab a) (j : u.Position a) :
    (u.chart main a g).outer⁻¹ j = u.target a j g :=
  (u.action a).inv_toPerm_apply g j

theorem original_rank (j : u.Position a) : u.original a (u.rank a j) = u.row a j := by
  rw [original,Equiv.symm_apply_apply]

end Source

open GI.LogSquared.Affine (Marker)
namespace Fields
variable {u : α → Source} (h : Fields Γ u) (main : GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (u i).s.x.d).P))
    (hd : Num Γ (fun i => (u i).s.x.d))
    (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))

include h hp hd ha

theorem alphabet : Num Γ (fun i => (u i).alphabet main (a i)) :=
  h.visible.letters (fun i => (u i).L.child (a i)) (h.child a ha) hp hd main

theorem degree : Num Γ (fun i => (u i).localDegree main (a i)) :=
  (h.width a ha).mul (h.alphabet main hp hd a ha)

theorem baseAction (j : ∀ i, (u i).Position (a i))
    (hj : Num Γ (fun i => ((u i).row (a i) (j i)).val))
    (g : ∀ i, (u i).stab (a i)) (hg : Scan.Table Γ (fun i => (u i).embed (a i) (g i))) :
    Scan.Table Γ (fun i => ((u i).chart main (a i) (g i)).base (j i)) :=
  h.visible.tests (fun i => (u i).L.child (a i)) (h.child a ha) hp hd main
    (fun i => (u i).route (a i) (j i) (g i)) (h.route a ha j hj g hg)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
