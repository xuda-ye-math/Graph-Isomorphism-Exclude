module

public import GIMachine.First.Atom.General.Advance
public import GIMachine.First.Atom.General.Driver.Relay
public import GIMachine.First.Atom.Route.Slice
public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# Removing a fixed point and returning to the parent numbering

The point stabilizers of the block kernel and the denominator give
the two lists at the child. Both are reindexed on the punctured
domain. Faithfulness there permits a single paired lift of the
returned element to its original permutation degree.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open Formula GI.Service Image

namespace Query

variable (q : Query)

abbrev fixed := q.v.restrict q.subgroup

theorem upper_eq : q.upper.map q.fixed.act =
    (q.v.D.fix q.point q.kernel).map q.v.act :=
  Route.visible_full q.v q.subgroup _ q.subgroup_eq

theorem lower_eq : q.lower.map q.fixed.act = (q.v.D.fix q.point q.t).map q.v.act := by
  change (liftList q.subgroup (q.v.D.fix q.point q.t)
    (q.v.D.denominator_le q.φ q.point q.t q.ht)).map (q.v.act ∘ q.subgroup.subtype) = _
  rw [← List.map_map,liftList_map]

theorem fixed_point (g : q.fixed.G) (x : q.fixed.X) (hx : x = q.point) :
    q.fixed.D.ρ.act x g = x := by
  subst x
  exact g.property.2

end Query

namespace Task

variable {C : Selector} {α : Type} {Γ : Context α} (x : α → Task C)
    (h : ∀ a, ¬(x a).q.outside = none)

theorem restore
    (hn : Num Γ (fun a => (x a).q.v.n))
    (hm : Num Γ (fun a => ((x a).child (h a)).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.upper.map (x a).q.fixed.act))
    (ht : PermList Γ (fun a => ((x a).child (h a)).q.s.map ((x a).child (h a)).q.v.act))
    (hg : Word Γ (fun a => response (some ((x a).child (h a))))) :
    Word Γ (fun a => response (some (x a))) := by
  let y := fun a => (x a).child (h a)
  let m := fun a => (y a).q.v.n
  have hw : PermList Γ (fun a => [(y a).q.v.act (y a).z]) :=
    (PermList.empty m).cons hg
  have hp := Lift.transfer (G := fun a => (y a).q.v.G)
    (fun a => (y a).q.v.act) (fun a => (x a).q.fixed.act)
    (fun a => (y a).q.v.faithful) (fun a => (y a).q.s) (fun a => [(y a).z])
    (fun a => (y a).q.hs) hm hn ht hs hw
  apply hp.data.congr
  intro a
  change (Codec.permutation (x a).q.v.n).put
    ((x a).q.v.act ((x a).q.subgroup.subtype ((x a).child (h a)).z)) ++ [] = _
  rw [List.append_nil,included]
  rfl

include h in
theorem proceed (hn : Num Γ (fun a => (x a).q.v.n))
    (ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d))
    (hk : PermList Γ (fun a => (x a).q.kernel.map (x a).q.v.act)) :
    Relay Γ (fun a => (x a).next) (fun a => response (some (x a))) := by
  let q := fun a => (x a).q
  let v := fun a => (q a).v
  let w := fun a => (q a).fixed
  let point := fun a => (q a).point
  let p := fun a (z : (v a).X) => z = point a
  let dec : ∀ a, DecidablePred (p a) := fun a z =>
    inferInstanceAs (Decidable (z = point a))
  have hx := Grow.first (Γ := Γ) (fun a => (x a).q.v)
  have mask := Grow.equal v point hn hx
  have hu : PermList Γ (fun a => (q a).upper.map (w a).act) := by
    apply Word.congr (Probe.fix v (fun a => (q a).kernel) point hn hk hx)
    exact fun a => congrArg (Codec.permutation (v a).n).list.put (q a).upper_eq.symm
  have hl : PermList Γ (fun a => (q a).lower.map (w a).act) := by
    apply Word.congr (Probe.fix v (fun a => (q a).t) point hn ht hx)
    exact fun a => congrArg (Codec.permutation (v a).n).list.put (q a).lower_eq.symm
  have u := @Route.remove α Γ w (fun a => (q a).upper) p dec
    (fun a => (q a).fixed_point) hn hu mask
  have l := @Route.remove α Γ w (fun a => (q a).lower) p dec
    (fun a => (q a).fixed_point) hn hl mask
  let y := fun a => (x a).child (h a)
  have hr := Relay.invoke y u.1 u.2 l.2 hd
  have he := hr.map (restore x h hn u.1 hu u.2)
  apply he.adjust _ (fun _ => rfl)
  intro a
  rw [next,dite_eq_right (h a)]

end Task

end GI.RAM.First.Atom.General
