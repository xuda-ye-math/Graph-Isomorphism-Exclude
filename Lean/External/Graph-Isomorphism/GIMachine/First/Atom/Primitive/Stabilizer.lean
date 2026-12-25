module

public import GIMachine.First.Atom.Primitive.Choice
public import GIMachine.First.Atom.Route.Slice
public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# The recursive call at a point stabilizer

Two visible lists represent the same generators. The parent action
uses all points. The child action omits the fixed point and numbers
the remaining points in their original order. The paired lift restores
the parent's action on the returned generators.
-/

namespace GI.RAM.First.Atom.Route.Primitive

open Formula GI.Service Image

variable {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))

theorem point_num : Num Γ (fun a => ((v a).e (point (v a))).val) := by
  have : ∀ a, Nontrivial (v a).X := fun a => (v a).D.nontrivial
  exact Grow.first v

theorem other_num : Num Γ (fun a => ((v a).e (other (v a)).val).val) := by
  have : ∀ a, Nontrivial (v a).X := fun a => (v a).D.nontrivial
  exact Grow.other v

include hn hg in
theorem stabilizer (h : ∀ a, probe (v a) (s a) = none) :
    Relay Γ (fun a => some (smaller (v a) (s a) (hs a) (hp a) (h a)))
      (fun a => packed ((returned (v a) (s a) (hs a) (hp a) (h a)).gens.map
        ((v a).act.comp ((v a).D.ρ.stabilizer (point (v a))).subtype))) := by
  let x := fun a => point (v a)
  let w := fun a => (v a).restrict ((v a).D.ρ.stabilizer (x a))
  let l := fun a => (v a).D.stab (s a) (x a)
  have hx := point_num (Γ := Γ) v
  have hw : PermList Γ (fun a => (l a).map (w a).act) := by
    apply Word.congr (Probe.fix v s x hn hg hx)
    intro a
    exact congrArg (Codec.permutation (v a).n).list.put (visible_stab (v a) (s a) (x a)).symm
  have hm := Grow.equal v x hn hx
  have fixed (a : α) (g : (w a).G) (y : (w a).X) (he : y = x a) :
      (w a).D.ρ.act y g = y := by
    subst y
    exact g.property
  have hu := @remove α Γ w l (fun a y => y = x a)
    (fun a y => (v a).eqX y (x a)) fixed hn hw hm
  let j := fun a => smaller (v a) (s a) (hs a) (hp a) (h a)
  exact Relay.invoke j (fun a => (w a).act) hu.1 hn hu.2 hw

end GI.RAM.First.Atom.Route.Primitive
