module

public import GIMachine.First.Atom.Rename.Result
public import GIMachine.First.Atom.Grow.Flags
public import GIMachine.First.Atom.Grow.Elevate
public import GIMachine.First.Atom.Route.Relay
public import GIMachine.First.Atom.Route.SplitAction

@[expose] public section

/-!
# Encoding a recursive call on a stable subset or its complement

In the complement case the generator list describes a pointwise
kernel. The visible generators of the subgroup are the original
permutations in the same order. The paired lift and the normal
closure are performed after returning from the smaller action.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route

open Formula GI.Service Image

variable {α : Type} {Γ : Context α}

theorem remove (v : α → View) (s : ∀ a, List (v a).G)
    (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (hf : ∀ a g x, p a x → (v a).D.ρ.act x g = x)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y)))) :
    Num Γ (fun a => Fintype.card {y // ¬p a y}) ∧
      PermList Γ (fun a =>
        (s a).map (View.ofDomain ((v a).D.remove (p a) (hf a))).act) := by
  unfold Domain.remove
  exact Rename.slice v s (fun a x => ¬p a x) _ _ hn hs (Grow.negate v p hn hp)

namespace Stable

variable (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (h : ∀ a, (v a).D.Stable (p a))
    (hx : ∀ a, ∃ x, p a x) (hy : ∀ a, ∃ y, ¬p a y)
    (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y))))

include hn hg hp in
theorem on_left (ht : ∀ a, Service.trivial ((v a).D.fixedPart (s a) (p a))) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (p a) (h a) (hx a) (hy a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (p a) (h a) (hx a) (hy a)).gens.map
        (v a).act)) := by
  have hu := Rename.slice v s p h
    (fun a => faithful (v a) (s a) (hs a) (p a) (ht a)) hn hg hp
  let j := fun a => left (v a) (s a) (hs a) (p a) (h a) (ht a)
  have hr := Relay.invoke j (fun a => (v a).act) hu.1 hn hu.2 hg
  apply hr.adjust
  · intro a
    rw [route,dite_eq_left (ht a)]
    rfl
  intro a
  rw [left_gens _ _ _ _ _ _ _ (ht a)]
  rfl

include hn hg hp in
theorem on_right (ht : ∀ a, ¬Service.trivial ((v a).D.fixedPart (s a) (p a)))
    (hts : PermList Γ (fun a => ((v a).D.fixedPart (s a) (p a)).map (v a).act)) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (p a) (h a) (hx a) (hy a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (p a) (h a) (hx a) (hy a)).gens.map
        (v a).act)) := by
  let K := fun a => kernel (v a) (s a) (p a)
  let : ∀ a, Nontrivial (K a) := fun a => nontrivial _ _ _ (ht a)
  let : ∀ a, (K a).Normal := fun a => normal _ _ (hs a) _ (h a)
  let w := fun a => (v a).restrict (K a)
  let g := fun a => generators (v a) (s a) (p a)
  have hw : PermList Γ (fun a => (g a).map (w a).act) := by
    apply Word.congr hts
    exact fun a => congrArg (Codec.permutation (v a).n).list.put
      (visible_full (v a) (K a) _ rfl).symm
  have hu := @remove α Γ w g p ‹∀ a, DecidablePred (p a)› (fun a u =>
    ((v a).D.fixedPart_iff (s a) (hs a) (p a) u.val).mp u.property) hn hw hp
  let j := fun a => right (v a) (s a) (hs a) (p a) (ht a)
  let A := fun a => (complement (v a) (s a) (hs a) (p a)).piece (g a) (generated _ _ _)
  have hr := Relay.invoke j (fun a => (w a).act) hu.1 hn hu.2 hw
  have he : Relay Γ (fun a => some (j a)) (fun a =>
      packed (((v a).D.elevate (s a) (hs a) (A a)).gens.map (v a).act)) :=
    hr.map (fun ha => Grow.elevate v s hs K A hn hg ha)
  apply he.adjust
  · intro a
    rw [route,dite_eq_right (ht a)]
    rfl
  intro a
  rw [right_gens _ _ _ _ _ _ _ (ht a)]

end Stable

end GI.RAM.First.Atom.Route
