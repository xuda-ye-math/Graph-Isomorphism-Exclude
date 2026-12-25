module

public import GIMachine.First.Atom.Primitive.Choice
public import GIMachine.First.Atom.Route.Relay
public import GIMachine.First.Atom.Probe.Fix
public import GIMachine.First.Atom.Grow.Elevate

@[expose] public section

/-!
# A successful probe

The single reported permutation generates a normal subgroup by
conjugation. The same order of compression as in the abstract
minimal-normal routine is applied before returning to the caller.
-/

namespace GI.RAM.First.Atom.Route.Primitive

open Formula GI.Service Image

variable {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))

include hn hg in
theorem on_hit
    (ht : PermList Γ (fun a => (probe (v a) (s a)).toList.map (v a).act))
    (h : ∀ a, probe (v a) (s a) ≠ none) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (hp a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (hp a)).gens.map (v a).act)) := by
  let g := fun a => (probe (v a) (s a)).getD 1
  have he (a : α) : probe (v a) (s a) = some (g a) := by
    unfold g
    cases e : probe (v a) (s a) with
    | none => exact (h a e).elim
    | some _ => rfl
  have hm (a : α) := (v a).D.probe_some (s a) (point (v a)) (other (v a)).val
    (hs a) (hp a) (g := g a) (he a)
  have hw := Probe.defaultOne v (fun a => probe (v a) (s a)) hn ht
  have hr := Relay.stop (Grow.minimal v s hs g hm hn hg hw)
  apply hr.adjust
  · intro a
    rw [route,dite_eq_right (h a)]
    rfl
  intro a
  rw [hit _ _ _ _ (he a)]
  rfl

end GI.RAM.First.Atom.Route.Primitive
