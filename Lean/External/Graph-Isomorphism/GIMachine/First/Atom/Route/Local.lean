module

public import GIMachine.First.Atom.Route.Choice
public import GIMachine.First.Atom.Route.Kernel
public import GIMachine.First.Maximal.Domain

@[expose] public section

/-!
# The normal-piece transition

Maximal block search supplies the class count and the quotient labels.
The comparison with the current degree is the only test needed before
entering the primitive or block-kernel transition. Both produce the
literal generator list of one step in the bounded iterator.
-/

namespace GI.RAM.First.Atom.Route

open Formula GI.Service Image

def PrimitiveStep : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive),
    Num Γ (fun a => (v a).n) → PermList Γ (fun a => (s a).map (v a).act) →
    Relay Γ (fun a => (Primitive.route (v a) (s a) (hs a) (hp a)).target)
      (fun a => packed ((Primitive.result (v a) (s a) (hs a) (hp a)).gens.map (v a).act))

namespace Job

variable {α : Type} {Γ : Context α} (x : α → Job)
    (hn : Num Γ (fun a => (x a).v.n))
    (hg : PermList Γ (fun a => (x a).s.map (x a).v.act))

include hn hg

theorem coarse (hc : ∀ a, (x a).smaller)
    (hm : Num Γ (fun a => Fintype.card (Quotient (x a).blocks.r)))
    (hl : Word Γ (fun a => fields ((x a).v.D.points.map fun y =>
      (x a).blocks.points.idxOf (Quotient.mk (x a).blocks.r y)))) :
    Relay Γ (fun a => (x a).route.target) (fun a => response (some (x a))) := by
  have h := Coarse.step (fun a => (x a).v) (fun a => (x a).s) (fun a => (x a).hs)
    (fun a => (x a).blocks) (fun a => (x a).proper) hc hn hg hm hl
  apply h.adjust
  · intro a
    rw [route,dite_eq_left (hc a)]
  intro a
  rw [response,coarse_eq _ (hc a)]

theorem simple (solve : PrimitiveStep) (hc : ∀ a, ¬(x a).smaller) :
    Relay Γ (fun a => (x a).route.target) (fun a => response (some (x a))) := by
  have h := solve (fun a => (x a).v) (fun a => (x a).s) (fun a => (x a).hs)
    (fun a => (x a).primitive (hc a)) hn hg
  apply h.adjust
  · intro a
    rw [route,dite_eq_right (hc a)]
  intro a
  rw [response,primitive_eq _ (hc a)]

theorem transition (solve : PrimitiveStep) :
    Relay Γ (fun a => (x a).route.target) (fun a => response (some (x a))) := by
  obtain ⟨hm,hl⟩ := Maximal.compute (fun a => (x a).v)
    (fun a => (x a).s) (fun a => (x a).hs) hn hg
  have hc : Num Γ (fun a => Fintype.card (x a).v.X) :=
    hn.congr (fun a => (x a).v.size.symm)
  have test : Num Γ (fun a => bit (x a).smaller) := by
    apply (hm.iteLt hc (Num.const Γ 1) (Num.const Γ 0)).congr
    intro a
    by_cases h : (x a).smaller
    · rw [bit_true h]
      exact ite_eq_left h
    rw [bit_false h]
    exact ite_eq_right h
  apply Relay.branch test
  · let i := @Subtype.val α (fun a => (x a).smaller)
    exact coarse (x ∘ i) (hn.reindex i) (hg.reindex i) Subtype.property
      (hm.reindex i) (hl.reindex i)
  let i := @Subtype.val α (fun a => ¬(x a).smaller)
  exact simple (x ∘ i) (hn.reindex i) (hg.reindex i) solve Subtype.property

end Job

end GI.RAM.First.Atom.Route
