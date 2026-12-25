module

public import GIMachine.First.Atom.General.Continue
public import GIMachine.First.Atom.General.Finish
public import GIMachine.First.Atom.General.Orbits
public import GIMachine.First.Atom.Grow.Outside

@[expose] public section

/-!
# One local transition of the quotient algorithm

A visible outside-generator test decides whether to stop at the
current orbit action or to remove a point. Neither the quotient
homomorphism nor the selected output is an input to this test.
-/

namespace GI.RAM.First.Atom.General.Task

open Formula Image

theorem step {C : Selector} {α : Type} {Γ : Context α} (x : α → Task C)
    (hn : Num Γ (fun a => (x a).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.s.map (x a).q.v.act))
    (ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d)) :
    Relay Γ (fun a => (x a).next) (fun a => response (some (x a))) := by
  let q := fun a => (x a).q
  let v := fun a => (q a).v
  let t := fun a => (q a).t
  obtain ⟨hm,hl⟩ := Orbits.compute v (T := fun a => (q a).T)
    (fun a => (q a).φ) t (fun a => (q a).ht) hn ht
  have hk := Pointwise.kernel v (fun a => (q a).s)
    (fun a => (q a).partition) hn hs hm hl
  have hw := Grow.outside v (fun a => (q a).kernel) t hn hk ht
  let p := fun a => (q a).outside = none
  have test : Num Γ (fun a => bit (p a)) := by
    apply (bit_isZero hw.count).congr
    intro a
    simp only [List.length_map,Option.length_toList_eq_zero_iff]
    rfl
  apply Relay.branch test
  · let i := @Subtype.val α p
    exact stop (x ∘ i) Subtype.property (hn.reindex i) (hs.reindex i)
      (hd.reindex i) (hm.reindex i) (hl.reindex i)
  let i := @Subtype.val α (fun a => ¬p a)
  exact proceed (x ∘ i) Subtype.property (hn.reindex i) (ht.reindex i)
    (hd.reindex i) (hk.reindex i)

end GI.RAM.First.Atom.General.Task
