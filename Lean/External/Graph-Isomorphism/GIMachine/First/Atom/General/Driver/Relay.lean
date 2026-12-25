module

public import GIMachine.First.Atom.General.Task
public import GIMachine.First.Atom.Route.Job

@[expose] public section

/-!
# Two-list requests for a quotient selector

The task identifier, the chosen element and the denominator proof
are semantic data. The visible request contains just one parameter,
the degree and both counted lists of permutations. The empty word
means there is no further request.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open Formula Image

variable {C : Selector}

def request : Option (Task C) → Bits
  | none => []
  | some j => Codec.nat.put j.d ++ (Codec.nat.put j.q.v.n ++
      (Route.packed (j.q.s.map j.q.v.act) ++ Route.packed (j.q.t.map j.q.v.act)))

def response : Option (Task C) → Bits
  | none => []
  | some j => (Codec.permutation j.q.v.n).put (j.q.v.act j.z)

structure Relay {α : Type} (Γ : Context α) (c : α → Option (Task C)) (r : α → Bits) : Prop where
  down : Word Γ (fun a => request (c a))
  up : Word Γ (fun a => response (c a)) → Word Γ r

namespace Relay

variable {α : Type} {Γ : Context α} {c c' : α → Option (Task C)} {r r' : α → Bits}

theorem stop (h : Word Γ r) : Relay (C := C) Γ (fun _ => none) r :=
  ⟨Word.const Γ [],fun _ => h⟩

theorem adjust (h : Relay Γ c r) (hc : ∀ a, c a = c' a) (hr : ∀ a, r a = r' a) :
    Relay Γ c' r' := by
  rw [← funext hc,← funext hr]
  exact h

theorem map (h : Relay Γ c r) (f : Word Γ r → Word Γ r') : Relay Γ c r' :=
  ⟨h.down,fun hr => f (h.up hr)⟩

theorem branch {p : α → Prop} (test : Num Γ (fun a => Image.bit (p a)))
    (yes : Relay (Γ.reindex (@Subtype.val α p)) (fun a => c a.val) (fun a => r a.val))
    (no : Relay (Γ.reindex (@Subtype.val α (fun a => ¬p a))) (fun a => c a.val)
      (fun a => r a.val)) :
    Relay Γ c r :=
  ⟨cases_word test yes.down no.down,fun h => cases_word test
    (yes.up (h.reindex Subtype.val)) (no.up (h.reindex Subtype.val))⟩

theorem invoke (x : α → Task C) (hn : Num Γ (fun a => (x a).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.s.map (x a).q.v.act))
    (ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d)) :
    Relay Γ (fun a => some (x a)) (fun a => response (some (x a))) :=
  ⟨hd.put.append (hn.put.append (Word.append hs ht)),id⟩

end Relay

end GI.RAM.First.Atom.General
