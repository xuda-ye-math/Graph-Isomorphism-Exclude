module

public import GIMachine.First.Atom.Route.Job
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Local compilation rules for a normal-piece request

A relay builds one smaller request from the current inputs. The
returning computation is allowed the response to that exact request.
For a change of representation the paired generator lift restores the
original degree before the postprocessing step.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route

open Formula GI.Service Image
open GI.Faithful (Perm)

structure Relay {α : Type} (Γ : Context α) (c : α → Option Job) (r : α → Bits) : Prop where
  down : Word Γ (fun a => request (c a))
  up : Word Γ (fun a => response (c a)) → Word Γ r

namespace Relay

variable {α : Type} {Γ : Context α} {c c' : α → Option Job} {r r' : α → Bits}

theorem stop (h : Word Γ r) : Relay Γ (fun _ => none) r :=
  ⟨Word.const Γ [],fun _ => h⟩

theorem adjust (h : Relay Γ c r) (hc : ∀ a, c a = c' a) (hr : ∀ a, r a = r' a) :
    Relay Γ c' r' := by
  rw [← funext hc, ← funext hr]
  exact h

theorem map (h : Relay Γ c r) (f : Word Γ r → Word Γ r') : Relay Γ c r' :=
  ⟨h.down,fun hr => f (h.up hr)⟩

theorem branch {p : α → Prop} (test : Num Γ (fun a => Image.bit (p a)))
    (yes : Relay (Γ.reindex (@Subtype.val α p)) (fun a => c a.val) (fun a => r a.val))
    (no : Relay (Γ.reindex (@Subtype.val α (fun a => ¬p a))) (fun a => c a.val)
      (fun a => r a.val)) :
    Relay Γ c r :=
  ⟨cases_word test yes.down no.down, fun h => cases_word test
    (yes.up (h.reindex Subtype.val)) (no.up (h.reindex Subtype.val))⟩

theorem invoke {m : α → ℕ} (j : α → Job)
    (f : ∀ a, (j a).v.G →* Perm (m a))
    (hn : Num Γ (fun a => (j a).v.n)) (hm : Num Γ m)
    (hs : PermList Γ (fun a => (j a).s.map (j a).v.act))
    (hf : PermList Γ (fun a => (j a).s.map (f a))) :
    Relay Γ (fun a => some (j a))
      (fun a => packed (((j a).v.D.piece (j a).s (j a).hs).gens.map (f a))) := by
  refine ⟨hn.put.append hs,fun h => ?_⟩
  exact Lift.transfer (fun a => (j a).v.act) f (fun a => (j a).v.faithful)
    (fun a => (j a).s) (fun a => ((j a).v.D.piece (j a).s (j a).hs).gens)
    (fun a => (j a).hs) hn hm hs hf h

end Relay

theorem visible_full (v : View) (K : Subgroup v.G) (l : List v.G)
    (e : listGroup l = K) :
    (fullList K l e).map (v.restrict K).act = l.map v.act := by
  change (liftList K l _).map (v.act ∘ K.subtype) = _
  rw [← List.map_map, liftList_map]

theorem visible_stab (v : View) (s : List v.G) (x : v.X) :
    (v.D.stab s x).map (v.restrict (v.D.ρ.stabilizer x)).act =
      (v.D.fix x s).map v.act := by
  change (v.D.stab s x).map (v.act ∘ (v.D.ρ.stabilizer x).subtype) = _
  rw [← List.map_map, Domain.stab, liftList_map]

end GI.RAM.First.Atom.Route
