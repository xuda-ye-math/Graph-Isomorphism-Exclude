module

public import Isomorphism.First.Quartic.First.Linear.Engine.Cursor

@[expose] public section

/-!
# Classifying one position of the prescribed chain

The tests are performed in the order used to build the chain. The
small-width and solvable arms expose the very same method used by the
return operation. An end or an obstruction leaves both values fixed.
-/

namespace GI.Quartic.Large.Linear.Engine.Cursor

open GI.Faithful GI.Faithful.Layer

variable {d cap : ℕ} {t : TopQuestion d} {T : Slice t.J} {q : Cursor t cap T}

def idle (q : Cursor t cap T) := q.next.here = q.here ∧ ∀ z, q.retreat z = z

def move (q : Cursor t cap T) (w : q.here.Found T) (m : Method cap q.here w.upper) :=
  q.next.here = w.upper ∧ ∀ z, q.retreat z = t.nextPair q.here w.upper w.strict.le m z

theorem edge {w : q.here.Found T} {m : Method cap q.here w.upper}
    (h : ∃ p, q.plan = .step q.here w m p) : q.move w m := by
  rcases q with ⟨B,P⟩
  obtain ⟨p,hp⟩ := h
  change P = .step _ _ _ _ at hp
  rw [hp]
  exact ⟨rfl,fun _ => rfl⟩

theorem bound (q : Cursor t cap T) : q.here.group ≤ T.group :=
  q.plan.ascending.trans q.plan.contained

theorem Built.eq {q : Cursor t cap T} (hq : q.Built) :
    q.plan = Stairs.build cap T q.here q.bound := hq.choose_spec

theorem done (hq : q.Built) (h : T.group ≤ q.here.group) : q.idle := by
  have hp := hq.eq
  rw [Stairs.build,dite_eq_left h] at hp
  rcases q with ⟨B,p⟩
  change p = .done _ _ at hp
  rw [hp]
  exact ⟨rfl,fun _ => rfl⟩

abbrev pick (q : Cursor t cap T) (h : ¬ T.group ≤ q.here.group) :=
  q.here.select T (lt_of_le_not_ge q.bound h)

variable (hq : q.Built) (h : ¬ T.group ≤ q.here.group)
include hq

theorem listed (hw : q.here.width (q.pick h).node.upper ≤ cap) :
    q.move (q.pick h).node (.listed hw) := by
  apply edge
  rw [hq.eq,Stairs.build,dite_eq_right h]
  dsimp only
  rw [dite_eq_left hw]
  exact ⟨_,rfl⟩

variable (hw : ¬ q.here.width (q.pick h).node.upper ≤ cap)
include hw

theorem linear (hs : SolvableSection q.here.group (q.pick h).node.upper.group) :
    q.move (q.pick h).node (.linear hs (q.here.vector_of_classified _
      (q.pick h).node.strict (q.pick h).node.classified hs)) := by
  apply edge
  rw [hq.eq,Stairs.build,dite_eq_right h]
  dsimp only
  rw [dite_eq_right hw]
  split
  · rename_i hn _
    exact (hn q.here.group q.here.normal le_rfl (q.pick h).node.strict hs).elim
  · exact ⟨_,rfl⟩

theorem stopped (hs : ¬ SolvableSection q.here.group (q.pick h).node.upper.group) :
    q.idle := by
  have hp := hq.eq
  rw [Stairs.build,dite_eq_right h] at hp
  dsimp only at hp
  rw [dite_eq_right hw] at hp
  split at hp
  · rcases q with ⟨B,p⟩
    change p = .stop _ _ _ _ at hp
    rw [hp]
    exact ⟨rfl,fun _ => rfl⟩
  · rename_i he _
    exact (hs he).elim

end GI.Quartic.Large.Linear.Engine.Cursor
