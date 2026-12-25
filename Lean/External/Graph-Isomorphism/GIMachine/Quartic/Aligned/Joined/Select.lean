module

public import GIMachine.Quartic.Aligned.Joined.Profile
public import GIMachine.Quartic.Aligned.Joined.Take

@[expose] public section

/-!
# A selector word using only subgroup inclusion tests

For arbitrary replies we always compute the same bounded sequence of
local operations. In the valid case both answers are subcosets of the
old packet, so the two inclusion bits suffice to implement the strict
rank tests. At a tie we return the two compressed first projections.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

variable (tail : Bits) (z l r : D.Coset)

def indicator := bit (listGroup (D.seen z).generators ≤ listGroup (D.grow l).generators)

def small := slice (front D.A D.B) z.rep l

def smallWord := (Payload.cosetCodec D.t).put (D.small z l)

def finalPair :=
  Driver.frame (D.state tail z) ++ (Driver.frame (D.smallWord z l) ++ D.smallWord z r)

def record : Choice :=
  ⟨1,D.indicator z l,D.indicator z r,D.normalized tail l,D.normalized tail r,
    D.finalPair tail z l r⟩

def select : Answer D.Y → Answer D.Y → Bits
  | some a,some b => (D.record tail z a b).wire
  | _,_ => [false]

variable (u : Perm D.n) (p : D.A.Packet D.B u)

theorem normalized_eq (h : l.solutions ⊆ D.A.equality D.B u) :
    D.normalized tail l = packet (D.header tail) D.A D.B u (D.A.packet D.B u l h) := by
  unfold normalized
  rw [← D.grown u l h]
  rfl

theorem finalPair_eq (hl : l.solutions ⊆ p.value.solutions)
    (hr : r.solutions ⊆ p.value.solutions) :
    D.finalPair tail p.value l r = (data (D.header tail) D.A D.B u).ready (p.ready l r) := by
  unfold finalPair smallWord small
  rw [← take_word D.A D.B u p l hl,← take_word D.A D.B u p r hr]
  rfl

variable [Finite D.Q]

theorem indicator_eq (hl : l.solutions ⊆ p.value.solutions)
    (h : l.solutions ⊆ D.A.equality D.B u) :
    D.indicator p.value l < 1 ↔ (D.A.packet D.B u l h).height < p.height := by
  rw [indicator,← D.grown u l h]
  exact strict_candidate p l hl h

theorem record_eq (hl : l.solutions ⊆ p.value.solutions)
    (hr : r.solutions ⊆ p.value.solutions)
    (a : l.solutions ⊆ D.A.equality D.B u) (b : r.solutions ⊆ D.A.equality D.B u) :
    (D.record tail p.value l r).select =
      ((data (D.header tail) D.A D.B u).choice p l r a b).select := by
  have e := D.indicator_eq l u p hl a
  have f := D.indicator_eq r u p hr b
  simp only [record,Choice.select,Wire.choice,e,f,
    D.normalized_eq tail l u a,D.normalized_eq tail r u b,D.finalPair_eq tail l r u p hl hr]
  rfl

variable [DecidableEq D.Q]

theorem select_eq (a b : Answer D.Y) (ha : values a ⊆ p.value.solutions)
    (hb : values b ⊆ p.value.solutions) :
    Choice.decideRanks (D.select tail p.value a b) =
      Choice.decideRanks ((data (D.header tail) D.A D.B u).ranks p a b) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      have h₁ : a.solutions ⊆ D.A.equality D.B u := ha.trans p.inside
      have h₂ : b.solutions ⊆ D.A.equality D.B u := hb.trans p.inside
      rw [select,Choice.decideRanks_wire,Wire.decide_turn,p.turn_eq a b h₁ h₂,← Wire.compare]
      exact D.record_eq tail a b u p ha hb h₁ h₂

end Layout
end GI.RAM.QuarticJoined
