module

public import GIMachine.Quartic.Aligned.Joined.Choice
public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Round

@[expose] public section

/-!
# The two rank comparisons on an actual packet

The strict tests are run in order. A tie never chooses the
corresponding restart. In particular, two equal ranks leave the
original fixed packet available to both projections.
-/

namespace GI.RAM.QuarticJoined

open GI.Faithful GI.Faithful.Linked GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q}

structure Wire (A B : x.Side) (u : Perm n) where
  packet : A.Packet B u → Bits
  ready : A.Ready B u → Bits

namespace Wire

variable {A B : x.Side} {u : Perm n} (W : Wire A B u)

def done : Option (A.Ready B u) → Bits
  | none => [false]
  | some l => true :: W.ready l

def tagged : Sum (Option (A.Ready B u)) (A.Packet B u) → Bits
  | .inl v => false :: W.done v
  | .inr z => true :: W.packet z

def choice (z : A.Packet B u) (a b : GeneratorCoset (A.Product B))
    (ha : a.solutions ⊆ A.equality B u) (hb : b.solutions ⊆ A.equality B u) : Choice :=
  let c := A.packet B u a ha
  let e := A.packet B u b hb
  ⟨z.height,c.height,e.height,W.packet c,W.packet e,W.ready (z.ready a b)⟩

theorem compare (z : A.Packet B u) (a b : GeneratorCoset (A.Product B))
    (ha : a.solutions ⊆ A.equality B u) (hb : b.solutions ⊆ A.equality B u) :
    (W.choice z a b ha hb).select = W.tagged (Iteration.decision A B u (z.compare a b ha hb)) := by
  by_cases hl : (A.packet B u a ha).height < z.height
  · simp [Choice.select,choice,Side.Packet.compare,hl,Iteration.decision,tagged]
  by_cases hr : (A.packet B u b hb).height < z.height <;>
    simp [Choice.select,choice,Side.Packet.compare,hl,hr,Iteration.decision,tagged,done]

variable [DecidableEq Q]

def ranks (z : A.Packet B u) : Answer (A.Product B) → Answer (A.Product B) → Bits
  | some a,some b =>
    if ha : A.pairCheck B u a = true then
      if hb : A.pairCheck B u b = true then
        (W.choice z a b ((A.pairCheck_iff B u a).mp ha) ((A.pairCheck_iff B u b).mp hb)).wire
      else [false]
    else [false]
  | _,_ => [false]

theorem decide_turn (z : A.Packet B u) (l r : Answer (A.Product B)) :
    Choice.decideRanks (W.ranks z l r) = W.tagged (Iteration.decision A B u (z.turn l r)) := by
  cases l with
  | none => rfl
  | some a =>
    cases r with
    | none => rfl
    | some b =>
      simp only [ranks,Side.Packet.turn]
      split_ifs <;> first | rfl | exact (Choice.decideRanks_wire _).trans (W.compare ..)

structure Bound (P : ℕ) : Prop where
  packet : ∀ z, (W.packet z).length ≤ P
  ready : ∀ l, (W.ready l).length ≤ P

def lengthBudget (s n P : ℕ) := 3*((s+n)+(s+n))^2 + 5*P + 6

theorem ranks_length [Finite Q] {P : ℕ} (h : W.Bound P)
    (z : A.Packet B u) (l r : Answer (A.Product B)) :
    (W.ranks z l r).length ≤ lengthBudget s n P := by
  have short : [false].length ≤ lengthBudget s n P := by unfold lengthBudget; simp
  cases l with
  | none => exact short
  | some a =>
    cases r with
    | none => exact short
    | some b =>
      rw [ranks]
      split
      next ha =>
        split
        next hb =>
          let c := A.packet B u a ((A.pairCheck_iff B u a).mp ha)
          let e := A.packet B u b ((A.pairCheck_iff B u b).mp hb)
          rw [Choice.wire_length]
          change z.height + c.height + e.height + 2*(W.packet c).length +
            2*(W.packet e).length + (W.ready (z.ready a b)).length + 6 ≤ _
          have hr (p : A.Packet B u) : p.height ≤ ((s+n)+(s+n))^2 := A.rank_le B _
          unfold lengthBudget
          have := hr z
          have := hr c
          have := hr e
          have := h.packet c
          have := h.packet e
          have := h.ready (z.ready a b)
          omega
        next => exact short
      next => exact short

end Wire

end GI.RAM.QuarticJoined
