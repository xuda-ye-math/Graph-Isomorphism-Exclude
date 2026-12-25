module

public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Mode
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# A forward construction of the reverse walk

The current slice precedes a stack of completed rows. Replacing
the slice by the selected upper endpoint pushes the row in front
of all earlier rows. At the full group the packet is already the
required reverse plan, and further passes leave it unchanged.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Plan

open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated

structure Cursor {d : ℕ} (J : TopBase d) where
  base : Slice J
  low : J.cover.denominator ≤ base.group
  stack : Bits

namespace Cursor

variable {d cap : ℕ} {J : TopBase d} (p : Cursor J)

def wire := Driver.frame (slice p.base) ++ p.stack

def target (cap : ℕ) := plan (Chain.build cap p.base p.low) ++ p.stack

def push (cap : ℕ) (z : p.base.Selected (.full J)) : Cursor J where
  base := z.node.upper
  low := p.low.trans z.node.strict.le
  stack := Driver.frame (row p.base z.node.upper
    (Inflated.choose cap p.base p.low z)) ++ p.stack

def advance (cap : ℕ) (p : Cursor J) : Cursor J :=
  let T := Slice.full J
  letI := T.leTest p.base
  if he : T.group ≤ p.base.group then p
  else p.push cap (p.base.select T (lt_of_le_not_ge le_top he))

theorem fixed (h : (Slice.full J).group ≤ p.base.group) :
    advance cap p = p := by
  simp only [advance, dite_eq_left h]

theorem terminal (h : (Slice.full J).group ≤ p.base.group) :
    p.wire = p.target cap := by
  rw [target, Chain.build]
  simp only [dite_eq_left h, plan, wire]

theorem saved (h : ¬(Slice.full J).group ≤ p.base.group) :
    (advance cap p).target cap = p.target cap := by
  have hp : advance cap p = p.push cap
      (p.base.select (.full J) (lt_of_le_not_ge le_top h)) := by
    simp only [advance, dite_eq_right h]
  rw [hp]
  unfold target
  conv_rhs => rw [Chain.build]
  simp only [dite_eq_right h, plan, push, List.append_assoc]

theorem rises (h : ¬(Slice.full J).group ≤ p.base.group) :
    p.base.rank < (advance cap p).base.rank := by
  simp only [advance, dite_eq_right h, push]
  exact p.base.rank_mono _ (p.base.select _ _).node.strict

theorem exact (cap n : ℕ) (hn : J.degree^2+1 ≤ p.base.rank+n) :
    ((advance cap)^[n] p).wire = p.target cap := by
  induction n generalizing p with
  | zero =>
    have := p.base.rank_bound
    omega
  | succ n ih =>
    by_cases h : (Slice.full J).group ≤ p.base.group
    · rw [Function.iterate_fixed (p.fixed (cap := cap) h)]
      exact p.terminal h
    have hr := p.rises (cap := cap) h
    rw [Function.iterate_succ_apply]
    exact (ih (advance cap p) (by omega)).trans (p.saved h)

def initial (J : TopBase d) : Cursor J := ⟨.start J, le_rfl, []⟩

theorem result (J : TopBase d) (cap : ℕ) :
    ((advance cap)^[J.degree^2+1] (initial J)).wire =
      plan (Chain.build cap (Slice.start J) le_rfl) := by
  rw [exact _ _ _ (Nat.le_add_left _ _), target, initial, List.append_nil]

end Cursor

end GI.RAM.QuarticProjection.Inflation.Plan
