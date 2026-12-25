module

public import Isomorphism.First.Quartic.Ordinary.Pairs.Packet
public import Isomorphism.First.Quartic.Ordinary.Pairs.Reply
public import Isomorphism.First.Quartic.Ordinary.Listed.Pairs
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Segment

@[expose] public section

/-!
# Restoring the pair at the terminal slice

The segment packet reuses the original coordinates. Lifting both
components and restoring their kernels can therefore use the
existing walk program, even when the terminal reply is empty.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful

variable {α : Type} {Γ : Context α} {x : α → Sample} {B : ∀ i, (x i).Slice}

theorem recover_word (hx : Given Γ x phase) (hb : At Γ x B)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group)
    (y : ∀ i, ((x i).t.segment (B i) (h i)).Reply) (hy : AtReply Γ x y) :
    AtPairs Γ x (fun i => (x i).t.recoverAt (B i) (h i) (y i)) := by
  let t := fun i => (x i).t
  let u := fun i => (t i).segment (B i) (h i)
  have p := ShortRead.parseExact (p := fun i => (t i).packet) hx.single
  have s := QuarticProjection.Inflation.segment_word (d := fun i => (x i).d) (t := t) B h p hb
  have w := ShortRead.parseExact (p := fun i => (u i).packet) s
  have z := QuarticProjection.Inflation.segment_restore (d := fun i => (x i).d) (t := t)
    B h p w y ((reply x y hx.n).mp hy)
  exact (convert x _ hx.n).mpr z

theorem recover_short (x : α → Sample) (B : ∀ i, (x i).Slice)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group)
    (y : ∀ i, ((x i).t.segment (B i) (h i)).Reply)
    (good : ∀ i, ((x i).t.segment (B i) (h i)).Good (y i)) :
    ∀ i, (x i).short ((x i).t.recoverAt (B i) (h i) (y i)) :=
  fun i _ hp => (x i).t.initial_length (B i) (h i) (good i) hp

theorem recover (hx : Given Γ x phase) (hb : At Γ x B)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group)
    (y : ∀ i, ((x i).t.segment (B i) (h i)).Reply) (hy : AtReply Γ x y)
    (_good : ∀ i, ((x i).t.segment (B i) (h i)).Good (y i)) :
    AtPairs Γ x (fun i => (x i).t.recoverAt (B i) (h i) (y i)) :=
  recover_word hx hb h y hy

end GI.Quartic.Large.Linear.Engine.Pairs

