module

public import Isomorphism.First.Quartic.Ordinary.Terminal.Search
public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Segment
public import GIMachine.First.Affine.Chart.Locate.Order

@[expose] public section

/-!
# Preparing the terminal quotient from one slice

The slice generators are appended to the original two lists once.
Both the segment measure and the search allowance refer directly
to the initial single-coordinate question.
-/

namespace GI.Quartic.Large.Linear.Engine.Terminal

open GI.Faithful GI.RAM GI.RAM.Formula GI.RAM.ShortRead.Second

variable {α : Type} {Γ : Context α} {x : α → Sample} {B : ∀ i, (x i).Slice}

theorem segment (hx : Given Γ x) (hb : At Γ x B)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group)
    (hp : Word Γ (fun i => (x i).t.packet.encode)) :
    Word Γ (fun i => QuarticProjection.output (QuarticProjection.number (x i).t)
      (((x i).t.segment (B i) (h i)).tryTerminal ((x i).t.measure^26))) := by
  have hm : Num Γ (fun i => (x i).t.measure) := (Num.const Γ 16).add hp.length
  have hn := First.Affine.Chart.Locate.power hm 26
  have p := ShortRead.parseExact (p := fun i => (x i).t.packet) hp
  have w := QuarticProjection.Inflation.segment_word (t := fun i => (x i).t) B h p hb
  let y := fun i => (x i).t.segment (B i) (h i)
  exact replay (t := y) (N := fun i => (x i).t.measure^26) hx.degree (hn.put.append w) hx.cap
    (fun i => (x i).t.segment_measure (B i) (h i))

end GI.Quartic.Large.Linear.Engine.Terminal
