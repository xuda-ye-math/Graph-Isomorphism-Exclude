module

public import Isomorphism.LogSquared.FrameRAM.LocalGrid

@[expose] public section

/-! # Five finite tables for an inherited action and its paired letters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.RAM.Auxiliary.SingleExponential.Double
namespace Tape
variable (c : Tables)

def multiply := grid c.space.labels c.space.labels fun x y => c.space.label (x*y)
def addition := grid c.space.vectors c.space.vectors fun x y => c.space.column (x+y)
def aligned := grid c.space.vectors c.space.vectors fun x y => bit (c.space.onLine x y)
def applied := grid c.space.labels c.space.vectors fun x y => c.space.column (c.space.act x y)
def paired := grid c.space.vectors c.forms fun x y => bit (y x = 0)

def deck :=
  join (join (join (ones c.space.order) (ones c.space.degree))
      (join (ones c.forms.rows.length) (multiply c)))
    (join (join (addition c) (aligned c)) (join (applied c) (paired c)))

variable {p : α → Tables}

set_option maxHeartbeats 400000 in
theorem showDeck (h : Seen Γ p) : Word Γ (fun i => deck (p i)) := by
  unfold deck
  refine join_word (join_word (join_word h.order.ones h.degree.ones) (join_word h.length.ones ?_))
    (join_word (join_word ?_ ?_) (join_word ?_ ?_))
  · apply write (fun i => (p i).space.labels) (fun i => (p i).space.labels)
      (fun i x y => (p i).space.label (x*y)) h.order h.order
    intro β Δ e inc x y hx hy
    exact (h.pull inc).mul (g := x) (h := y) hx hy
  · apply write (fun i => (p i).space.vectors) (fun i => (p i).space.vectors)
      (fun i x y => (p i).space.column (x+y)) h.degree h.degree
    intro β Δ e inc x y hx hy
    exact (h.pull inc).add (x := x) (y := y) hx hy
  · apply write (fun i => (p i).space.vectors) (fun i => (p i).space.vectors)
      (fun i x y => bit ((p i).space.onLine x y)) h.degree h.degree
    intro β Δ e inc x y hx hy
    exact h.line inc x y hx hy
  · apply write (fun i => (p i).space.labels) (fun i => (p i).space.vectors)
      (fun i x y => (p i).space.column ((p i).space.act x y)) h.order h.degree
    intro β Δ e inc x y hx hy
    exact (h.pull inc).move (g := x) (x := y) hx hy
  · apply write (fun i => (p i).space.vectors) (fun i => (p i).forms)
      (fun i x y => bit (y x = 0)) h.degree h.length
    intro β Δ e inc x y hx hy
    exact h.vanishes inc x hx y hy
end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
