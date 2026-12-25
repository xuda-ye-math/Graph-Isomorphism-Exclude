module

public import Isomorphism.LogSquared.FrameRAM.LocalGridDeck

@[expose] public section

/-! # Storage cost of the complete paired table -/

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

structure Small (N : ℕ) (c : Tables) : Prop where
  order : c.space.order ≤ N
  degree : c.space.degree ≤ N
  forms : c.forms.rows.length ≤ N

theorem sizeDeck {N : ℕ} (h : 2 ≤ N) {c : Tables} (b : Small N c) :
    (deck c).length ≤ N^16 := by
  have tiny (p : Prop) : bit p ≤ N := by unfold bit; split <;> omega
  have narrow {x : ℕ} (e : x ≤ N) : (ones x).length ≤ N^1 := by simpa
  have prod : (multiply c).length ≤ N^9 :=
    size_grid _ _ _ h b.order b.order fun x y =>
      (Roster.position c.space.labels (x*y)).isLt.le.trans b.order
  have plus : (addition c).length ≤ N^9 :=
    size_grid _ _ _ h b.degree b.degree fun x y =>
      (Roster.position c.space.vectors (x+y)).isLt.le.trans b.degree
  have act : (applied c).length ≤ N^9 :=
    size_grid _ _ _ h b.order b.degree fun x y =>
      (Roster.position c.space.vectors (c.space.act x y)).isLt.le.trans b.degree
  have line : (aligned c).length ≤ N^9 :=
    size_grid _ _ _ h b.degree b.degree fun _ _ => tiny _
  have zero : (paired c).length ≤ N^9 :=
    size_grid _ _ _ h b.degree b.forms fun _ _ => tiny _
  exact Size.joined h (Size.joined h (Size.joined h (narrow b.order) (narrow b.degree))
    (Size.joined h (narrow b.forms) prod))
    (Size.joined h (Size.joined h plus line) (Size.joined h act zero))
end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
