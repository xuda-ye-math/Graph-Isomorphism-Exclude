module

public import Isomorphism.LogSquared.FrameRAM.OrderedInput

@[expose] public section

/-! # Generate the whole matrix from an ordered stabilizer solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}

abbrev Answers {s : Sheet} {u : List s.node.v.P.I} (d : s.node.Book u) (z : s.Hit) :=
  ∀ y (j : z.Column d y), PairReply z y (z.turn d y j)

theorem Display.cells (h : Display Γ (b := b) D) (P : ∀ i, Answers (D i) (w i))
    (op : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (y : ∀ i, (b (e i)).Mark) (j : ∀ i, (w (e i)).Column (D (e i)) (y i)),
      Ordered Δ (b := fun i => b (e i)) (l := fun i => l (e i))
        (fun i => D (e i)) (fun i => w (e i)) y
        (fun i => (w (e i)).turn (D (e i)) (y i) (j i)) →
      Word Δ (fun i => Solvable.reply (atRow (y i)) (P (e i) (y i) (j i)).answer)) :
    Cells Γ (b := b) (D := D) (w := w) (fun i => (w i).solutions (D i) (P i)) := by
  intro β Δ e inc y hy j hj
  have u := Display.ordered (b := fun i => b (e i)) (l := fun i => l (e i))
    (D := fun i => D (e i)) (w := fun i => w (e i)) (x := y) (h.pull inc) hy j hj
  exact u.restore (fun i => P (e i) (y i) (j i)) (op inc y j u)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
