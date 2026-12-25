module

public import GIE.Pieces.Child
public import GIE.Arrays.Choose

@[expose] public section

/-! # Charging the labels, including the two membership bits and all moving coordinates -/

noncomputable section
namespace GIE.Pieces.Cut.Known

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary

variable {A : ∀ i, Cut (n i)} {x y : ∀ i, Fin (n i)}

theorem tone (a : Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Word Γ (fun i => (A i).tone (x i)) := by
  classical
  have w := a.core.get (x := x) hx
  exact writePair w.write (writePair (a.first (x := x) hx).write (writePair
    (a.piece.mark.get (x := x) hx).write
    (w.word (a.piece.color.get (j := x) hx) (Word.const _ []))))

theorem rows {r : α → Fin 3} (a : Known Γ A) (hr : Num Γ (fun i => (r i).val))
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Truth Γ (fun i => (A i).rows (x i) (r i) (y i)) := by
  have f (j : Fin 3) : Truth Γ (fun i => r i = j) :=
    (Truth.num hr (Num.const Γ j.val)).iff fun _ => Fin.val_inj
  have c := a.core.get (x := x) hx
  have l := c.both ((a.core.get (x := y) hy).both (a.piece.edge.get (x := x) (y := y) hx hy))
  exact ((f 0).both (c.both (Truth.same (x := x) (y := y) hx hy))).either
    (((f 1).both l).either ((f 2).both (a.rim (x := x) (y := y) hx hy)))

theorem label (a : Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Word Γ (fun i => Lift.labelWord ((A i).label (x i))) := by
  refine writePair (Lift.stamp_word (P := fun i => (A i).rows (x i))
    a.order (.const _ 3) ?_) (a.tone (x := x) hx)
  let d := fun _ : α => 3
  let s := fun z : Pos d => n z.1
  apply Board.make (Num.const Γ 3) a.order
  exact ((a.lift d).lift s).rows (n := next s) (x := fun z => x z.1.1) (y := Sigma.snd)
    (r := fun z => z.1.2) ((Num.finIndex Γ d).liftFin s) ((hx.liftFin d).liftFin s)
    (Num.finIndex _ s)

theorem labels (a : Known Γ A) : Lift.Given Γ (fun i => (A i).label) :=
  View.make a.order ((a.lift n).label (n := next n) (x := Sigma.snd) (Num.finIndex Γ n))

end GIE.Pieces.Cut.Known
