module

public import GIE.Pieces.Trials
public import GIE.Arrays.Paths

@[expose] public section

/-! # Bit descriptions of a colored piece and a chosen core -/

noncomputable section
namespace GIE.Pieces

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

namespace Piece

def code {v} (A : Piece v) := pair (board A.graph.Adj)
  (pair (Arrays.code A.color) (pair (mask A.inside) (mask A.mark)))

structure Known (Γ : Context α) {n : α → ℕ} (A : ∀ i, Piece (n i)) : Prop where
  edge : Board Γ (fun i => (A i).graph.Adj)
  color : View Γ (fun i => (A i).color)
  inside : Mask Γ (fun i => (A i).inside)
  mark : Mask Γ (fun i => (A i).mark)

variable {A : ∀ i, Piece (n i)}

theorem read (h : Word Γ (fun i => (A i).code)) : Known Γ A :=
  ⟨(readPair h).1,(readPair (readPair h).2).1,
    (readPair (readPair (readPair h).2).2).1,(readPair (readPair (readPair h).2).2).2⟩

theorem Known.write (a : Known Γ A) : Word Γ (fun i => (A i).code) :=
  writePair a.edge (writePair a.color (writePair a.inside a.mark))

theorem Known.lift (a : Known Γ A) (k : α → ℕ) :
    Known (Γ.bindFin k) (fun z => A z.1) :=
  ⟨a.edge.lift k,a.color.lift k,a.inside.lift k,a.mark.lift k⟩

theorem Known.adjoin (a : Known Γ A) (w : α → Bits) :
    Known (Γ.adjoin w) A :=
  ⟨a.edge.adjoin w,a.color.adjoin w,a.inside.adjoin w,a.mark.adjoin w⟩

end Piece

namespace Cut

structure Known (Γ : Context α) {n : α → ℕ} (A : ∀ i, Cut (n i)) : Prop where
  piece : Piece.Known Γ (fun i => (A i).piece)
  core : Mask Γ (fun i => (A i).core)

namespace Known

variable {A : ∀ i, Cut (n i)}

theorem order (a : Known Γ A) : Num Γ n := View.order a.core

theorem lift (a : Known Γ A) (k : α → ℕ) :
    Known (Γ.bindFin k) (fun z => A z.1) := ⟨a.piece.lift k,a.core.lift k⟩

theorem adjoin (a : Known Γ A) (w : α → Bits) :
    Known (Γ.adjoin w) A := ⟨a.piece.adjoin w,a.core.adjoin w⟩

theorem rest (a : Known Γ A) : Mask Γ (fun i => (A i).rest) := by
  apply Mask.make a.order
  have c := a.lift n
  have u := Num.finIndex Γ n
  exact (c.piece.inside.get (x := Sigma.snd) u).both (c.core.get (x := Sigma.snd) u).neg

theorem edge (a : Known Γ A) : Board Γ (fun i => (A i).edge) := by
  apply Board.make a.order a.order
  have r := (a.rest.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  exact (r.get (x := x) (ix Γ n)).both ((r.get (x := Sigma.snd) (iy Γ n)).both
    (((a.piece.edge.lift n).lift (next n)).get (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)))

theorem joined (a : Known Γ A) : Board Γ (fun i => (A i).joined) := a.edge.paths a.order

variable {x y : ∀ i, Fin (n i)}

theorem tag (a : Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => ((A i).tag (x i)).val) :=
  first_num (Q := fun i => (A i).joined (x i)) _ a.order
    ((a.joined.lift n).get (x := fun z => x z.1) (y := Sigma.snd) (hx.liftFin n) (Num.finIndex Γ n))

theorem first (a : Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Truth Γ (fun i => (A i).first (x i)) :=
  (a.rest.get (x := x) hx).both (Truth.same (x := fun i => (A i).tag (x i)) (y := x)
    (a.tag (x := x) hx) hx)

theorem field (a : Known Γ A) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) : Truth Γ (fun i => (A i).field (x i) (y i)) :=
  (a.rest.get (x := y) hy).both (Truth.same (x := fun i => (A i).tag (y i)) (y := x)
    (a.tag (x := y) hy) hx)

end Known
end Cut

end GIE.Pieces
