module

public import GIE.Pieces.Known

@[expose] public section

/-! # Computing boundaries and child masks from a core -/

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

theorem rim (a : Known Γ A) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) : Truth Γ (fun i => (A i).rim (x i) (y i)) := by
  apply (a.core.get (x := y) hy).both
  apply Truth.any a.order (F := fun i z => (A i).field (x i) z ∧ (A i).piece.graph.Adj (y i) z)
  have w := Num.finIndex Γ n
  exact ((a.lift n).field (n := next n) (x := fun z => x z.1) (y := Sigma.snd)
    (hx.liftFin n) w).both ((a.piece.edge.lift n).get (x := fun z => y z.1)
      (y := Sigma.snd) (hy.liftFin n) w)

theorem boundary (a : Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Mask Γ (fun i => (A i).rim (x i)) :=
  Mask.make a.order ((a.lift n).rim (n := next n) (x := fun z => x z.1) (y := Sigma.snd)
    (hx.liftFin n) (Num.finIndex Γ n))

theorem child (a : Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Piece.Known Γ (fun i => (A i).child (x i)) := by
  refine ⟨a.piece.edge,a.piece.color,?_,a.boundary (x := x) hx⟩
  apply Mask.make a.order
  have w := Num.finIndex Γ n
  exact ((a.lift n).field (n := next n) (x := fun z => x z.1) (y := Sigma.snd)
    (hx.liftFin n) w).either ((a.lift n).rim (n := next n) (x := fun z => x z.1)
      (y := Sigma.snd) (hx.liftFin n) w)

theorem same_rim (a : Known Γ A) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    Truth Γ (fun i => (A i).rim (x i) = (A i).rim (y i)) := by
  have w := Num.finIndex Γ n
  have f := (a.lift n).rim (n := next n) (x := fun z => x z.1) (y := Sigma.snd) (hx.liftFin n) w
  have g := (a.lift n).rim (n := next n) (x := fun z => y z.1) (y := Sigma.snd) (hy.liftFin n) w
  exact (Truth.all a.order (F := fun i z => (A i).rim (x i) z ↔ (A i).rim (y i) z)
    (both_ways f g)).iff fun _ =>
      ⟨fun h => funext fun z => propext (h z),fun h => by rw [h]; simp⟩

theorem frames (a : Known Γ A) (h : Num Γ b) :
    View Γ (fun i j => board (slots (b i) ((A i).rim j))) := by
  apply View.make a.order
  exact slots_board (a.order.liftFin n) (h.liftFin n)
    ((a.lift n).boundary (n := next n) (x := Sigma.snd) (Num.finIndex Γ n))

end GIE.Pieces.Cut.Known
