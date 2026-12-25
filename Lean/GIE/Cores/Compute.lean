module

public import GIE.Cores.Transfer

@[expose] public section

/-! # Computing the last small set and the final core -/

noncomputable section
namespace GIE.Cores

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
open GIE.Pieces

variable {A B : ∀ i, Piece (n i)}

variable {D : ∀ i, State (A i)}

theorem links_board (a : Piece.Known Γ A) : Board Γ (fun i => link (A i)) := by
  apply Board.make (View.order a.inside) (View.order a.inside)
  have r := (a.inside.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  exact (r.get (x := x) (ix Γ n)).both ((r.get (x := Sigma.snd) (iy Γ n)).both
    (((a.edge.lift n).lift (next n)).get (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)))

theorem seeds_mask (a : Cut.Known Γ (fun i => cut (D i))) (ht : Num Γ t) :
    Mask Γ (fun i => seeds (t i) (D i)) := by
  apply Mask.make a.order
  have f := Num.finIndex Γ n
  exact ((a.core.lift n).get (x := Sigma.snd) f).either
    (((Saturation.selected_mask a ht).lift n).get (x := Sigma.snd) f)

theorem close_mask (a : Cut.Known Γ (fun i => cut (D i))) (ht : Num Γ t) :
    Mask Γ (fun i => close (t i) (D i)) := by
  have z (i) := recode (A i).inside (link (A i)) (t i) (seeds (t i) (D i))
    binary_injective binary_injective
  simp only [close,z]
  exact Closure.compute a.order ht a.piece.inside (links_board a.piece) (seeds_mask a ht)

theorem expand_mask (a : Cut.Known Γ (fun i => cut (D i))) (ht : Num Γ t) :
    Mask Γ (fun i => (expand (t i) (D i)).val) := by
  apply Mask.make a.order
  have f := Num.finIndex Γ n
  exact ((a.piece.inside.lift n).get (x := Sigma.snd) f).both
    (((close_mask a ht).lift n).get (x := Sigma.snd) f)

theorem advance_mask (a : Cut.Known Γ (fun i => cut (D i))) (ht : Num Γ t) (hb : Num Γ b) :
    Mask Γ (fun i => (advance (b i) (t i) (D i)).val) := by
  have u := expand_mask a ht
  have k := (Truth.less hb u.count).neg.iff fun _ => not_lt
  exact (k.word (x := fun i => mask (expand (t i) (D i)).val)
    (y := fun i => mask (D i).val) u a.core).congr fun i => by
      by_cases e : amount (expand (t i) (D i)).val ≤ b i <;> simp [advance,mask,e]

theorem prior_known (a : Piece.Known Γ A) (ht : Num Γ t) (hb : Num Γ b) :
    Cut.Known Γ (fun i => cut (prior (A i) (b i) (t i))) := by
  refine ⟨a,?_⟩
  let Q i := rounds (advance (b i) (t i)) (beginAt (A i))
  let v i j := mask (Q i j).val
  have hn : Num Γ n := View.order a.inside
  refine Word.iterateFin (v := v) a.mark hn ?_ (extent_num hn (.const _ 2))
    (fun _ _ _ => Mask.size _)
  let x := fun z : Pos n => v z.1 z.2.val
  let Δ := (Γ.bindFin n).adjoin x
  have w : Cut.Known Δ (fun z => cut (Q z.1 z.2.val)) :=
    ⟨(a.lift n).adjoin x,Word.input Δ none⟩
  have s (k : α → ℕ) (h : Num Γ k) : Num Δ (fun z => k z.1) :=
    Word.pull (h.liftFin n).ones id some (fun _ _ => rfl)
  exact advance_mask w (s _ ht) (s _ hb)

theorem core_known (a : Piece.Known Γ A) (hb : Num Γ b) (ht : Num Γ t) :
    Cut.Known Γ (fun i => core (A i) (b i) (t i)) :=
  ⟨a,expand_mask (prior_known a ht hb) ht⟩

end GIE.Cores
