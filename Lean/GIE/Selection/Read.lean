module

public import GIE.Selection.Core

@[expose] public section

/-! # Constructing both the ordered pair table and each trial scene -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Anchors
open scoped Classical

variable {A B : ∀ i, Piece (n i)} {b t k : α → ℕ} {x y : ∀ i, Fin (n i)}
  {a : ∀ i, Code (n i) (k i)}

theorem bare_known (h : Piece.Known Γ A) : Cut.Known Γ (fun i => bare (A i)) :=
  ⟨h,h.mark⟩

theorem dial_num (h : Piece.Known Γ A) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => dial (A i) (x i)) :=
  Triples.color (x := x) (y := x) (bare_known h) hx hx

theorem pair_grid (h : Piece.Known Γ A) : Grid Γ (fun i => χ (A i)) := by
  have g := bare_known h
  apply Grid.make g.order g.order
  exact (Triples.color (n := next (next n)) (x := fun z => z.1.2) (y := Sigma.snd)
    ((g.lift n).lift (next n)) (ix Γ n) (iy Γ n)).put

theorem arc_grid (h : Piece.Known Γ A) : Grid Γ (fun i => arc (A i)) := by
  have g := bare_known h
  have v := Closure.tags (G := fun i => (A i).graph) g.order h.edge (pair_grid h)
  apply Grid.make g.order g.order
  let x := fun z : Pos (next n) => z.1.2
  let y := fun z : Pos (next n) => z.2
  have r := (g.rest.lift n).lift (next n)
  have z : Truth (Context2 Γ n) (fun z => (A z.1.1).interior z.1.2 ∧ (A z.1.1).interior z.2) :=
    (r.get (x := x) (ix Γ n)).both (r.get (x := y) (iy Γ n))
  exact z.word (((v.lift n).lift (next n)).get (x := x) (y := y) (ix Γ n) (iy Γ n)) (.const _ [])

theorem initial_visible (h : Piece.Known Γ A) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) (ha : Num Γ (fun i => (a i).val)) :
    Lift.Scene.Visible Γ (fun i => initial (A i) (a i)) := by
  have g := bare_known h
  have hn := g.order
  refine ⟨View.make hn ?_,View.make hn (Word.const _ (binary False)),arc_grid h⟩
  have f := Num.finIndex Γ n
  have r := read_ink (Γ := Γ.bindFin n) (n := next n) (k := fun z => k z.1)
    (a := fun z => a z.1) (x := Sigma.snd) (hn.liftFin n)
    (hk.liftFin n) (hw.liftFin n) (ha.liftFin n) f
  exact writePair ((h.mark.lift n).get (x := Sigma.snd) f).write
    (writePair ((g.rest.lift n).get (x := Sigma.snd) f).write
      (writePair (dial_num (n := next n) (x := Sigma.snd) (h.lift n) f).put r))

theorem domain_mask (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) (ha : Num Γ (fun i => (a i).val)) :
    Mask Γ (fun i => (initial (A i) (a i)).domain (t i)) := by
  obtain ⟨c,s,r⟩ := initial_visible (a := a) h hk hw ha
  exact Closure.compute (bare_known h).order ht c r s

end GIE.Selection
