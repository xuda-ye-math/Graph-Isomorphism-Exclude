module

public import GIE.Trees.Read

@[expose] public section

/-! # A polynomial depth computation, including unsuccessful threshold choices -/

noncomputable section
namespace GIE.Trees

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
open GIE.Pieces GIE.Cores

variable {G : ∀ i, Ink (n i)} {s : ∀ i, Layer (n i)} {x y : ∀ i, Fin (n i)}

namespace Layer

theorem Known.step (h : Known Γ s) (g : Ink.Known Γ G) (hb : Num Γ b) (ht : Num Γ t)
    (hk : Num Γ k) (hw : Num Γ (fun i => Anchors.span (n i) (k i))) :
    Known Γ (fun i => descend (G i) (b i) (t i) (k i) (s i)) := by
  let m := next n
  let r := next m
  have hn := g.order
  have z := (hn.liftFin n).liftFin m
  have a := ((h.lift n).lift m).lift r
  have w := ((g.lift n).lift m).lift r
  have u := Num.finIndex (Context2 Γ n) r
  have v := (ix Γ n).liftFin r
  have l := (iy Γ n).liftFin r
  have d := a.piece (n := next r) (x := Sigma.snd) w u
  have c := route_known d (((hb.liftFin n).liftFin m).liftFin r)
    (((ht.liftFin n).liftFin m).liftFin r)
    (((hk.liftFin n).liftFin m).liftFin r) (((hw.liftFin n).liftFin m).liftFin r)
  let j := fun y : Pos r => y.1.1.2
  let x := fun y : Pos r => y.1.2
  have f := c.first (x := j) v
  have e := c.child (x := j) v
  constructor
  · apply Board.make hn hn
    exact Truth.any (Γ := Context2 Γ n) (n := r) z (F := fun (y : Pos m) i =>
      parent (G y.1.1) (b y.1.1) (t y.1.1) (k y.1.1) (s y.1.1) i y.1.2 ∧
      (child (G y.1.1) (b y.1.1) (t y.1.1) (k y.1.1) (s y.1.1) i y.1.2).part y.2)
      (f.both (e.inside.get (x := x) l))
  · apply Board.make hn hn
    exact Truth.any (Γ := Context2 Γ n) (n := r) z (F := fun (y : Pos m) i =>
      parent (G y.1.1) (b y.1.1) (t y.1.1) (k y.1.1) (s y.1.1) i y.1.2 ∧
      (child (G y.1.1) (b y.1.1) (t y.1.1) (k y.1.1) (s y.1.1) i y.1.2).mark y.2)
      (f.both (e.mark.get (x := x) l))

end Layer

namespace Ink.Known

variable {d : α → ℕ}

theorem tree (g : Known Γ G) (hb : Num Γ b) (ht : Num Γ t)
    (hk : Num Γ k) (hw : Num Γ (fun i => Anchors.span (n i) (k i))) (hd : Num Γ d) :
    Layer.Known Γ (fun i => (G i).tree (b i) (t i) (k i) (d i)) := by
  let v i j := Layer.code ((G i).tree (b i) (t i) (k i) j)
  apply Layer.read
  refine Word.iterateFin (v := v) (Layer.root_known g.order).write hd ?_
    (Layer.cap_num g.order) (fun _ _ _ => Layer.size _)
  let x := fun z : Pos d => v z.1 z.2.val
  let Δ := (Γ.bindFin d).adjoin x
  have a : Layer.Known Δ (fun z => (G z.1).tree (b z.1) (t z.1) (k z.1) z.2.val) :=
    Layer.read (Word.input Δ none)
  have s (k : α → ℕ) (h : Num Γ k) : Num Δ (fun z => k z.1) :=
    Word.pull (h.liftFin d).ones id some (fun _ _ => rfl)
  exact (a.step ((g.lift d).adjoin x) (s _ hb) (s _ ht) (s _ hk) (s _ hw)).write

theorem piece (g : Known Γ G) (hb : Num Γ b) (ht : Num Γ t)
    (hk : Num Γ k) (hw : Num Γ (fun i => Anchors.span (n i) (k i))) (hd : Num Γ d)
    (hx : Num Γ (fun i => (x i).val)) :
    Piece.Known Γ (fun i => (G i).piece (b i) (t i) (k i) (d i) (x i)) :=
  (g.tree hb ht hk hw hd).piece (x := x) g hx

end Ink.Known

end GIE.Trees
