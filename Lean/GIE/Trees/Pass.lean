module

public import GIE.Trees.Build

@[expose] public section

/-! # Checking every boundary and the empty terminal depth -/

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

theorem small_test {A : ∀ i, Piece (n i)} (a : Piece.Known Γ A)
    (hb : Num Γ b) (ht : Num Γ t)
    (hk : Num Γ k) (hw : Num Γ (fun i => Anchors.span (n i) (k i))) :
    Truth Γ (fun i => Small (b i) (t i) (k i) (A i)) := by
  have h := route_known a hb ht hk hw
  have s := (Truth.less hb a.mark.count).neg.iff fun _ => not_lt
  have v := (h.lift n).boundary (n := next n) (x := Sigma.snd) (Num.finIndex Γ n)
  have e := (Truth.less (hb.liftFin n) v.count).neg.iff fun _ => not_lt
  have z := Truth.all h.order
    (F := fun i x => amount ((route (A i) (b i) (t i) (k i)).rim x) ≤ b i) e
  have ok := (Truth.num hk (.const _ 0)).either (Selection.accepts_test a ht hk hw)
  exact (s.both (z.both ok)).iff fun _ =>
    ⟨fun r => ⟨r.1,r.2.1,r.2.2⟩,fun r => ⟨r.mark,r.rim,r.eligible⟩⟩

theorem Ink.Known.test (g : Known Γ G) (hb : Num Γ b) (ht : Num Γ t)
    (hk : Num Γ k) (hw : Num Γ (fun i => Anchors.span (n i) (k i))) :
    Truth Γ (fun i => (G i).Pass (b i) (t i) (k i)) := by
  have h := (g.lift n).lift (next n)
  have c := (hb.liftFin n).liftFin (next n)
  have r := (ht.liftFin n).liftFin (next n)
  have w := (hk.liftFin n).liftFin (next n)
  have p := (hw.liftFin n).liftFin (next n)
  have f := h.piece (n := next (next n)) (x := Sigma.snd) c r w p (ix Γ n) (iy Γ n)
  have e := (g.tree hb ht hk hw g.order).part.neg g.order
  apply Truth.both
  · exact Truth.all₂ (P := fun i d j => Small (b i) (t i) (k i) ((G i).piece (b i) (t i) (k i) d.val j))
      g.order (small_test f c r w p)
  · apply Truth.all₂ g.order
    exact ((e.lift n).lift (next n)).get (x := fun z => z.1.2) (y := Sigma.snd) (ix Γ n) (iy Γ n)

end GIE.Trees
