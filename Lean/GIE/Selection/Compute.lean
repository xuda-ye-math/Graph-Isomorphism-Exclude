module

public import GIE.Selection.Read

@[expose] public section

/-! # Charging the search over all padded words, including failed class tests -/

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

theorem good_test (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) (hx : Num Γ (fun i => (x i).val)) :
    Truth Γ (fun i => good (A i) (t i) (k i) (x i)) := by
  let r i := span (n i) (k i)
  let s (z : Pos r) := n z.1
  have g := bare_known h
  apply (g.rest.get (x := x) hx).both
  apply Truth.any hw (F := fun i a => ∀ y, (A i).interior y → dial (A i) y = dial (A i) (x i) →
    (initial (A i) a).domain (t i) y)
  have m := domain_mask (n := s) (k := fun z => k z.1) (a := Sigma.snd) (h.lift r)
    (ht.liftFin r) (hk.liftFin r) (hw.liftFin r) (Num.finIndex Γ r)
  apply Truth.all (g.order.liftFin r) (F := fun z y => (A z.1).interior y →
    dial (A z.1) y = dial (A z.1) (x z.1) → (initial (A z.1) z.2).domain (t z.1) y)
  have f := Num.finIndex (Γ.bindFin r) s
  have y := dial_num (n := next s) (x := Sigma.snd) ((h.lift r).lift s) f
  have z := ((dial_num (x := x) h hx).liftFin r).liftFin s
  exact (((g.rest.lift r).lift s).get (x := Sigma.snd) f).imp
    ((Truth.num y z).imp ((m.lift s).get (x := Sigma.snd) f))

theorem chosen_test (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) (hx : Num Γ (fun i => (x i).val)) :
    Truth Γ (fun i => chosen (A i) (t i) (k i) (x i)) := by
  have g := bare_known h
  apply (good_test (x := x) h ht hk hw hx).both
  apply Truth.all g.order (F := fun i y => good (A i) (t i) (k i) y →
    dial (A i) (x i) ≤ dial (A i) y)
  have f := Num.finIndex Γ n
  have z := good_test (n := next n) (x := Sigma.snd) (h.lift n)
    (ht.liftFin n) (hk.liftFin n) (hw.liftFin n) f
  have y := dial_num (n := next n) (x := Sigma.snd) (h.lift n) f
  exact z.imp ((Truth.less y ((dial_num (x := x) h hx).liftFin n)).neg.iff fun _ => not_lt)

theorem class_mask (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) :
    Mask Γ (fun i => chosen (A i) (t i) (k i)) := by
  apply Mask.make (bare_known h).order
  exact chosen_test (n := next n) (x := Sigma.snd) (h.lift n)
    (ht.liftFin n) (hk.liftFin n) (hw.liftFin n) (Num.finIndex Γ n)

theorem whole_seen (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) :
    Lift.Scene.Visible Γ (fun i => whole (A i) (t i) (k i)) := by
  refine ⟨h.inside,Mask.make (bare_known h).order ?_,Cores.links_board h⟩
  have f := Num.finIndex Γ n
  exact ((h.mark.lift n).get (x := Sigma.snd) f).either
    (((class_mask h ht hk hw).lift n).get (x := Sigma.snd) f)

end GIE.Selection
