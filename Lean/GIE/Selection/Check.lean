module

public import GIE.Selection.Compute

@[expose] public section

/-! # Testing connectivity, the failure condition and the ordinary expansion -/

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

theorem connected_test (h : Piece.Known Γ A) : Truth Γ (fun i => connected (A i)) := by
  have a := bare_known h
  have v := (a.rest.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  apply Truth.all₂ (P := fun i x y => (A i).interior x → (A i).interior y →
    (bare (A i)).joined x y) a.order
  exact (v.get (x := x) (ix Γ n)).imp ((v.get (x := Sigma.snd) (iy Γ n)).imp
    (((a.joined.lift n).lift (next n)).get (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)))

theorem accepts_test (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) :
    Truth Γ (fun i => accepts (A i) (t i) (k i)) := by
  have g := bare_known h
  have f := Num.finIndex Γ n
  exact (connected_test h).imp
    ((Truth.any (F := fun i => (A i).interior) g.order
      ((g.rest.lift n).get (x := Sigma.snd) f)).imp
    (Truth.any (F := fun i => chosen (A i) (t i) (k i)) g.order
      (((class_mask h ht hk hw).lift n).get (x := Sigma.snd) f)))

theorem core_known (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) :
    Cut.Known Γ (fun i => core (A i) (t i) (k i)) := by
  have g := bare_known h
  obtain ⟨v,s,e⟩ := whole_seen h ht hk hw
  have q : Mask Γ (fun i => close (A i) (t i) (k i)) := by
    simp only [← whole_domain]
    exact Closure.compute g.order ht v e s
  refine ⟨h,Mask.make g.order ?_⟩
  have f := Num.finIndex Γ n
  have z := ((h.inside.lift n).get (x := Sigma.snd) f).both ((q.lift n).get (x := Sigma.snd) f)
  have r := (h.mark.lift n).get (x := Sigma.snd) f
  apply Num.congr (((connected_test h).lift n).number z r)
  intro i
  by_cases a : connected (A i.1) <;> simp [core,a]

end GIE.Selection
