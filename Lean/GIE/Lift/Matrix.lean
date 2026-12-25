module

public import GIE.Lift.Cells
public import GIE.Lift.Sequence

@[expose] public section

/-! # Evaluating a signature on either scene by polynomial scans -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

open GIE.Closure
namespace Scene

theorem width_num (hn : Num Γ n) : Num Γ (fun i => width (n i)) :=
  (hn.add (Num.const _ 1)).mul (hn.mul hn)

variable {D L : ∀ i, Palette (n i)} {P : ∀ i, Relation (Fin (n i))}

theorem test_read {x y : ∀ i, Fin (n i)} {j : ∀ i, Fin (width (n i))}
    (hn : Num Γ n) (a : Grid Γ D) (b : Grid Γ L) (p : Board Γ P)
    (hx : Num Γ (fun i => (x i).val)) (hj : Num Γ (fun i => (j i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    Truth Γ (fun i => test (D i) (L i) (P i) (x i) (j i) (y i)) := by
  obtain ⟨r,s⟩ := digits (m := fun i => n i+1) (j := j) (hn.mul hn) hj
  obtain ⟨u,v⟩ := digits (m := n) (j := fun i => (j i).modNat) hn s
  have tag := a.get (x := fun i => (j i).modNat.divNat)
    (y := fun i => (j i).modNat.modNat) u v
  have w := compute_mass (x := x) (y := y) hn p b hx hy tag
  have z := Num.const Γ 0
  exact ((Truth.num r z).both (p.get (x := x) (y := y) hx hy)).either
    ((Truth.less z r).both (Truth.less w r).neg)

theorem make_stamp {x : ∀ i, Fin (n i)}
    (hn : Num Γ n) (a : Grid Γ D) (b : Grid Γ L) (p : Board Γ P)
    (hx : Num Γ (fun i => (x i).val)) :
    SetWord Γ (fun i => stamp (test (D i) (L i) (P i) (x i))) := by
  let k i := width (n i)
  let v := fun z : Pos k => n z.1
  apply stamp_word hn (width_num hn)
  apply Board.make (width_num hn) hn
  exact test_read (n := fun z : Pos v => n z.1.1)
    (x := fun z => x z.1.1) (y := Sigma.snd) (j := fun z => z.1.2)
    ((hn.liftFin k).liftFin v) ((a.lift k).lift v) ((b.lift k).lift v) ((p.lift k).lift v)
    ((hx.liftFin k).liftFin v) ((Num.finIndex Γ k).liftFin v) (Num.finIndex _ v)

theorem encode (hn : Num Γ n) (a : Grid Γ D) (b : Grid Γ L) (p : Board Γ P) :
    Given Γ (fun i => signature (D i) (L i) (P i)) := by
  apply View.make (a := fun i j => labelWord (signature (D i) (L i) (P i) j)) hn
  have z := make_stamp (n := next n) (x := Sigma.snd) (hn.liftFin n)
    (a.lift n) (b.lift n) (p.lift n) (Num.finIndex Γ n)
  exact writePair z (Word.const _ [])

end Scene

end GIE.Lift
