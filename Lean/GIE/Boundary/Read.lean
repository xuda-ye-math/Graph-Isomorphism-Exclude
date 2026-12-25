module

public import GIE.Boundary.Projection
public import GIE.Lift.Run

@[expose] public section

/-! # Computing padded restrictions by a bounded search -/

noncomputable section
namespace GIE.Boundary

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Occurrences GIE.Pasting GIE.Closure

variable {A B : ∀ i, Mark (n i)} {p : ∀ i, Maps (n i)}

theorem before_num {x : ∀ i, Fin (n i)} (hn : Num Γ n) (a : Mask Γ A)
    (hx : Num Γ (fun i => (x i).val)) : Num Γ (fun i => before (A i) (x i)) := by
  apply Truth.count hn (F := fun i y => A i y ∧ y < x i)
  have r := Num.finIndex Γ n
  exact ((a.lift n).get (x := Sigma.snd) r).both (Truth.less r (hx.liftFin n))

theorem slots_board (hn : Num Γ n) (hb : Num Γ b) (a : Mask Γ A) :
    Board Γ (fun i => slots (b i) (A i)) := by
  apply Board.make hn hb
  let m := fun z : Pos n => b z.1
  have r := Num.finIndex Γ n
  have f := (a.lift n).get (x := Sigma.snd) r
  have e := before_num (n := next n) (x := Sigma.snd) (hn.liftFin n) (a.lift n) r
  exact (f.lift m).both (Truth.num (e.liftFin m) (Num.finIndex _ m))

theorem both_ways {P Q : α → Prop} (p : Truth Γ P) (q : Truth Γ Q) :
    Truth Γ (fun i => P i ↔ Q i) :=
  ((p.imp q).both (q.imp p)).iff fun _ => iff_iff_implies_and_implies.symm

theorem fits_word {j k : ∀ i, Fin (b i)}
    (hn : Num Γ n) (hb : Num Γ b) (a : Mask Γ A) (c : Mask Γ B)
    (w : Scan.Table Γ p) (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Truth Γ (fun i => Fits (A i) (B i) (p i) (j i) (k i)) := by
  have l := (Truth.less hj c.count).neg
  have v := (l.iff fun _ => not_lt).imp (Truth.same (x := k) (y := j) hk hj)
  apply v.both
  apply Truth.all hn (F := fun i x => slots (b i) (A i) (p i x) (k i) ↔ slots (b i) (B i) x (j i))
  have r := Num.finIndex Γ n
  have u := (w.liftFin n).apply (j := Sigma.snd) r
  exact both_ways (((slots_board hn hb a).lift n).get (x := fun z => p z.1 z.2)
    (y := fun z => k z.1) u (hk.liftFin n))
    (((slots_board hn hb c).lift n).get (x := Sigma.snd) (y := fun z => j z.1) r (hj.liftFin n))

theorem restrict_table (hn : Num Γ n) (hb : Num Γ b) (a : Mask Γ A) (c : Mask Γ B)
    (w : Scan.Table Γ p) (h : ∀ i, MapsTo (A i) (B i) (p i))
    (e : ∀ i, amount (A i) ≤ b i) :
    Scan.Table Γ (fun i => restrict (h i) (e i)) := by
  apply Scan.table hb
  let Q := fun z : Pos b => Fits (A z.1) (B z.1) (p z.1) z.2
  have s : ∀ z, ∃ i, Q z i := fun z => exists_slot (h z.1) (e z.1) z.2
  have r := fits_word (b := next (next b)) (n := fun z : Pos (next b) => n z.1.1) (j := fun z => z.1.2) (k := Sigma.snd)
    ((hn.liftFin b).liftFin (next b)) ((hb.liftFin b).liftFin (next b))
    ((a.lift b).lift (next b)) ((c.lift b).lift (next b))
    ((w.liftFin b).liftFin (next b)) (ix Γ b) (iy Γ b)
  exact (first_num (Q := Q) s (hb.liftFin b) r).congr fun z =>
    congrArg Fin.val ((first_hit (s z)).unique (chosen (h z.1) (e z.1) z.2))

end GIE.Boundary
