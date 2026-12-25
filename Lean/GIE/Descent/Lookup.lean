module

public import GIE.Descent.Step
public import GIE.Backend.Second

@[expose] public section

/-! # Polynomial formulas for the first occupied parent and local multiplier -/

noncomputable section
namespace GIE.Descent

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
variable {X Y : ∀ i, List (Row (b i))} {l : ∀ i, List (Map (b i))}
  {f g : ∀ i, Map (b i)} {j : ∀ i, Slot (X i)} {s : ∀ i, Stamp (listGroup (l i))}

theorem rep_table (hb : Num Γ b) (h : ReadList Γ X) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => rep (X i) (j i)) := by
  let P i := (j i).val < (X i).length
  apply cases_word (Truth.less hj h.count)
  · let e := @Subtype.val α P
    let a : ReadList (Γ.reindex e) (fun z => X (e z)) := Word.reindex h e
    let w := fun z : Subtype P => (⟨(j (e z)).val,z.2⟩ : Fin (X (e z)).length)
    have u := (read_row (r := fun z => (X (e z)).get (w z))
      (a.get (i := w) (hj.reindex e))).rep
    exact Word.congr u (fun z => by dsimp [e,w]; rw [rep,dite_eq_left z.2]; rfl)
  · let e := @Subtype.val α (fun i => ¬P i)
    exact Word.congr (Scan.Table.identity (hb.reindex e))
      (fun z => by dsimp [e]; rw [rep,dite_eq_right z.2])

theorem idx_num (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X) (d : Scan.Table Γ f) :
    Num Γ (fun i => (idx (listGroup (l i)) (X i) (f i)).val) := by
  let m i := (X i).length+1
  apply first_num (fun i => exists_slot (listGroup (l i)) (X i) (f i))
    (h.count.add (Num.const Γ 1))
  have w := hb.liftFin m
  have y := rep_table (X := fun z : Pos m => X z.1) (j := fun z => z.2) w (h.liftFin m) (Num.finIndex Γ m)
  have z := (a.liftFin m).member ((d.liftFin m).mul (y.inv w) w) w
  apply Truth.either (Truth.num (Num.finIndex Γ m) (h.count.liftFin m))
  exact Truth.iff z (fun _ => (cosets _ _ _).symm)

theorem active_bit (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X)
    (hj : Num Γ (fun i => (j i).val)) :
    Truth Γ (fun i => Active (listGroup (l i)) (X i) (j i)) :=
  (Truth.less hj h.count).both (Truth.same (x := fun i =>
    idx (listGroup (l i)) (X i) (rep (X i) (j i))) (y := j)
    (idx_num hb a h (rep_table (j := j) hb h hj)) hj)

theorem coord_table (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X) (d : Scan.Table Γ f) :
    Scan.Table Γ (fun i => (coord (listGroup (l i)) (X i) (f i)).val) := by
  let w i := idx (listGroup (l i)) (X i) (f i)
  have z := rep_table (j := w) hb h (idx_num hb a h d)
  have q := d.mul (z.inv hb) hb
  apply (Word.iteEq (a.member q hb) (Num.const Γ 1) q (Scan.Table.identity hb)).congr
  intro i
  by_cases e : f i*(rep (X i) (idx (listGroup (l i)) (X i) (f i)))⁻¹ ∈ listGroup (l i) <;> simp [w,e,bit,coord]

theorem send_num (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X) (d : Scan.Table Γ f)
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (send (listGroup (l i)) (f i) (j i)).val) := by
  have t := (rep_table (j := j) hb h hj).mul d hb
  have u := active_bit (j := j) hb a h hj
  apply (Num.iteEq u (Num.const Γ 1) (idx_num hb a h t) hj).congr
  intro i
  by_cases e : Active (listGroup (l i)) (X i) (j i) <;> simp [send,e,bit]

theorem delta_table (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X) (d : Scan.Table Γ f)
    (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (delta (listGroup (l i)) (f i) (j i)).val) := by
  have t := (rep_table (j := j) hb h hj).mul d hb
  have u := active_bit (j := j) hb a h hj
  apply (Word.iteEq u (Num.const Γ 1) (coord_table hb a h t) (Scan.Table.identity hb)).congr
  intro i
  by_cases e : Active (listGroup (l i)) (X i) (j i) <;> simp [delta,e,bit]

end GIE.Descent
