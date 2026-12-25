module

public import GIE.Descent.Visible

@[expose] public section

/-! # Writing each tuple in its own copy of the letter domain -/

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

variable {u : α → ℕ}

theorem copied {x : ∀ i, Tuples.Tuple (k i) (u i)} {j : ∀ i, Fin (m i)}
    {r : ∀ i, Perm (Fin (u i))} (hu : Num Γ u)
    (a : Num Γ (fun i => (j i).val)) (d : Scan.Table Γ r)
    (h : Word Γ (fun i => Tuples.arg (x i))) :
    Word Γ (fun i => Tuples.arg (relabel (fun t => finProdFinEquiv (j i,r i t)) (x i))) := by
  let n i := (x i).val.length
  have p : Wire.Records Γ (fun _ => Tuples.letter) (fun i => (x i).val) := h
  have z := Tuples.letter_num (Γ := Γ.bindFin n) (a := fun y => (x y.1).val.get y.2) p.entries
  have y := (d.liftFin n).apply (j := fun y => (x y.1).val.get y.2) z
  exact p.map (B := fun i => Fin (m i*u i)) (g := fun _ => Tuples.letter)
    (fun i t => finProdFinEquiv (j i,r i t)) (y.add ((hu.mul a).liftFin n)).put

theorem code_word (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X) (w : Shown Γ s)
    (d : Scan.Table Γ f) : Word Γ (fun i => Tuples.raw ((s i).code (X i) (f i))) := by
  let j i := idx (listGroup (l i)) (X i) (f i)
  let v i := coord (listGroup (l i)) (X i) (f i)
  let n i := (s i).Z.length
  have y := idx_num hb a h d
  have r := w.act hb a v (coord_table hb a h d)
  have q := copied (m := fun z : Pos n => (X z.1).length+1)
    (j := fun z => j z.1) (x := fun z => (s z.1).Z.get z.2)
    (w.size.liftFin n) (y.liftFin n) (r.liftFin n) w.family.entries
  exact y.put.append (w.family.map (g := fun _ => Tuples.arg) (B := fun i =>
    Tuples.Tuple (s i).k (((X i).length+1)*(s i).u))
    (fun i => relabel ((s i).entry (X i) (f i))) q)

theorem packets (hb : Num Γ b) (a : PermList Γ l) (h : ReadList Γ X) (w : Shown Γ s)
    (hY : ReadList Γ Y) (d : Scan.Table Γ f) :
    Tuples.Given Γ (fun i => (Y i).map ((s i).packet (X i) (f i))) := by
  let n i := (Y i).length
  have e := read_list hY
  have r := code_word (hb.liftFin n) (a.liftFin n) (h.liftFin n) (w.lift n)
    (e.rep.mul (d.liftFin n) (hb.liftFin n))
  exact hY.map (g := fun _ => Weighted.word Tuples.raw)
    (B := fun i => Weighted (Tuples.Raw ((X i).length+1) (s i).k (((X i).length+1)*(s i).u)))
    (fun i => (s i).packet (X i) (f i)) (writePair r (writePair e.color e.weight))

end GIE.Descent
