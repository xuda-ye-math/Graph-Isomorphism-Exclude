module

public import GIE.Search.Rows
public import GIE.Machine.Pair

@[expose] public section

/-! # Reading the unique final images as the witness permutation -/

noncomputable section
namespace GIE.Search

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

open GIE.Lists GIE.Trees

variable {u : α → Room} {P : ∀ i, Pins (u i).n}
variable (L : Port) (R : CoprimeSolver) {l c : ℕ} (S : Backend.Tables l)

theorem finish_known (s : ∀ i, hit (u i) (P i)) (h : Num Γ (fun i => (u i).n))
    (a : Board Γ (fun i => forcedRows (u i) (P i) (u i).n)) :
    Scan.Table Γ (fun i => finish (u i) (P i) (s i)) := by
  let n i := (u i).n
  apply Scan.table h
  apply firstFin (p := fun (z : Pos n) y => forcedRows (u z.1) (P z.1) (n z.1) z.2 y)
    (h.liftFin n) (((a.lift n).lift (next n)).get (x := fun z => z.1.2) (y := Sigma.snd)
      (ix Γ n) (iy Γ n))
  · exact fun z => (image _ _ (s z.1) _ _).mpr rfl
  · intro z y d r
    exact (show y < finish (u z.1) (P z.1) (s z.1) z.2 from d).ne ((image _ _ (s z.1) _ _).mp r).symm

namespace Ask

def output (a : Ask) := answer a.room a.pins

def encoded (a : Ask) := (Codec.answer a.size).put a.output

theorem print_answer {f : α → Ask} (n : Num Γ (fun i => (f i).size))
    (h : Truth Γ (fun i => (f i).yes)) (w : Word Γ (fun i => (f i).tape (f i).size)) :
    Word Γ (fun i => (f i).encoded) := by
  apply cases_word h
  · let e := @Subtype.val α (fun i => (f i).yes)
    have z := finish_known (u := fun j => (f (e j)).room) (P := fun j => (f (e j)).pins)
      (fun i => i.property) (n.reindex e) (w.reindex e)
    apply ((Word.bit _ true).append z).congr
    intro i
    have v : hit (f (e i)).room (f (e i)).pins := i.property
    change _ = (Codec.answer (f (e i)).size).put (answer (f (e i)).room (f (e i)).pins)
    rw [answer,dite_eq_left v]
    rfl
  · apply (Word.bit _ false).congr
    intro i
    have v : ¬hit (f i.val).room (f i.val).pins := i.property
    change _ = (Codec.answer (f i.val).size).put (answer (f i.val).room (f i.val).pins)
    rw [answer,dite_eq_right v]
    rfl

variable (D : Schedule L)

theorem solve (hr : SubsetProgram 20 R) : Routine c (fee L R S D) input encoded := by
  have a := (check (c := c+2) L R S D hr).raise (e := fee L R S D)
    (fun _ => D.raise _ _ (le_max_left ..))
  refine ((a.both (build L R S D hr)).call (z := input) input
    (fun _ w => w) (fun _ w => w)).post ?_
  intro α Γ f w
  obtain ⟨v,a⟩ := readPair w
  exact print_answer (f := f) (order f v) (Truth.read (readPair a).1) (readPair a).2

end Ask

end GIE.Search
