module

public import GIE.Search.Ask

@[expose] public section

/-! # A polynomial number of calls selects all images in order -/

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

open GI.LogSquared.Feedback

namespace Ask

def rows (a : Ask) := forcedRows a.room a.pins
def tape (a : Ask) (j : ℕ) := board (a.rows j)
abbrev Step := Positions size
def amount (z : Step) := size z.1
def page (z : Step) := stage z.1.input z.2.val (z.1.tape z.2.val)
def item (v : Positions amount) : Ask :=
  ⟨v.1.1.room,pin (v.1.1.rows v.1.2.val) v.1.2.val v.2⟩

theorem read_page {f : α → Step} (w : Word Γ (fun i => page (f i))) :
    Known Γ (fun i => (f i).1.room) ∧ Num Γ (fun i => (f i).2.val) ∧
    Board Γ (fun i => (f i).1.rows (f i).2.val) := by
  obtain ⟨j,a,s⟩ := readStage w
  exact ⟨(parse (f := fun i => (f i).1) a).1,j,s⟩

theorem count : Count page amount := fun f w => (read_page (f := f) w).1.size

theorem send_item : Transform (Machine.indexed page amount) (fun z => (item z).input) := by
  intro α Γ f w
  obtain ⟨j,p⟩ := readNat w
  obtain ⟨h,a,s⟩ := read_page (f := fun i => (f i).1) p
  exact writePair h.write (pin_known (x := fun i => (f i).2) h.size s a j)

def batch (z : Step) := mask (test z.1.room (z.1.rows z.2.val) z.2.val)

include S in
theorem probe_all (hr : SubsetProgram 20 R) :
    Routine c (fun z : Step => fee L z.1) page batch := by
  refine Routine.view (j := 0) (m := amount)
    (f := fun z i => binary (test z.1.room (z.1.rows z.2.val) z.2.val i)) count ?_
  exact ((check (c := 0) L R S hr).pull item).pre send_item

include S in
theorem step (hr : SubsetProgram 20 R) :
    Routine c (fun z : Step => fee L z.1) page
      (fun z => z.1.tape (z.2.val+1)) := by
  refine ((probe_all (c := c+1) L R S hr).call (z := page) page
    (fun _ w => w) (fun _ w => w)).post ?_
  intro α Γ f w
  obtain ⟨v,y⟩ := readPair w
  obtain ⟨h,j,s⟩ := read_page (f := f) v
  let u i := (f i).1.room
  let A i := (f i).1.rows (f i).2.val
  let k i := (f i).2.val
  have e := choose_num (P := A) (j := k) h y
  exact pin_known (x := fun i => choose (u i) (A i) (k i)) h.size s j e

theorem length :
    Limited (fun a => a.input.length) (fee L) size tape := by
  have bound : Count input (fun a => extent a.size (extent a.size 2)) :=
    fun f h => extent_num (order f h) (extent_num (order f h) (.const _ 2))
  exact limited (bound.paid (.input _ _)) fun a j _ => Board.size (a.rows j)

include S in
theorem build (hr : SubsetProgram 20 R) :
    Routine c (fee L) input (fun a => a.tape a.size) :=
  Routine.loop (s := tape) order (fun _ w => (readPair w).2) (length L) (step L R S hr)

end Ask

end GIE.Search
