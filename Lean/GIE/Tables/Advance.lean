module

public import GIE.Tables.Access

@[expose] public section

/-! # All entries of the new table use the same previous table -/

noncomputable section
namespace GIE.Tables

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

variable (L : Port) (R : CoprimeSolver) {l c : ℕ} (S : Backend.Tables l)

def fuel (u : Round) := max (degree u.b) (L.price u.b)

def tape (u : Round) (j : ℕ) := matrix (trace L R S u j)

def page (z : Phase) := stage z.1.input z.2.val (tape L R S z.1 z.2.val)

def span (z : Phase) := size z.1

abbrev Entry := Machine.Cells span span

def request (v : Entry) := job L R S v.1.1 v.1.2 v.2

theorem send : Transform (indexed (indexed (page L R S) span) (fun z => span z.1))
    (fun v : Entry => (request L R S v).input) := by
  intro α Γ f w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨a,w⟩ := readNat w
  obtain ⟨j,r,y⟩ := readStage w
  have h := Round.read (f := fun i => (f i).1.1.1) r
  have d := h.body.size.sub (j.add (.const _ 1))
  let i x := (f x).1.2
  let k x := (f x).2
  exact Compare.pack (f := fun x => request L R S (f x))
    ⟨h.body.size,degree_num h.width,h.width,read_slot (i := i) h a d,read_slot (i := k) h b d⟩
    (visible (a := fun x => later L R S (f x).1.1) h y)
    (names (i := i) h a) (names (i := k) h b)

theorem count : Count (page L R S) span := by
  intro α Γ f w
  exact slots (Round.read (f := fun i => (f i).1) (readStage w).2.1)

theorem advance (hr : SubsetProgram 20 R) :
    Routine c (fun z : Phase => fuel L z.1) (page L R S)
      (fun z => tape L R S z.1 (z.2.val+1)) := by
  refine Routine.grid (j := 0) (n := span) (m := span) (x := page L R S)
    (d := fun z : Phase => fuel L z.1)
    (f := fun z i j => Candidate.record ((trace L R S z.1 (z.2.val+1)).data i j))
    (count L R S) (count L R S) ?_
  refine Routine.congr (ι := Entry) (((Compare.routine (d := 0) L S hr).pull
    (request L R S)).pre (send L R S)) ?_
  intro v
  exact congrArg Candidate.record (next_data L R S v.1.1 v.1.2 v.2).symm

end GIE.Tables
