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

def batches (u : Round) := Labels.peak fun d : Fin u.n =>
  Labels.peak fun i : Key u => Labels.peak fun j : Key u =>
    (job L R S ⟨u,d⟩ i j).query.batches

theorem cell_le (z : Phase) (i j : Key z.1) :
    (job L R S z i j).query.batches ≤ batches L R S z.1 := by
  let f (d : Fin z.1.n) (i j : Key z.1) := (job L R S ⟨z.1,d⟩ i j).query.batches
  exact (below_peak (f z.2 i) j).trans ((below_peak (fun i => Labels.peak (f z.2 i)) i).trans
    (below_peak (fun d => Labels.peak fun i => Labels.peak (f d i)) z.2))

variable (D : Schedule L)

def fuel (u : Round) := D.cost u.t u.b (batches L R S u)

def tape (u : Round) (j : ℕ) := matrix (trace L R S u j)

def page (z : Phase) := stage z.1.input z.2.val (tape L R S z.1 z.2.val)

def span (z : Phase) := size z.1

abbrev Entry := Machine.Cells span span

def request (v : Entry) := job L R S v.1.1 v.1.2 v.2

theorem send : Transform (Machine.indexed (Machine.indexed (page L R S) span) (fun z => span z.1))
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
    ⟨h.plan.length,h.plan.cap,⟨h.body.size,h.plan.degree,h.plan.width,
      read_slot (i := i) h a d,read_slot (i := k) h b d⟩⟩
    (visible (a := fun x => later L R S (f x).1.1) h y)
    (names (i := i) h a) (names (i := k) h b)

theorem count : Count (page L R S) span := by
  intro α Γ f w
  exact slots (Round.read (f := fun i => (f i).1) (readStage w).2.1)

theorem advance (hr : SubsetProgram 20 R) :
    Routine c (fun z : Phase => fuel L R S D z.1) (page L R S)
      (fun z => tape L R S z.1 (z.2.val+1)) := by
  refine Routine.grid (j := 0) (n := span) (m := span) (x := page L R S)
    (d := fun z : Phase => fuel L R S D z.1)
    (f := fun z i j => Candidate.record ((trace L R S z.1 (z.2.val+1)).data i j))
    (count L R S) (count L R S) ?_
  have a := ((Compare.routine (d := 0) L D S hr).pull (request L R S)).pre (send L R S)
  apply (a.raise (e := fun v : Entry => fuel L R S D v.1.1.1)
    (fun v => D.raise _ _ (cell_le L R S v.1.1 v.1.2 v.2))).congr
  intro v
  exact congrArg Candidate.record (next_data L R S v.1.1 v.1.2 v.2).symm

end GIE.Tables
