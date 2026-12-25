module

public import GIE.Tables.Advance

@[expose] public section

/-! # One priced oracle on arbitrary colors and all positive equal orders -/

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

open GI.LogSquared.Feedback

def cap (u : Round) := extent (size u) (extent (size u) ((u.b+2)^5))

theorem capacity : Count Round.input cap := by
  intro α Γ f w
  have h := Round.read (f := f) w
  exact extent_num (slots h) (extent_num (slots h) (degree_num (h.plan.width.add (.const _ 2))))

variable (D : Schedule L)

theorem length : Limited (fun u => u.input.length) (fuel L R S D) (fun u => u.n) (tape L R S) :=
  limited (capacity.paid (.input _ _)) fun u j _ =>
    Grid.bound (x := fun i k => Candidate.record ((trace L R S u j).data i k))
      fun i k => short_cap ((trace L R S u j).short i k)

theorem table (hr : SubsetProgram 20 R) :
    Routine c (fuel L R S D) Round.input (fun u => matrix (final L R S u)) := by
  apply Routine.loop (m := fun u : Round => u.n) (s := tape L R S)
  · exact fun e w => (Round.read (f := e) w).body.size
  · intro α Γ f w
    simp only [tape,trace]
    exact start (Round.read (f := f) w)
  · exact length L R S D
  · exact advance L R S D hr

def price (u : PairInput) := fuel L R S D u.choice

theorem decide_pair (hr : SubsetProgram 20 R) :
    Routine c (price L R S D) PairInput.input (fun u => binary (iso u)) := by
  have e := (table (c := c+1) L R S D hr).call (z := Round.input) Round.input
    (fun _ w => w) (fun _ w => w)
  have r : Routine c (fuel L R S D) Round.input (fun u => binary (iso u.toPairInput)) := by
    apply e.post
    intro α Γ f w
    obtain ⟨y,t⟩ := readPair w
    exact (read_final (a := fun i => final L R S (f i)) (Round.read y) t).write
  exact (r.pull PairInput.choice).pre Round.choose

end GIE.Tables
