module

public import GIE.Descent.Transition
public import GIE.Integration.Records

@[expose] public section

/-! # A single charged loop independent of the number of rows -/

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

namespace Task

variable (p : Provider) (S : CoprimeSolver)

def price (q : Task) := max 5 q.b

def state (q : Task) (i : ℕ) := (q.chain p S i).word

def atTime (z : Positions count) : Turn := ⟨z.1,z.1.chain p S z.2.val⟩

theorem loop {d : ℕ} (h : Turn.service S (d+1)) :
    Routine d price input (fun q => state p S q q.count) := by
  refine Routine.loop (s := state p S) count_num init
    (limited (capacity_num.paid (.input _ _)) fun _ _ _ => Node.size _) ?_
  refine (((Turn.run p S h).pull (atTime p S)).pre ?_)
  intro α Γ e w
  exact (readNat w).2

def output (q : Task) := Candidate.record (q.result p S).answer

theorem run (h : SubsetProgram 20 S) :
    Routine 8 price input (output p S) := by
  have a := Tuples.Request.Coset.routine (S := S) (d := 18)
    (Tuples.Request.routine (S := S) (d := 19) h)
  have j := Step.run (S := S) (d := 9) ((Step.program a).limit (by decide))
  exact (loop p S j).post fun _ w => (readPair w).2

end Task

end GIE.Descent
