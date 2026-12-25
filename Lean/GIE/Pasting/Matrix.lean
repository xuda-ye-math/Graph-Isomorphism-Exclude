module

public import GIE.Pasting.Data

@[expose] public section

/-! # The price of all ordered entries and the final compatible-table call -/

noncomputable section
namespace GIE.Pasting

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Actions

namespace Box

variable {l d : ℕ} (S : Backend.Tables l)

def value (z : Index) := Solvable.reply z.1.1.D.embedding (z.1.1.get S z.1.2 z.2)

theorem calls : Routine d (fun z => z.1.1.t) tape (value S) := by
  apply Routine.branch empty
  · intro α Γ f w
    exact Candidate.absent (r := fun i => pos (f i)) (load (f := f) w).2.2.2
  · apply Routine.poly
    intro α Γ f _
    apply (Word.bit _ false).congr
    intro i
    have e : pos (f i).val = none := (f i).2
    change _ = Solvable.reply _ ((pos (f i).val).bind _)
    rw [e]
    rfl
  · refine (Entry.routine (s := fun z => tape z.val) S call (fun f w => active (f := f) w)).congr ?_
    intro z
    have eq : pos z.1 = some ((call z).z) := (Option.some_get _).symm
    change _ = Solvable.reply _ ((pos z.val).bind _)
    rw [eq]
    rfl

theorem header : Transform input (fun u => u.D.tableHeader (u.matrix S)) := by
  intro α Γ f w
  have h := visible (x := f) w
  apply Acting.tableHeader_word (fun i => (f i).D) (fun i => (f i).matrix S)
    (Acting.header_word _ h.group.param h.group.degree h.group.perms) h.count
  exact Word.congr h.actions fun i => by simp only [matrix,row,RightAction.toPerm_ofPerm]

def output (u : Box) := Solvable.reply u.D.embedding (u.solve S).answer

theorem routine : Routine d Box.t input (output S) := by
  have r := S.array (fun u : Box => u.D) (fun u => u.matrix S)
    le_rfl (fun f w => (visible (x := f) w).count) (header S) (calls S)
  exact r.reserve d

end Box

end GIE.Pasting
