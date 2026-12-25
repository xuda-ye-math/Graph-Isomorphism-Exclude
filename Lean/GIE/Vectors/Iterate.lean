module

public import GIE.Vectors.Advance

@[expose] public section

/-! # Keeping all intermediate spaces in the original coordinate bound -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.LogSquared.ModuleTest GIE.Machine

variable {α : Type} {Γ : Context α} {z : α → Query}

open scoped Classical
namespace Read

variable (h : Read Γ z)
include h

theorem step (r : ∀ i, (z i).Screen) (hr : Word Γ (fun i => (r i).code)) :
    Word Γ (fun i => (r i).step.code) := by
  let P i := (r i).U ≠ ⊥
  apply cases_word (h.nonempty r hr)
  · let f := @Subtype.val α P
    exact ((h.reindex f).next (fun i => r (f i)) (hr.reindex f) (fun i => i.2)).congr
      fun i => by rw [Screen.step,dite_eq_left i.2]
  · let f := @Subtype.val α (fun i => ¬ P i)
    apply (hr.reindex f).congr
    intro i
    rw [Screen.step,dite_eq_right i.2]
    rfl

theorem stage {m : α → ℕ} (hm : Num Γ m) :
    Word Γ (fun i => ((z i).atStep (m i)).code) := by
  let v := fun i k => ((z i).atStep k).code
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => v t.1 t.2)
  have hd : Read Δ (fun b => z b.1) := read (h.write.pull Prod.fst some (fun _ _ => rfl))
  have go : Word Δ (fun t => v t.1 (t.2+1)) := by
    apply (hd.step (fun t => (z t.1).atStep t.2) (Word.input Δ none)).congr
    intro t
    rw [show v t.1 (t.2+1) = _ from congrArg Screen.code ((z t.1).at_step t.2)]
  have hw : Num Γ (fun i => (z i).N.width) :=
    (h.data.height.iteLe h.data.width h.data.width h.data.height).congr
      fun _ => (max_def ..).symm
  refine Word.iterate (v := v) h.data.basis hm go
    (Elimination.capacity_num h.data.prime hw h.data.width) ?_
  intro i k _
  apply (Elimination.rows_length (z i).N.coords.tests ((z i).atStep k).rows).trans
  exact Nat.add_le_add (Nat.add_le_add_right ((z i).atStep k).short _)
    (Nat.mul_le_mul_right _ ((z i).atStep k).short)

end Read

end GIE.Vectors.Query
