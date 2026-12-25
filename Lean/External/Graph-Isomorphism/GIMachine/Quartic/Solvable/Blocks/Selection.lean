module

public import GIMachine.Quartic.Solvable.Blocks.Orbit
public import GIMachine.Quartic.Solvable.Blocks.Family
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Selecting the exact block or orbit decision

Orbit size tests transitivity. A failed test emits the row-reduced
orbit cut. A successful test emits the full ordered block record,
including the kernel generator list before further compression.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

namespace Input

variable {α : Type} {Γ : Context α} {L : α → Labels}
variable (h : Input Γ L)
include h

theorem transitive : Num Γ (fun a => Image.bit ((L a).test = true)) := by
  apply (h.count.iteEq h.size (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  rw [(L a).test_size]
  by_cases he : (L a).reps.length = (L a).k <;> simp [Image.bit,he]

theorem blockChoice (ht : ∀ a, (L a).test = true) :
    Word Γ (fun a => (L a).F.decision (L a).choice) := by
  have hw := (Num.const Γ 2).put.append
    ((Listed.Pack.frame_word h.kernel).append (h.classes.put.append h.family))
  apply hw.congr
  intro a
  rw [Labels.choice,dite_eq_left (ht a)]
  rfl

theorem orbitCut (ht : ∀ a, ¬ (L a).test = true) :
    Word Γ (fun a => (L a).F.decision (L a).choice) := by
  apply ((Num.const Γ 0).put.append (h.sum (fun a => (L a).orbit) h.orbit)).congr
  intro a
  rw [Labels.choice,dite_eq_right (ht a)]
  rfl

theorem choice : Word Γ (fun a => (L a).F.decision (L a).choice) :=
  Image.cases_word h.transitive
    ((h.reindex _).blockChoice (fun a => a.property))
    ((h.reindex _).orbitCut (fun a => a.property))

end Input

theorem available : Available := fun h => h.choice

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks
