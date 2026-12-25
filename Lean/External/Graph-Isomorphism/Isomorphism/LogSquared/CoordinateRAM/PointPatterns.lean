module

public import GIMachine.First.Image.Conditional
public import GIReduce.LogSquared.Coordinates.AtomMask

@[expose] public section

/-! # Shared membership tests and cardinalities for four subsets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native GI.Vector.Source
open scoped _root_.Classical

theorem fixedFamily {X : Type} [Fintype X] (P : α → X → Prop)
    (each : ∀ x, Num Γ (fun i => bit (P i x))) :
    Num Γ (fun i => bit (∀ x, P i x)) := by
  have aux (s : Finset X) : Num Γ (fun i => bit (∀ x ∈ s, P i x)) := by
    induction s using Finset.induction_on with
    | empty => exact (Num.const _ 1).congr fun _ => (bit_true (by simp)).symm
    | @insert x s _ ih =>
      exact (bit_and (each x) ih).congr fun _ =>
        congrArg bit (propext (by simp))
  exact (aux Finset.univ).congr fun _ => congrArg bit (propext (by simp))

variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (seen : ∀ j, Num (Γ.bindFin n) (fun z => bit (z.2 ∈ B z.1 j)))
    (c : Atoms.Color)

include seen

theorem colorBits :
    Num (Γ.bindFin n) (fun z => bit (Atoms.pattern (B z.1) z.2 = c.val)) := by
  have test (j : Fin 4) :
      Num (Γ.bindFin n) (fun z => bit (Atoms.pattern (B z.1) z.2 j = c.val j)) := by
    cases c.val j with
    | false =>
      exact (bit_not (seen j)).congr fun _ => congrArg bit (propext (by simp [Atoms.pattern]))
    | true =>
      exact (seen j).congr fun _ => congrArg bit (propext (by simp [Atoms.pattern]))
  exact (fixedFamily (fun z j => Atoms.pattern (B z.1) z.2 j = c.val j) test).congr
    fun _ => congrArg bit (propext funext_iff.symm)

variable (hn : Num Γ n)
include hn

theorem colorCount : Num Γ (fun i => Fintype.card (Atoms.Atom (B i) c)) := by
  apply (hn.sumFin (f := fun i x => bit (Atoms.pattern (B i) x = c.val))
    (colorBits B seen c)).congr
  intro i
  rw [← Observation.size (B i) c]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Atoms.pattern (B i) x = c.val <;> simp [bit,h]


end GI.LogSquared.Wide.Wire.CoordinatePlay
end
