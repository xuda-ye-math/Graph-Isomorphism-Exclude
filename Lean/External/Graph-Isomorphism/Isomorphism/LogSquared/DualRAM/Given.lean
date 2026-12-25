module

public import Isomorphism.LogSquared.DualRAM.Slot

@[expose] public section

/-! # Evaluating arbitrary alternating permutations on the original matrices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

structure Given {α : Type} (Γ : Context α) (z : α → SlotInput) : Prop where
  letters : Num Γ (fun i => (z i).j)
  display : Visible Γ (fun i => (z i).board)
  labels : PermList Γ (fun i => (z i).labels)
  matrices : Word Γ (Evaluate.store (fun i => (z i).board.encode) (fun i => (z i).matrices))

namespace Given

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {z : α → SlotInput} (h : Given Γ z)

include h

theorem pull {e : β → α} (inc : Inclusion Γ Δ e) : Given Δ (fun i => z (e i)) :=
  ⟨h.letters.weaken inc,h.display.pull inc,
    Word.weaken h.labels inc,h.matrices.weaken inc⟩

theorem lift (k : α → ℕ) : Given (Γ.bindFin k) (fun i => z i.1) :=
  ⟨h.letters.liftFin k,h.display.lift k,h.labels.liftFin k,
    h.matrices.liftFin k⟩

theorem image (g : ∀ i, (z i).A)
    (hx : Scan.Table Γ (fun i => (z i).A.subtype (g i))) :
    Word Γ (fun i => (z i).board.encode ((z i).image (g i))) := by
  have code := circuit_word h.letters h.labels hx
  have size := h.labels.count.congr (fun i => (z i).same_size.symm)
  apply Evaluate.result (p := fun i => (z i).script (g i)) (s := fun i => (z i).matrices)
    h.display.data h.display.inversion (fun i => (z i).legal (g i)) code size h.matrices
  intro i
  rw [← (z i).evaluated]
  exact Evaluate.last _ _

end Given

end GI.LogSquared.ShortDual
end
