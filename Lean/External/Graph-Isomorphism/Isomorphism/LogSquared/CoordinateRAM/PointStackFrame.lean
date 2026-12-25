module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRank

@[expose] public section

/-! # Each frame column is the corresponding vector of the ordered basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead

variable {K S V : Type} [Field K] [Group S] [AddCommGroup V] [Module K V]
    {m n : ℕ} {U W : Submodule K V}

def columns (x : Stack.Rows K V m) := (List.finRange m).map fun i => x (Pi.single i 1)

theorem frame_columns (b : IndexedBasis K U) : columns (Stack.frame b.2) = values b := by
  unfold columns values
  apply List.map_congr_left
  intro i _
  change (b.2.equivFun.symm (Pi.single i 1)).val = _
  rw [Basis.equivFun_symm_single]

theorem align_columns (b : IndexedBasis K U) (c : IndexedBasis K W) (he : b.1 = c.1) :
    columns (Stack.frame (align b c he)) = values c := by
  obtain ⟨i,b⟩ := b
  obtain ⟨j,c⟩ := c
  change i = j at he
  subst j
  have h : align (⟨i,b⟩ : IndexedBasis K U) (⟨i,c⟩ : IndexedBasis K W) rfl = c := by
    change c.reindex (Equiv.refl (Fin i)) = c
    simp
  exact (congrArg (fun e : Basis (Fin i) K W => columns (Stack.frame e)) h).trans
    (frame_columns ⟨i,c⟩)

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
