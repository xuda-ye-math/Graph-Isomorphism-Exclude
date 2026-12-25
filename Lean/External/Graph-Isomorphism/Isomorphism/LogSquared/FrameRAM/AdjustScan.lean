module

public import Isomorphism.LogSquared.FrameRAM.AdjustColumn

@[expose] public section

/-! # Compute the selected column by equality tests on the projector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Adjust
open Blocks
variable {K G : α → Type} [∀ a, Field (K a)] [∀ a, Group (G a)] {c e : α → ℕ}
    (T : ∀ a, Twisted (K a) (G a) (c a) (e a)) (i : ∀ a, Fin (e a)) (g : ∀ a, G a)

theorem index (he : Num Γ e) (test :
    Num ((Γ.bindFin e).bindFin (fun z => e z.1)) (fun z => bit
      ((T z.1.1).twist (g z.1.1) (Matrix.single (i z.1.1) (i z.1.1) 1) z.2 z.1.2 = 0))) :
    Num Γ (fun a => (column (T a) (i a) (g a)).val) := by
  refine firstFin (p := fun a => live (T a) (i a) (g a)) he ?_
    (fun a => column (T a) (i a) (g a)) (fun a => hit _ _ _) (fun a => miss _ _ _)
  apply (bit_not (noneFin (he.liftFin e)
    (p := fun z k => (T z.1).twist (g z.1) (Matrix.single (i z.1) (i z.1) 1) k z.2 ≠ 0)
    (bit_not test))).congr
  intro z
  simp only [not_forall,not_not,live]

end Adjust

end GI.LogSquared.FrameRAM
end
