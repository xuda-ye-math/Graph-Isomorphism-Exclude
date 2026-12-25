module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreCompleteBy

@[expose] public section

/-! # Assemble the native ordered list of all selected-subgroup replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


theorem byTails (hm : Num Γ (fun i => (x i).points.length))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hl : Lists h main z Γ) (s : Solvers h main z)
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ i, branch (z (e i)), Scan.Table Δ (fun i => perm z (e i) (g i)) →
        Word Δ (fun i => Solvable.reply
          ((perm z (e i)).comp (selected (x (e i)) (h (e i)) (main (e i)) (z (e i))).T.subtype)
          (s (e i) (g i)))) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction (output h main z s i)) :=
  completeBy (fun i => (x i).stabilizerAction)
    (fun i => (x i).upper_injective.comp (x i).fixedGroup.subtype_injective)
    z (fun i => points (x i) (z i)) (fun i => (selected (x i) (h i) (main i) (z i)).T)
    (fun i => kernelRows (x i) (r := r i) (z i)) (fun i => tails (x i) (h i) (main i) (z i))
    s hm hz hl.1 hl.2 one

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
