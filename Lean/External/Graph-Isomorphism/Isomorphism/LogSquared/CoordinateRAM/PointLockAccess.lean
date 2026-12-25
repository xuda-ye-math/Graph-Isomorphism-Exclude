module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockTarget

@[expose] public section

/-! # Recover both anchor predicates from the actual left permutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    {u : ∀ i, Stored (d i)} {l : ∀ i, Reached (d i)}
    (b : ∀ i, (l i).Hit (u i))

open PrefixRead


open GI.RAM.First.Quartic.LabelScheme Reached

theorem testAnchors (h : Names Γ x)
    (j : ∀ i, Option (decks b i).I) (hj : EligibleMark Γ (decks b) j)
    (g : ∀ i, (l i).Eligible (u i)) (hg : MoveWord Γ (decks b) g)
    (m : ∀ i, (decks b i).A.Frame)
    (f : Num Γ (fun i => bit (g i ∈ (decks b i).A.row (m i)))) :
    Num Γ (fun i => bit (g i ∈ Hit.target (m i) (j i) (l i) (u i))) := by
  have w : Scan.Table Γ (fun i => (x i).fullAction (g i).val) :=
    Word.congr hg fun i => congrArg (Codec.permutation _).put ((b i).left_action (g i))
  have p : Num Γ (fun i => (x i).markNumber (j i)) :=
    (Word.length hj).congr fun i => (b i).mark_length (j i)
  have a := h.quietRead (fun i => (g i).val) w
  have t := h.lockRead (fun i => (g i).val) w j p
  exact (bit_and (bit_and f a) t).congr fun i =>
    congrArg bit (propext ((b i).target_iff (m i) (j i) (g i)).symm)

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
