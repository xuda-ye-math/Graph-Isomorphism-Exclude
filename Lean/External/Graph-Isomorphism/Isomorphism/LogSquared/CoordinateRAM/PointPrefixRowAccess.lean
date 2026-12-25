module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowLists

@[expose] public section

/-! # Reduce the prefix operations to marked membership and actual light replies -/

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

open Reached

structure RowAccess (Γ : Formula.Context α) : Prop where
  test : ∀ m, FrameWord Γ (decks b) m → Fit (decks b) m →
    ∀ j, EligibleMark Γ (decks b) j →
      RowScan.Test (fun i => (decks b i).left) (fun i => Hit.target (m i) (j i) (l i) (u i)) Γ
  child : ∀ m, FrameWord Γ (decks b) m → Fit (decks b) m →
    ∀ j, EligibleMark Γ (decks b) j →
    ∀ w, MoveWord Γ (decks b) w → (∀ i, w i ∈ (decks b i).D.reps (m i) (j i)) →
    Word Γ (fun i => Solvable.reply (decks b i).right ((b i).light ((m i,j i),w i)))

theorem commands (h : Names Γ x) (s : Sizes Γ x) (t : Aligned b Γ)
    (cap : Num Γ (fun i => rowCap (x i).u (r i))) (p : RowAccess b Γ) :
    Commands Γ (decks b) where
  height m hm _ := heightRead b m hm
  extend m hm _ j hj := extendRead b h s m hm j hj
  reps m hm f j hj := (rowLists b h.toLengths t cap m f j (p.test m hm f j hj)).1
  gens m hm f j hj := (rowLists b h.toLengths t cap m f j (p.test m hm f j hj)).2
  member m hm f w hw := by
    have hj : EligibleMark Γ (decks b) (fun _ => none) := Word.const Γ []
    apply (p.test m hm f _ hj (e := id) ⟨id,fun _ _ => rfl⟩ w hw).congr
    intro i
    exact congrArg bit (propext ((b i).correct (m i) none (w i)).symm)
  child m hm f j hj w hw hw' := by
    apply (p.child m hm f j hj w hw hw').congr
    intro i
    exact congrArg (Solvable.reply (decks b i).right)
      ((b i).actual (m i) (j i) (w i) (f i) (hw' i)).symm

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
