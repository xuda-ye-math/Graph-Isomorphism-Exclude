module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockPull

@[expose] public section

/-! # Install the marked membership predicate for every reindexed permutation -/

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

theorem checkedMove (f : FixedLetters Γ x) (h : Names Γ x) (s : Sizes Γ x)
    (m : ∀ i, (decks b i).A.Frame) (hm : FrameWord Γ (decks b) m)
    (j : ∀ i, Option (decks b i).I) (hj : EligibleMark Γ (decks b) j)
    (g : ∀ i, (l i).Eligible (u i)) (hg : MoveWord Γ (decks b) g) :
    Num Γ (fun i => bit (g i ∈ Hit.target (m i) (j i) (l i) (u i))) := by
  apply testAnchors b h j hj g hg m
  let z := fun i => embed (x i).D (space (u i)) (l i).k.val
    (spaceAt (x i).D (space (u i)) (u i).left (l i).k) (g i)
  have w : Scan.Table Γ (fun i => (x i).fullAction (z i).val) :=
    Word.congr hg fun i => congrArg (Codec.permutation _).put ((b i).left_action (g i))
  exact (f.frame h s z w m hm).congr fun i =>
    congrArg bit (propext ((b i).in_row (m i) (g i)))

theorem checkedRows (f : FixedLetters Γ x) (h : Names Γ x) (s : Sizes Γ x)
    (m : ∀ i, (decks b i).A.Frame) (hm : FrameWord Γ (decks b) m)
    (j : ∀ i, Option (decks b i).I) (hj : EligibleMark Γ (decks b) j) :
    RowScan.Test (fun i => (decks b i).left)
      (fun i => Hit.target (m i) (j i) (l i) (u i)) Γ := by
  intro β Δ e inc g hg
  exact checkedMove (fun i => b (e i)) (f.pull inc) (h.pull inc) (s.pull inc)
    (fun i => m (e i)) (Word.weaken hm inc) (fun i => j (e i)) (Word.weaken hj inc) g hg

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
