module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixLetters
public import Isomorphism.LogSquared.CoordinateRAM.PointVectorSizes

@[expose] public section

/-! # Read the height and all one-letter extensions of a concrete frame -/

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

theorem heightRead (m : ∀ i, (decks b i).A.Frame) (hm : FrameWord Γ (decks b) m) :
    Num Γ (fun i => (decks b i).A.length (m i)) :=
  Roster.height (v := fun i => (x i).vectorList) (f := fun i => (x i).formList) (x := m) hm

theorem extendRead (h : Names Γ x) (sizes : Sizes Γ x)
    (m : ∀ i, (decks b i).A.Frame) (hm : FrameWord Γ (decks b) m)
    (j : ∀ i, (decks b i).I) (hj : Word Γ (fun i => (decks b i).site (j i))) :
    Archive.Visible Γ (fun i v => (decks b i).frame (Prefix.push (decks b i).A (m i) (j i) v))
      (fun i => (decks b i).D.letters (j i)) := by
  have p : Num Γ (fun i => Roster.rank (Hit.sites (x i)) (j i)) := by
    apply hj.headField.congr
    intro i
    simpa only [List.append_nil] using! field_zero (Roster.rank (Hit.sites (x i)) (j i)) []
  have e : (fun i v => (decks b i).frame (Prefix.push (decks b i).A (m i) (j i) v)) =
      (fun i v => Roster.stamp (x i).vectorList (x i).formList (Roster.insertAt (m i) (j i) v)) := by
    funext i v
    cases v <;> rfl
  rw [e]
  exact Roster.letters (fun i => Hit.sites (x i))
    (fun i => alphabet (x i).D (Main (x i).D).subtype (main_names (x i).D))
    (fun i => dualAlphabet (x i).D (Main (x i).D).subtype (main_names (x i).D))
    (fun i => (x i).vectorList) (fun i => (x i).formList)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => List.length_map _)
    h.heavyList.count sizes m hm j p

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
