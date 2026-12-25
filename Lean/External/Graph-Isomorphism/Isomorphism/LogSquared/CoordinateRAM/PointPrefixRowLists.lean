module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowTarget

@[expose] public section

/-! # Produce left representatives and row generators from the same marked membership test -/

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

theorem Aligned.leftLists (t : Aligned b Γ) :
    PermList Γ (fun i => (b i).gens.map (decks b i).left) := by
  apply Word.congr t.gens
  intro i
  exact congrArg (Codec.permutation _).list.put (List.map_congr_left
    fun g _ => ((b i).left_action g).symm)

theorem reps_eq (m : ∀ i, (decks b i).A.Frame) (j : ∀ i, Option (decks b i).I) (i : α) :
    (decks b i).D.reps (m i) (j i) =
      (GI.Position.Batches.tails (Hit.target (m i) (j i) (l i) (u i))
        (Hit.test (m i) (j i) (l i) (u i) (b i).gens)
        ((b i).correct (m i) (j i)) (b i).gens (rowCap (x i).u (r i))).map (·⁻¹) := by
  dsimp only [decks,Hit.deck,Hit.rows,GI.LogSquared.Positions.Mixed.Chart.data,
    GI.LogSquared.Positions.Mixed.Chart.representatives,leftList,rowTails,Hit.test,Hit.target,marked,localRow]
  rfl

theorem gens_eq (m : ∀ i, (decks b i).A.Frame) (j : ∀ i, Option (decks b i).I) (i : α) :
    (decks b i).D.gens (m i) (j i) =
      smallGenerators (Hit.target (m i) (j i) (l i) (u i))
        (Hit.test (m i) (j i) (l i) (u i) (b i).gens)
        ((b i).correct (m i) (j i)) (b i).gens (rowCap (x i).u (r i)) := by
  dsimp only [decks,Hit.deck,Hit.rows,GI.LogSquared.Positions.Mixed.Chart.data,
    rowList,rowGens,Hit.test,Hit.target,marked,localRow]
  rfl

set_option maxHeartbeats 600000 in
theorem rowLists (h : Lengths Γ x) (t : Aligned b Γ)
    (cap : Num Γ (fun i => rowCap (x i).u (r i)))
    (m : ∀ i, (decks b i).A.Frame) (hm : Fit (decks b) m)
    (j : ∀ i, Option (decks b i).I)
    (test : RowScan.Test (fun i => (decks b i).left)
      (fun i => Hit.target (m i) (j i) (l i) (u i)) Γ) :
    Archive.Visible Γ (fun i => (decks b i).image)
      (fun i => (decks b i).D.reps (m i) (j i)) ∧
    PermList Γ (fun i => ((decks b i).D.gens (m i) (j i)).map (decks b i).left) := by
  let : ∀ i, Finite ((l i).Eligible (u i)) := fun i =>
    Finite.of_injective _ ((l i).Eligible (u i)).subtype_injective
  simp only [reps_eq b m j,gens_eq b m j]
  exact RowScan.lists (J := fun i => (l i).Eligible (u i)) (n := fun i => (x i).points.length)
    (fun i => (decks b i).left) h.total
    (fun i => Hit.target (m i) (j i) (l i) (u i)) (fun i => (b i).gens)
    (fun i => Hit.test (m i) (j i) (l i) (u i) (b i).gens)
    (fun i => (b i).correct (m i) (j i)) cap (Aligned.leftLists b t)
    (fun i => Hit.price (m i) (j i) (l i) (u i) (hm i)) test

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
