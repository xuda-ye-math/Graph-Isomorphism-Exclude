module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankReserve

@[expose] public section

/-! # Use the charged scan before invoking a solver for unaffordable products -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport
theorem splitComputed {P : α → Prop} [DecidablePred P]
    (hp : Num Γ (fun i => bit (P i)))
    (yes : Computed (Γ.reindex (@Subtype.val α P)) (fun i => q i.val))
    (no : Computed (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => q i.val)) :
    Computed Γ q := by
  obtain ⟨y,hy,ey⟩ := yes
  obtain ⟨n,hn,en⟩ := no
  let r : ∀ i, Option (GeneratorCoset (HeavyProduct (q i).a.D)) := fun i => if e : P i then y ⟨i,e⟩ else n ⟨i,e⟩
  refine ⟨r,cases_word hp ?_ ?_,?_⟩
  · exact hy.congr fun i => by simp only [r,dite_eq_left i.property]
  · exact hn.congr fun i => by simp only [r,dite_eq_right i.property]
  intro i
  unfold r
  split
  · next h => exact ey ⟨i,h⟩
  · next h => exact en ⟨i,h⟩

theorem solveLarge (p : MainCase) : Solves := by
  rw [computed_iff]
  intro β Δ t h pos
  obtain ⟨m,hm,hb⟩ := reserve h
  apply splitComputed (affordable h hm)
  · exact scan (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
      (hm.pull Subtype.val id (fun _ _ => rfl)) (fun i => i.property)
  exact p _ (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
    (fun i => pos i.val) (fun i => (hb i.val).trans_lt (Nat.lt_of_not_ge i.property))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
