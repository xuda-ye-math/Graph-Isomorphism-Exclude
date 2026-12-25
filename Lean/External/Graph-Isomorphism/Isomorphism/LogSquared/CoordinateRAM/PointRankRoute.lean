module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankInterior

@[expose] public section

/-! # Restrict the open solver to interior ranks and large active mass -/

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
theorem interior {t : ℕ} (p : InteriorSolver t) (h : Displayed Γ q)
    (pos : ∀ i, 0 < (q i).k) (lt : ∀ i, (q i).k < (q i).n)
    (big : ∀ i, (q i).Large) : Computed Γ q := by
  obtain ⟨m,hm,hb⟩ := scanReserve h t
  apply splitComputed (affordable h hm)
  · exact scan (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
      (hm.pull Subtype.val id (fun _ _ => rfl)) (fun i => i.property)
  apply p _ (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
  intro i
  have hl := (hb i.val).trans_lt (Nat.lt_of_not_ge i.property)
  rw [← labelCount_eq] at hl
  have hh := large_scan (q i.val).a.D (q i.val).layout t hl
  exact ⟨pos i.val,lt i.val,big i.val,hl,hh.1,hh.2⟩

theorem reducePositive {t : ℕ} (p : InteriorSolver t) : Solves := by
  apply solveLarge
  intro β Δ z h pos big
  have full : Num Δ (fun i => bit ((z i).k = (z i).n)) := by
    apply (h.rank.iteEq h.n (Num.const Δ 1) (Num.const Δ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply splitComputed full
  · exact endpoint (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
      fun i => Or.inr i.property
  exact interior p (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩)
    (fun i => pos i.val) (fun i => lt_of_le_of_ne (z i.val).le i.property)
    (fun i => big i.val)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
