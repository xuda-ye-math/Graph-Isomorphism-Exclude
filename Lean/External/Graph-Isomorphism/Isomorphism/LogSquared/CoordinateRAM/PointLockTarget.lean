module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockRead

@[expose] public section

/-! # Separate the row condition from the light and optional anchor tests -/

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

open PrefixRead
namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {l : Reached d} {u : Stored d} (b : l.Hit u)
namespace Hit

open GI.LogSquared.Positions

theorem mark_length (j : Option (Heavy a.A a.w a.u)) :
    (b.deck.mark j).length = a.markNumber j := by
  cases j with
  | none => rfl
  | some k =>
    change (true :: Codec.unary (Roster.rank (sites a) k)).length = _
    simp only [Codec.unary,List.length_cons,List.length_append,List.length_replicate,
      List.length_nil,markNumber]

theorem optional_iff (j : Option (Heavy a.A a.w a.u)) (g : l.Eligible u) :
    optionalLock a.D (l.Eligible u).subtype g j = true ↔ a.lockAt g.val j := by
  cases j with
  | none => simp [optionalLock,lockAt]
  | some k =>
    simp only [optionalLock,decide_eq_true_eq,lockAt,Option.some.injEq,forall_eq',idleAt]
    exact ⟨fun h => ⟨main_names a.D (embed a.D (space u) l.k.val
      (spaceAt a.D (space u) u.left l.k) g) k,h⟩,And.right⟩

theorem target_iff (m : (globalHeavy a.D).Frame) (j : Option (Heavy a.A a.w a.u))
    (g : l.Eligible u) :
    g ∈ target m j l u ↔ (g ∈ b.deck.A.row m ∧ a.quiet g.val) ∧ a.lockAt g.val j := by
  rw [← b.correct m j g]
  unfold Hit.test GI.LogSquared.Positions.Mixed.Chart.checkRow
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine and_congr (and_congr ?_ ?_) (optional_iff j g)
  · let names := span_names a.D (space u) l.k.val (spaceAt a.D (space u) u.left l.k)
    exact @Named.rowMember_iff _ _ _ _ _ _ _
      (heavy a.D (l.Eligible u).subtype names)
      (heavyVectors a.D _ names) (vectorEq a.D _ names)
      (forms a.D _ names) (formEq a.D _ names)
      (domain a.D (l.Eligible u).subtype (l.Eligible u).subtype_injective) b.gens b.top m g
  · unfold idleLight
    rw [decide_eq_true_eq]
    rfl

end Hit
end Reached
end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
