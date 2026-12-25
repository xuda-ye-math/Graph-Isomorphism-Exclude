module

public import GIReduce.LogSquared.Positions.ChartScan
public import GITheory.LogSquared.Positions.LockedOrbits

@[expose] public section

/-!
# Joint faithfulness and the row test on the actual lifted subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable (hi : Function.Injective η)
include hi

theorem joint : JointFaithful (heavy D η fixedNames) (light D η) := by
  intro g hg he
  apply hi
  rw [map_one]
  apply Subtype.ext
  apply Wreath.ext
  · funext x
    by_cases hx : Nat.clog 2 (u+2) ≤ w (A.color x)
    · exact (heavy_idle D η fixedNames ⟨x,hx⟩ g).mp (he _)
    exact congrArg (fun y : Wreath D.Base (Light A w u) =>
      y.base ⟨x,lt_of_not_ge hx⟩) hg
  apply Equiv.ext
  intro x
  by_cases hx : Nat.clog 2 (u+2) ≤ w (A.color x)
  · exact fixedNames g ⟨x,hx⟩
  exact congrArg (fun y : Wreath D.Base (Light A w u) =>
    (y.outer ⟨x,lt_of_not_ge hx⟩).val) hg

theorem separates [Finite S] {R : Type} [Ring R] [Finite R] (E : UnitSection S R)
    (Y : Subgroup S) {r : ℕ} (hY : (heavy D η fixedNames).eligible r Y)
    (h : ∀ x, (heavy D η fixedNames).length x ≤ 4*r → ∀ i, ∀ y ∈ Y,
      (E.s y : R) ∈ E.span (testRow (heavy D η fixedNames) (light D η) x i)) :
    ∀ y ∈ Y, ∃ a : E.Bˣ, (E.s y : R) = ((a : E.B) : R) := by
  have := hY.1
  exact locked_separation _ _ Y hY.2 (joint D η fixedNames hi) E h

end Chart

end Mixed
end GI.LogSquared.Positions
end

