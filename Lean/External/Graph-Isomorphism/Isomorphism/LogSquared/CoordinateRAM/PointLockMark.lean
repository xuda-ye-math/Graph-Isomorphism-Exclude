module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockLight

@[expose] public section

/-! # Decode an optional mark without choosing a default heavy site -/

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
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

open BranchPlan.Reached

variable (a : PointBoard) [Fintype a.I]
def markNumber : Option (Heavy a.A a.w a.u) → ℕ
  | none => 0
  | some k => Roster.rank (Hit.sites a) k + 2

def lockAt (g : a.D.lifted.ambient) (k : Option (Heavy a.A a.w a.u)) :=
  ∀ j : Heavy a.A a.w a.u, k = some j → a.idleAt g j.val

theorem marked_iff (g : a.D.lifted.ambient) (k : Option (Heavy a.A a.w a.u)) :
    (∀ j : Fin (heavyOrder a.D).length,
       ¬ (a.markNumber k = j.val + 2 ∧ ¬ a.idleAt g ((heavyOrder a.D).get j).val)) ↔
      a.lockAt g k := by
  constructor
  · intro h i e
    subst k
    specialize h (Roster.position (Hit.sites a) i)
    have v : a.idleAt g ((Hit.sites a).rows.get (Roster.position (Hit.sites a) i)).val :=
      not_not.mp (fun t => h ⟨rfl,t⟩)
    rwa [Roster.retrieve] at v
  · intro h j e
    apply e.2
    apply h
    cases k with
    | none => simp [markNumber] at e
    | some i =>
      apply congrArg some
      apply Roster.rank_inj (Hit.sites a)
      exact (Nat.add_right_cancel e.1).trans (Roster.rank_at (Hit.sites a) j).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
