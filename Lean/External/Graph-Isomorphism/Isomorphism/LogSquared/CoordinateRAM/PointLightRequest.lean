module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixInstall

@[expose] public section

/-! # Retrieve the exact ordered reply at a requested ticket -/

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

abbrev outsideAct (l : Reached d) :=
  a.fullAction.comp (remainingMap a.D a.embedFixed l.k)

namespace Hit

theorem right_action : b.deck.right = l.outsideAct := by
  apply MonoidHom.ext
  intro g
  change a.fullAction (remainingMap a.D a.embedFixed l.k g * 1) =
    a.fullAction (remainingMap a.D a.embedFixed l.k g)
  rw [mul_one]

theorem requested_word (i : Ticket a.D (space u) u.left l.k) (hi : i ∈ b.tickets) :
    Solvable.reply b.deck.right (b.light i) =
      Solvable.reply l.outsideAct (b.children i hi).answer := by
  rw [b.right_action]
  unfold light providedReply
  rw [dite_eq_left hi]
  rfl

end Hit
end Reached
end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
