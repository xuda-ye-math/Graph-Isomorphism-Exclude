module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedProduct
public import Isomorphism.LogSquared.CoordinateRAM.PointStoredReader

@[expose] public section

/-! # Represent a reached section and its two exact intermediate replies -/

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

structure Reached {a : PointBoard} [Fintype a.I] {r : ℕ} (d : a.BranchPlan r) where
  t : a.upper
  ht : t ∈ a.representatives
  k : a.ShortRow r
  j : a.ShortRow r
  q : GeneratorCoset a.fixedGroup
  hq : q ∈ (a.cutRow d.layout k).branches j

namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    (l : Reached d) (u : Stored d)

abbrev spanAnswer := a.spanAt u.model d.layout u.left u.right u.src l.t l.k l.j l.q l.ht l.hq
abbrev pairAnswer := a.prefixReply u.model d.layout u.left u.right u.src l.t l.k l.j l.q l.ht l.hq
abbrev adjustment := a.shiftBy u.model d.layout u.left u.right u.src l.t l.k l.j l.q l.ht l.hq
abbrev image := a.proposal u.model d.layout u.left u.right u.src l.t l.k l.j l.q

abbrev batchAct := a.fullAction.comp (a.batchMap l.k)
abbrev pairs := a.fullAction.comp (a.pairMap u.model u.left l.k)

theorem translated :
    Adjusted.shift false a.points.length ((Codec.permutation _).put (a.fullAction (l.adjustment u)))
      (Solvable.reply (l.pairs u) (l.pairAnswer u)) = Solvable.reply a.fullAction (l.image u) := by
  exact (shift_reply a.fullAction (a.pairMap u.model u.left l.k)
    (l.adjustment u) (l.pairAnswer u)).trans (congrArg (Solvable.reply a.fullAction)
      (a.projected_shift u.model d.layout u.left u.right u.src l.t l.k l.j l.q l.ht l.hq).symm)

end Reached
end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
