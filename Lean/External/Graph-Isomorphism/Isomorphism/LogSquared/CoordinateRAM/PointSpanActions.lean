module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanRun

@[expose] public section

/-! # The restored coset uses the coordinate action on the heavy product -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

theorem mapReply {G H : Type} [Group G] [Group H] {n : ℕ} (u : G →* Perm n)
    (f : H →* G) (q : Option (GeneratorCoset H)) :
    Solvable.reply u (q.map (GeneratorCoset.project f)) = Solvable.reply (u.comp f) q := by
  cases q with
  | none => rfl
  | some c =>
    simp only [Solvable.reply,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl

attribute [local instance] Atlas.rightModule Atlas.rightTower
namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r} (l : Reached d)
variable (u : Stored d) (solver : ProductSolver a.D u.model u.left r)

abbrev productAct := l.coreAct.comp (coordinates a.D).symm.toMonoidHom

theorem readRestored (g : l.Batch) :
    Solvable.reply (l.batchAct.comp l.fromCore) (l.restored u solver (g.val * l.spanMove)).answer =
      Solvable.reply l.productAct (l.productAt u solver g).answer :=
  mapReply l.coreAct (coordinates a.D).symm.toMonoidHom (l.productAt u solver g).answer

def Via : Prop :=
  (l.bundle u).span =
    (atSite a.D u.model d.layout a.s u.left u.right l.t l.k l.j l.q).run (solver l.k)

theorem via_eq (h : l.Via u solver) :
    l.spanAnswer u = l.assemble (fun g => (l.restored u solver (g.val * l.spanMove)).answer) :=
  (congrArg (fun v => v.answer) h).trans (l.planned_eq u solver)

end Reached

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
