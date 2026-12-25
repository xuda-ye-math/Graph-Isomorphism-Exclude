module

public import Isomorphism.LogSquared.TowerRAM.CellTables

@[expose] public section

/-! # Exact transcript for the orbit equation before lifting its answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace Cell
variable {t : Setup} (u : Cell t)


theorem same : u.link.Matches := by
  intro q
  simp only [link,route,Link.board,Link.L,Link.leaf,RouteData.number,RouteData.descent,
    L,image,Board.solve,pairs,OrbitCell.linear,VectorRoute.raise,OrbitCell.procedure,
    OrbitCell.child,leaf,Top.localLeaf,VectorRoute.recover,VectorRoute.fill,Top.provide,
    ServiceJob.Q,Setup.port]
  rfl

theorem attached : Attached .cell u.route u.link :=
  ⟨rfl,rfl,rfl,u.root_seen,u.outer_seen,u.inner_seen,u.same⟩

abbrev solve := OrbitCell.solve (M := u.M) t.main t.y t.A t.C t.hw t.hu t.fee t.r
  t.he t.hf t.weak t.hd (leaf t) u.x u.T u.T.classBound u.bounds u.small u.width
  u.origin u.simple u.positive (congrArg List.length u.gens)

theorem body : u.solve.run = u.route.solve t.main := by
  simp only [solve,OrbitCell.solve,Equations.Solution.price,route,ProjectedPlay.Route.solve,
    pairs,Setup.port]

theorem receipt :
    Receipt t.main .cell t.e t.port (Affine.packet u.T.action u.x)
      (t.port.log u.solve.run)
      (Solvable.reply u.T.action (t.port.output u.solve.run)) := by
  rw [u.body]
  exact ⟨u.route,u.link,rfl,rfl,u.attached,rfl,rfl,rfl⟩

end Cell

end GI.LogSquared.Wide.Wire.TowerPlay
end
