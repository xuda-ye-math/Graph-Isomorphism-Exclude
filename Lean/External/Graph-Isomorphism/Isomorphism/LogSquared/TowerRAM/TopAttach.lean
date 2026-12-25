module

public import Isomorphism.LogSquared.TowerRAM.TopTables

@[expose] public section

/-! # The chief procedure and its two accounting wrappers agree on every pair -/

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

namespace Upper
variable {t : Setup} (u : Upper t)


set_option maxHeartbeats 45000 in
theorem same : u.link.Matches := by
  intro q
  simp only [link,route,Link.board,Link.L,Link.leaf,RouteData.number,RouteData.descent,
    L,image,Board.solve,pairs,VectorRoute.pairs,VectorRoute.raise,VectorRoute.procedure,
    VectorRoute.child,leaf,Top.leaf,VectorRoute.recover,VectorRoute.fill,Top.provide,
    ServiceJob.Q,Z,T,n,Setup.port]
  rfl

theorem attached : Attached .top u.route u.link :=
  ⟨rfl,rfl,rfl,u.root_seen,u.outer_seen,u.inner_seen,u.same⟩

theorem receipt :
    Receipt t.main .top t.e t.port (Affine.packet u.T.action u.Z.job)
      (t.port.log (u.route.solve t.main))
      (Solvable.reply u.T.action (t.port.output (u.route.solve t.main))) :=
  ⟨u.route,u.link,rfl,rfl,u.attached,rfl,rfl,rfl⟩

end Upper

end GI.LogSquared.Wide.Wire.TowerPlay
end
