module

public import Isomorphism.LogSquared.TowerRAM.TopAttach

@[expose] public section

/-! # The charged top fragment and its complete sequence of requests -/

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

open Track GI.Tasks
universe i
variable {X : Tariff.Auxiliary.{i}}
    (go : Respond t.R t.e X (Early.rules t.e t.w t.A t.C) t.w t.u (Sum.inl t.y))

def fragment := Equations.together t.main t.y u.en t.A t.C t.hw t.hu t.fee t.r
  t.he t.hf t.weak u.ht u.hg go
  (VectorRoute.pairs t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.weak t.hd
    (leaf t) u.H u.en u.ht u.hg)
  u.q u.req u.only (u.req.large_top u.ht u.only)

theorem empty : (u.fragment go).visits t.f = [] := rfl

set_option maxHeartbeats 50000 in
theorem body : (u.fragment go).body = u.route.solve t.main := by
  simp only [fragment,Equations.together,Fragment.terminal,ProjectedPlay.Route.solve,
    route,Setup.port,pairs,T,Z]

theorem played :
    Receipt t.main .top t.e t.port (Affine.packet u.T.action u.Z.job)
      (t.port.log (u.fragment go).body)
      (Solvable.reply u.T.action (t.port.output (u.fragment go).body)) := by
  rw [u.body go]
  exact u.receipt

end Upper

end GI.LogSquared.Wide.Wire.TowerPlay
end
