module

public import Isomorphism.LogSquared.CarrierRAM.Width
public import GIReduce.Bound.LogSquared.Stages.Install

@[expose] public section

/-! # The returned chart packets are compact even at a guarded stage -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula

open GI.Faithful.Ordinary.Elementary GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d}

universe i
variable {w u work calls : ℕ} {c : Rules} {X : Tariff.Auxiliary.{i}}

theorem packed_run {H Q I : Type} [Group H] [Group Q] [DecidableEq H] {n : ℕ}
    (C : GI.Abelian.Preliminary.Cover.Chart H Q I n) (fee : ℕ)
    (q : Dialogue R c w u (GI.Tables.Answer H)) (f : Inputs R c w u) :
    GI.Tables.Compact n ((GI.Query.charge fee (q.bind fun y => .done (C.packed y))).run f) := by
  rw [GI.Query.run,GI.Query.run_bind,GI.Query.run]
  exact C.packed_compact _

theorem marked_fits (main : GI.CFSG) (v : Active.Packet R e hd) :
    Jobs.ChartRAM.Fits (marked v) (((Cost.extent j e)^chartPower)^8) :=
  (marked_profile v).fits (marked_width main v) ((Cost.room j e).trans (cap_large j e))

theorem marked_within (main : GI.CFSG) (v : Active.Packet R e hd)
    (go : Stages.At R e hd X c w u (.inl v)) (fee : ℕ) (t : Stages.markedPlan v go work calls)
    (f : Inputs R c w u) :
    Within (Cost.extent j e) (MarkedChart.packet v)
      ((Stages.markedAction v go fee t).body.run f) := by
  apply chart (marked v) (marked_fits main v)
  dsimp only [Stages.markedAction,Stages.charge,Stages.stageAction,Stages.Plan.action]
  exact packed_run (Active.presentation v.item v.seed v.mark) fee (Stages.Plan.body t) f

variable (v : Wide.Principal.Packet R e hd) (b : GI.Tables.Answer (v.item.task.Γ v.frame))
    (y : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (hy : v.item.task.LinearFits v.frame v.item.inside v.live y)

theorem principal_fits (hy : v.item.task.LinearFits v.frame v.item.inside v.live y) :
    Jobs.ChartRAM.Fits (principal v b y) (((Cost.extent j e)^chartPower)^8) :=
  (principal_profile v b y hy).fits (linear_width v) ((Cost.room j e).trans (cap_large j e))

theorem principal_within
    (h : Track.Reaches R e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (go : Stages.Route v X c w u (.preliminary b y hy) h)
    (fee : ℕ) (t : Stages.linearPlan v b y hy h go work calls) (f : Inputs R c w u) :
    Within (Cost.extent j e) (Wire.LinearPlay.packet (Stages.replace v (.preliminary b y hy) h))
      ((Stages.linearAction v b y hy h go fee t).body.run f) := by
  apply chart (principal v b y) (principal_fits v b y hy)
  dsimp only [Stages.linearAction,Stages.charge,Stages.stageAction,Stages.Plan.action]
  exact packed_run (v.item.task.principalDirect v.frame v.item.inside v.live v.exact b)
    fee (Stages.Plan.body t) f

end GI.LogSquared.Wide.VectorEntry.Carrier
end
