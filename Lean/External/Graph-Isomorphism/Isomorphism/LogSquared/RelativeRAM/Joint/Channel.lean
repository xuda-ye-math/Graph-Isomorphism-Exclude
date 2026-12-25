module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Return
public import Isomorphism.LogSquared.RelativeRAM.Joint.Enlarge

@[expose] public section

/-! # A width-checked one-sided question on the extended quotient -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
structure Channel where
  z : Task
  base : WreathRequest z.x.k (z.x.G × z.extra.group)
  fit : base.q ≤ z.x.X.d

namespace Channel
variable (a : Channel)
abbrev X := a.z.x.X
abbrev s := a.z.x.s + a.z.extra.degree + 0
abbrev R := addAuxiliary a.z.enlarged a.base.overBase.extra
abbrev w := a.base.overBase.problem
abbrev data := a.z.data.pull (MonoidHom.fst _ a.base.overBase.extra.group)
abbrev room := a.z.port.pull (MonoidHom.fst _ a.base.overBase.extra.group)
abbrev bound := a.fit.trans (width_lower a.X.d a.X.w)
abbrev raw := a.data.ticket a.w.right a.w.left a.w.positive a.bound
abbrev call := OneSided.packet a.room a.z.x.h.cap a.w a.fit
abbrev step := a.X.script a.call
abbrev read := OneSided.decode a.room a.z.x.h.cap a.w a.fit a.R (a.X.f a.call)
abbrev response := a.w.response a.R a.read
abbrev θ := Wreath.map (Fin a.w.q) a.data.embed
abbrev joint := a.raw.onSource.comp a.θ
abbrev cost := a.w.q + a.w.q*a.s
abbrev input (c : GeneratorCoset a.w.Source) := Pullback.coset (Blocks.number a.R a.w.q) c
end Channel

structure Sent (Γ : Formula.Context α) (a : α → Channel) : Prop where
  visible : Visible Γ (fun i => (a i).z)
  count : Num Γ (fun i => (a i).w.q)
  left : Word Γ (fun i => (a i).input (a i).w.left)
  right : Word Γ (fun i => (a i).input (a i).w.right)

namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Sent Δ (fun i => a (e i)) :=
  ⟨t.visible.pull inc,t.count.weaken inc,t.left.weaken inc,t.right.weaken inc⟩

theorem phys : Physical Γ (fun i => (a i).X) := t.visible.data.origin.wire

theorem size : Num Γ (fun i => (a i).s) :=
  (t.visible.data.size.add t.visible.parsed.points).add (Num.const Γ 0)

theorem shape : Shape Γ (fun i => (a i).raw) :=
  ⟨t.count,t.visible.data.size,t.visible.parsed.points⟩

theorem cost : Num Γ (fun i => (a i).cost) :=
  t.count.add (t.count.mul t.size)

end Sent

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
