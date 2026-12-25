module

public import Isomorphism.LogSquared.JointRAM.Return

@[expose] public section

/-! # A short wreath request on an arbitrary split presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
structure Channel where
  X : Sweep.Port
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered X.d s G
  S : Split R
  h : SplitFrame.Fits S X.F X.c X.w X.u (2*X.N) (Wide.width X.d X.w)
  w : WreathRequest X.d G

attribute [instance] Channel.group

namespace Channel
variable (a : Channel)
abbrev data := SplitFrame.base a.S a.X.w
abbrev bound := a.w.short.trans (width_lower a.X.d a.X.w)
abbrev raw := a.data.ticket a.w.left a.w.right a.w.positive (a.bound.trans a.h.limit)
abbrev call := SplitFrame.packet a.h a.w a.bound
abbrev step := a.X.script a.call
abbrev read := SplitFrame.decode a.h a.w a.bound (a.X.f a.call)
abbrev response := a.w.response a.R a.read
abbrev θ := Wreath.map (Fin a.w.q) a.data.embed
abbrev joint := a.raw.onSource.comp a.θ
abbrev cost := a.w.q + a.w.q*a.s
abbrev input (c : GeneratorCoset a.w.Source) := Pullback.coset (Blocks.number a.R a.w.q) c

end Channel

structure Sent (Γ : Formula.Context α) (a : α → Channel) : Prop where
  phys : Physical Γ (fun i => (a i).X)
  size : Num Γ (fun i => (a i).s)
  gens : PermList Γ (fun i => (a i).R.gens.map (a i).R.action)
  split : TableLocal.Given Γ (fun i => (a i).R) (fun i => (a i).S)
  count : Num Γ (fun i => (a i).w.q)
  left : Word Γ (fun i => (a i).input (a i).w.left)
  right : Word Γ (fun i => (a i).input (a i).w.right)

namespace Sent
variable {a : α → Channel} (t : Sent Γ a)
include t

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Sent Δ (fun i => a (e i)) :=
  ⟨t.phys.pull inc,t.size.weaken inc,Word.weaken t.gens inc,t.split.pull e inc.port inc.value,
    t.count.weaken inc,t.left.weaken inc,t.right.weaken inc⟩

theorem shape : Shape Γ (fun i => (a i).raw) :=
  ⟨t.count,t.split.topSize,t.split.localSize⟩

theorem cost : Num Γ (fun i => (a i).cost) :=
  t.count.add (t.count.mul t.size)

end Sent

end GI.LogSquared.Wide.Wire.JointPlay
end
