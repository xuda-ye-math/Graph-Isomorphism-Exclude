module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Installed

@[expose] public section

/-! # A split request on a restricted action with a prescribed outer group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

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

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
abbrev _root_.GI.LogSquared.Wide.Wire.RelativeRun.Fiber.denote (x : Fiber) :=
  x.μ.comp x.D.embed

theorem _root_.GI.LogSquared.Wide.Wire.RelativeRun.Fiber.rel_exact (x : Fiber) :
    listGroup x.relations = x.denote.ker :=
  VisibleTable.exact_relations x.D x.T x.hi

structure Crossing where
  x : Fiber
  q : ℕ
  positive : 1 ≤ q
  fits : q ≤ Wide.width x.X.d x.X.w
  W : Subgroup (Perm q)
  bound : GammaHat x.X.d W
  left : GeneratorCoset (Wreath x.H (Fin q))
  right : GeneratorCoset (Wreath x.H (Fin q))
  hl : Star.Inside W left
  hr : Star.Inside W right

namespace Crossing
variable (a : Crossing)
abbrev Source := Wreath a.x.H (Fin a.q)
abbrev raw := a.x.data.ticket a.left a.right a.positive (a.fits.trans a.x.room.limit)
abbrev ticket := a.x.room.submit a.left a.right a.positive a.fits a.bound a.hl a.hr
theorem grade : a.ticket.val.sourceDegree ≤ (2*a.x.X.N)^3 :=
  a.x.room.grade _ _ _ _ _ _ _
abbrev call : Limited a.x.X.F a.x.X.c a.x.X.w a.x.X.u :=
  ⟨a.ticket,fun hj => (Nat.add_le_add_left a.grade _).trans (a.x.h.cap hj)⟩
abbrev θ := Wreath.map (Fin a.q) a.x.data.embed
abbrev joint := a.raw.onSource.comp a.θ
abbrev cost := a.q + a.q*a.x.s
abbrev action := Blocks.number a.x.D.base a.q
abbrev input (c : GeneratorCoset a.Source) := Pullback.coset a.action c
abbrev read := a.x.data.receive a.left a.right a.positive (a.fits.trans a.x.room.limit)
  a.x.D.base a.x.relations (a.x.X.f a.call)
abbrev response := Pullback.reply a.action a.read

end Crossing

structure Ready (Γ : Formula.Context α) (a : α → Crossing) : Prop where
  phys : Physical Γ (fun i => (a i).x.X)
  coord : Coordinates Γ (fun i => (a i).x)
  count : Num Γ (fun i => (a i).q)
  left : Word Γ (fun i => (a i).input (a i).left)
  right : Word Γ (fun i => (a i).input (a i).right)

namespace Ready
variable {a : α → Crossing} (t : Ready Γ a)
include t

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Ready Δ (fun i => a (e i)) :=
  ⟨t.phys.pull inc,t.coord.pull inc,t.count.weaken inc,t.left.weaken inc,t.right.weaken inc⟩

theorem shape : Shape Γ (fun i => (a i).raw) :=
  ⟨t.count,t.coord.size,Num.const Γ 0⟩

theorem cost : Num Γ (fun i => (a i).cost) :=
  t.count.add (t.count.mul t.coord.size)

end Ready

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
