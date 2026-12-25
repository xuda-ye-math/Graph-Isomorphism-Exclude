module

public import Isomorphism.LogSquared.LocalRAM.ComparisonOrigin

@[expose] public section

/-! # The local table environment and its faithful subgroups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

structure Atlas where
  X : Sweep.Port
  G : Type
  [groupG : Group G]
  s : ℕ
  R : Numbered X.d s G
  S : Split R
  fee : ℕ
  h : Labels.Margin S X.F X.c X.w X.u X.N

attribute [instance] Atlas.groupG

structure Fiber extends Atlas where
  H : Type
  [groupH : Group H]
  D : Scope R H

attribute [instance] Fiber.groupH

def Atlas.self (x : Atlas) : Fiber := ⟨x,x.G,Scope.self x.R⟩

namespace Fiber

variable (x : Fiber)

abbrev Value := Answer x.H
abbrev reply (y : x.Value) := QuarticJoined.reply x.D.base y
abbrev result (p : x.X.Program x.Value) := x.reply (x.X.output p)
abbrev meet := Series.meet x.D x.h x.fee
abbrev conjunction := Series.impose x.D x.h x.fee

end Fiber

end GI.LogSquared.Wide.Wire.TablesRun
end
