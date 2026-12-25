module

public import Isomorphism.LogSquared.LocalRAM.ComparisonOrigin
public import GIReduce.Bound.LogSquared.TerminalEntry.AtOrigin

@[expose] public section

/-! # A table at any affine subframe containing the invisible kernel -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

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
  k : ℕ
  hk : X.d ≤ k
  R : Numbered k s G
  L : Type
  [groupL : Group L]
  μ : G →* L
  T : Hint X.d R μ
  fee : ℕ
  h : TerminalEntry.Gateway T X.F X.c X.w X.u X.N
  env : OneSided.Envelope R X.d X.N
  A : Type
  [groupA : Group A]
  E : Scope R A
  entry : μ.ker ≤ E.embed.range
  numbered : k = X.d + s
  good : ∀ q, Wide.valid q (X.f q)

attribute [instance] Atlas.groupG Atlas.groupL Atlas.groupA

structure Fiber extends Atlas where
  H : Type
  [groupH : Group H]
  D : Scope R H
  hi : μ.ker ≤ D.embed.range

attribute [instance] Fiber.groupH

def Atlas.self (x : Atlas) : Fiber := ⟨x,x.A,x.E,x.entry⟩

namespace Fiber

variable (x : Fiber)

abbrev Legal {n : ℕ} (ρ : RightAction x.H (Fin n)) (M : Cells x.H n) :=
  Compatible ρ (entries M) ∧ Row.Rows (x.μ.comp x.D.embed).ker M

abbrev Value := Answer x.H
abbrev reply (y : x.Value) := QuarticJoined.reply x.D.base y
abbrev result (p : x.X.Program x.Value) := x.reply (x.X.output p)
abbrev relations := VisibleTable.relations x.D x.T
abbrev meet := VisibleTable.meet x.D x.h x.fee x.hi
abbrev conjunction := VisibleTable.impose x.D x.h x.fee x.hi

end Fiber

end GI.LogSquared.Wide.Wire.RelativeRun
end
