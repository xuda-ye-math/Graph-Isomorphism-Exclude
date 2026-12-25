module

public import Isomorphism.LogSquared.RelativeRAM.Power.Map

@[expose] public section

/-! # A route cursor whose counter is the remaining number of fans -/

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
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

structure Trail (x : Fiber) (V : ℕ) where
  X : Type
  E : ℕ
  W : ℕ
  l : ℕ
  h : ℕ
  ρ : RightAction x.H (Fin l)
  D : Fin l → Set X
  path : Star.Route (x.denote) X (Wide.width x.X.d x.X.w) E W V ρ D h
  c : Cells x.H l

variable {x : Fiber} {V : ℕ}
namespace Trail
variable (u : Trail x V)

abbrev word := Focus.grid x.D.base u.c
abbrev follow := Star.follow x.D.base (port x) x.relations x.rel_exact u.path u.c
abbrev solve := Relay.send x u.follow

def head : Trail x V → Option (Hop x)
  | ⟨_,_,_,_,_,_,_,.root _ _,_⟩ => none
  | ⟨_,E,W,_,_,_,_,.step q p r _ hf S _ _,_⟩ =>
    some ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩

def next : Trail x V → Trail x V
  | ⟨X,E,W,_,_,ρ,D,.root _ _,c⟩ => ⟨X,E,W,_,_,ρ,D,.root ρ D,c⟩
  | ⟨X,E,W,_,_,_,_,.step q p r _ hf S _ up,c⟩ =>
    let a : Hop x := ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩
    ⟨X,E,W,_,_,_,_,up,a.result c⟩

def emit : Trail x V → Script
  | ⟨_,_,_,_,_,_,_,.root _ _,_⟩ => []
  | ⟨_,E,W,_,_,_,_,.step q p r _ hf S _ _,c⟩ =>
    let a : Hop x := ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩
    x.X.log (a.send c)

abbrev atStep (k : ℕ) := next^[k] u
abbrev last := u.atStep u.h
abbrev script (j : Fin u.h) := (u.atStep j.val).emit

theorem height : u.next.h = u.h - 1 := by
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := u
  cases p <;> rfl

theorem remaining (j : ℕ) : (u.atStep j).h = u.h - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [atStep,Function.iterate_succ_apply',height]
    change (u.atStep j).h - 1 = _
    omega

end Trail

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
