module

public import Isomorphism.LogSquared.RelativeRAM.Power.Trail

@[expose] public section

/-! # Exact output, trace and memory along the successive fans -/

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
variable {x : Fiber} {V : ℕ}
namespace Trail
variable (u : Trail x V)

theorem trace : x.X.log u.solve = u.emit ++ x.X.log u.next.solve := by
  obtain ⟨X,E,W,_,_,_,_,p,c⟩ := u
  cases p with
  | root => rfl
  | step q p r cov hf S limit up =>
    let a : Hop x := ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩
    exact Relay.log x (a.fan c) (Star.follow x.D.base (port x) x.relations x.rel_exact up)

theorem value : x.X.output u.solve = x.X.output u.next.solve := by
  obtain ⟨X,E,W,_,_,_,_,p,c⟩ := u
  cases p with
  | root => rfl
  | step q p r cov hf S limit up =>
    let a : Hop x := ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩
    exact Relay.output x (a.fan c) (Star.follow x.D.base (port x) x.relations x.rel_exact up)

theorem space : u.next.word.length ≤ max u.word.length (extent x V ^ 12) := by
  obtain ⟨X,E,W,_,_,_,_,p,c⟩ := u
  cases p with
  | root => exact le_max_left _ _
  | step q p r cov hf S limit up =>
    let a : Hop x := ⟨_,_,_,_,_,_,_,_,q,p,r,E,W,S,hf⟩
    exact (grid_bound x (a.result c) (a.bound.trans limit) (a.size c)).trans (le_max_right _ _)

theorem budget (j : ℕ) : (u.atStep j).word.length ≤ u.word.length + extent x V ^ 12 := by
  induction j with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    rw [atStep,Function.iterate_succ_apply']
    exact (u.atStep j).space.trans (max_le ih (Nat.le_add_left _ _))

theorem same (j : ℕ) : x.X.output u.solve = x.X.output (u.atStep j).solve := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [atStep,Function.iterate_succ_apply']
    exact ih.trans (u.atStep j).value

end Trail

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
