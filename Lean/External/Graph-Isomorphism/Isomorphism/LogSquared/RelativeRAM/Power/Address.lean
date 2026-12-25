module

public import Isomorphism.LogSquared.RelativeRAM.Power.Diagram

@[expose] public section

/-! # The numerical depth determines the instruction before any query is made -/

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

namespace Diagram
variable (v : Diagram)

theorem first (h j : ℕ) (e : j+(h+1) = v.k) (z : Cells v.x.H (v.count j)) :
    (v.suffix (h+1) j e z).head = some (v.atLevel ⟨j,by omega⟩) := by
  unfold suffix
  rw [Star.Flags.Parts.routeFrom]
  rfl

theorem advance (h j : ℕ) (e : j+(h+1) = v.k) (z : Cells v.x.H (v.count j)) :
    (v.suffix (h+1) j e z).next = v.suffix h (j+1) (by omega)
      ((v.atLevel ⟨j,by omega⟩).result z) := by
  unfold suffix
  rw [Star.Flags.Parts.routeFrom]
  rfl

variable (c : Cells v.x.H v.n)

theorem position (j h : ℕ) (e : j+h = v.k) :
    ∃ z, (v.start c).atStep j = v.suffix h j e z := by
  induction j generalizing h with
  | zero =>
    have he : h = v.k := by omega
    subst h
    exact ⟨_,rfl⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih (h+1) (by omega)
    refine ⟨(v.atLevel ⟨j,by omega⟩).result z,?_⟩
    rw [Trail.atStep,Function.iterate_succ_apply']
    exact (congrArg Trail.next hz).trans (v.advance h j _ z)

theorem address (j : Fin v.k) : (v.start c).instruction j = v.atLevel j := by
  apply Option.some.inj
  rw [Trail.instruction,Option.some_get]
  obtain ⟨z,hz⟩ := v.position c j.val ((v.k-j.val-1)+1) (by omega)
  rw [hz]
  exact v.first _ _ _ z

end Diagram

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
