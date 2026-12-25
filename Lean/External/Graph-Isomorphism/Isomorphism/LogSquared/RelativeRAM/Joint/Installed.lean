module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Branches
public import Isomorphism.LogSquared.RelativeRAM.Joint.Live

@[expose] public section

/-! # Replay of every alternating-factor comparison from the original job -/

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
variable (r : Rates)

theorem Visible.replay {z : α → Task} (v : Visible Γ z) :
    Plays Γ (fun i => (z i).x.X.log ((z i).reported r))
      (fun i => (z i).x.result ((z i).reported r)) := by
  have step := Plays.finish (v.execute r)
    (v := fun i => (z i).x.result ((z i).reported r)) (by
      intro β e h
      exact (v.pull (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).restore r h)
  exact step.congr (fun i => ((z i).trace r).symm) (fun _ => rfl)

theorem letters : LetterRuns r := by
  intro α Γ p y h active narrow c
  let z := fun i => Task.mk (p i) (y i) (active i) (narrow i) (c i)
  have v : Visible Γ z := ⟨h⟩
  exact v.replay r

theorem cells {main : GI.CFSG} (child : ChildRuns main) : CellRuns main r :=
  cell_runs child (letters r)

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
