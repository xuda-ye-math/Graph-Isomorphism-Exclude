module

public import Isomorphism.LogSquared.RelativeRAM.Power.Space

@[expose] public section

/-! # The concatenated stage scripts and the unique terminal cell -/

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
variable {x : Fiber} {V : ℕ}

namespace State
variable (u : State x V)

theorem stopped : ¬2 ≤ u.last.n :=
  descent next State.n (fun y => y.drops) (fun y h => (y.terminal h).1) u.n u le_rfl

theorem full : (List.finRange u.n).flatMap u.script = x.X.log u.solve := by
  have e := emit_prefix next emit (fun y => x.X.log y.solve) (fun y => y.trace) u.n u
  change _ = _ ++ x.X.log u.last.solve at e
  rw [(u.last.terminal u.stopped).2.1] at e
  exact (e.trans (List.append_nil _)).symm

theorem same (k : ℕ) : x.X.output u.solve = x.X.output (u.atStep k).solve := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atStep,Function.iterate_succ_apply']
    exact ih.trans (u.atStep k).value

theorem final_answer : x.X.output u.solve = u.last.first :=
  (u.same u.n).trans (u.last.terminal u.stopped).2.2

end State

variable {y : α → Fiber} {cap : α → ℕ} {u : ∀ i, State (y i) (cap i)}

theorem separate (input : Word Γ (fun i => (u i).input)) :
    Word Γ (fun i => plan (u i).T) ∧ Word Γ (fun i => (u i).packetOf.encode) :=
  GI.RAM.Quartic.Aligned.Common.Fields.split (w := fun i => plan (u i).T)
    (tail := fun i => (u i).packetOf.encode) input

theorem rows (input : Word Γ (fun i => (u i).input)) : Num Γ (fun i => (u i).n) :=
  Restrict.rows_num (t := fun i => (u i).packetOf) (separate input).2

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
