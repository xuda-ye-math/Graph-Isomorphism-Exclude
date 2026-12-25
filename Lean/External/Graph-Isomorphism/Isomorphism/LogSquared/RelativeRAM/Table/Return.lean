module

public import GIMachine.First.Adjusted.Scope
public import Isomorphism.LogSquared.RelativeRAM.Table.Restriction

@[expose] public section

/-! # Returning the primitive answer in the original numbering -/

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

open GI.Graph.FirstPlans.Frame.Layers (columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {s : α → Spot}

theorem Spot.restore (u : Spot) (y : Answer u.T.acting) :
    (u.T.restore u.D y).map (GeneratorCoset.project u.R.action) =
      Fixed.shift u.raw.shift (y.map (GeneratorCoset.project u.K.base.action)) := by
  rw [Aligned.restore,Fixed.shift_project]
  exact congrArg (Fixed.shift u.raw.shift) ((u.T.scope u.D).send_project y)

theorem Marked.restore (k : Marked Γ s) (y : ∀ i, Answer (s i).T.acting)
    (v : Word Γ (fun i => (s i).localGroup.reply (y i))) :
    Word Γ (fun i => (s i).x.self.reply ((s i).T.restore (s i).D (y i))) := by
  have t := Adjusted.transporter_word k.extended
  apply (Adjusted.shift_word false k.size t v).congr
  intro i
  change Adjusted.shift false _ _ (First.Meet.tag ((y i).map (GeneratorCoset.project
    (s i).K.base.action))) = First.Meet.tag
      (((s i).T.restore (s i).D (y i)).map (GeneratorCoset.project (s i).R.action))
  rw [Adjusted.shift_eq,(s i).restore]
  rfl

theorem Spot.trace (u : Spot) (main : GI.CFSG) (r : Rates) :
    u.x.X.log (u.task main r) = u.x.X.log (u.primitive main r) := by
  rw [u.aligned,Sweep.Port.log,events,Query.requests,Query.requests,Query.requests_bind,
    Query.requests,List.append_nil]
  rfl

theorem Spot.value (u : Spot) (main : GI.CFSG) (r : Rates) :
    u.x.X.output (u.task main r) = u.T.restore u.D (u.x.X.output (u.primitive main r)) := by
  rw [u.aligned,Sweep.Port.output,Query.run,Query.run,Query.run_bind,Query.run]

theorem Marked.returned (k : Marked Γ s) (main : GI.CFSG) (r : Rates)
    (p : Plays Γ (fun i => (s i).x.X.log ((s i).primitive main r))
      (fun i => (s i).localGroup.result ((s i).primitive main r))) :
    Plays Γ (fun i => (s i).x.X.log ((s i).task main r))
      (fun i => (s i).x.self.result ((s i).task main r)) := by
  let y := fun i => (s i).x.X.output ((s i).primitive main r)
  have step := Plays.finish (v := fun i =>
    (s i).x.self.reply ((s i).T.restore (s i).D (y i))) p (by
      intro β e hw
      exact (k.pull (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩).restore
        (fun i => y (e i)) hw)
  exact step.congr (fun i => ((s i).trace main r).symm)
    (fun i => congrArg (s i).x.self.reply ((s i).value main r).symm)

end GI.LogSquared.Wide.Wire.RelativeRun
end
