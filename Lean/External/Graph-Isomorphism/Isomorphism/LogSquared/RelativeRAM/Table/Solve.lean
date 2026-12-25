module

public import Isomorphism.LogSquared.RelativeRAM.Table.Tick

@[expose] public section

/-! # The table algorithm from its ordered primitive cells -/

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

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)
variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task}
    {b : ∀ i, (x i).Board (z i)}

variable {main : GI.CFSG} {r : Rates}

variable (run : CellRuns main r) (data : ContextData Γ x z)
    (input : Word Γ (fun i => (b i).word))
include run data

include input in
theorem climb :
    Plays Γ (fun i => (x i).X.log ((b i).solve main r))
      (fun i => (x i).self.result ((b i).solve main r)) := by
  apply Plays.finish (loop (b := b) run data input)
  intro β f word
  let t := fun i => (b (f i)).terminal main r
  let v := fun i => (t i).cell (t i).zero (t i).zero
  have cell := Atlas.Board.cell_word (b := t) word (fun i => (t i).zero)
    (fun i => (t i).zero) (Num.const _ 0) (Num.const _ 0)
  have final := GI.Quartic.TableRAM.shrinkWord (fun i => (x (f i)).self.D.base)
    v (data.source.arena.degree.reindex f) cell
  exact final.congr (fun i =>
    congrArg (x (f i)).self.reply ((b (f i)).answer main r).symm)

abbrev Atlas.Task.program {x : Atlas} (z : x.Task) (main : GI.CFSG) (r : Rates) :=
  VisibleTable.solve x.E x.h x.fee x.entry main z.he r z.hd x.hk z.t z.visible z.bound

theorem solve :
    Plays Γ (fun i => (x i).X.log ((z i).program main r))
      (fun i => (x i).self.result ((z i).program main r)) := by
  let call := fun i => VisibleTable.orbit (x i).E (x i).h (x i).fee (x i).entry main (z i).he r
    (z i).hd (x i).hk (z i).t (z i).visible (z i).bound
  apply conjoin call data.source.arena data.source.coordinates data.wire data.source.rows
  intro β Δ f addr he j hj
  have now := data.pull (Δ := Δ) (e := f) ⟨addr,he⟩
  exact climb (b := fun i => (z (f i)).initial (j i)) run now (now.source.initial j hj)

end GI.LogSquared.Wide.Wire.RelativeRun
end
