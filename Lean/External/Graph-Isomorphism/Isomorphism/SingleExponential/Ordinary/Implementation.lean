module

public import Isomorphism.SingleExponential.Ordinary.Entry.Machine
public import Isomorphism.SingleExponential.Chief.Install
public import Isomorphism.SingleExponential.Tables.Work
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Installed
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Run
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Bridge
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Program
public import Isomorphism.First.Quartic.Ordinary.RowLast.Installed
public import Isomorphism.Quartic.Model.Reduced.Active
public import Isomorphism.Quartic.Model.Reduced.Scripts

@[expose] public section

/-!
# Physical programs for the short ordinary solver

The chief tables and the nonprincipal cells both use the supplied
span solver. The active equations, the comparative row scans and
the vector, chart and attachment scripts all see the same unary
allowance. Their programs precede the degree and the transcript.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.Quartic GI.Quartic.OrdinaryRAM GI.Quartic.Model.Reduced.Installed
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.Auxiliary.SingleExponential (Solver Physical)

variable (main : GI.CFSG.Factors) (aux : Solver) (physical : Physical aux)

theorem installed_resources :
    letI := GI.Vector.Affine.Frame.Chief.shortCells aux
    ∃ B : Components, resources main aux physical B := by
  let := GI.Vector.Affine.Frame.Chief.shortCells aux
  let := structuralCells (β := 1)
  let := Timing.chart main aux physical
  have table : TableRAM.EnumerationComputes (activeTables main) Timing.work :=
    TableRAM.SingleExponential.matching base.rates
      (a := GI.Faithful.Ordinary.Frame.Enumeration.Model.exponent) (fun _ _ => main.aut)
  have render : Terminal.RendersAt :=
    Terminal.rendersAt_short main aux physical
      (Terminal.SingleExponential.renders_of_physical physical)
  have equations : ActiveRoutineExists main :=
    active_of_tables main table
      (External.top_of_render _ _ table ChiefScan.refine render _ _)
      (Principal.principal_program _ _ table _ _)
  have jobs : AuxiliaryBlocksExist main :=
    auxiliary_of_scripts main (trace_price main)
      (vector_of_render main TableRAM.SingleExponential.lifted render.relative)
      (chart_of_tables main table) (attachment_of_tables main table)
  obtain ⟨B,h⟩ := (implementations_iff main).mpr ⟨initializers main table,equations,jobs⟩
  obtain ⟨C,hc⟩ := remaining_of_starts main B h
  exact ⟨components main C,ready_of_remaining main C hc⟩

def shortReplay :
    letI := GI.Vector.Affine.Frame.Chief.shortCells aux
    GI.Quartic.Large.Entry.Replay GI.Enumeration.Table.reserve
      (fun _ hd => installed main aux base 0 hd) :=
  letI := GI.Vector.Affine.Frame.Chief.shortCells aux
  installedReplay main aux physical _ (Classical.choose_spec (installed_resources main aux physical))

end GI.SingleExponential.Frames
