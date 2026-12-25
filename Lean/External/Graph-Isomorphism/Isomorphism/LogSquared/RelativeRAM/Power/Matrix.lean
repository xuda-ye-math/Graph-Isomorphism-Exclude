module

public import Isomorphism.LogSquared.RelativeRAM.Power.Entry

@[expose] public section

/-! # All ordered comparisons of a tower level on the same limited gate -/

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
namespace Stage
variable (v : Stage)

abbrev queries := Star.matrix (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query
abbrev matrix := Gate.send v.x.h.cap v.queries
abbrev rows := v.x.X.output v.matrix

theorem cell (a b : Fin v.m) : v.rows a b = v.x.X.output (v.program a b) := by
  unfold rows matrix program Sweep.Port.output
  erw [Gate.run,Gate.run]
  exact Star.matrix_apply (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query _ a b

theorem trace : v.x.X.log v.matrix =
    (Tables.Layer.pairs v.m).flatMap (fun j => v.x.X.log (v.program j.1 j.2)) := by
  unfold matrix program Sweep.Port.log Gate.send
  unfold events queries
  erw [Query.requests_substitute,Star.matrix_requests
    (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query
    (Gate.replies v.x.h.cap v.x.X.f),List.flatMap_assoc,List.flatMap_assoc]
  apply congrArg (List.flatMap · (Tables.Layer.pairs v.m))
  funext j
  erw [Query.requests_substitute,List.flatMap_assoc]
  rfl

abbrev word := Focus.grid v.x.D.base v.rows
abbrev upper := packet v.x.D.base v.σ v.rows

end Stage

namespace KnownStage
variable {v : α → Stage} (k : KnownStage Γ v)
include k

theorem pairs : Batch.Pairs Γ (fun i a b => (v i).x.X.log ((v i).program a b))
    (fun i a b => (v i).x.result ((v i).program a b)) := by
  intro β Δ e port value a b ha hb
  exact (k.pull (e := e) (Δ := Δ) ⟨port,value⟩).play a b ha hb

theorem matrix : Plays Γ (fun i => (v i).x.X.log (v i).matrix)
    (fun i => (v i).word) := by
  apply (Plays.square k.data.count k.pairs).congr
  · exact fun i => (v i).trace.symm
  intro i
  rw [Stage.word,← Batch.packed_grid]
  simp only [Stage.cell]
  rfl

theorem stage : Plays Γ (fun i => (v i).x.X.log (v i).matrix)
    (fun i => (v i).upper.encode) := by
  apply k.matrix.finish
  intro β f grid
  apply ((k.data.top.reindex f).append grid).congr
  intro i
  simp only [Stage.upper,Level.top,Graph.FirstPlans.Frame.Layers.packet,Stage.word,
    Function.comp_apply,Tables.Packet.encode,header,First.Request.header,List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put (columns (v (f i)).x.D.base (v (f i)).σ).length)]
  rfl

end KnownStage

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
