module

public import Isomorphism.LogSquared.RelativeRAM.Power.Slice

@[expose] public section

/-! # Restricted squares on a whole table or one child block -/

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
structure Window extends Cut where
  k : ℕ
  atRow : Fin k → Fin n

namespace Window
variable (v : Window)
abbrev query (i j : Fin v.k) := v.slice (v.atRow i) (v.atRow j)
abbrev program (i j : Fin v.k) := v.send (v.atRow i) (v.atRow j)

abbrev queries := Star.matrix (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query
abbrev matrix := Gate.send v.x.h.cap v.queries
abbrev rows := v.x.X.output v.matrix

theorem cell (a b : Fin v.k) : v.rows a b = v.x.X.output (v.program a b) := by
  unfold rows matrix program Sweep.Port.output
  erw [Gate.run,Gate.run]
  exact Star.matrix_apply (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query _ a b

theorem trace : v.x.X.log v.matrix =
    (Tables.Layer.pairs v.k).flatMap (fun j => v.x.X.log (v.program j.1 j.2)) := by
  unfold matrix program Sweep.Port.log Gate.send
  unfold events queries
  erw [Query.requests_substitute,Star.matrix_requests
    (I := Wide.channel v.x.X.F v.x.X.c v.x.X.w (2*v.x.X.N)) v.query
    (Gate.replies v.x.h.cap v.x.X.f),List.flatMap_assoc,List.flatMap_assoc]
  apply congrArg (List.flatMap · (Tables.Layer.pairs v.k))
  funext j
  erw [Query.requests_substitute,List.flatMap_assoc]
  rfl

abbrev word := Focus.grid v.y.D.base v.rows

end Window

structure WindowData (Γ : Formula.Context α) (v : α → Window) : Prop where
  cut : CutData Γ (fun i => (v i).toCut)
  count : Num Γ (fun i => (v i).k)
  index : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (v (e i)).k, Num Δ (fun i => (a i).val) →
      Num Δ (fun i => ((v (e i)).atRow (a i)).val)

namespace WindowData
variable {v : α → Window} (h : WindowData Γ v)
include h

theorem pairs : Batch.Pairs Γ (fun i a b => (v i).x.X.log ((v i).program a b))
    (fun i a b => (v i).y.result ((v i).program a b)) := by
  intro β Δ e port value a b ha hb
  have inc : Inclusion Γ Δ e := ⟨port,value⟩
  exact (h.cut.pull inc).play (fun i => (v (e i)).atRow (a i))
    (fun i => (v (e i)).atRow (b i)) (h.index inc a ha) (h.index inc b hb)

theorem matrix : Plays Γ (fun i => (v i).x.X.log (v i).matrix)
    (fun i => (v i).word) := by
  apply (Plays.square h.count h.pairs).congr
  · exact fun i => (v i).trace.symm
  intro i
  erw [Window.word,← Batch.packed_grid (v i).y.D.base (v i).rows]
  simp only [Window.cell]
  rfl

end WindowData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
