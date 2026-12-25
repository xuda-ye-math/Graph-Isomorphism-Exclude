module

public import Isomorphism.LogSquared.RelativeRAM.Power.Cut

@[expose] public section

/-! # The unsifted point stabilizer used by the intersection query -/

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
open GI.RAM.First.Quartic GI.RAM.First.Affine.Chart
open GI.RAM.First.Quartic GI.RAM.First.Affine.Chart
variable {c : α → Cut}

namespace CutData
variable (h : CutData Γ c)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    CutData Δ (fun i => c (e i)) :=
  ⟨h.phys.pull inc,h.coord.pull inc,h.table.weaken inc,h.count.weaken inc,
    Word.weaken h.top inc,h.point.weaken inc,Word.weaken h.shift inc⟩

theorem action : LabelScheme.Actions Γ (fun i => (c i).R) (fun i => (c i).σ) :=
  ⟨h.coord.size,h.count,h.top⟩

theorem arena : Arena Γ (fun i => (c i).x) :=
  RelativeCascade.original (x := fun i => (c i).x) (fun i => (c i).ρ) (fun i => (c i).M) h.table

theorem keep : Word Γ (fun i => (c i).x.reply (c i).keep) := by
  let σ := fun i => (c i).σ
  let x := fun i => (c i).a
  let f := fun i => (c i).R.action
  let l := fun i => (c i).R.gens
  have size : Num Γ (fun i => Fintype.card (Fin (c i).m)) :=
    h.count.congr (fun i => (Fintype.card_fin _).symm)
  have hm : Seed.Matches Γ σ x f := h.action.point x h.point
  have hr := Seed.stages σ x f l h.coord.size size h.arena.gens
    (fun _ => Sift.orbitReps_length _ _ _) hm
  have hg := LabelScheme.Schreier.list (ρ := σ) (x := x) (f := f) hm h.coord.size
    (fun i => Sift.orbitReps (σ i) (x i) (l i)) hr l h.arena.gens
  apply ((Word.bit Γ true).append (Word.append hg (Scan.Table.identity h.coord.size))).congr
  intro i
  simp only [Cut.keep,Star.keep,Fiber.reply,QuarticJoined.reply,Option.map_some,GeneratorCoset.project,map_one]
  rfl

end CutData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
