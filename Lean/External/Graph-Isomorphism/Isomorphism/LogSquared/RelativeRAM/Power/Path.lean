module

public import Isomorphism.LogSquared.RelativeRAM.Power.Position

@[expose] public section

/-! # Replay each prescribed level, addressing the schedule by depth only -/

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
variable {y : α → Fiber} {V : α → ℕ} {u : ∀ i, Trail (y i) (V i)}

structure PathData (Γ : Formula.Context α) {y : α → Fiber} {V : α → ℕ}
    (u : ∀ i, Trail (y i) (V i)) : Prop where
  env : Env Γ y V
  height : Num Γ (fun i => (u i).h)
  instruction : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (u (e i)).h, Num Δ (fun i => (j i).val) →
      MapData Δ (y := fun i => y (e i)) (fun i => (u (e i)).instruction (j i))

namespace PathData
variable (h : PathData Γ u)
include h

theorem turn : Fold.Turn Γ (fun i => (u i).h) (fun i => (u i).script)
    (fun i j => ((u i).atStep j).word) := by
  intro β Δ e inc j hj w
  let a := fun i => (u (e i)).instruction (j i)
  let y₀ := fun i => (u (e i)).atStep (j i).val
  have inst := h.instruction inc j hj
  have cur := h.env.pull inc
  choose z hz he hn using fun i => (y₀ i).expose (a i)
    (Option.some_get ((y₀ i).present ((u (e i)).active (j i)))).symm
  apply (inst.play cur.phys cur.coord z (w.congr hz)).congr (fun i => (he i).symm)
  intro i
  change _ = ((u (e i)).atStep ((j i).val+1)).word
  rw [Trail.atStep,Function.iterate_succ_apply']
  exact (hn i).symm

theorem loop (w : Word Γ (fun i => (u i).word)) :
    Plays Γ (fun i => (y i).X.log (u i).solve) (fun i => (u i).last.word) := by
  have s := h.env.coord.size
  have B := (((Cap.fixed_power s 2).add s).add h.env.bound).add (Num.const Γ 16)
  have total := w.length.add (Cap.fixed_power B 12)
  have p := Plays.fold (p := fun i => (u i).script) (u := fun i j => ((u i).atStep j).word)
    w h.height h.turn total (fun i j _ => (u i).budget j)
  exact Plays.congr p (fun i => (u i).full) (fun _ => rfl)

end PathData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
