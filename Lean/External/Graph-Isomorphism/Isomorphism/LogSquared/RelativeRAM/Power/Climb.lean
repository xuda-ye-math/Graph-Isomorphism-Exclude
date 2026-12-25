module

public import Isomorphism.LogSquared.RelativeRAM.Power.Tick

@[expose] public section

/-! # Playing an entire tower with a readable list of parent labels -/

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
variable {y : α → Fiber} {cap : α → ℕ}
namespace Env
variable (env : Env Γ y cap)
include env

variable (u : ∀ i, State (y i) (cap i)) (w : Word Γ (fun i => (u i).input))
include w

theorem loop : Plays Γ (fun i => (y i).X.log (u i).solve)
    (fun i => (u i).last.input) := by
  let t := fun i j => ((u i).atStep j).input
  let p := fun i => (u i).script
  have turn : Fold.Turn Γ (fun i => (u i).n) p t := by
    intro β Δ e inc j _ seen
    apply Plays.congr ((env.pull inc).turn (fun i => (u (e i)).atStep (j i).val) seen)
      (fun _ => rfl)
    intro i
    simp only [t,State.atStep,Function.iterate_succ_apply']
  have n := rows w
  have s := env.coord.size
  have B := (((Cap.fixed_power s 2).add s).add n).add (Num.const Γ 16)
  have total := w.length.add (Cap.fixed_power B 14)
  have out := Plays.fold (p := p) (u := t) w n turn total
    (fun i j _ => ((u i).budget j).2.2)
  exact Plays.congr out (fun i => (u i).full) (fun _ => rfl)

theorem climb : Plays Γ (fun i => (y i).X.log (u i).solve)
    (fun i => (y i).result (u i).solve) := by
  apply Plays.finish (env.loop u w)
  intro β f hw
  let last := fun i => (u (f i)).last
  let a := fun i => (⟨0,(last i).positive⟩ : Fin (last i).n)
  have c := Restrict.select_word (t := fun i => (last i).packetOf)
    (separate (u := last) hw).2 (u := a) (v := a) (Num.const _ 0) (Num.const _ 0)
  exact c.congr (fun i => congrArg (y (f i)).reply (u (f i)).final_answer.symm)

end Env

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
