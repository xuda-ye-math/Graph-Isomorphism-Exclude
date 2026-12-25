module

public import Isomorphism.LogSquared.RelativeRAM.Power.End

@[expose] public section

/-! # Reading the schedule and replacing one level by its table of answers -/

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
structure Env (Γ : Formula.Context α) (y : α → Fiber) (cap : α → ℕ) : Prop where
  phys : Physical Γ (fun i => (y i).X)
  coord : Coordinates Γ y
  bound : Num Γ cap

variable {y : α → Fiber} {cap : α → ℕ}
namespace Env
variable (env : Env Γ y cap)
include env

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Env Δ (fun i => y (e i)) (fun i => cap (e i)) :=
  ⟨env.phys.pull inc,env.coord.pull inc,env.bound.weaken inc⟩

theorem advance (z : ∀ i, Move (y i) (cap i))
    (w : Word Γ (fun i => (z i).start.input)) :
    Plays Γ (fun i => (z i).start.emit) (fun i => (z i).finish.input) := by
  have data := separate (u := fun i => (z i).start) w
  have l := GI.RAM.Quartic.Aligned.Common.Fields.split (w := fun i => legend (z i).p)
    (tail := fun i => plan (z i).up) data.1
  have d : KnownStage Γ (fun i => (z i).stage) :=
    ⟨⟨env.phys,env.coord,data.2,l.1⟩,env.bound⟩
  apply d.stage.finish
  intro β e packet
  exact (GI.RAM.Quartic.Aligned.Common.Fields.frame_word (l.2.reindex e)).append packet

theorem turn (u : ∀ i, State (y i) (cap i)) (w : Word Γ (fun i => (u i).input)) :
    Plays Γ (fun i => (u i).emit) (fun i => (u i).next.input) := by
  apply Plays.cases (Fold.isLess (Num.const Γ 1) (rows w))
  · let f := @Subtype.val α (fun i => 1 < (u i).n)
    choose z hz using fun i : {i // 1 < (u i).n} => (u (f i)).move i.property
    have k := env.pull (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩
    have h := k.advance z ((w.reindex f).congr fun i => congrArg State.input (hz i))
    exact h.congr (fun i => congrArg State.emit (hz i).symm)
      (fun i => congrArg (fun t => t.next.input) (hz i).symm)
  let f := @Subtype.val α (fun i => ¬ 1 < (u i).n)
  apply (Plays.done (w.reindex f)).congr
  · intro i
    have h := (u (f i)).terminal i.property
    have e := (u (f i)).trace
    rw [h.1,h.2.1,List.append_nil] at e
    exact e
  intro i
  exact congrArg State.input ((u (f i)).terminal i.property).1.symm

end Env

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
