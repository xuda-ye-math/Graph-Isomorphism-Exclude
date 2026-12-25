module

public import Isomorphism.LogSquared.RecoveryRAM.Visible

@[expose] public section

/-! # Connecting the coordinate input to the installed table program -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation GI.Faithful.Ordinary
open GI.Bound GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Quartic
open scoped IsMulCommutative


structure Machine (Γ : Formula.Context α) (y : α → ServiceJob) : Prop where
  shown : ChartData Γ (fun i => (y i).toChart)
  tables : Sweep.TablesPlay Γ (fun i => (y i).port)
  layout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ (fun i => (y i).T) (fun i => (y i).split)
  seen : ∀ i, (y i).Exchanges
  valid : ∀ i, (y i).Valid

namespace Machine
variable {y : α → ServiceJob} (h : Machine Γ y)
include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (inc : Inclusion Γ Δ e) :
    Machine Δ (fun i => y (e i)) where
  shown := h.shown.pull e inc
  tables := Sweep.TablesPlay.pull (Γ := Γ) (x := fun i => (y i).port) h.tables e inc
  layout := h.layout.pull e inc.port inc.value
  seen i := h.seen (e i)
  valid i := h.valid (e i)

variable (q : ∀ i, (y i).N.VectorPair)
    (hl : Word Γ (fun i => (y i).row (q i).source))
    (hr : Word Γ (fun i => (y i).row (q i).target))

include hl hr

theorem play (render : Renders) :
    Plays Γ (fun i => (y i).port.log ((y i).run (q i)))
      (fun i => Solvable.reply (y i).act ((y i).port.output ((y i).run (q i)))) := by
  choose bound margin eq using fun i => h.seen i ((y i).input (q i)) ((y i).Q (q i)).small
  have t := h.tables id ⟨id,fun _ _ => rfl⟩ (fun i => (y i).T)
    (fun i => (y i).split) (fun i => (y i).input (q i)) bound margin h.layout
    (h.shown.packet (y := y) q hl hr render)
  have table : Plays Γ (fun i => (y i).port.log ((y i).run (q i)))
      (fun i => Solvable.reply (y i).T.action ((y i).output (q i))) := by
    apply t.congr
    · exact fun i => (congrArg (y i).port.log (eq i).symm).trans ((y i).log (q i))
    exact fun i => congrArg (fun a => Solvable.reply (y i).T.action ((y i).port.output a))
      (eq i).symm
  apply table.finish
  intro β e hw
  have k := h.pull (Δ := Γ.reindex e) e ⟨id,fun _ _ => rfl⟩
  exact k.shown.correct (y := fun i => y (e i)) (fun i => q (e i)) (hl.reindex e) (hr.reindex e) k.valid hw

end Machine

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
