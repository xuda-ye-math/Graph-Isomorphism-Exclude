module

public import Isomorphism.LogSquared.RelativeRAM.Power.Gate

@[expose] public section

/-! # Replaying the star leaf from aligned cells and the ordered child image -/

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
namespace Selected
variable {v : α → Visit} (h : Selected Γ v)
include h

theorem empty : Num Γ (fun i => bit ((v i).choices = [])) := by
  apply (bit_isZero (h.board.allowed (fun i => (v i).tops) h.tops).count).congr
  intro i
  simp only [Board.keys,List.length_map,List.length_eq_zero_iff]

theorem present (hp : ∀ i, (v i).choices ≠ []) :
    Plays Γ (fun i => (v i).x.X.log (v i).program)
      (fun i => (v i).x.result (v i).program) := by
  choose z l he using fun i => List.exists_cons_of_ne_nil (hp i)
  have hv := h.board.first (fun i => (v i).tops) h.tops z l he
  have live := h.ready z hv (fun i => (v i).member _ _ (he i))
  exact live.finish.congr (fun i => ((v i).trace _ _ (he i)).symm)
    (fun i => congrArg (v i).x.reply ((v i).output _ _ (he i) (h.phys.valid i)).symm)

theorem play :
    Plays Γ (fun i => (v i).x.X.log (v i).program)
      (fun i => (v i).x.result (v i).program) := by
  apply Plays.cases h.empty
  · let e := @Subtype.val α (fun i => (v i).choices = [])
    apply Plays.congr (Plays.done (Word.bit (Γ.reindex e) false))
    · intro i
      rw [Visit.failure _ i.property]
      rfl
    intro i
    rw [Visit.failure _ i.property]
    rfl
  let e := @Subtype.val α (fun i => (v i).choices ≠ [])
  exact (h.pull (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).present
    (fun i => i.property)

end Selected

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
