module

public import Isomorphism.LogSquared.LocalRAM.SweepVisit
public import Isomorphism.First.Quartic.Ordinary.RowSlice.Panels

@[expose] public section

/-! # Computing the relation of late classes from retained and null lists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular

open GI.RAM.First.Quartic.Inflation.Affine.Height GI.Height.Alignment
open GI.Quartic.OrdinaryRAM.Regular.Rows

namespace Classes


variable {α : Type} {Γ : Formula.Context α} {r : α → LateSide} (h : ReadSide Γ r)
    (a c : ∀ i, (r i).Row) (ha : Num Γ (fun i => (a i).val)) (hc : Num Γ (fun i => (c i).val))
include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ReadSide Δ (fun b => r (e b)) := by
  have g := h.origin.data
  exact ⟨⟨⟨g.parameter.weaken inc,g.degree.weaken inc,g.measure.weaken inc,
    g.packet.weaken inc,Word.pull g.slice e inc.port inc.value,Word.pull g.source e inc.port inc.value,
    Word.pull g.left e inc.port inc.value,Word.pull g.right e inc.port inc.value,Word.pull g.offset e inc.port inc.value⟩,
    h.origin.top.pull e inc.port inc.value,fun i => h.origin.pointwise (e i)⟩,h.panel.weaken inc⟩

include ha hc

theorem central :
    Num Γ (fun i => bit (((r i).nulls (c i)).all
      (Copies.centralizes (r i).p.x.P (r i).flags (r i).residuals (a i)) = true)) := by
  have v := h.retained heightOperations a ha
  have hn := h.panel.degree
  apply ((v.commutators (h.nulls c hc) hn).included (h.nulls a ha) hn).congr
  intro i
  rw [← Atom.Grow.commutators_map,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (r i).p.onKernel.faithful]
  exact congrArg bit (propext ((r i).centralizes (a i) (c i)))

theorem same :
    Num Γ (fun i => bit ((r i).x.source.lateClass (r i).A (a i) (c i) = true)) := by
  have he := sameIndex (i := a) (j := c) ha hc
  apply (anyBit he (bit_and (h.select heightOperations a ha)
    (central h a c ha hc))).congr
  intro i
  simp only [GI.Faithful.Ordinary.Frame.RowSource.lateClass,Copies.sameClass,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rfl


end Classes

end GI.LogSquared.Wide.Wire.Sweep
end
