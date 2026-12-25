module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Decode

@[expose] public section

/-! # The search exposes its chart without a supplied isomorphism -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem reindex {β : Type} (f : β → α) :
    Data (Γ.reindex f) (fun i => p (f i)) (fun i => y (f i)) :=
  h.pull ⟨id,fun _ _ => rfl⟩

theorem last (miss : ∀ i, Work.detected (p i) (y i) = none)
    (no : ∀ i, Work.small (p i) (y i) SmallAlt.seven = none) :
    Word Γ (fun i => Work.output (p i) (y i)) := by
  apply cases_word (h.reject SmallAlt.eight)
  · exact (Word.const _ []).congr fun i =>
      (Work.absent _ _ (miss i.val) (no i.val) i.property).symm
  exact (h.reindex Subtype.val).small SmallAlt.eight (fun i => i.property)
    (fun i => Work.eight _ _ (miss i.val) (no i.val))

theorem fallback (miss : ∀ i, Work.detected (p i) (y i) = none) :
    Word Γ (fun i => Work.output (p i) (y i)) := by
  apply cases_word (h.reject SmallAlt.seven)
  · exact (h.reindex Subtype.val).last (fun i => miss i.val) (fun i => i.property)
  exact (h.reindex Subtype.val).small SmallAlt.seven (fun i => i.property)
    (fun i => Work.seven _ _ (miss i.val))

theorem output : Word Γ (fun i => Work.output (p i) (y i)) := by
  apply cases_word h.missed
  · exact (h.reindex Subtype.val).fallback (fun i => i.property)
  exact (h.reindex Subtype.val).large (fun i => i.property)

theorem chart (c : ∀ i, Work.Chart (p i) (y i)) :
    Num Γ (fun i => (c i).m) ∧
    PermList Γ (fun i => (Work.seed (p i) (y i)).generators.map
      (fun g => ((c i).e g).val)) :=
  First.Labels.readNat (h.output.congr fun i => Work.packed _ _ (c i))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
