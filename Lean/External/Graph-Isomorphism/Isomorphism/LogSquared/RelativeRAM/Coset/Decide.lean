module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Select

@[expose] public section

/-! # Run the large refinement construction only above the numerical threshold -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters

theorem layouts {v : α → Shell} {P : α → Prop} (test : Num Γ (fun i => bit (P i)))
    (yes : Layout (Γ.reindex (@Subtype.val α P)) (fun i => v i.val))
    (no : Layout (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => v i.val)) :
    Layout Γ v := by
  constructor
  · exact cases_word (f := fun i => RAM.ones (v i).V) test yes.bound no.bound
  · exact cases_word (f := fun i => RAM.ones (v i).degree) test yes.degree no.degree
  · apply cases_word test <;> [exact yes.parent; exact no.parent]
  · exact cases_word test yes.leaf no.leaf
  · exact cases_word test yes.levels no.levels

variable {t : α → Tag}

theorem perm_weaken {m : α → ℕ} {l : ∀ i, List (Perm (m i))}
    (w : PermList Γ l) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : PermList Δ (fun i => l (e i)) := Word.weaken w inc

theorem screen_pull (s : Screen Γ t) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Screen Δ (fun i => t (e i)) := by
  refine ⟨s.size.weaken inc,perm_weaken s.images inc,?_⟩
  intro γ Λ f r
  exact s.test (Δ := Λ) (e := e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

theorem decide_width (h : TagData Γ t) (s : Screen Γ t) (r : ∀ i, Regular (t i))
    (b : Num Γ (fun i => Wide.width (t i).x.X.d (t i).x.X.w))
    (large : Layout (Γ.reindex (@Subtype.val α (fun i => ¬ Short (t i))))
      (fun i => (t i.val).blank)) : Profile Γ t := by
  have test : Num Γ (fun i => bit (Short (t i))) := by
    apply (s.size.iteLe b (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    unfold Short
    split
    · exact (bit_true ‹_›).symm
    exact (bit_false ‹_›).symm
  let e := @Subtype.val α (fun i => Short (t i))
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have k := small (h.pull inc) (screen_pull s inc) (fun i => r (e i)) (fun i => i.property)
  exact build_profile h s (layouts test k.toLayout large)

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
