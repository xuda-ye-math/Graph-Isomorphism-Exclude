module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Fallback

@[expose] public section

/-! # The natural images are readable on all three successful paths -/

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
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks (Catalogue)
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem large (found : ∀ i, Work.detected (p i) (y i) ≠ none) :
    Word Γ (fun i => Work.output (p i) (y i)) := by
  let b := fun i => Work.book (p i) (y i)
  have ok : ∀ i, (b i).degree ≠ 0 := fun i he => found i ((b i).small_iff.mp he)
  have data : Catalogue.Display Γ b := ⟨h.displayed.1,h.displayed.2,
    _,h.detected,fun i => ((b i).natural_size (ok i)).ge⟩
  apply ((data.chart_ready ok).count.put.append (FactorPlay.Natural.images data ok)).congr
  intro i
  exact (Work.large _ _ (ok i)).symm

theorem small {m : ℕ} (c : SmallAlt.Plan m)
    (found : ∀ i, Work.small (p i) (y i) c ≠ none)
    (reads : ∀ i (e : (Work.seed (p i) (y i)).T ≃* Alt m),
      Work.small (p i) (y i) c = some e →
      Work.output (p i) (y i) = Work.encode (p i) (y i) e) :
    Word Γ (fun i => Work.output (p i) (y i)) := by
  choose e eq using fun i => Option.ne_none_iff_exists'.mp (found i)
  let v := fun i => FactorPlay.Display.image (Work.part (p i) (y i)) (Work.seed (p i) (y i))
  let s : ∀ i, List (v i).G := fun i => (Work.seed (p i) (y i)).generators
  have fin : ∀ i, Finite (v i).G := fun i => Finite.of_injective _ (v i).faithful
  have l : FactorPlay.Small.ScanList Γ v s := ⟨h.displayed.1,h.displayed.2⟩
  have out := l.images c (fun i => (Work.seed (p i) (y i)).generates) e eq
  exact ((Num.const Γ m).put.append out).congr fun i => (reads i (e i) (eq i)).symm

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
