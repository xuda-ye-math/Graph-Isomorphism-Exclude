module

public import Isomorphism.LogSquared.CoordinateRAM.PointOuter
public import Isomorphism.LogSquared.CoordinateRAM.PointReduce

@[expose] public section

/-! # Reduce actual row recovery to block lengths, local products and the projected call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

def ReadsWidths : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    PositionTape.Branch.WidthAt Γ (fun b => branch (y b) (i b))

def ReadsProducts : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    Products Γ (fun b => (branch (y b) (i b)).board)

theorem pullCut {y : α → ChiefJob} (i : ∀ b, Index (y b))
    (u : PermList Γ (fun b => cutRows (y b) (i b)))
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    PermList Δ (fun b => cutRows (y (e b)) (i (e b))) := Word.weaken u inc

theorem tests (w : ReadsWidths) (p : ReadsProducts) : ReadsTests := by
  intro α Γ y h l i hi u
  have sizes : PositionTape.Branch.Widths Γ (fun b => branch (y b) (i b)) := by
    intro β Δ e inc
    exact w _ (h.pull e inc) (l.pull e inc) (fun b => i (e b)) (hi.weaken inc)
      (pullCut i u inc)
  apply combine (PositionTape.Branch.fromWidths (selected h i hi) sizes)
  · intro β Δ e inc
    with_reducible_and_instances exact generatorTest (h.pull e inc) (fun b => i (e b)) (hi.weaken inc) (pullCut i u inc)
  · intro β Δ e inc
    exact p _ (h.pull e inc) (l.pull e inc) (fun b => i (e b)) (hi.weaken inc)
      (pullCut i u inc)

theorem readLines (w : ReadsWidths) (p : ReadsProducts) (a : ReadsObserved) : ReadsLines :=
  lines (tests w p) a

theorem recover (w : ReadsWidths) (p : ReadsProducts) (a : ReadsObserved) : Renders :=
  render_from_lines (readLines w p a)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
