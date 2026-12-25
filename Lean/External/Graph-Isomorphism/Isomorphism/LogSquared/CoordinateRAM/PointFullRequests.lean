module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullOutput

@[expose] public section

/-! # Separate the covering group multiplication from the lifted mixed solver -/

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

def ReadsCover : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    PointBoard.CoverProduct Γ (fun b => (branch (y b) (i b)).board)

def ReadsLifted : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      Word Γ (fun b => (delivery (y b) (i b) (q b)).lifted)

theorem reports (c : ReadsCover) (a : ReadsLifted) : Reports := by
  intro α Γ y h l r hr g q v
  have b : PointBoard.CoverTests Γ (fun i => (branch (y i) (r i)).board) := by
    refine ⟨boardTests y h l r hr g,?_⟩
    intro β Δ e inc
    exact c _ (h.pull e inc) (l.pull e inc) (fun i => r (e i)) (hr.weaken inc)
      (pullCut r g inc)
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  obtain ⟨t,m⟩ := DispatchRow.input e b (PermList.count g)
  exact DispatchRow.supply (d := fun i => delivery (y i) (r i) (q i)) t m
    (a y h l r hr g q v t m)

theorem renderLifted (c : ReadsCover) (a : ReadsLifted) : JobTape.ReadsObserved :=
  recoverFromReports (reports c a)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
