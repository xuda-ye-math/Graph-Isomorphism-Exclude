module

public import Isomorphism.LogSquared.CoordinateRAM.PointSamplePackage
public import Isomorphism.LogSquared.CoordinateRAM.PointInstance
public import Isomorphism.LogSquared.CoordinateRAM.FirstUnits

@[expose] public section

/-! # Read a projective reply by an ordered table test and a projected call -/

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
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

theorem BranchFacts.read {v : α → PositionTape.Branch} {p : α → AtlasPort} {m : α → ℕ}
    {s : ∀ i, List (Perm (m i))} {b r : α → Bits}
    (facts : ∀ i, BranchFacts (v i) (p i) (s i) (b i) (r i))
    (hm : Num Γ m) (hs : PermList Γ s)
    (h : PointBoard.LocalTests Γ (fun i => (v i).board)) (hb : Word Γ b) :
    Word Γ r :=
  PortFacts.read (x := fun i => (v i).board) (p := p) (s := s) (b := b)
    facts hm hs h hb

def ReadsTests : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    PointBoard.LocalTests Γ (fun b => (branch (y b) (i b)).board)

def ReadsObserved : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      Word Γ (fun b => observed (y b) (i b) (q b))

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem lineWord_sampled (y : ChiefJob) (i : Index y) (q : y.N.VectorPair) :
    lineWord y i (sampled y i q) = lineBits y i q := by
  rfl

theorem lines (t : ReadsTests) (a : ReadsObserved) : ReadsLines := by
  intro α Γ y h l i hi u q hl hr
  let x := fun b => sampled (y b) (i b) (q b)
  have hw := BranchFacts.read (fun b => facts (y b) (i b) (x b)) h.data.degree u
    (t y h l i hi u) (a y h l i hi u x (SampleChart.views h i hi q hl hr))
  exact hw.congr fun b => lineWord_sampled (y b) (i b) (q b)

theorem render (t : ReadsTests) (a : ReadsObserved) : Renders :=
  render_from_lines (lines t a)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
