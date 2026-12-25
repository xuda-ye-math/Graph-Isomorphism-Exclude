module

public import Isomorphism.LogSquared.CoordinateRAM.PointGiven
public import Isomorphism.LogSquared.CoordinateRAM.PointSampleMatrix

@[expose] public section

/-! # Expose both native samples and genuine matrices in every enlarged input context -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))


structure Views (Γ : Formula.Context α) {y : α → ChiefJob}
    (i : ∀ b, Index (y b)) (q : ∀ b, LinePair (y b) (i b)) : Prop where
  rank : Num Γ (fun b => size (y b) (i b))
  source : Word Γ (fun b => encode (y b) (i b) (q b).1)
  target : Word Γ (fun b => encode (y b) (i b) (q b).2)
  matrices : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ z, stabilizerAt (y (e z)) (i (e z)),
      Scan.Table Δ (fun z => rowAct (y (e z)) (i (e z)) (g z)) →
      Spectral.Table Δ (fun z => (y (e z)).D.scalarBasis)
        (fun z => List.finRange (size (y (e z)) (i (e z))))
        (fun z => matrix (y (e z)) (i (e z)) (g z))

include h hi in
theorem views (q : ∀ b, (y b).N.VectorPair)
    (hs : Word Γ (fun b => (y b).row (q b).source))
    (ht : Word Γ (fun b => (y b).row (q b).target)) :
    Views Γ i (fun b => sampled (y b) (i b) (q b)) := by
  refine ⟨dimension h i hi, sample h i hi (fun b => (q b).source) hs,
    sample h i hi (fun b => (q b).target) ht, ?_⟩
  intro β Δ e inc g hg
  exact actionMatrix (h.pull e inc) (fun z => i (e z)) (hi.weaken inc) g hg

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
