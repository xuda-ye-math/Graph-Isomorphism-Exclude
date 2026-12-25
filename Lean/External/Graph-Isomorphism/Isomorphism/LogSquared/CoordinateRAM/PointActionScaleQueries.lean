module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionQueries
public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleCalls

@[expose] public section

/-! # Choose common frame scalars on all positive-rank inputs -/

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


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
abbrev Scale := ∀ (y : ChiefJob) (i : Index y) (g : Tape.Element (ambientBoard y i)),
  (tensorGrid y i g).X → y.N.powerBase.Kˣ

def ScaledQueries (a : Scale) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ r : ∀ i, Index (y i), Num Γ (fun i => (r i).val) →
    PermList Γ (fun i => cutRows (y i) (r i)) →
    ∀ g : ∀ i, Tape.Element (ambientBoard (y i) (r i)),
      AmbientView Γ (fun i => ambientBoard (y i) (r i)) g →
    (∀ i, (tensorGrid (y i) (r i) (g i)).m ≠ 0) →
    TensorEntry.Prepared (fun i => (tensorGrid (y i) (r i) (g i)).rescale
      (a (y i) (r i) (g i))) Γ (fun i => (y i).D.scalarBasis)

theorem scaled_of_queries (a : Scale) (p : ScaledQueries a) : ScaledInputs := by
  intro α Γ y h r hr cut g hg
  let z := fun i => tensorGrid (y i) (r i) (g i)
  have hm : Num Γ (fun i => (z i).m) := (SampleChart.dimension h r hr).congr
    fun i => (grid_rank (y i) (r i) (g i)).symm
  have hs : Num Γ (fun i => (z i).l.length) := (slotLength h).congr
    fun i => (grid_length (y i) (r i) (g i)).symm
  let u := @Subtype.val α (fun i => (z i).m ≠ 0)
  have j : Inclusion Γ (Γ.reindex u) u := ⟨id,fun _ _ => rfl⟩
  have read := p (fun i => y (u i)) (h.pull u j) (fun i => r (u i)) (hr.weaken j)
    (cut.weaken j) (fun i => g (u i)) (hg.pull j) (fun i => i.property)
  let w := fun i => a (y i) (r i) (g i)
  exact ⟨w,TensorEntry.inputsOfPositive (fun i => (z i).rescale (w i)) hm hs read⟩

theorem renderRescaled (a : Scale) (p : ScaledQueries a) (q : SolverInputs) : JobTape.ReadsObserved :=
  renderScaled (scaled_of_queries a p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
