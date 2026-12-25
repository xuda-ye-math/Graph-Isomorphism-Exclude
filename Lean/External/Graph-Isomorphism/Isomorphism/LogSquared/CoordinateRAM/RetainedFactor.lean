module

public import Isomorphism.LogSquared.CoordinateRAM.BlockCases
public import GIReduce.LogSquared.Coordinates.RetainedBlock
public import Isomorphism.Enumeration.Chief.Rows.Factors

@[expose] public section

/-! # Read each factor of the projected row by solving on stabilizer generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y) (i : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val))

variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

variable (hl : ∀ b, compress (y b).D (a b)) (k : Fin 4)

include h hi ha in
theorem retainedVisible :
    ChiefScan.Layers.VisibleSubset Γ (n := fun b => Physical.count (y b).D (a b) (hl b))
      (fun b => Physical.retained (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k) := by
  intro β Δ e inc v hv
  have z := h.pull e inc
  exact retainedAt z (chartWidths z) (fun b => i (e b)) (hi.weaken inc)
    (fun b => a (e b)) (ha.weaken inc) (fun b => hl (e b)) (fun _ => k)
    (Num.const _ k.val) v hv

include h hi ha in
theorem retainedFactor :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.ambientRows)
      (fun b => Physical.factorMatrix (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k) := by
  let B : ∀ b, Finset (Fin (Physical.count (y b).D (a b) (hl b))) :=
    fun b => Physical.retained (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k
  have vis : ChiefScan.Layers.VisibleSubset Γ B := @retainedVisible α Γ y h i hi a ha hl k
  have hk := fixedKernel (layers h) a ha h.degree hl B (@vis)
  apply (layers h).nativeTable (fun b =>
    Physical.representedFactor (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k)
  apply Word.congr (h.data.projector (fun b => Physical.kernelRows (y b).D (a b) (hl b) (B b)) hk)
  intro b
  exact congrArg (Elimination.row (y b).N.coords.endomorphisms.tests)
    (Physical.retainedProjector (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k).choose_spec.1.symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
