module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionSamples
public import GIReduce.LogSquared.Coordinates.RefinedSplit
public import Isomorphism.Enumeration.Chief.Rows.Projector

@[expose] public section

/-! # The spectral product at the digits of the refined row -/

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

include h hi in
theorem spectralProduct :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
      (fun b => ((y b).D.lineSlots.map fun j =>
        (y b).D.localMatrix j (lineDigit (y b) (i b) j)).prod) := by
  let n := fun b => (y b).D.lineSlots.length
  let w := layers h
  let l := w.liftFin n
  let a := fun z : Σ b, Fin (n b) => (y z.1).D.lineSlots.get z.2
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have k := Num.finIndex Γ n
  have z := h.pull _ inc
  have digit := readableLine z (chartWidths z) (fun b => i b.1) Sigma.snd (hi.liftFin n) k
  exact Spectral.Table.product (h.data.scalarBasis (fun b => (y b).D)) w.fourthLength
    (fun b => (y b).N.fourthRows_spec) (fun b => (y b).D.lineSlots)
    (fun b j => (y b).D.localMatrix j (lineDigit (y b) (i b) j))
    w.lineLength (l.localMatrix a (l.lineAt (j := Sigma.snd) k) _ digit)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
